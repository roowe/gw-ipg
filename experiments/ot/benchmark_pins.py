"""Compare PINS with exact EMD and ripALM on the static OT benchmark."""

import argparse
from contextlib import nullcontext
import csv
import ctypes
from pathlib import Path
import resource
import sys
from time import perf_counter
from zipfile import Path as ZipPath, ZipFile

import numpy as np
from scipy.spatial.distance import cdist

from benchmark import (
    DOTMARK_DATA, LP_STOP_STATUS, instances, load_native_emd, measure, solve_native,
)
from benchmark_ripalm import load_ripalm, plan_metrics, solve_ripalm


class Grid(ctypes.Structure):
    _fields_ = [
        ("side", ctypes.c_uint32),
        ("rows", ctypes.POINTER(ctypes.c_uint32)),
        ("cols", ctypes.POINTER(ctypes.c_uint32)),
    ]


class Options(ctypes.Structure):
    _fields_ = [
        ("eta", ctypes.c_double),
        ("tolerance", ctypes.c_double),
        ("time_ms", ctypes.c_uint32),
        ("max_outer", ctypes.c_uint32),
    ]


class Result(ctypes.Structure):
    _fields_ = [
        ("outer_iterations", ctypes.c_size_t),
        ("newton_steps", ctypes.c_size_t),
        ("objective", ctypes.c_double),
        ("marginal_l1", ctypes.c_double),
        ("gap_bound", ctypes.c_double),
    ]


def load_pins(path):
    solver = ctypes.CDLL(str(path.resolve())).ot_pins
    array = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
    solver.argtypes = [
        ctypes.c_size_t, ctypes.c_size_t, array, array, ctypes.c_void_p,
        ctypes.POINTER(Grid), ctypes.c_void_p, ctypes.POINTER(Options), ctypes.POINTER(Result),
    ]
    solver.restype = ctypes.c_int
    return solver


def solve_pins(solver, options, a, b, costs=None, grid=None):
    plan = np.empty_like(costs) if costs is not None else np.empty((a.size, b.size))
    result = Result()
    status = solver(
        a.size, b.size, a, b, costs.ctypes.data if costs is not None else None,
        ctypes.byref(grid) if grid is not None else None, plan.ctypes.data,
        ctypes.byref(options), ctypes.byref(result),
    )
    if status != 0 and status not in LP_STOP_STATUS:
        raise RuntimeError(f"Zig PINS failed with status {status}")
    return plan if result.outer_iterations else None, result, LP_STOP_STATUS.get(status, "returned")


def checked_metrics(plan, result, a, b, costs, reference, tolerance):
    linear, _, residual, _ = plan_metrics(plan, a, b, costs)
    excess = linear - reference
    if (
        not np.isfinite(plan).all() or plan.min() < 0
        or abs(linear - result.objective) > 1e-10
        or abs(residual - result.marginal_l1) > 1e-10
        or residual > tolerance or abs(excess) > tolerance
        or not 0 <= result.gap_bound <= tolerance
    ):
        raise RuntimeError(f"PINS check failed: residual={residual}, excess={excess}, gap={result.gap_bound}")
    return residual, excess


def measure_pins(pins, options, a, b, costs):
    times = []
    for _ in range(3):
        started = perf_counter()
        plan, result, status = solve_pins(pins, options, a, b, costs)
        times.append((perf_counter() - started) * 1000)
        if status != "returned":
            break
    return float(np.median(times)), plan, result, status


def run_static(args, writer):
    emd = load_native_emd(args.emd_library)
    ripalm = load_ripalm(args.ripalm_library)
    pins = load_pins(args.pins_library)
    options = Options(args.eta, args.tolerance, args.time_ms, args.max_outer)
    writer.writerow((
        "dataset", "case", "seed", "rows", "cols", "solver", "ms", "status",
        "marginal_l1", "linear_excess_vs_emd", "gap", "outer_iterations", "newton_steps",
    ))
    for dataset, case, seed, a, b, costs in instances(args.dotmark):
        costs = np.ascontiguousarray((costs - costs.min()) / np.ptp(costs))
        key = (dataset, case, seed, *costs.shape)
        elapsed, (plan, reference, _), status = measure(solve_native, emd, a, b, costs)
        _, _, residual, _ = plan_metrics(plan, a, b, costs)
        writer.writerow((*key, "Native EMD", elapsed, status, residual, 0, "", "", ""))
        elapsed, solved, status = measure(solve_ripalm, ripalm, args.time_ms, 0.0, a, b, costs)
        if solved is None:
            writer.writerow((*key, "Zig ripALM", elapsed, status, "", "", "", "", ""))
        else:
            plan, result = solved
            linear, _, residual, _ = plan_metrics(plan, a, b, costs)
            if residual > 5e-8 or abs(linear - reference) > 2e-7:
                raise RuntimeError(f"{key}: ripALM failed validation")
            writer.writerow((
                *key, "Zig ripALM", elapsed, status, residual, linear - reference,
                result.primal_dual_gap, result.outer_iterations, result.newton_steps,
            ))
        elapsed, plan, result, status = measure_pins(pins, options, a, b, costs)
        if status == "returned":
            residual, excess = checked_metrics(plan, result, a, b, costs, reference, args.tolerance)
        elif plan is not None:
            residual, excess = result.marginal_l1, result.objective - reference
        else:
            residual, excess = "", ""
        writer.writerow((
            *key, "Zig PINS", elapsed, status, residual, excess,
            result.gap_bound if plan is not None else "", result.outer_iterations, result.newton_steps,
        ))


def grid_marginals(root, side, category):
    masses = []
    indices = []
    for image in (1001, 1002):
        with (root / category / f"data{side}_{image}.csv").open("rb") as file:
            pixels = np.loadtxt(file, delimiter=",").ravel()
        kept = np.flatnonzero(pixels > 0).astype(np.uint32)
        values = pixels[kept]
        masses.append(values / values.sum())
        indices.append(kept)
    return *masses, *indices


def run_memory(args, writer):
    side = args.side
    if args.dotmark.is_dir():
        a, b, rows, cols = grid_marginals(args.dotmark, side, args.category)
    else:
        with ZipFile(args.dotmark) as archive:
            a, b, rows, cols = grid_marginals(ZipPath(archive, "Data/"), side, args.category)
    if args.memory == "emd":
        solver = load_native_emd(args.emd_library)
        started = perf_counter()
        costs = cdist(
            np.column_stack(divmod(rows, side)), np.column_stack(divmod(cols, side)),
            metric="sqeuclidean",
        )
        costs /= 2 * (side - 1) ** 2
        plan, objective, _ = solve_native(solver, a, b, costs)
        status = "returned"
        result = Result(objective=objective)
    else:
        solver = load_pins(args.pins_library)
        options = Options(args.eta, args.tolerance, args.time_ms, args.max_outer)
        index_pointer = ctypes.POINTER(ctypes.c_uint32)
        grid = Grid(side, rows.ctypes.data_as(index_pointer), cols.ctypes.data_as(index_pointer))
        started = perf_counter()
        plan, result, status = solve_pins(solver, options, a, b, grid=grid)
    elapsed = perf_counter() - started
    if plan is not None:
        residual = max(np.abs(plan.sum(1) - a).sum(), np.abs(plan.sum(0) - b).sum())
        if args.memory == "pins" and abs(residual - result.marginal_l1) > 1e-10:
            raise RuntimeError("Streamed PINS marginal residual differs from its returned dense coupling")
    peak_rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        peak_rss *= 1024
    writer.writerow((
        "solver", "side", "category", "rows", "cols", "seconds", "peak_rss_mib",
        "status", "linear_cost", "marginal_l1", "gap_bound", "outer_iterations", "newton_steps",
    ))
    writer.writerow((
        args.memory, side, args.category, a.size, b.size, elapsed, peak_rss / 2**20, status,
        result.objective if plan is not None else "", residual if plan is not None else "",
        result.gap_bound if result.outer_iterations else "", result.outer_iterations, result.newton_steps,
    ))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("emd_library", type=Path)
    parser.add_argument("ripalm_library", type=Path)
    parser.add_argument("pins_library", type=Path)
    parser.add_argument("--dotmark", type=Path, default=DOTMARK_DATA)
    parser.add_argument("--time-ms", type=int, default=3000)
    parser.add_argument("--eta", type=float, default=0.01)
    parser.add_argument("--tolerance", type=float, default=5e-8)
    parser.add_argument("--max-outer", type=int, default=2000)
    parser.add_argument("--memory", choices=("emd", "pins"), help="Run one DOTmark case in this process")
    parser.add_argument("--side", type=int, default=64)
    parser.add_argument("--category", default="CauchyDensity")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not 0 < args.time_ms < 2**31 or not 0 < args.max_outer < 2**32:
        parser.error("iteration and time budgets must be positive integers within C ABI limits")
    if not 0 < args.eta < np.inf or not 0 < args.tolerance < np.inf or not 2 <= args.side <= 32768:
        parser.error("eta and tolerance must be positive and finite, and side must be in [2, 32768]")
    with (args.output.open("w", newline="", buffering=1) if args.output else nullcontext(sys.stdout)) as out:
        (run_memory if args.memory else run_static)(args, csv.writer(out))


if __name__ == "__main__":
    main()
