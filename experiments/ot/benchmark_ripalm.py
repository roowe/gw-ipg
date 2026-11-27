"""Compare linear EMD and ripALM at several quadratic regularization strengths."""

import argparse
from contextlib import nullcontext
import csv
import ctypes
import sys
from pathlib import Path

import numpy as np

from benchmark import (
    DOTMARK_DATA,
    LP_STOP_STATUS,
    LpStopped,
    instances,
    load_native_emd,
    measure,
    solve_native,
    solve_pot,
)


class RipalmResult(ctypes.Structure):
    _fields_ = [
        ("outer_iterations", ctypes.c_size_t),
        ("newton_steps", ctypes.c_size_t),
        ("primal_dual_gap", ctypes.c_double),
    ]


def load_ripalm(path):
    solver = ctypes.CDLL(str(path.resolve())).ot_ripalm
    array = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
    solver.argtypes = [
        ctypes.c_size_t, ctypes.c_size_t, array, array, array, array,
        ctypes.c_int, ctypes.c_double, ctypes.POINTER(RipalmResult),
    ]
    solver.restype = ctypes.c_int
    return solver


def solve_ripalm(solver, milliseconds, strength, a, b, costs):
    plan = np.empty_like(costs)
    result = RipalmResult()
    status = solver(*costs.shape, a, b, costs, plan, milliseconds, strength, ctypes.byref(result))
    if status in LP_STOP_STATUS:
        raise LpStopped(LP_STOP_STATUS[status])
    if status != 0:
        raise RuntimeError(f"Zig ripALM failed with status {status}")
    return plan, result


def plan_metrics(plan, a, b, costs):
    residual = max(np.abs(plan.sum(1) - a).sum(), np.abs(plan.sum(0) - b).sum())
    return np.sum(plan * costs), np.sum(plan**2), residual, np.count_nonzero(plan > 1e-12)


def run_cases(args, output):
    native_emd = load_native_emd(args.emd_library)
    ripalm = load_ripalm(args.ripalm_library)
    strengths = (0.0, 0.1, 1.0) if args.strengths is None else args.strengths
    writer = csv.writer(output)
    writer.writerow((
        "dataset", "case", "seed", "rows", "cols", "solver", "lambda", "ms", "status",
        "linear_cost", "linear_excess_vs_emd", "frobenius_squared", "regularized_objective",
        "regularized_improvement_vs_emd", "marginal_l1", "positive_entries",
        "primal_dual_gap", "outer_iterations", "newton_steps",
    ))
    for dataset, case, seed, a, b, costs in instances(args.dotmark):
        costs = np.ascontiguousarray((costs - costs.min()) / np.ptp(costs))
        key = (dataset, case, seed, *costs.shape)
        elapsed, (emd_plan, emd_value, _), status = measure(solve_native, native_emd, a, b, costs)
        _, pot_value, _ = solve_pot(a, b, costs)
        emd_linear, emd_norm_sq, emd_residual, emd_positive = plan_metrics(emd_plan, a, b, costs)
        np.testing.assert_allclose([emd_linear, emd_value], pot_value, rtol=0, atol=1e-12)
        if emd_residual > 1e-12:
            raise RuntimeError(f"{key}: invalid EMD marginal residual {emd_residual}")
        writer.writerow((
            *key, "Native EMD", 0, elapsed, status, emd_linear, 0,
            emd_norm_sq, emd_linear, 0, emd_residual, emd_positive, "", "", "",
        ))

        for strength in strengths:
            elapsed, solved, status = measure(solve_ripalm, ripalm, args.time_ms, strength, a, b, costs)
            prefix = (*key, "Zig ripALM", strength, elapsed)
            if solved is None:
                writer.writerow((*prefix, status, *("",) * 10))
                continue
            plan, diagnostics = solved
            if not np.isfinite(plan).all() or plan.min() < 0:
                writer.writerow((*prefix, "numerical_check_failed", *("",) * 10))
                continue
            linear, norm_sq, residual, positive = plan_metrics(plan, a, b, costs)
            excess = linear - emd_linear
            objective = linear + strength * norm_sq / 2
            improvement = emd_linear + strength * emd_norm_sq / 2 - objective
            gap = diagnostics.primal_dual_gap
            if (
                residual > 1e-7
                or not np.isfinite(gap)
                or not 0 <= gap <= 5e-8
                or excess < -2e-7
                or improvement < -2e-7
            ):
                status = "numerical_check_failed"
                print(
                    f"{key}, lambda={strength}: residual={residual}, gap={gap}, excess={excess}",
                    file=sys.stderr,
                )
            writer.writerow((
                *prefix, status, linear, excess, norm_sq, objective, improvement, residual,
                positive, gap, diagnostics.outer_iterations, diagnostics.newton_steps,
            ))
        output.flush()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("emd_library", type=Path)
    parser.add_argument("ripalm_library", type=Path)
    parser.add_argument("--dotmark", type=Path, default=DOTMARK_DATA)
    parser.add_argument(
        "--lambda", type=float, dest="strengths", action="append",
        help="Repeat to override the default 0, 0.1, 1",
    )
    parser.add_argument("--time-ms", type=int, default=3000)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not 0 < args.time_ms <= 2**31 - 1:
        parser.error("--time-ms must be a positive C int")
    if args.strengths and any(
        not 0 <= strength <= np.finfo(np.float64).max / 1e4 for strength in args.strengths
    ):
        parser.error("--lambda must be finite and nonnegative")
    with (
        args.output.open("w", newline="") if args.output else nullcontext(sys.stdout)
    ) as output:
        run_cases(args, output)


if __name__ == "__main__":
    main()
