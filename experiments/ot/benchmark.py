"""Time native OT and LP solvers on the same static inputs."""

import argparse
import csv
import ctypes
import sys
from contextlib import nullcontext
from pathlib import Path
from statistics import median
from time import perf_counter
from zipfile import Path as ZipPath, ZipFile

import numpy as np
import ot
import scipy
from gwipg.benchmarks.graph_alignment import generate_gw_graph_instance_noisy
from scipy.spatial.distance import cdist

MAX_ITERATIONS = 1_000_000
DOTMARK_DATA = Path(__file__).parent / "data" / "dotmark"
LP_NAMES = {"highs": "HiGHS", "clp": "Clp", "glpk": "GLPK", "glop": "GLOP", "ripalm": "Zig ripALM"}
LP_STOP_STATUS = {1: "time_limit", 5: "iteration_limit", 6: "numerical_check_failed"}


class LpStopped(Exception):
    pass


def instances(dotmark_path):
    for n in (100, 300, 500):
        for seed in range(3):
            _, _, cx, cy, a, b, perm = generate_gw_graph_instance_noisy(n=n, seed=seed)
            aligned = np.zeros((n, n))
            aligned[perm, np.arange(n)] = 1 / n
            coupling = (np.outer(a, b) + aligned) / 2
            yield "GW", str(n), seed, a, b, -2 * cx @ coupling @ cy

            rng = np.random.default_rng(seed)
            m = n * 3 // 2
            a = rng.dirichlet(np.ones(n))
            b = rng.dirichlet(np.ones(m))
            yield "Random", f"{n}x{m}", seed, a, b, rng.random((n, m))

    if dotmark_path.is_dir():
        yield from dotmark_instances(dotmark_path)
    else:
        with ZipFile(dotmark_path) as archive:
            yield from dotmark_instances(ZipPath(archive, "Data/"))


def dotmark_instances(data_root):
    coords = np.indices((32, 32)).reshape(2, -1).T
    grid = cdist(coords, coords, metric="sqeuclidean")
    for category in ("CauchyDensity", "ClassicImages", "MicroscopyImages"):
        masses = []
        for image in (1001, 1002):
            with (data_root / category / f"data32_{image}.csv").open("rb") as file:
                masses.append(np.loadtxt(file, delimiter=",").ravel())
        a, b = masses
        rows, cols = a > 0, b > 0
        a, b = a[rows], b[cols]
        yield "DOTmark", category, 0, a / a.sum(), b / b.sum(), grid[np.ix_(rows, cols)]


def load_native_emd(path):
    native = ctypes.CDLL(str(path.resolve())).ot_emd
    array = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
    native.argtypes = [
        ctypes.c_size_t, ctypes.c_size_t, array, array, array, array,
        ctypes.POINTER(ctypes.c_double), ctypes.c_uint64,
    ]
    native.restype = ctypes.c_int
    return native


def load_lp(path):
    library = ctypes.CDLL(str(path.resolve()))
    solver = library.ot_lp
    array = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
    solver.argtypes = [ctypes.c_size_t, ctypes.c_size_t, array, array, array, array, ctypes.c_int]
    solver.restype = ctypes.c_int
    return solver


def solve_lp(native, milliseconds, a, b, costs):
    plan = np.empty_like(costs)
    status = native(*costs.shape, a, b, costs, plan, milliseconds)
    if status in LP_STOP_STATUS:
        raise LpStopped(LP_STOP_STATUS[status])
    if status != 0:
        raise RuntimeError(f"Native LP failed with status {status}")
    return plan, None, None


def solve_native(native, a, b, costs):
    plan = np.empty_like(costs)
    value = ctypes.c_double()
    status = native(*costs.shape, a, b, costs, plan, ctypes.byref(value), MAX_ITERATIONS)
    if status != 0:
        raise RuntimeError(f"Native EMD failed with status {status}")
    return plan, value.value, 0


def solve_pot(a, b, costs):
    plan, info = ot.emd(a, b, costs, log=True, numItermax=MAX_ITERATIONS)
    if info["warning"] is not None:
        raise RuntimeError(info["warning"])
    return plan, info["cost"], 0


def solve_sinkhorn(a, b, costs, epsilon):
    plan, info = ot.sinkhorn(
        a, b, costs, epsilon, numItermax=3000, stopThr=1e-8, log=True, warn=False,
    )
    return plan, None, info["niter"] + 1


def measure(solve, *args):
    times = []
    for _ in range(3):
        start = perf_counter()
        try:
            result = solve(*args)
        except LpStopped as stop:
            return (perf_counter() - start) * 1000, None, str(stop)
        times.append((perf_counter() - start) * 1000)
    return median(times), result, "returned"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    parser.add_argument(
        "dotmark", nargs="?", type=Path, default=DOTMARK_DATA,
        help="DOTmark data directory or original ZIP (default: bundled CSVs)",
    )
    parser.add_argument("--lp", metavar="NAME=LIBRARY", action="append", default=[])
    parser.add_argument("--lp-time-ms", type=int, default=3000)
    parser.add_argument("--output", type=Path, help="Write CSV to this file")
    args = parser.parse_args()
    if not 0 < args.lp_time_ms <= 2**31 - 1:
        parser.error("--lp-time-ms must be a positive C int")
    lp_solvers = {}
    for option in args.lp:
        name, separator, library_path = option.partition("=")
        if name not in LP_NAMES or not separator or not library_path:
            parser.error(f"--lp expects NAME=LIBRARY with NAME in {', '.join(LP_NAMES)}")
        lp_solvers[LP_NAMES[name]] = load_lp(Path(library_path))
    if ot.__version__ != "0.9.7.post1":
        raise RuntimeError(f"Expected POT 0.9.7.post1, got {ot.__version__}")
    print(f"POT {ot.__version__}, SciPy {scipy.__version__}, NumPy {np.__version__}", file=sys.stderr)
    native = load_native_emd(args.library)
    solve_native(native, np.array([1.0]), np.array([1.0]), np.array([[0.0]]))
    with (
        args.output.open("w", newline="") if args.output else nullcontext(sys.stdout)
    ) as output:
        run_cases(native, lp_solvers, args.dotmark, args.lp_time_ms, output)


def run_cases(native, lp_solvers, dotmark, milliseconds, output):
    writer = csv.writer(output)
    writer.writerow((
        "dataset", "case", "seed", "rows", "cols", "solver", "ms", "marginal_l1",
        "objective_excess", "iterations", "linf_plan_diff", "status",
    ))
    for dataset, case, seed, a, b, costs in instances(dotmark):
        costs = np.ascontiguousarray((costs - costs.min()) / np.ptp(costs))
        _, reference, _ = solve_pot(a, b, costs)
        solvers = (
            ("Native EMD", solve_native, (native, a, b, costs)),
            ("POT EMD", solve_pot, (a, b, costs)),
            *(
                (label, solve_lp, (solver, milliseconds, a, b, costs))
                for label, solver in lp_solvers.items()
            ),
            *(
                (f"POT Sinkhorn {epsilon}", solve_sinkhorn, (a, b, costs, epsilon))
                for epsilon in (0.01, 0.003)
            ),
        )
        plans = {}
        for label, solve, inputs in solvers:
            elapsed, result, status = measure(solve, *inputs)
            if result is None:
                writer.writerow((
                    dataset, case, seed, *costs.shape, label, elapsed,
                    "", "", "", "", status,
                ))
                continue
            plan, value, iterations = result
            is_lp = label in lp_solvers
            finite = np.isfinite(plan).all()
            if not finite and is_lp:
                writer.writerow((
                    dataset, case, seed, *costs.shape, label, elapsed,
                    "", "", "", "", "numerical_check_failed",
                ))
                continue
            minimum = plan.min()
            if not finite or (not is_lp and minimum < 0):
                raise RuntimeError(f"{dataset}/{case}/{seed}: invalid {label} plan")
            residual = max(np.abs(plan.sum(1) - a).sum(), np.abs(plan.sum(0) - b).sum())
            objective = np.sum(plan * costs)
            excess = objective - reference
            plan_diff = ""
            if label.endswith("EMD"):
                np.testing.assert_allclose([objective, value], reference, rtol=0, atol=1e-12)
                if residual >= 1e-12:
                    raise RuntimeError(f"{dataset}/{case}/{seed}: {label} marginal residual {residual}")
                plans[label] = plan
                if label == "POT EMD":
                    plan_diff = np.max(np.abs(plans["Native EMD"] - plan))
            if is_lp:
                plan_diff = np.max(np.abs(plans["POT EMD"] - plan))
                if minimum < -1e-10 or residual >= 1e-7 or abs(excess) > 2e-7:
                    status = "numerical_check_failed"
                    print(
                        f"{dataset}/{case}/{seed}: {label} failed quality checks "
                        f"(min={minimum:.3g}, residual={residual:.3g}, gap={excess:.3g})",
                        file=sys.stderr,
                    )
            writer.writerow((
                dataset, case, seed, *costs.shape, label, elapsed, residual,
                excess, iterations, plan_diff, status,
            ))
        output.flush()


if __name__ == "__main__":
    main()
