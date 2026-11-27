"""Compare four squared-loss GW solvers on seeded small graph pairs."""

import argparse
import csv
import itertools
import platform
from contextlib import nullcontext
from pathlib import Path
from statistics import median
import sys
from time import perf_counter

from gwipg import gwipg
from gwipg.benchmarks.graph_alignment import generate_gw_graph_instance_noisy, matching_accuracy
import networkx
import numpy as np
import ot
import scipy

from akl_bapg import solve as adaptive_bapg


def marginal_error(plan, a, b):
    return max(np.abs(plan.sum(axis=1) - a).sum(), np.abs(plan.sum(axis=0) - b).sum())


def round_coupling(plan, a, b):
    # Clip surplus mass on each side, then fill both deficits with a rank-one plan.
    def scale(target, actual):
        return np.minimum(1, np.divide(target, actual, out=np.ones_like(target), where=actual > 0))

    clipped = plan * scale(a, plan.sum(axis=1))[:, None]
    clipped *= scale(b, clipped.sum(axis=0))[None, :]
    row_deficit = np.maximum(a - clipped.sum(axis=1), 0)
    col_deficit = np.maximum(b - clipped.sum(axis=0), 0)
    if col_deficit.sum() > 0:
        clipped += np.outer(row_deficit, col_deficit / col_deficit.sum())
    if marginal_error(clipped, a, b) > 1e-12:
        raise RuntimeError("rounding did not restore both marginals")
    return clipped


def metrics(plan, cx, cy, a, b, permutation):
    if plan.shape != (a.size, b.size) or not np.isfinite(plan).all() or plan.min() < 0:
        raise RuntimeError("invalid coupling")
    residual = marginal_error(plan, a, b)
    feasible = round_coupling(plan, a, b)
    constant, hx, hy = ot.gromov.init_matrix(cx, cy, a, b, loss_fun="square_loss")
    objective = float(ot.gromov.gwloss(constant, hx, hy, feasible))
    gradient = ot.gromov.gwggrad(constant, hx, hy, feasible)
    direction_plan = ot.emd(a, b, gradient)
    gap = np.sum(gradient * (feasible - direction_plan))
    if objective < -1e-12 or gap < -1e-12:
        raise RuntimeError(f"unexpected feasible GW objective or FW gap: {objective}, {gap}")
    return residual, float(np.abs(feasible - plan).sum()), max(0.0, objective), max(0.0, gap), matching_accuracy(feasible, permutation)


def run_case(writer, n, noise, seed, max_iter, repeats):
    _, _, cx, cy, a, b, perm = generate_gw_graph_instance_noisy(
        n=n, edge_prob=0.25, noise_level=noise, seed=seed,
    )
    initial = np.outer(a, b)
    initial_gw = metrics(initial, cx, cy, a, b, perm)[2]
    planted = np.zeros_like(initial)
    planted[perm, np.arange(n)] = b
    planted_gw = metrics(planted, cx, cy, a, b, perm)[2]
    if noise == 0 and planted_gw > 1e-12:
        raise RuntimeError("clean permutation must give zero GW loss")

    def solve_ipg(start):
        plan, log = gwipg(
            cx, cy, a, b, G0=start, max_iter=max_iter, max_iter_proj=5000,
            iter_check=100, tol=1e-9, expon=3, lr_const=20.0 * n,
            symmetric=True, log=True, projection_failure="ignore",
        )
        return plan, log["status"], log["projection_criterion_failures"], ""

    def solve_cg(start):
        plan = ot.gromov.gromov_wasserstein(
            cx, cy, a, b, G0=start, loss_fun="square_loss", symmetric=True,
            max_iter=max_iter, tol_rel=1e-9, tol_abs=1e-9,
        )
        return plan, "returned", "", ""

    def solve_bapg(start):
        plan = ot.gromov.BAPG_gromov_wasserstein(
            cx, cy, a, b, G0=start, loss_fun="square_loss", symmetric=True,
            epsilon=0.4, marginal_loss=False, max_iter=max_iter, tol=1e-9,
        )
        return plan, "returned", "", ""

    def solve_adaptive(start):
        plan, backtracks = adaptive_bapg(cx, cy, a, b, start, max_iter=max_iter)
        return plan, "iteration_budget", "", backtracks

    for name, solver in (
        ("iPG", solve_ipg), ("POT GW", solve_cg), ("BAPG", solve_bapg), ("A-KL-BAPG", solve_adaptive),
    ):
        times = []
        for _ in range(repeats):
            start = initial.copy()
            before = perf_counter()
            plan, status, projection_failures, backtracks = solver(start)
            times.append((perf_counter() - before) * 1000)
        result = metrics(plan, cx, cy, a, b, perm)
        writer.writerow((
            n, noise, seed, name, max_iter, status, projection_failures, backtracks, median(times),
            initial_gw, planted_gw, *result,
        ))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-iter", type=int, default=4000)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.max_iter < 1 or args.repeats < 1:
        parser.error("max iterations and repeats must be positive")
    print(
        f"Python {platform.python_version()}, NumPy {np.__version__}, SciPy {scipy.__version__}, "
        f"POT {ot.__version__}, NetworkX {networkx.__version__}", file=sys.stderr,
    )
    with (args.output.open("w", newline="") if args.output else nullcontext(sys.stdout)) as output:
        writer = csv.writer(output)
        writer.writerow((
            "n", "edge_flip", "seed", "method", "max_iter", "status", "ipg_projection_failures",
            "akl_backtracks", "ms", "initial_gw", "planted_gw", "raw_marginal_l1",
            "rounding_l1", "feasible_gw", "fw_gap", "matching_accuracy",
        ))
        for n, noise, seed in itertools.product((12, 24), (0, 0.05), range(3)):
            run_case(writer, n, noise, seed, args.max_iter, args.repeats)
            output.flush()


if __name__ == "__main__":
    main()
