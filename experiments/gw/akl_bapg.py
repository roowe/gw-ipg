"""Dense A-KL-BAPG, Algorithm 1 of arXiv:2610.04264v1."""

import numpy as np
from scipy.special import logsumexp


def projective_diameter(log_plan):
    # For each row pair the maximum log cross-ratio is the range of their difference.
    differences = log_plan[:, None, :] - log_plan[None, :, :]
    return np.ptp(differences, axis=2).max()


def kl_cycle(log_plan, cx, cy, log_a, log_b, step, first_gradient):
    rows = log_plan + step * first_gradient
    rows += log_a[:, None] - logsumexp(rows, axis=1, keepdims=True)
    cols = rows + step * (cx @ np.exp(rows) @ cy)
    return cols + log_b[None, :] - logsumexp(cols, axis=0, keepdims=True)


def solve(cx, cy, a, b, initial, *, max_iter, burn_in=1000):
    """Use the paper's graph-alignment parameters on symmetric costs and positive mass."""
    rho = 0.1
    proposal_scale, beta, guard_slope, shrink = 1.0, 0.75, 0.1, 0.5
    log_a, log_b = np.log(a), np.log(b)
    log_plan = np.log(initial)
    for _ in range(min(burn_in, max_iter)):
        first_gradient = cx @ np.exp(log_plan) @ cy
        log_plan = kl_cycle(log_plan, cx, cy, log_a, log_b, 1 / rho, first_gradient)
    backtracks = 0
    if max_iter > burn_in:
        base_diameter = projective_diameter(log_plan)
        growth_bound = 8 * np.max(np.abs(cx)) * np.max(np.abs(cy))
        step = np.inf
        for t in range(max_iter - burn_in):
            proposal = proposal_scale * ((burn_in + 1) / (t + burn_in + 1)) ** beta
            safe = guard_slope * np.log1p(1 / (t + 1)) / growth_bound if growth_bound else np.inf
            floor = shrink * min(proposal, safe)
            step = max(floor, min(proposal, step))
            limit = base_diameter + guard_slope * np.log(t + 2)
            first_gradient = cx @ np.exp(log_plan) @ cy
            while True:
                candidate = kl_cycle(log_plan, cx, cy, log_a, log_b, step, first_gradient)
                if projective_diameter(candidate) <= limit + 1e-12:
                    log_plan = candidate
                    break
                if step <= safe:
                    raise FloatingPointError("diameter guard rejected a theoretically safe step")
                step *= shrink
                backtracks += 1
    return np.exp(log_plan), backtracks
