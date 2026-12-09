"""Compare count-triggered and timer-closed batching at equal mean delay (Section 4.4).

For Poisson arrivals at rate lambda and a mean-delay budget D, the comparison
depends only on u = lambda*D: count-triggered batching may use any n <= N =
floor(1 + 2u) (Lemma 2), and a timer with mean delay D has window tau = 2D,
i.e. lambda*tau = 2u (Proposition 3). We evaluate both on a grid of u and
report the largest u at which the timer is strictly cheaper.

Output: generated/timer_macros.tex, generated/timer_grid.json
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from params import (GENERATED, H_BYTES, SIG, COMPOSITE_H1, bal_total_depth, constrained_opt,  # noqa: E402
                    cost_balanced, cost_ceiling, n_opt)
from verify_math import time_triggered_formula  # noqa: E402

SCHEMES = {"Falcon": SIG["Falcon-512"].sig, "Hone": COMPOSITE_H1.sig, "Pone": SIG["ML-DSA-87"].sig}


def count_cost(S: int, u: float, tree: str) -> float:
    N = max(1, int(math.floor(1 + 2 * u + 1e-12)))
    if tree == "padded":
        return float(min(cost_ceiling(n, S, H_BYTES) for n in constrained_opt(S, H_BYTES, N)))
    no = n_opt(S, H_BYTES)
    return float(cost_balanced(min(N, no), S, H_BYTES))


def timer_cost(S: int, u: float, tree: str = "padded") -> float:
    if tree == "padded":
        return time_triggered_formula(S, H_BYTES, 1.0, 2 * u)
    # balanced unpadded trees: replace k*ceil(log2 k) by the complete-tree total depth
    mu = 2 * u
    tot = 0.0
    for k in range(1, 100000):
        p = math.exp(-mu + k * math.log(mu) - math.lgamma(k + 1))
        tot += p * bal_total_depth(k)
        if k > mu and p < 1e-18:
            break
    return (S * (1 - math.exp(-mu)) + H_BYTES * tot) / mu


def main() -> None:
    grid = sorted(set(np.round(np.concatenate([np.geomspace(0.01, 1000, 900), np.arange(0.01, 5, 0.01)]), 6)))
    out = {}
    macros = []
    for key, S in SCHEMES.items():
        rows = []
        for u in grid:
            rows.append((u, count_cost(S, u, "padded"), count_cost(S, u, "balanced"),
                         timer_cost(S, u, "padded"), timer_cost(S, u, "balanced")))
        worse_p = [u for u, cp, cb, tp, tb in rows if tp < cp - 1e-9]
        worse_b = [u for u, cp, cb, tp, tb in rows if tb < cb - 1e-9]
        ustar_p = max(worse_p) if worse_p else 0.0
        ustar_b = max(worse_b) if worse_b else 0.0
        out[key] = dict(S=S, ustar_padded=ustar_p, ustar_balanced=ustar_b, n_points=len(rows),
                        timer_wins_padded=len(worse_p), timer_wins_balanced=len(worse_b))
        macros.append(f"\\newcommand{{\\Ustar{key}}}{{{ustar_p:.2f}}}")
        macros.append(f"\\newcommand{{\\UstarBal{key}}}{{{ustar_b:.2f}}}")
        print(key, out[key])
    # referee examples (LC-H1)
    S = COMPOSITE_H1.sig
    ex = {"a": (1.0, 0.4), "b": (0.5, 0.9)}
    for tag, (lam, D) in ex.items():
        u = lam * D
        macros.append(f"\\newcommand{{\\TvC{tag}Count}}{{{count_cost(S, u, 'padded'):.1f}}}")
        macros.append(f"\\newcommand{{\\TvC{tag}Timer}}{{{timer_cost(S, u):.1f}}}")
        print(tag, lam, D, count_cost(S, u, 'padded'), timer_cost(S, u))
    macros.append(f"\\newcommand{{\\TvCgridMin}}{{{min(grid):g}}}")
    macros.append(f"\\newcommand{{\\TvCgridMax}}{{{max(grid):g}}}")
    macros.append(f"\\newcommand{{\\TvCgridN}}{{{len(grid)}}}")
    (GENERATED / "timer_macros.tex").write_text("\n".join(macros) + "\n")
    (GENERATED / "timer_grid.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
