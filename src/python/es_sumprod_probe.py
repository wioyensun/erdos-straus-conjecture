"""Exact Full-Interval Sum-Product & Type I/II Complementarity Probe (Route 1).

For moderate primes p, scans EVERY integer x in (p/4, (p+1)/3] with e = 4*x - p,
collects S(x) = {a+b : a <= b, a*b | x}, measures exact Type II solutions
(e | a+b), random-model collision ratio actual / E_rand, relative quantile
positions in (p/4, (p+1)/3], and checks Type I rescue for f_II(p) == 0 or
bottom-10% primes.
"""

from __future__ import annotations

import math
import statistics
from typing import Any

from sympy import factorint, isprime, legendre_symbol, primerange

from es_core import (
    MORDELL_840,
    _generate_divisors_from_factors,
    solve_type1_by_e,
    verify_es,
)


def full_type2_census(p: int) -> dict[str, Any]:
    """Exact census of ALL Type II solutions and sum-product collisions for prime p."""
    x_lo = p // 4 + 1
    x_hi = (p + 1) // 3
    width = max(1.0, p / 12.0)

    total_S = 0
    E_rand = 0.0
    total_div_pairs = 0
    solutions: list[tuple[int, int, int, int, int]] = []  # (x, e, a, b, c)
    rel_positions: list[float] = []
    collision_x_count = 0

    for x in range(x_lo, x_hi + 1):
        e = 4 * x - p
        factors = factorint(x)
        divs, _ = _generate_divisors_from_factors(factors, max_divisors=20000)
        divs.sort()
        n_d = len(divs)

        S_x: set[int] = set()
        hit_here = False
        for i in range(n_d):
            a = divs[i]
            q = x // a
            for j in range(i, n_d):
                b = divs[j]
                if b > q:
                    break
                if q % b != 0:
                    continue
                total_div_pairs += 1
                s = a + b
                S_x.add(s)
                if s % e == 0:
                    c = s // e
                    d_val = q // b
                    xs = d_val * a * b
                    ys = p * d_val * c * a
                    zs = p * d_val * c * b
                    assert verify_es(p, xs, ys, zs), f"Census verify fail p={p}, x={x}"
                    solutions.append((x, e, a, b, c))
                    rel_positions.append((x - p / 4.0) / width)
                    hit_here = True

        if hit_here:
            collision_x_count += 1
        sz = len(S_x)
        total_S += sz
        E_rand += sz / e

    f_II = len(solutions)
    # Also compute count of distinct x values having at least one Type II solution
    ratio = (f_II / E_rand) if E_rand > 0 else 0.0
    return {
        "p": int(p),
        "interval_len": int(x_hi - x_lo + 1),
        "f_II": int(f_II),
        "collision_x_count": int(collision_x_count),
        "total_div_pairs": int(total_div_pairs),
        "total_distinct_S": int(total_S),
        "E_rand": float(E_rand),
        "collision_ratio": float(ratio),
        "mean_rel_pos": float(statistics.mean(rel_positions)) if rel_positions else None,
        "min_rel_pos": float(min(rel_positions)) if rel_positions else None,
        "rel_positions": rel_positions,
        "min_e_II": int(min(sol[1] for sol in solutions)) if solutions else None,
    }


def _select_sumprod_samples(
    lo: int = 20_000, hi: int = 120_000, count: int = 30
) -> tuple[list[int], list[int]]:
    """Select 30 baseline (p ≡ 1 mod 24) and 30 Mordell-hard / high-QR primes in [lo, hi]."""
    baseline: list[int] = []
    # Evenly spaced across [lo, hi] for baseline p ≡ 1 (mod 24)
    all_mod24 = [int(p) for p in primerange(lo, hi) if p % 24 == 1]
    step = max(1, len(all_mod24) // count)
    baseline = all_mod24[::step][:count]

    # Mordell-hard: p % 840 in MORDELL_840, scored by number of consecutive odd primes
    # q >= 11 where legendre_symbol(p, q) == 1 (and avoiding small shift-e hits).
    mordell_set = set(MORDELL_840)
    candidates: list[tuple[int, int, int]] = []
    for p in all_mod24:
        if (p % 840) not in mordell_set:
            continue
        qr_count = 0
        consec_qr = 0
        still_consec = True
        for q in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
            if legendre_symbol(p, q) == 1:
                qr_count += 1
                if still_consec:
                    consec_qr += 1
            else:
                still_consec = False
        # Bonus if p == 1 mod 840 and avoids p ≡ -3,-7 mod 11,13
        bonus = 1 if (p % 840 == 1) else 0
        candidates.append((consec_qr, qr_count + bonus, p))

    candidates.sort(key=lambda t: (-t[0], -t[1], t[2]))
    hard = [t[2] for t in candidates[:count]]
    return baseline, hard


def run_sumprod_experiment(
    lo: int = 20_000, hi: int = 120_000, count: int = 30
) -> dict[str, Any]:
    """Run comparative Route 1 census on baseline vs Mordell-hard primes."""
    baseline_ps, hard_ps = _select_sumprod_samples(lo=lo, hi=hi, count=count)
    base_res = [full_type2_census(p) for p in baseline_ps]
    hard_res = [full_type2_census(p) for p in hard_ps]

    # Identify f_II == 0 and bottom 10% across combined set, run Type I rescue
    combined = [("baseline", r) for r in base_res] + [("hard", r) for r in hard_res]
    f_vals = sorted(r["f_II"] for _, r in combined)
    bottom_thresh = f_vals[max(0, int(0.10 * len(f_vals)) - 1)]

    rescues: list[dict[str, Any]] = []
    for grp, r in combined:
        if r["f_II"] == 0 or r["f_II"] <= bottom_thresh:
            t1 = solve_type1_by_e(r["p"], e_max=2000)
            rescues.append({
                "group": grp,
                "p": r["p"],
                "f_II": r["f_II"],
                "min_e_II": r["min_e_II"],
                "E_rand": round(r["E_rand"], 3),
                "t1_found": t1 is not None,
                "min_e_I": t1["e"] if t1 else None,
                "t1_triple": (t1["x"], t1["y"], t1["z"]) if t1 else None,
            })

    def summarize(rows: list[dict[str, Any]]) -> dict[str, Any]:
        fs = [r["f_II"] for r in rows]
        ratios = [r["collision_ratio"] for r in rows]
        all_pos = [pos for r in rows for pos in r["rel_positions"]]
        zero_cnt = sum(1 for f in fs if f == 0)
        q25 = sum(1 for x in all_pos if x <= 0.25) / len(all_pos) if all_pos else 0.0
        q50 = sum(1 for x in all_pos if x <= 0.50) / len(all_pos) if all_pos else 0.0
        return {
            "count": len(rows),
            "p_min": min(r["p"] for r in rows),
            "p_max": max(r["p"] for r in rows),
            "f_II_mean": float(statistics.mean(fs)),
            "f_II_median": float(statistics.median(fs)),
            "f_II_min": int(min(fs)),
            "f_II_max": int(max(fs)),
            "f_II_zero_count": int(zero_cnt),
            "E_rand_mean": float(statistics.mean(r["E_rand"] for r in rows)),
            "collision_ratio_mean": float(statistics.mean(ratios)),
            "collision_ratio_median": float(statistics.median(ratios)),
            "rel_pos_mean": float(statistics.mean(all_pos)) if all_pos else None,
            "rel_pos_frac_le_025": float(q25),
            "rel_pos_frac_le_050": float(q50),
            "total_solutions_counted": len(all_pos),
        }

    return {
        "baseline_summary": summarize(base_res),
        "hard_summary": summarize(hard_res),
        "bottom_thresh_f_II": int(bottom_thresh),
        "rescues": rescues,
        "baseline_rows": [
            {k: v for k, v in r.items() if k != "rel_positions"} for r in base_res
        ],
        "hard_rows": [
            {k: v for k, v in r.items() if k != "rel_positions"} for r in hard_res
        ],
    }


if __name__ == "__main__":
    out = run_sumprod_experiment(lo=20_000, hi=120_000, count=30)
    print("Baseline:", out["baseline_summary"])
    print("Hard    :", out["hard_summary"])
    print("Rescues :", out["rescues"])
