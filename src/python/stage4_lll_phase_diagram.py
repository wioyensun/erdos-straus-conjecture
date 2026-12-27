"""Stage 4A: Coppersmith/LLL Anti-Collapse & Exact Phase-Diagram Proof.

Tests the exact algebraic phase transition for Type II:
    N = 4*d*c^2*p + 1 = u*v,  M = 4*c*d,  u = M*a - 1,  v = M*b - 1,  beta = ln(v)/ln(N).
    Coppersmith bound: rho = ln(b) / (beta^2 * ln(N)) < 1  <==>  a < M^((1-beta)/beta).

Part 1: Breaks the (M*y - 1)^m trivial collapse on ALL 12 Stage-1 a=1 cases
        (10^10, 10^16, 10^25) by pushing X into the anti-collapse window
        b < X < N^(beta^2 - eps).
Part 2: Maps the sharp phase boundary for a > 1 (cases strictly inside vs outside
        a < M^((1-beta)/beta)).
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any

import flint
import gmpy2

from es_core import breed_baseline_primes, verify_es
from stage1_flint_extreme import flint_lll_recover_type2


def _anti_collapse_search(
    p: int, c: int, d: int, u: int, v: int, max_mt: int = 5
) -> dict[str, Any]:
    N = u * v
    M = 4 * c * d
    b = (v + 1) // M
    a = (u + 1) // M
    lnN = math.log(N)
    beta = math.log(v) / lnN
    rho = math.log(max(b, 2)) / (beta * beta * lnN)
    a_thresh = M ** ((1.0 - beta) / beta) if beta > 0 else 1.0
    a_ratio = a / a_thresh

    # Candidate anti-collapse X values spanning b < X < N^(beta^2)
    X_candidates: list[tuple[str, int]] = []
    for mult in (4, 16, 64, 256):
        X_candidates.append((f"{mult}b", max(4, b * mult)))
    for delta in (0.002, 0.005, 0.01, 0.02, 0.04, 0.06):
        exp = beta * beta - delta
        if exp > 0:
            X_val = max(4, int(math.exp(exp * lnN)))
            X_candidates.append((f"N^(b2-{delta})", X_val))

    # Deduplicate roughly by bit-length while keeping label
    seen_X: set[int] = set()
    filtered: list[tuple[str, int]] = []
    for lbl, xv in X_candidates:
        if xv not in seen_X and xv >= b:
            seen_X.add(xv)
            filtered.append((lbl, xv))
    # Sort ascending by X
    filtered.sort(key=lambda t: t[1])
    if not filtered:
        filtered = [("2b", max(4, 2 * b))]

    mt_list = [(3, 3), (4, 4)]
    if max_mt >= 5:
        mt_list.append((5, 5))

    tries = 0
    total_ms = 0.0
    for m, t in mt_list:
        for lbl, X in filtered:
            tries += 1
            res = flint_lll_recover_type2(p, c, d, X=X, m=m, t=t)
            total_ms += res["elapsed_ms"]
            if res["recovered"]:
                xs, ys, zs = int(res["x"]), int(res["y"]), int(res["z"])
                assert verify_es(p, xs, ys, zs)
                return {
                    "p": str(p),
                    "p_digits": len(str(p)),
                    "c": c,
                    "d": d,
                    "M": M,
                    "a": a,
                    "b": str(b),
                    "beta": round(beta, 4),
                    "rho": round(rho, 4),
                    "a_thresh": round(a_thresh, 3),
                    "a_ratio": round(a_ratio, 4),
                    "in_bound": bool(rho < 1.0),
                    "recovered": True,
                    "m": m,
                    "t": t,
                    "X_label": lbl,
                    "X_over_b": round(X / b, 2),
                    "row_idx": res["row_idx"],
                    "tries": tries,
                    "hit_ms": res["elapsed_ms"],
                    "total_ms": round(total_ms, 2),
                }

    return {
        "p": str(p),
        "p_digits": len(str(p)),
        "c": c,
        "d": d,
        "M": M,
        "a": a,
        "b": str(b),
        "beta": round(beta, 4),
        "rho": round(rho, 4),
        "a_thresh": round(a_thresh, 3),
        "a_ratio": round(a_ratio, 4),
        "in_bound": bool(rho < 1.0),
        "recovered": False,
        "m": -1,
        "t": -1,
        "X_label": "-",
        "X_over_b": None,
        "row_idx": -1,
        "tries": tries,
        "hit_ms": None,
        "total_ms": round(total_ms, 2),
    }


def _harvest_a_gt_1_cases() -> list[tuple[int, int, int, int, int]]:
    """Harvest ~10 in-bound (rho < 1) and ~10 out-of-bound (rho >= 1) Type II a > 1 cases."""
    primes_small = breed_baseline_primes(10**7, 30, seed=707)
    primes_mid = breed_baseline_primes(10**10, 30, seed=808)
    primes_all = primes_small + primes_mid

    in_cases: list[tuple[int, int, int, int, int]] = []
    out_cases: list[tuple[int, int, int, int, int]] = []
    used_p_in: set[int] = set()
    used_p_out: set[int] = set()

    # Scan small a > 1 and moderate (c, d) to populate both sides of rho = 1 cleanly
    # For a=2..50, we need u = 4*c*d*a - 1 | (4*d*c^2*p + 1)
    for a in (2, 3, 4, 5, 7, 10, 15, 25):
        for prod in range(1, 3500):
            u = 4 * prod * a - 1
            if not gmpy2.is_prime(u):
                continue
            for c in range(1, prod + 1):
                if prod % c != 0:
                    continue
                d = prod // c
                if c * d != prod:
                    continue
                coef = (4 * d * c * c) % u
                if coef == 0:
                    continue
                inv_c = int(gmpy2.invert(coef, u))
                target_r = (u - inv_c) % u
                for p in primes_all:
                    if p % u != target_r:
                        continue
                    N = 4 * d * c * c * p + 1
                    if N % u != 0:
                        continue
                    v = N // u
                    if v <= u or (v + 1) % (4 * prod) != 0:
                        continue
                    b = (v + 1) // (4 * prod)
                    if b <= 1:
                        continue
                    beta = math.log(v) / math.log(N)
                    rho = math.log(b) / (beta * beta * math.log(N))
                    if rho < 0.992 and len(in_cases) < 10 and p not in used_p_in:
                        in_cases.append((p, c, d, u, v))
                        used_p_in.add(p)
                    elif 1.005 <= rho <= 1.25 and len(out_cases) < 10 and p not in used_p_out:
                        out_cases.append((p, c, d, u, v))
                        used_p_out.add(p)
                    if len(in_cases) >= 10 and len(out_cases) >= 10:
                        return in_cases + out_cases
                if len(in_cases) >= 10 and len(out_cases) >= 10:
                    return in_cases + out_cases
    return in_cases + out_cases


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 78)
    print("STAGE 4A: COPPERSMITH / FLINT LLL ANTI-COLLAPSE & EXACT PHASE DIAGRAM")
    print("=" * 78)

    # Part 1: Break the trivial collapse on ALL 12 Stage-1 a=1 cases
    from es_paths import data_dir
    s1_path = data_dir(Path(__file__).resolve().parent) / "stage1_results.json"
    s1_data = json.loads(s1_path.read_text(encoding="utf-8"))
    print("\n--- PART 1: Breaking (M*y-1)^m Collapse on Stage-1 a=1 Cases (10^10, 10^16, 10^25) ---")
    p1_rows: list[dict[str, Any]] = []
    for item in s1_data["lll_cases"]:
        p = int(item["p"])
        c, d = int(item["c"]), int(item["d"])
        M = 4 * c * d
        N = 4 * d * c * c * p + 1
        u = M - 1
        assert N % u == 0
        v = N // u
        r = _anti_collapse_search(p, c, d, u, v, max_mt=5)
        r["scale"] = item["scale"]
        p1_rows.append(r)
        st = f"OK({r['m']},{r['t']}) X={r['X_label']}({r['X_over_b']}b) row={r['row_idx']} {r['hit_ms']:.2f}ms" if r["recovered"] else "FAIL"
        print(
            f"  [{r['scale']}] p({r['p_digits']:2d}d) cd={c*d:3d}({c:2d},{d:2d}) "
            f"beta={r['beta']:.3f} rho={r['rho']:.3f} a/ath={r['a_ratio']:.3f} -> {st}"
        )

    p1_ok = sum(1 for r in p1_rows if r["recovered"])
    print(f"  PART 1 RECOVERY (was 0/12 at X=2b!): {p1_ok}/{len(p1_rows)}")

    # Part 2: Exact a > 1 phase boundary mapping
    print("\n--- PART 2: Exact a > 1 Phase Boundary (rho<1 <=> a < M^((1-beta)/beta)) ---")
    a_gt1_raw = _harvest_a_gt_1_cases()
    print(f"  Harvested {len(a_gt1_raw)} a>1 Type II cases across 10^7-10^10 primes.")
    p2_rows: list[dict[str, Any]] = []
    for p, c, d, u, v in a_gt1_raw:
        r = _anti_collapse_search(p, c, d, u, v, max_mt=5)
        p2_rows.append(r)
    p2_rows.sort(key=lambda r: r["rho"])

    for r in p2_rows:
        side = "IN " if r["in_bound"] else "OUT"
        st = f"OK({r['m']},{r['t']}) X={r['X_label']} {r['hit_ms']:.2f}ms" if r["recovered"] else "FAIL"
        print(
            f"  p({r['p_digits']:2d}d) a={r['a']:2d} cd={r['c']*r['d']:4d} "
            f"beta={r['beta']:.3f} rho={r['rho']:.3f} a/ath={r['a_ratio']:.3f} [{side}] -> {st}"
        )

    in_rows = [r for r in p2_rows if r["in_bound"]]
    out_rows = [r for r in p2_rows if not r["in_bound"]]
    in_ok = sum(1 for r in in_rows if r["recovered"])
    out_ok = sum(1 for r in out_rows if r["recovered"])
    print(f"  PART 2 PHASE TRANSITION: rho<1 recovered {in_ok}/{len(in_rows)} | rho>=1 recovered {out_ok}/{len(out_rows)}")

    out = {
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "part1_a1_total": len(p1_rows),
        "part1_a1_recovered": p1_ok,
        "part1_rows": p1_rows,
        "part2_in_total": len(in_rows),
        "part2_in_recovered": in_ok,
        "part2_out_total": len(out_rows),
        "part2_out_recovered": out_ok,
        "part2_rows": p2_rows,
    }
    out_path = data_dir(Path(__file__).resolve().parent) / "stage4_lll_phase.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\nStage 4A completed in {out['elapsed_s']:.2f}s -> {out_path}")


if __name__ == "__main__":
    main()
