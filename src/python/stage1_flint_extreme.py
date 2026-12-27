"""Stage 1: gmpy2 + python-flint upgrade for 10^25 - 10^35 adversarial primes
and C-level LLL phase-transition verification on guaranteed rho < 1 (a=1) hits.
"""

from __future__ import annotations

import json
import math
import os
import random
import statistics
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

import flint
import gmpy2
from sympy.ntheory.modular import crt

from es_core import MORDELL_840, _select_crt_primes, surviving_killer_residues, verify_es


def _flint_factor_dict(n: int) -> dict[int, int]:
    """Factor positive integer n using FLINT's C-level fmpz.factor()."""
    if n <= 1:
        return {}
    return {int(p): int(e) for p, e in flint.fmpz(n).factor()}


def _generate_divisors(factors: dict[int, int], max_divisors: int = 80000) -> list[int]:
    total = 1
    for exp in factors.values():
        total *= exp + 1
    truncated = total > max_divisors
    divs = [1]
    for prime, exp in factors.items():
        new_divs: list[int] = []
        p_pow = 1
        for _ in range(exp + 1):
            for d in divs:
                new_divs.append(d * p_pow)
                if truncated and len(new_divs) >= max_divisors:
                    return new_divs
            p_pow *= prime
        divs = new_divs
    return divs


def _find_pair_mod_e_flint(M: int, e: int, max_divisors: int = 80000) -> tuple[int, int, int, int] | None:
    factors = _flint_factor_dict(M)
    divs = _generate_divisors(factors, max_divisors=max_divisors)
    buckets: dict[int, list[int]] = defaultdict(list)
    for d in divs:
        buckets[d % e].append(d)

    for r in range(e // 2 + 1):
        list_a = buckets.get(r)
        if not list_a:
            continue
        comp = (e - r) % e
        list_b = buckets.get(comp)
        if not list_b:
            continue
        if r == comp:
            list_a.sort()
            na = len(list_a)
            for i in range(na):
                a = list_a[i]
                q = M // a
                for j in range(i, na):
                    b = list_a[j]
                    if b > q:
                        break
                    if q % b == 0:
                        return (a, b, q // b, (a + b) // e)
        else:
            list_a.sort()
            list_b.sort()
            for a in list_a:
                q = M // a
                for b in list_b:
                    if b > q:
                        break
                    if q % b == 0:
                        a0, b0 = (a, b) if a <= b else (b, a)
                        return (a0, b0, q // b, (a0 + b0) // e)
    return None


def solve_type1_flint(p: int, e_max: int = 400) -> dict[str, Any] | None:
    start = 3 if (3 * p + 1) % 4 == 0 else 1
    for e in range(start, e_max + 1, 4):
        M_e = (p * e + 1) // 4
        hit = _find_pair_mod_e_flint(M_e, e)
        if hit is not None:
            a, b, d, c = hit
            x = d * c * a
            y = d * c * b
            z = p * a * b * d
            assert verify_es(p, x, y, z)
            return {
                "type": "I",
                "e": int(e),
                "a": int(a),
                "b": int(b),
                "c": int(c),
                "d": int(d),
                "x": str(x),
                "y": str(y),
                "z": str(z),
            }
    return None


def solve_type2_flint(p: int, e_max: int = 400) -> dict[str, Any] | None:
    start = 3 if (p + 3) % 4 == 0 else 1
    for e in range(start, e_max + 1, 4):
        K_e = (p + e) // 4
        hit = _find_pair_mod_e_flint(K_e, e)
        if hit is not None:
            a, b, d, c = hit
            x = d * a * b
            y = p * d * c * a
            z = p * d * c * b
            assert verify_es(p, x, y, z)
            return {
                "type": "II",
                "e": int(e),
                "a": int(a),
                "b": int(b),
                "c": int(c),
                "d": int(d),
                "x": str(x),
                "y": str(y),
                "z": str(z),
            }
    return None


def find_a1_type2_hit(p: int, cd_max: int = 5000) -> dict[str, Any] | None:
    """Fast O(1)-per-pair scan for a=1 Type II hits: u = 4cd-1 divides N = 4dc^2p + 1.

    Every a=1 hit satisfies beta^2 - log(b)/log(N) ≈ (1 - beta)^2 > 0, so rho < 1!
    """
    for prod in range(1, cd_max + 1):
        u = 4 * prod - 1
        for c in range(1, prod + 1):
            if prod % c == 0:
                d = prod // c
                N = 4 * d * c * c * p + 1
                if N % u == 0:
                    v = N // u
                    M = 4 * prod
                    if (v + 1) % M == 0:
                        b = (v + 1) // M
                        x = d * b
                        y = p * d * c
                        z = p * d * c * b
                        assert verify_es(p, x, y, z)
                        lnN = math.log(N)
                        beta = math.log(v) / lnN
                        rho = math.log(max(b, 2)) / (beta * beta * lnN)
                        return {
                            "c": int(c),
                            "d": int(d),
                            "cd": int(prod),
                            "a": 1,
                            "b": int(b),
                            "u": int(u),
                            "v": int(v),
                            "N": int(N),
                            "M": int(M),
                            "beta": beta,
                            "rho": rho,
                            "x": int(x),
                            "y": int(y),
                            "z": int(z),
                        }
    return None


def breed_killer_gmpy2(scale: int, count: int, q_max: int, seed: int = 42) -> tuple[list[int], dict[str, Any]]:
    rng = random.Random(seed)
    crt_primes = _select_crt_primes(scale, q_max, headroom=10)
    moduli = [840] + crt_primes
    M = math.prod(moduli)
    allowed: dict[int, list[int]] = {}
    modes: dict[int, str] = {}
    for q in crt_primes:
        res_list, mode = surviving_killer_residues(q)
        allowed[q] = res_list
        modes[q] = mode

    out: list[int] = []
    seen: set[int] = set()
    attempts = 0
    hi = max(2 * scale, scale + 500 * M)
    while len(out) < count and attempts < count * 8000:
        attempts += 1
        r840 = rng.choice(MORDELL_840)
        rems = [r840] + [rng.choice(allowed[q]) for q in crt_primes]
        r_total, _ = crt(moduli, rems)
        r_total = int(r_total)
        k_lo = max(0, (scale - r_total + M - 1) // M)
        k_hi = max(k_lo + 1, (hi - r_total) // M)
        cand = r_total + rng.randint(k_lo, k_hi) * M
        if cand > 2 and cand not in seen and gmpy2.is_prime(cand):
            seen.add(cand)
            out.append(int(cand))

    meta = {
        "q_max_requested": q_max,
        "q_crt_max": max(crt_primes) if crt_primes else 7,
        "total_primes_blocked": 4 + len(crt_primes),
        "crt_primes": crt_primes,
        "modulus_digits": len(str(M)),
        "attempts": attempts,
    }
    return out, meta


def _dissect_worker(args: tuple[int, str, int]) -> dict[str, Any]:
    p, label, e_max = args
    t0 = time.perf_counter()
    s1 = solve_type1_flint(p, e_max=e_max)
    s2 = solve_type2_flint(p, e_max=e_max)
    dt = time.perf_counter() - t0
    escaped = (s1 is not None) or (s2 is not None)
    e1 = s1["e"] if s1 else None
    e2 = s2["e"] if s2 else None
    if e1 is not None and e2 is not None:
        winner = "I" if e1 < e2 else ("II" if e2 < e1 else "tie")
        min_e = min(e1, e2)
    elif e1 is not None:
        winner = "I_only"
        min_e = e1
    elif e2 is not None:
        winner = "II_only"
        min_e = e2
    else:
        winner = "UNRESOLVED"
        min_e = None
    return {
        "p": str(p),
        "p_digits": len(str(p)),
        "scale": label,
        "escaped": escaped,
        "winner": winner,
        "min_e": min_e,
        "e_I": e1,
        "e_II": e2,
        "t1": s1,
        "t2": s2,
        "elapsed_s": round(dt, 4),
    }


def _poly_mul_list(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            out[i + j] += ai * bj
    return out


def flint_lll_recover_type2(
    p: int, c: int, d: int, X: int, m: int = 3, t: int = 3
) -> dict[str, Any]:
    """Pure C-level FLINT fmpz_mat.lll() + fmpz_poly.factor() Type II recovery."""
    t0 = time.perf_counter()
    M = 4 * c * d
    N = 4 * d * c * c * p + 1
    dim = m + t

    # Build powers of g(y) = c*p + y
    g = [c * p, 1]
    g_pow: list[list[int]] = [[1]]
    for _ in range(m):
        g_pow.append(_poly_mul_list(g_pow[-1], g))

    X_pows = [X ** k for k in range(dim)]
    rows: list[list[int]] = []
    log_det = 0.0
    for i in range(m):
        scale_n = N ** (m - i)
        poly = g_pow[i]
        row = [0] * dim
        for k, coef in enumerate(poly):
            row[k] = scale_n * coef * X_pows[k]
        log_det += math.log(abs(row[i]))
        rows.append(row)
    for j in range(t):
        poly = g_pow[m]
        row = [0] * dim
        for k, coef in enumerate(poly):
            row[k + j] = coef * X_pows[k + j]
        log_det += math.log(abs(row[m + j]))
        rows.append(row)

    mat = flint.fmpz_mat([[int(v) for v in r] for r in rows])
    red = mat.lll()
    red_rows = [[int(red[r, k]) for k in range(dim)] for r in range(dim)]
    red_rows.sort(key=lambda r: sum(v * v for v in r))

    s0_sq = sum(v * v for v in red_rows[0])
    mink_ratio = math.exp(min(0.5 * math.log(max(s0_sq, 1)) - log_det / dim, 500.0))

    for row_idx, r in enumerate(red_rows):
        unscaled = [r[k] // X_pows[k] for k in range(dim)]
        while unscaled and unscaled[-1] == 0:
            unscaled.pop()
        if len(unscaled) <= 1:
            continue
        poly = flint.fmpz_poly(unscaled)
        _, factors = poly.factor()
        for fac, _ in factors:
            if fac.degree() == 1:
                c0 = int(fac[0])
                c1 = int(fac[1])
                if c1 != 0 and (-c0) % c1 == 0:
                    y0 = (-c0) // c1
                    if y0 > 0:
                        g_val = int(gmpy2.gcd(y0 + c * p, N))
                        if 1 < g_val < N and (g_val + 1) % M == 0:
                            u = min(g_val, N // g_val)
                            v = max(g_val, N // g_val)
                            a = (u + 1) // M
                            b = (v + 1) // M
                            xs = d * a * b
                            ys = p * d * c * a
                            zs = p * d * c * b
                            if verify_es(p, xs, ys, zs):
                                return {
                                    "recovered": True,
                                    "row_idx": row_idx,
                                    "minkowski_ratio": mink_ratio,
                                    "elapsed_ms": round((time.perf_counter() - t0) * 1000, 3),
                                    "a": int(a),
                                    "b": int(b),
                                    "u": str(u),
                                    "v": str(v),
                                    "x": str(xs),
                                    "y": str(ys),
                                    "z": str(zs),
                                }

    return {
        "recovered": False,
        "row_idx": -1,
        "minkowski_ratio": mink_ratio,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000, 3),
    }


def flint_lll_blind_grid(p: int, c: int, d: int, m: int = 3, t: int = 3) -> dict[str, Any]:
    N = 4 * d * c * c * p + 1
    max_bits = max(6, int(math.log2(N) * 0.95) + 1)
    tries = 0
    for k in range(3, max_bits + 1):
        tries += 1
        res = flint_lll_recover_type2(p, c, d, X=(1 << k), m=m, t=t)
        if res["recovered"]:
            res["grid_tries"] = tries
            res["X_hit_bits"] = k
            return res
    return {"recovered": False, "grid_tries": tries}


def main() -> None:
    t_all = time.perf_counter()
    print("=" * 74)
    print("STAGE 1: gmpy2 + python-flint EXTREME SCALE (10^25 - 10^35) & LLL rho<1")
    print("=" * 74)

    # Mandatory p = 73 FLINT LLL self-test
    st = flint_lll_recover_type2(73, 3, 1, X=25, m=3, t=3)
    assert st["recovered"] and (st["x"], st["y"], st["z"]) == ("20", "219", "4380")
    print(f"  FLINT LLL self-test p=73 (c=3,d=1,X=25): OK in {st['elapsed_ms']:.2f} ms "
          f"(row={st['row_idx']}, mink={st['minkowski_ratio']:.3f})")

    # Part A: Breed & dissect 10^25, 10^30, 10^35 Filter-Killer primes
    specs = [
        ("10^25", 10**25, 15, 61, 400, 1101),
        ("10^30", 10**30, 10, 71, 400, 2202),
        ("10^35", 10**35, 8, 83, 400, 3303),
    ]
    breeding_meta: dict[str, Any] = {}
    tasks: list[tuple[int, str, int]] = []
    bred_by_scale: dict[str, list[int]] = {}
    for label, scale, count, q_max, e_max, seed in specs:
        t_b = time.perf_counter()
        ps, meta = breed_killer_gmpy2(scale, count, q_max=q_max, seed=seed)
        meta["breed_s"] = round(time.perf_counter() - t_b, 3)
        breeding_meta[label] = meta
        bred_by_scale[label] = ps
        for p in ps:
            tasks.append((p, label, e_max))
        print(
            f"  Bred {label}: {len(ps)} primes in {meta['breed_s']:.2f}s "
            f"(CRT q<={meta['q_crt_max']}, {meta['total_primes_blocked']} primes blocked, "
            f"mod {meta['modulus_digits']}d)"
        )

    workers = min(12, os.cpu_count() or 4)
    print(f"  Running FLINT Type I/II dissection on {len(tasks)} primes ({workers} workers)...")
    t_d = time.perf_counter()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        rows = list(pool.map(_dissect_worker, tasks))
    print(f"  Dissection complete in {time.perf_counter() - t_d:.2f}s")

    summaries: dict[str, Any] = {}
    for label, _, _, _, _, _ in specs:
        sub = [r for r in rows if r["scale"] == label]
        esc = sum(1 for r in sub if r["escaped"])
        e1s = [r["e_I"] for r in sub if r["e_I"] is not None]
        e2s = [r["e_II"] for r in sub if r["e_II"] is not None]
        mines = [r["min_e"] for r in sub if r["min_e"] is not None]
        t1w = sum(1 for r in sub if r["winner"] in ("I", "I_only"))
        s = {
            "count": len(sub),
            "escaped": esc,
            "e_I_med": statistics.median(e1s) if e1s else None,
            "e_I_max": max(e1s) if e1s else None,
            "e_II_med": statistics.median(e2s) if e2s else None,
            "e_II_max": max(e2s) if e2s else None,
            "min_e_mean": round(statistics.mean(mines), 2) if mines else None,
            "min_e_max": max(mines) if mines else None,
            "t1_beats_t2_frac": round(t1w / len(sub), 3) if sub else 0.0,
            "avg_elapsed_s": round(statistics.mean(r["elapsed_s"] for r in sub), 3),
            "max_elapsed_s": round(max(r["elapsed_s"] for r in sub), 3),
        }
        summaries[label] = s
        print(
            f"  [{label}] esc={esc}/{len(sub)} "
            f"e_I(med/max)={s['e_I_med']}/{s['e_I_max']} "
            f"e_II(med/max)={s['e_II_med']}/{s['e_II_max']} "
            f"min_e(mean/max)={s['min_e_mean']}/{s['min_e_max']} "
            f"T1>T2={s['t1_beats_t2_frac']:.1%} "
            f"time(avg/max)={s['avg_elapsed_s']:.3f}/{s['max_elapsed_s']:.3f}s"
        )

    # Part B: True rho < 1 (a = 1) FLINT LLL Phase-Transition Verification
    print("\n  --- FLINT LLL Phase-Transition Verification (Guaranteed rho < 1, a=1) ---")
    ps_10, _ = breed_killer_gmpy2(10**10, 8, q_max=23, seed=555)
    ps_16, _ = breed_killer_gmpy2(10**16, 8, q_max=37, seed=666)
    ps_25 = bred_by_scale["10^25"][:8]

    lll_cases: list[dict[str, Any]] = []
    for label, plist in (("10^10", ps_10), ("10^16", ps_16), ("10^25", ps_25)):
        found = 0
        for p in plist:
            if found >= 4:
                break
            hit = find_a1_type2_hit(p, cd_max=5000)
            if hit is None:
                continue
            found += 1
            b = hit["b"]
            X = max(4, 2 * b)
            r33 = flint_lll_recover_type2(p, hit["c"], hit["d"], X=X, m=3, t=3)
            r44 = None
            if not r33["recovered"]:
                r44 = flint_lll_recover_type2(p, hit["c"], hit["d"], X=X, m=4, t=4)
            blind = None
            if label in ("10^10", "10^16") and found <= 2:
                blind = flint_lll_blind_grid(p, hit["c"], hit["d"], m=3, t=3)
            ok = r33["recovered"] or (r44 is not None and r44["recovered"])
            entry = {
                "scale": label,
                "p": str(p),
                "p_digits": len(str(p)),
                "c": hit["c"],
                "d": hit["d"],
                "cd": hit["cd"],
                "beta": round(hit["beta"], 4),
                "rho": round(hit["rho"], 4),
                "recovered_33": r33["recovered"],
                "recovered_44": r44["recovered"] if r44 else None,
                "recovered": ok,
                "row_idx": r33["row_idx"] if r33["recovered"] else (r44["row_idx"] if r44 else -1),
                "minkowski_ratio": round(r33["minkowski_ratio"], 4),
                "elapsed_ms": r33["elapsed_ms"],
                "blind_recovered": blind["recovered"] if blind else None,
                "blind_tries": blind["grid_tries"] if blind else None,
            }
            lll_cases.append(entry)
            bstr = "" if blind is None else f" blind={blind['recovered']}({blind['grid_tries']}t)"
            rec_s = "OK(3,3)" if r33["recovered"] else ("OK(4,4)" if (r44 and r44["recovered"]) else "FAIL")
            print(
                f"  [{label}] p({entry['p_digits']:2d}d) cd={hit['cd']:4d}({hit['c']},{hit['d']}) "
                f"beta={hit['beta']:.3f} rho={hit['rho']:.3f} -> {rec_s:7s} "
                f"row={entry['row_idx']} {r33['elapsed_ms']:6.2f}ms{bstr}"
            )

    n_ok = sum(1 for c_ in lll_cases if c_["recovered"])
    b_tested = [c_ for c_ in lll_cases if c_["blind_recovered"] is not None]
    b_ok = sum(1 for c_ in b_tested if c_["blind_recovered"])
    print(f"  LLL rho<1 recovery: {n_ok}/{len(lll_cases)} | blind grid: {b_ok}/{len(b_tested)}")

    out = {
        "total_elapsed_s": round(time.perf_counter() - t_all, 2),
        "flint_self_test_p73": st,
        "breeding_meta": breeding_meta,
        "scale_summaries": summaries,
        "all_rows": rows,
        "lll_rho_lt_1_total": len(lll_cases),
        "lll_rho_lt_1_recovered": n_ok,
        "lll_blind_tested": len(b_tested),
        "lll_blind_recovered": b_ok,
        "lll_cases": lll_cases,
    }
    from es_paths import data_dir
    out_path = data_dir(Path(__file__).resolve().parent) / "stage1_results.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"Stage 1 finished in {out['total_elapsed_s']:.2f}s -> {out_path}")


if __name__ == "__main__":
    main()
