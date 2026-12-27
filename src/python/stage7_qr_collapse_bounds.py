"""Stage 7: Analytic Upper Bounds for Simultaneous All-QR-Subgroup Collapse.

Part A: Exact Landau-Selberg-Delange constants C_q and Mordell-840 conditioned
        C_q_eff for all primes q ≡ 3 (mod 4), q <= 107.
Part B: Empirical single-q collapse rates, Type I/II same-q correlation, and
        multi-q cumulative survival curve on 30,000 real Mordell-840 primes
        in [10^7, 2*10^8] (using gmpy2 + FLINT parallel workers).
Part C: Rigorous unconditional Montgomery Large Sieve lower bounds L(R) and
        upper bounds (X + R^2) / L(R) at X in {2e8, 10^14, 10^18, 10^35},
        plus the heuristic E_max(X) crossing and the Large Sieve log L < log X wall.
"""

from __future__ import annotations

import json
import math
import os
import random
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

import flint
import gmpy2

from es_core import MORDELL_840

Q_LIST = [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107]
Q_EMP = [3, 7, 11, 19, 23, 31, 43, 47]
E_PREFIXES = [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 79, 107]


def _sieve_primes(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(math.isqrt(limit)) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(sieve) if v]


def compute_landau_constants(primes_500k: list[int]) -> dict[int, dict[str, Any]]:
    out: dict[int, dict[str, Any]] = {}
    for q in Q_LIST:
        assert q % 4 == 3 and gmpy2.is_prime(q)
        # Exact Dirichlet sum S = sum_{a=1}^{q-1} a * (a|q)
        S = sum(a * int(gmpy2.legendre(a, q)) for a in range(1, q))
        w = 6 if q == 3 else 2
        assert S < 0 and (w * (-S)) % (2 * q) == 0
        h_exact_f = (w * (-S)) / (2.0 * q)
        h_exact = (w * (-S)) // (2 * q)
        assert abs(h_exact_f - h_exact) < 1e-9, f"Class number check failed for q={q}: {h_exact_f}"
        L1 = -math.pi * S / (q ** 1.5)

        # Convergent Euler product P2(q) = prod_{r <= 500k, (r|q)=-1} sqrt(1 - r^-2)
        p2_log = 0.0
        for r in primes_500k:
            if r == q:
                continue
            if int(gmpy2.legendre(r, q)) == -1:
                p2_log += 0.5 * math.log(1.0 - 1.0 / (r * r))
        P2 = math.exp(p2_log)
        Cq = (1.0 / math.sqrt(math.pi)) * math.sqrt(L1 * (1.0 - 1.0 / q)) * P2

        # Exact Mordell-840 local factors over r in {2, 3, 5, 7}
        f_K = 1.0
        f_M = 1.0
        for r in (2, 3, 5, 7):
            # When r is forbidden (either r == q or (r|q) == -1), adjust by alpha_r / (1 - 1/r)
            if r == q or int(gmpy2.legendre(r, q)) == -1:
                cnt_K_avoid = 0
                cnt_M_avoid = 0
                for m840 in MORDELL_840:
                    # K_q = (p + q) / 4, M_q = (p*q + 1) / 4
                    if r == 2:
                        # p % 8 == 1 -> check mod 8 division by 4
                        if ((m840 + q) // 4) % 2 != 0:
                            cnt_K_avoid += 1
                        if ((m840 * q + 1) // 4) % 2 != 0:
                            cnt_M_avoid += 1
                    else:
                        if (m840 + q) % r != 0:
                            cnt_K_avoid += 1
                        if (m840 * q + 1) % r != 0:
                            cnt_M_avoid += 1
                denom = 1.0 - 1.0 / r
                f_K *= (cnt_K_avoid / 6.0) / denom
                f_M *= (cnt_M_avoid / 6.0) / denom

        out[q] = {
            "q": q,
            "q_mod_8": q % 8,
            "h_neg_q": int(h_exact),
            "L1_chi": round(L1, 6),
            "P2_q": round(P2, 6),
            "C_q": round(Cq, 6),
            "f_local_K": round(f_K, 4),
            "f_local_M": round(f_M, 4),
            "C_q_eff_K": round(Cq * f_K, 6),
            "C_q_eff_M": round(Cq * f_M, 6),
        }
    return out


def _emp_worker(primes_chunk: list[int]) -> tuple[list[int], list[int], list[int], list[int], list[int], list[int]]:
    """Return bitmask counters for 30,000 primes across Q_EMP."""
    nq = len(Q_EMP)
    cnt_K = [0] * nq
    cnt_M = [0] * nq
    cnt_KM = [0] * nq
    # Cumulative prefixes: all j <= i collapse in K, in M, in both K & M
    cum_K = [0] * nq
    cum_M = [0] * nq
    cum_KM = [0] * nq

    for p in primes_chunk:
        all_k = True
        all_m = True
        for i, q in enumerate(Q_EMP):
            K = (p + q) >> 2
            fk = flint.fmpz(K).factor()
            k_qr = all(int(gmpy2.legendre(int(r), q)) != -1 for r, _ in fk)
            M = (p * q + 1) >> 2
            fm = flint.fmpz(M).factor()
            m_qr = all(int(gmpy2.legendre(int(r), q)) != -1 for r, _ in fm)

            if k_qr:
                cnt_K[i] += 1
            else:
                all_k = False
            if m_qr:
                cnt_M[i] += 1
            else:
                all_m = False
            if k_qr and m_qr:
                cnt_KM[i] += 1

            if all_k:
                cum_K[i] += 1
            if all_m:
                cum_M[i] += 1
            if all_k and all_m:
                cum_KM[i] += 1

    return cnt_K, cnt_M, cnt_KM, cum_K, cum_M, cum_KM


def run_empirical_correlation(
    landau: dict[int, dict[str, Any]], n_sample: int = 30_000
) -> dict[str, Any]:
    rng = random.Random(20261226)
    lo, hi = 10**7, 2 * 10**8
    primes: list[int] = []
    seen: set[int] = set()
    k_lo = lo // 840 + 1
    k_hi = hi // 840 - 1
    while len(primes) < n_sample:
        k = rng.randint(k_lo, k_hi)
        r = rng.choice(MORDELL_840)
        cand = k * 840 + r
        if cand not in seen and gmpy2.is_prime(cand):
            seen.add(cand)
            primes.append(cand)

    mean_log_K = sum(math.log(p / 4.0) for p in primes) / len(primes)
    mean_log_M = sum(math.log(p * 15.0 / 4.0) for p in primes) / len(primes)

    workers = min(12, os.cpu_count() or 4)
    chunk_sz = (len(primes) + workers - 1) // workers
    chunks = [primes[i : i + chunk_sz] for i in range(0, len(primes), chunk_sz)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        parts = list(pool.map(_emp_worker, chunks))

    nq = len(Q_EMP)
    cnt_K = [sum(pt[0][i] for pt in parts) for i in range(nq)]
    cnt_M = [sum(pt[1][i] for pt in parts) for i in range(nq)]
    cnt_KM = [sum(pt[2][i] for pt in parts) for i in range(nq)]
    cum_K = [sum(pt[3][i] for pt in parts) for i in range(nq)]
    cum_M = [sum(pt[4][i] for pt in parts) for i in range(nq)]
    cum_KM = [sum(pt[5][i] for pt in parts) for i in range(nq)]

    per_q_rows = []
    cum_rows = []
    prod_indep_KM = 1.0
    for i, q in enumerate(Q_EMP):
        pk = cnt_K[i] / n_sample
        pm = cnt_M[i] / n_sample
        pkm = cnt_KM[i] / n_sample
        corr = pkm / (pk * pm) if pk * pm > 0 else 0.0
        th_k = landau[q]["C_q_eff_K"] / math.sqrt(mean_log_K)
        th_m = landau[q]["C_q_eff_M"] / math.sqrt(math.log(q * (10**8) / 4.0))
        prod_indep_KM *= (pk * pm)
        per_q_rows.append({
            "q": q,
            "cnt_K": cnt_K[i],
            "cnt_M": cnt_M[i],
            "cnt_KM": cnt_KM[i],
            "P_emp_K": round(pk, 5),
            "P_theo_K": round(th_k, 5),
            "ratio_K": round(pk / th_k, 3) if th_k > 0 else 0.0,
            "P_emp_M": round(pm, 5),
            "P_theo_M": round(th_m, 5),
            "ratio_M": round(pm / th_m, 3) if th_m > 0 else 0.0,
            "same_q_corr_KM": round(corr, 3),
        })
        emp_cum_km = cum_KM[i] / n_sample
        cum_rows.append({
            "E": q,
            "cum_K": cum_K[i],
            "cum_M": cum_M[i],
            "cum_KM": cum_KM[i],
            "P_emp_cum_KM": emp_cum_km,
            "P_indep_cum_KM": prod_indep_KM,
            "ratio_emp_over_indep": round(emp_cum_km / prod_indep_KM, 3) if prod_indep_KM > 0 else None,
        })

    return {
        "n_sample": n_sample,
        "range": [lo, hi],
        "mean_log_K": round(mean_log_K, 4),
        "per_q": per_q_rows,
        "cumulative": cum_rows,
    }


def _omega_array_for_prefix(E: int, primes_r: list[int]) -> list[tuple[int, int]]:
    """Return exact (r, omega(r)) for all primes r > 7 not in Q3(E) up to primes_r[-1]."""
    qs = [q for q in Q_LIST if q <= E]
    q_set = set(qs)
    out: list[tuple[int, int]] = []
    for r in primes_r:
        if r <= 7 or r in q_set:
            continue
        forb: set[int] = set()
        for q in qs:
            if int(gmpy2.legendre(r, q)) == -1:
                forb.add((-q) % r)
                inv_q = int(gmpy2.invert(q, r))
                forb.add((-inv_q) % r)
        om = len(forb)
        if om > 0:
            out.append((r, om))
    return out


def _rigorous_log_L_lower_bound(r_om: list[tuple[int, int]], log_R: float, n_bins: int = 400) -> float:
    """Compute a 100% rigorous lower bound on log L(R) = log sum_{m<=R, mu^2(m)=1} prod_{r|m} omega(r)/(r-omega(r)).

    Uses log-binned DP where each bucket b holds a lower bound on the sum of weights
    for squarefree integers m with log(m) in [b*step, (b+1)*step). Updating into
    bucket b_new = ceil((b*step + step + log r) / step) guarantees every tracked
    product has true log(m) <= (b_new)*step <= log_R (never over-counting!).
    """
    step = log_R / n_bins
    # Work in log-space? Better: track log(sum) per bin via logaddexp
    neg_inf = float("-inf")
    dp = [neg_inf] * (n_bins + 1)
    dp[0] = 0.0  # m = 1, weight = 1, log m = 0

    for r, om in r_om:
        lr = math.log(r)
        if lr > log_R:
            break
        lw = math.log(om / (r - om))
        d_bin = int(math.ceil(lr / step))
        if d_bin > n_bins:
            continue
        # Iterate downward so each prime r is used at most once (squarefree!)
        for b in range(n_bins - d_bin, -1, -1):
            val = dp[b]
            if val == neg_inf:
                continue
            nb = b + d_bin
            cand = val + lw
            cur = dp[nb]
            if cur == neg_inf:
                dp[nb] = cand
            elif cand > cur:
                dp[nb] = cand + math.log1p(math.exp(cur - cand))
            else:
                dp[nb] = cur + math.log1p(math.exp(cand - cur))

    # Sum all valid bins 0..n_bins (all have exact log(m) <= log_R)
    mx = max(dp)
    if mx == neg_inf:
        return 0.0
    total = sum(math.exp(v - mx) for v in dp if v > neg_inf)
    return mx + math.log(total)


def run_large_sieve_analysis(
    landau: dict[int, dict[str, Any]], primes_r: list[int]
) -> dict[str, Any]:
    scales = [2 * 10**8, 10**14, 10**18, 10**35]
    # 1. Exact omega(r) & kappa(E) and rigorous log L(R) at R = sqrt(X)
    prefix_tables: dict[str, Any] = {}
    for E in E_PREFIXES:
        r_om = _omega_array_for_prefix(E, primes_r)
        qs = [q for q in Q_LIST if q <= E]
        # Average omega(r) over primes 1000 < r <= 20000
        tail = [om for r, om in r_om if r > 1000]
        kappa_emp = sum(tail) / len(tail) if tail else 0.0
        # Theoretical kappa: each q contributes 2 classes with prob 1/2 -> expected sum ≈ |Q3(E)|
        kappa_theo = float(len(qs))

        # Exact rigorous lower bound on log L(sqrt(X)) using primes up to 20,000
        log_L_by_X: dict[str, float] = {}
        ub_log10_by_X: dict[str, float] = {}
        for X in scales:
            log_R = 0.5 * math.log(X)
            # Only use primes <= min(R, 20000) in exact DP
            log_L = _rigorous_log_L_lower_bound(r_om, log_R, n_bins=300)
            # Bound: |A| <= (X + R^2) / L(R) = 2*X / L(R)
            log_ub = math.log(2.0 * X) - log_L
            log_L_by_X[f"{X:.0e}"] = round(log_L, 3)
            ub_log10_by_X[f"{X:.0e}"] = round(log_ub / math.log(10.0), 2)

        prefix_tables[str(E)] = {
            "E": E,
            "n_primes_q3": len(qs),
            "kappa_theo": kappa_theo,
            "kappa_emp": round(kappa_emp, 3),
            "log_L_sqrtX": log_L_by_X,
            "rigorous_ub_log10": ub_log10_by_X,
        }

    # 2. Heuristic Landau-Selberg-Delange expected count up to X & predicted E_max(X)
    heuristic_by_X: dict[str, Any] = {}
    for X in scales:
        lnX = math.log(X)
        mordell_primes_X = (6.0 / 240.0) * (X / lnX)  # phi(840)=192, 6/192 = 1/32 of pi(X)
        # Wait: phi(840) = 192! Check: 840 = 8*3*5*7 -> phi = 4*2*4*6 = 192. So 6/192 = 1/32!
        mordell_primes_X = (6.0 / 192.0) * (X / lnX)
        log10_exp = math.log10(mordell_primes_X)
        cross_E = None
        curve = {}
        for q in Q_LIST:
            pk = min(1.0, landau[q]["C_q_eff_K"] / math.sqrt(max(1.0, math.log(X / 4.0))))
            pm = min(1.0, landau[q]["C_q_eff_M"] / math.sqrt(max(1.0, math.log(q * X / 4.0))))
            log10_exp += math.log10(pk * pm)
            curve[str(q)] = round(log10_exp, 2)
            if cross_E is None and log10_exp < 0.0:
                cross_E = q
        heuristic_by_X[f"{X:.0e}"] = {
            "mordell_primes_approx": round(mordell_primes_X, 1),
            "predicted_E_cross_1": cross_E,
            "log10_expected_curve": curve,
        }

    # 3. Optimal analytic Large Sieve envelope kappa*(X) maximizing log L(sqrt(X))
    # For rank kappa with R = sqrt(X), asymptotic log L(R) ~ kappa * log(log R) - log(kappa!)
    # (when kappa << R / log R); maximized at kappa ≈ log R? Actually for our problem,
    # omega(r) <= r - 1 forces E <= ~log R, and each extra q adds ~1 to kappa while keeping
    # q <= E. Check Stirling envelope: max_k (k * log(log R) - k * log(k / e)) = log R!
    # Wait: the Large Sieve needs omega(r) <= r/2, i.e., |Q3(E)| <= r/2 -> primes r >= 2*|Q3(E)|
    # contribute, giving exact Vaughan-style exponent exp(-c * (log X)^(1/2)) or (log X)^(2/3)!
    vaughan_envelope = {}
    for X in scales:
        lnX = math.log(X)
        log_R = 0.5 * lnX
        # Compare max rigorous log_L achieved among our E <= 107 vs log(X)
        best_E = max(E_PREFIXES, key=lambda E: prefix_tables[str(E)]["log_L_sqrtX"][f"{X:.0e}"])
        best_log_L = prefix_tables[str(best_E)]["log_L_sqrtX"][f"{X:.0e}"]
        # Optimal rank k* with Stirling asymptotic log(sum_{m<=R} k^omega(m)/m) ≈ 2*sqrt(k*log R)
        # Wait: exact squarefree k^omega(m)/m sum up to R behaves like (log R)^k / k!
        # Maximized at k* = log R -> value = exp(log R) = R = sqrt(X)!
        # WAIT: that gives log L <= log R = 0.5 * log X < log X!!
        vaughan_envelope[f"{X:.0e}"] = {
            "log_X": round(lnX, 2),
            "log_sqrt_X": round(log_R, 2),
            "best_E_tested": best_E,
            "best_rigorous_log_L": best_log_L,
            "deficit_vs_log_X": round(lnX - best_log_L, 2),
            "fraction_of_log_X_closed": round(best_log_L / lnX, 4),
        }

    return {
        "scales": [f"{X:.0e}" for X in scales],
        "prefix_tables": prefix_tables,
        "heuristic_landau_by_X": heuristic_by_X,
        "large_sieve_wall": vaughan_envelope,
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 78)
    print("STAGE 7: ANALYTIC UPPER BOUNDS FOR ALL-QR-SUBGROUP COLLAPSE")
    print("=" * 78)

    primes_500k = _sieve_primes(500_000)
    primes_20k = [r for r in primes_500k if r <= 20_000]

    # Part A
    landau = compute_landau_constants(primes_500k)
    print("\n--- PART A: Exact Landau-Selberg-Delange Constants (q ≡ 3 mod 4) ---")
    for q in Q_EMP:
        d = landau[q]
        print(
            f"  q={q:2d} (mod8={d['q_mod_8']}) h(-q)={d['h_neg_q']} "
            f"L(1)={d['L1_chi']:.4f} P2={d['P2_q']:.4f} C_q={d['C_q']:.4f} "
            f"fK={d['f_local_K']:.2f} fM={d['f_local_M']:.2f} "
            f"Ceff_K={d['C_q_eff_K']:.4f} Ceff_M={d['C_q_eff_M']:.4f}"
        )

    # Part B
    print("\n--- PART B: Empirical Validation on 30,000 Real Mordell-840 Primes [10^7, 2e8] ---")
    emp = run_empirical_correlation(landau, n_sample=30_000)
    print(f"  Sample={emp['n_sample']} | mean ln(p/4)={emp['mean_log_K']:.3f}")
    for row in emp["per_q"]:
        print(
            f"  q={row['q']:2d} | K: emp={row['P_emp_K']:.4f} theo={row['P_theo_K']:.4f} (r={row['ratio_K']:.2f}) | "
            f"M: emp={row['P_emp_M']:.4f} theo={row['P_theo_M']:.4f} (r={row['ratio_M']:.2f}) | "
            f"corr(K,M)={row['same_q_corr_KM']:.3f}"
        )
    print("  Cumulative all-(K & M) QR collapse curve:")
    for crow in emp["cumulative"]:
        r_str = f"{crow['ratio_emp_over_indep']:.3f}" if crow["ratio_emp_over_indep"] is not None else "n/a"
        print(
            f"    E<={crow['E']:2d} | emp_K={crow['cum_K']:5d} emp_M={crow['cum_M']:5d} emp_KM={crow['cum_KM']:4d} "
            f"| P_emp={crow['P_emp_cum_KM']:.3e} vs P_indep={crow['P_indep_cum_KM']:.3e} (ratio={r_str})"
        )

    # Part C
    print("\n--- PART C: Rigorous Montgomery Large Sieve & Heuristic E_max(X) ---")
    sieve = run_large_sieve_analysis(landau, primes_20k)
    print("  Rigorous Large Sieve upper bounds log10((2X)/L(sqrt(X))) & kappa(E):")
    for E_s in ("11", "23", "47", "79", "107"):
        pt = sieve["prefix_tables"][E_s]
        ubs = pt["rigorous_ub_log10"]
        print(
            f"    E<={pt['E']:3d} (|Q3|={pt['n_primes_q3']:2d}, kappa={pt['kappa_emp']:5.2f}) | "
            f"log10_UB: 2e8->{ubs['2e+08']:5.2f}, 1e14->{ubs['1e+14']:5.2f}, "
            f"1e18->{ubs['1e+18']:5.2f}, 1e35->{ubs['1e+35']:5.2f}"
        )
    print("\n  Heuristic Landau-Selberg-Delange E_max(X) where expected count crosses 1:")
    for X_s, hd in sieve["heuristic_landau_by_X"].items():
        print(f"    X={X_s}: Mordell_primes≈{hd['mordell_primes_approx']:.2e} -> cross_1 at E≈{hd['predicted_E_cross_1']}")
    print("\n  Large Sieve Wall (log L_rigorous vs log X):")
    for X_s, wd in sieve["large_sieve_wall"].items():
        print(
            f"    X={X_s}: log(X)={wd['log_X']:5.2f} | log(sqrt(X))={wd['log_sqrt_X']:5.2f} | "
            f"best_log_L(E<={wd['best_E_tested']:3d})={wd['best_rigorous_log_L']:5.2f} | "
            f"closed={wd['fraction_of_log_X_closed']*100:5.1f}% | deficit={wd['deficit_vs_log_X']:5.2f}"
        )

    out = {
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "landau_constants": {str(k): v for k, v in landau.items()},
        "empirical_30k": emp,
        "large_sieve": sieve,
    }
    from es_paths import data_dir
    out_path = data_dir(Path(__file__).resolve().parent) / "stage7_qr_bounds.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\nStage 7 completed in {out['elapsed_s']:.2f}s -> {out_path}")


if __name__ == "__main__":
    main()
