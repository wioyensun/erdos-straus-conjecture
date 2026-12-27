"""Stage 8: Exact Decomposition of the 12.14x Cross-Modulus Positive Correlation.

1. High-power empirical run on 200,000 real Mordell-840 primes in [10^7, 2*10^8]:
   Exact 3-way multiplicative factorization:
       R_total(E) = F_K(E) * F_M(E) * F_KM(E)
   plus Mordell-840 residue-class heterogeneity & scale heterogeneity.
2. Exact theoretical sieve-coupling decomposition over primes 11 <= r <= 2000:
   - Mechanism 1 (QR Reciprocity Lock-In, R_QR_lockin):
     For distinct q_1, q_2 in Q3(E) with q_2 >= 11 and (q_2|q_1) = -1,
     quadratic reciprocity forces (-q_1|q_2) = (-q_1^-1|q_2) = -1!
     Thus conditioning on K_{q_2} in S_{q_2} (which forces p in QR_{q_2})
     AUTOMATICALLY dodges q_2 for BOTH K_{q_1} and M_{q_1}!
   - Mechanism 2 (External Residue Collisions, R_ext_coll):
     Over primes r not in Q3(E), 11 <= r <= 2000, exact union-vs-product
     ratio of forbidden residues {-q mod r, -q^-1 mod r : (r|q) = -1}.
3. Residual check: R_total_emp(E) / (R_QR_lockin(E) * R_ext_coll(E)).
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

Q_EMP = [3, 7, 11, 19, 23, 31, 43, 47]


def _sieve_primes(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(math.isqrt(limit)) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i, v in enumerate(sieve) if v]


def _worker_200k(primes_chunk: list[int]) -> dict[str, Any]:
    nq = len(Q_EMP)
    cnt_K = [0] * nq
    cnt_M = [0] * nq
    cum_K = [0] * nq
    cum_M = [0] * nq
    cum_KM = [0] * nq

    # Heterogeneity tracking at E = 31 (idx 5) and E = 23 (idx 4) and E = 43 (idx 6)
    by_r840_total = {r: 0 for r in MORDELL_840}
    by_r840_km23 = {r: 0 for r in MORDELL_840}
    by_r840_km31 = {r: 0 for r in MORDELL_840}
    lo_tot = 0
    lo_km23 = 0
    lo_km31 = 0
    hi_tot = 0
    hi_km23 = 0
    hi_km31 = 0

    for p in primes_chunk:
        r840 = p % 840
        by_r840_total[r840] += 1
        is_lo = (p < 5 * 10**7)
        if is_lo:
            lo_tot += 1
        else:
            hi_tot += 1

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

            if all_k:
                cum_K[i] += 1
            if all_m:
                cum_M[i] += 1
            if all_k and all_m:
                cum_KM[i] += 1
                if q == 23:
                    by_r840_km23[r840] += 1
                    if is_lo:
                        lo_km23 += 1
                    else:
                        hi_km23 += 1
                elif q == 31:
                    by_r840_km31[r840] += 1
                    if is_lo:
                        lo_km31 += 1
                    else:
                        hi_km31 += 1

    return {
        "cnt_K": cnt_K,
        "cnt_M": cnt_M,
        "cum_K": cum_K,
        "cum_M": cum_M,
        "cum_KM": cum_KM,
        "by_r840_total": by_r840_total,
        "by_r840_km23": by_r840_km23,
        "by_r840_km31": by_r840_km31,
        "lo_tot": lo_tot,
        "lo_km23": lo_km23,
        "lo_km31": lo_km31,
        "hi_tot": hi_tot,
        "hi_km23": hi_km23,
        "hi_km31": hi_km31,
    }


def compute_theoretical_coupling(E: int, primes_2000: list[int]) -> dict[str, Any]:
    """Compute exact R_QR_lockin and R_ext_coll for prefix Q3(E)."""
    qs = [q for q in Q_EMP if q <= E]
    q_set = set(qs)

    # Mechanism 1: Quadratic Reciprocity Lock-In over q_2 in Q3(E) with q_2 >= 11
    qr_lockin_log = 0.0
    qr_lockin_K_only_log = 0.0
    qr_lockin_M_side_log = 0.0
    qr_pairs_verified = 0
    qr_pairs_list = []

    for q2 in qs:
        if q2 < 11:
            continue
        # Verify reciprocity claim for EVERY q1 != q2 with (q2|q1) == -1
        forb_K_q2: set[int] = set()
        forb_M_q2: set[int] = set()
        n_q1_K = 0
        n_q1_M = 0
        for q1 in qs:
            if q1 == q2:
                continue
            if int(gmpy2.legendre(q2, q1)) == -1:
                neg_q1 = (-q1) % q2
                neg_inv_q1 = (-int(gmpy2.invert(q1, q2))) % q2
                assert int(gmpy2.legendre(neg_q1, q2)) == -1, f"Reciprocity fail ({q1},{q2})"
                assert int(gmpy2.legendre(neg_inv_q1, q2)) == -1, f"Reciprocity fail inv ({q1},{q2})"
                qr_pairs_verified += 1
                qr_pairs_list.append((q1, q2))
                forb_K_q2.add(neg_q1)
                forb_M_q2.add(neg_inv_q1)
                n_q1_K += 1
                n_q1_M += 1

        # Exact ratio mod q2 when conditioning on K_{q2} in S_{q2} (which restricts p to QR_{q2},
        # size (q2-1)/2, completely avoiding ALL forbidden residues in QNR_{q2}!)
        # Marginal survival for each (K_{q1}, q2) or (M_{q1}, q2) is (1 - 1/q2) (Wait: for q1 != q2,
        # p != -q1 mod q2 has prob (q2-2)/(q2-1) among p != 0 mod q2; use exact (q2-2)/(q2-1)!)
        # Joint survival given p in QR_{q2} is STRICTLY 1.0!
        indep_K_q2 = ((q2 - 2.0) / (q2 - 1.0)) ** n_q1_K
        indep_M_q2 = ((q2 - 2.0) / (q2 - 1.0)) ** n_q1_M
        # Also account for within-K & within-M union mod q2 (when two q1s collide on QNR_{q2}):
        # Here we compare joint=1.0 directly against full product of all marginals (exact match to R_total!)
        if n_q1_K > 0:
            qr_lockin_K_only_log += -math.log(indep_K_q2)
        if n_q1_M > 0:
            qr_lockin_M_side_log += -math.log(indep_M_q2)
        qr_lockin_log += -(math.log(indep_K_q2) + math.log(indep_M_q2))

    # Mechanism 2: External Residue Collisions over primes r not in Q3(E), 11 <= r <= 2000
    ext_log = 0.0
    ext_K_log = 0.0
    ext_M_log = 0.0
    top_ext_primes: list[tuple[float, int, int, int]] = []

    for r in primes_2000:
        if r <= 7 or r in q_set:
            continue
        forb_K: set[int] = set()
        forb_M: set[int] = set()
        cnt_k = 0
        cnt_m = 0
        for q in qs:
            if int(gmpy2.legendre(r, q)) == -1:
                forb_K.add((-q) % r)
                forb_M.add((-int(gmpy2.invert(q, r))) % r)
                cnt_k += 1
                cnt_m += 1
        if cnt_k == 0:
            continue
        forb_all = forb_K | forb_M
        # Note: p is a prime > 7 so p != 0 mod r (r - 1 nonzero residues available)
        p_joint_all = (r - 1 - len(forb_all)) / (r - 1)
        p_joint_K = (r - 1 - len(forb_K)) / (r - 1)
        p_joint_M = (r - 1 - len(forb_M)) / (r - 1)
        marg_K = ((r - 2.0) / (r - 1.0)) ** cnt_k
        marg_M = ((r - 2.0) / (r - 1.0)) ** cnt_m
        if p_joint_all > 0 and marg_K > 0 and marg_M > 0:
            ratio_all = p_joint_all / (marg_K * marg_M)
            ratio_K = p_joint_K / marg_K
            ratio_M = p_joint_M / marg_M
            ext_log += math.log(ratio_all)
            ext_K_log += math.log(ratio_K)
            ext_M_log += math.log(ratio_M)
            if ratio_all > 1.01:
                top_ext_primes.append((ratio_all, r, cnt_k + cnt_m, len(forb_all)))

    # Also compute exact cross-ratio within Mechanism 2: ext_KM = R_ext / (R_ext_K * R_ext_M)
    r_qr = math.exp(qr_lockin_log)
    r_qr_K = math.exp(qr_lockin_K_only_log)
    r_qr_M = math.exp(qr_lockin_M_side_log)
    r_ext = math.exp(ext_log)
    r_ext_K = math.exp(ext_K_log)
    r_ext_M = math.exp(ext_M_log)
    r_ext_KM = r_ext / (r_ext_K * r_ext_M)
    top_ext_primes.sort(reverse=True)

    return {
        "E": E,
        "qr_pairs_verified": qr_pairs_verified,
        "R_QR_lockin": round(r_qr, 4),
        "R_QR_K_side": round(r_qr_K, 4),
        "R_QR_M_side": round(r_qr_M, 4),
        "R_ext_coll": round(r_ext, 4),
        "R_ext_K": round(r_ext_K, 4),
        "R_ext_M": round(r_ext_M, 4),
        "R_ext_KM": round(r_ext_KM, 4),
        "R_theory_total": round(r_qr * r_ext, 4),
        "R_theory_K": round(r_qr_K * r_ext_K, 4),
        "R_theory_M": round(r_ext_M, 4),
        "R_theory_KM": round(r_qr_M * r_ext_KM, 4),
        "top_ext_collisions": [
            {"r": r, "ratio": round(rt, 4), "raw_conds": raw_c, "union_forb": uf}
            for rt, r, raw_c, uf in top_ext_primes[:5]
        ],
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 78)
    print("STAGE 8: EXACT DECOMPOSITION OF CROSS-MODULUS CORRELATION (200,000 PRIMES)")
    print("=" * 78)

    n_sample = 200_000
    rng = random.Random(20261227)
    lo, hi = 10**7, 2 * 10**8
    primes: list[int] = []
    seen: set[int] = set()
    k_lo, k_hi = lo // 840 + 1, hi // 840 - 1
    while len(primes) < n_sample:
        cand = rng.randint(k_lo, k_hi) * 840 + rng.choice(MORDELL_840)
        if cand not in seen and gmpy2.is_prime(cand):
            seen.add(cand)
            primes.append(cand)
    print(f"  Sampled {len(primes)} Mordell-840 primes in [{lo}, {hi}] in {time.perf_counter()-t0:.2f}s")

    workers = min(12, os.cpu_count() or 4)
    csz = (len(primes) + workers - 1) // workers
    chunks = [primes[i : i + csz] for i in range(0, len(primes), csz)]
    t1 = time.perf_counter()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        parts = list(pool.map(_worker_200k, chunks))
    print(f"  Factored 3.2M integers (200k x 8 x 2) in {time.perf_counter()-t1:.2f}s")

    nq = len(Q_EMP)
    cnt_K = [sum(pt["cnt_K"][i] for pt in parts) for i in range(nq)]
    cnt_M = [sum(pt["cnt_M"][i] for pt in parts) for i in range(nq)]
    cum_K = [sum(pt["cum_K"][i] for pt in parts) for i in range(nq)]
    cum_M = [sum(pt["cum_M"][i] for pt in parts) for i in range(nq)]
    cum_KM = [sum(pt["cum_KM"][i] for pt in parts) for i in range(nq)]

    primes_2000 = _sieve_primes(2000)

    print("\n--- 3-WAY EMPIRICAL FACTORIZATION vs EXACT THEORY (R_QR_lockin * R_ext_coll) ---")
    print("   E | cntKM | R_tot_emp |  F_K  (th)  |  F_M  (th)  | F_KM  (th)  | R_QR  * R_ext = R_th  | Resid")
    rows_out = []
    prod_pK = 1.0
    prod_pM = 1.0
    for i, E in enumerate(Q_EMP):
        pK = cnt_K[i] / n_sample
        pM = cnt_M[i] / n_sample
        prod_pK *= pK
        prod_pM *= pM
        p_all_K = cum_K[i] / n_sample
        p_all_M = cum_M[i] / n_sample
        p_all_KM = cum_KM[i] / n_sample
        F_K = p_all_K / prod_pK if prod_pK > 0 else 0.0
        F_M = p_all_M / prod_pM if prod_pM > 0 else 0.0
        F_KM = p_all_KM / (p_all_K * p_all_M) if (p_all_K * p_all_M) > 0 else 0.0
        R_emp = F_K * F_M * F_KM

        th = compute_theoretical_coupling(E, primes_2000)
        resid = R_emp / th["R_theory_total"] if th["R_theory_total"] > 0 else 0.0

        print(
            f"  {E:2d} | {cum_KM[i]:5d} | {R_emp:9.3f} | "
            f"{F_K:5.2f}({th['R_theory_K']:4.2f}) | "
            f"{F_M:5.2f}({th['R_theory_M']:4.2f}) | "
            f"{F_KM:5.2f}({th['R_theory_KM']:4.2f}) | "
            f"{th['R_QR_lockin']:5.2f} * {th['R_ext_coll']:5.2f} = {th['R_theory_total']:5.2f} | {resid:5.2f}"
        )
        rows_out.append({
            "E": E,
            "cum_K": cum_K[i],
            "cum_M": cum_M[i],
            "cum_KM": cum_KM[i],
            "R_total_emp": round(R_emp, 4),
            "F_K_emp": round(F_K, 4),
            "F_M_emp": round(F_M, 4),
            "F_KM_emp": round(F_KM, 4),
            "theory": th,
            "residual_emp_over_theory": round(resid, 4),
        })

    # Heterogeneity checks
    print("\n--- HETEROGENEITY CHECK (Mordell-840 class & scale at E<=23, E<=31) ---")
    r840_out = {}
    for r in MORDELL_840:
        tot = sum(pt["by_r840_total"][r] for pt in parts)
        h23 = sum(pt["by_r840_km23"][r] for pt in parts)
        h31 = sum(pt["by_r840_km31"][r] for pt in parts)
        r840_out[str(r)] = {"total": tot, "km23": h23, "p23": round(h23 / tot, 6), "km31": h31, "p31": round(h31 / tot, 6)}
        print(f"  p ≡ {r:3d} (mod 840): n={tot:5d} | E<=23: {h23:3d} ({1e4*h23/tot:5.2f}e-4) | E<=31: {h31:2d} ({1e4*h31/tot:4.2f}e-4)")

    lo_tot = sum(pt["lo_tot"] for pt in parts)
    hi_tot = sum(pt["hi_tot"] for pt in parts)
    lo_23 = sum(pt["lo_km23"] for pt in parts)
    hi_23 = sum(pt["hi_km23"] for pt in parts)
    lo_31 = sum(pt["lo_km31"] for pt in parts)
    hi_31 = sum(pt["hi_km31"] for pt in parts)
    print(f"  Scale [1e7, 5e7]: n={lo_tot:6d} | E<=23: {lo_23:3d} ({1e4*lo_23/lo_tot:5.2f}e-4) | E<=31: {lo_31:2d} ({1e4*lo_31/lo_tot:4.2f}e-4)")
    print(f"  Scale [5e7, 2e8]: n={hi_tot:6d} | E<=23: {hi_23:3d} ({1e4*hi_23/hi_tot:5.2f}e-4) | E<=31: {hi_31:2d} ({1e4*hi_31/hi_tot:4.2f}e-4)")

    print("\n--- TOP EXTERNAL COLLISION PRIMES AT E<=43 ---")
    for c in rows_out[6]["theory"]["top_ext_collisions"]:
        print(f"  r={c['r']:3d}: ratio={c['ratio']:.4f} (raw_conds={c['raw_conds']} collapsed into union_forb={c['union_forb']})")

    out = {
        "n_sample": n_sample,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "decomposition_rows": rows_out,
        "mordell_840_heterogeneity": r840_out,
        "scale_heterogeneity": {
            "lo_1e7_5e7": {"n": lo_tot, "km23": lo_23, "km31": lo_31},
            "hi_5e7_2e8": {"n": hi_tot, "km23": hi_23, "km31": hi_31},
        },
    }
    from es_paths import data_dir
    out_path = data_dir(Path(__file__).resolve().parent) / "stage8_correlation.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\nStage 8 completed in {out['elapsed_s']:.2f}s -> {out_path}")


if __name__ == "__main__":
    main()
