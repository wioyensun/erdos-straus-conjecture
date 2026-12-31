"""Stage 26 (Part A/B/C): Kneser Stabilizer Unification & Zero-Parameter Composite-e CRT Model.

Loads:
  - data/stage26_kneser_stabilizer_5m5.json  (5.5M (p, q) pairs from 16-core C engine)
  - data/stage22_additive_crossover.json     (exact parity cross-check)
  - data/stage5_sieve_1e14.json, stage2_monsters.json, stage13_theory_and_titans.json,
    stage16_1e19_titans_anatomy.json, stage21b_1e20_titans_anatomy.json

Computes:
  Part A: Exact Stage 22 <-> Stage 26 parity check + trivial-QR (r ≡ 1 mod q) unification
          via |K_Sigma(M_q)| across safe vs non-safe prime moduli q.
  Part B: Exact |K_Sigma(M_e)|, |K_D(M_e)|, and twisted Jacobi kernel H_CRT(e) census
          across all 5 Titan cohorts (10^10-10^14, 10^15, 10^18 #1, 10^19 Top 5, 10^20 Top 9).
  Part C: Zero-free-parameter Poisson-Mertens + exact Mordell-840 (v_2, v_3) analytic model
          for composite e ∈ {15, 27, 35, 39, 51, 55, 63}, validated against:
            (i) unbiased Mordell-840 primes at 10^14 (5,000) and 10^18 (5,000),
            (ii) observed 5-scale Titan CRT cross-blocking shares (58.5%-75.0%), and
            (iii) asymptotic limit ln ln M -> 5, 8, 12.
"""

from __future__ import annotations

import json
import math
import random
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

import flint
import gmpy2

from es_paths import data_dir

MERTENS_B1 = 0.2614972128476427837554268386086958590516
COMPOSITE_ES = (15, 27, 35, 39, 51, 55, 63)
QS_PRIMES = [7, 11, 19, 23, 31, 43, 47, 59, 67, 71]
SAFE_QS = {11, 23, 47, 59}
SCALES = ["1e8", "1e11", "1e14", "1e18"]


def _flint_factor(n: int) -> dict[int, int]:
    if n <= 1:
        return {}
    return {int(p): int(e) for p, e in flint.fmpz(n).factor()}


def _all_divisors(fac: dict[int, int]) -> list[int]:
    divs = [1]
    for p, e in fac.items():
        cur = list(divs)
        pp = 1
        for _ in range(e):
            pp *= p
            divs.extend(d * pp for d in cur)
    return divs


def _group_units(m: int) -> list[int]:
    return [x for x in range(1, m) if math.gcd(x, m) == 1]


def _has_valid_pair(M: int, divs: list[int], mod_m: int) -> bool:
    buckets: dict[int, list[int]] = defaultdict(list)
    for d in divs:
        buckets[d % mod_m].append(d)
    for r in range(mod_m // 2 + 1):
        la = buckets.get(r)
        if not la:
            continue
        comp = 0 if r == 0 else (mod_m - r)
        lb = buckets.get(comp)
        if not lb:
            continue
        if r == comp:
            n = len(la)
            for i in range(n):
                a = la[i]
                q = M // a
                for j in range(i, n):
                    b = la[j]
                    if b <= q and q % b == 0:
                        return True
        else:
            for a in la:
                q = M // a
                for b in lb:
                    if b <= q and q % b == 0:
                        return True
    return False


def _kneser_profile_mod_e(fac: dict[int, int], e: int, units: list[int]) -> dict[str, Any]:
    """Exact |Sigma_e|, |K_Sigma|, |D_e|, |K_D| inside (Z/eZ)* (excluding factors sharing gcd with e)."""
    sigma = {1}
    for pr, ex in fac.items():
        if math.gcd(pr, e) != 1:
            continue
        rm = pr % e
        nxt = set(sigma)
        pp = 1
        for _ in range(ex):
            pp = (pp * rm) % e
            nxt.update((s * pp) % e for s in sigma)
        sigma = nxt
    invs = {u: pow(u, -1, e) for u in units}
    diff = {(a * invs[b]) % e for a in sigma for b in sigma}
    k_sigma = sum(1 for g in units if all((g * s) % e in sigma for s in sigma))
    k_diff = sum(1 for g in units if all((g * d) % e in diff for d in diff))
    return {
        "phi": len(units),
        "sigma_size": len(sigma),
        "k_sigma": k_sigma,
        "diff_size": len(diff),
        "k_diff": k_diff,
        "neg_one_in_diff": (e - 1) in diff,
    }


def _classify_composite_case(p: int, e: int, wtype: str, units_map: dict[int, list[int]]) -> dict[str, Any]:
    M = (p * e + 1) // 4 if wtype == "I" else (p + e) // 4
    fac = _flint_factor(M)
    divs = _all_divisors(fac)
    if _has_valid_pair(M, divs, e):
        return {"solved": True, "mech": "solved"}
    efac = _flint_factor(e)
    q3s = sorted(q for q in efac if q % 4 == 3)
    q1s = sorted(r for r in efac if r % 4 == 1)
    q3_pure = q3_add = False
    for q in q3s:
        has_q = q in fac
        has_qnr = any(int(gmpy2.legendre(pr, q)) == -1 for pr in fac if pr != q)
        pure_qr = (not has_q) and (not has_qnr)
        ok_q = False if pure_qr else _has_valid_pair(M, divs, q)
        if not ok_q:
            if pure_qr:
                q3_pure = True
            else:
                q3_add = True
    if q3_pure:
        mech = "inherited_3mod4_pure_QR"
    elif q3_add:
        mech = "inherited_3mod4_additive"
    elif len(efac) == 1:
        mech = "prime_power_lift_obstruction"
    elif any(not _has_valid_pair(M, divs, r) for r in q1s):
        mech = "killed_by_1mod4_factor"
    else:
        mech = "crt_cross_blocking"

    prof = _kneser_profile_mod_e(fac, e, units_map[e])
    is_twisted_qr = False
    if len(q3s) == 1 and len(q1s) == 1:
        q, r = q3s[0], q1s[0]
        if (q not in fac) and (r not in fac):
            is_twisted_qr = all(
                int(gmpy2.legendre(pr, q)) == int(gmpy2.legendre(pr, r))
                for pr in fac
            )
    return {
        "solved": False,
        "mech": mech,
        "omega": sum(fac.values()),
        "is_twisted_jacobi_kernel": is_twisted_qr,
        **prof,
    }


def part_a_kneser_unification(lab: Path) -> dict[str, Any]:
    s22 = json.loads((lab / "stage22_additive_crossover.json").read_text(encoding="utf-8"))
    s26 = json.loads((lab / "stage26_kneser_stabilizer_5m5.json").read_text(encoding="utf-8"))

    # Exact 40-cell parity check
    mismatches = 0
    for sc in SCALES:
        for q in QS_PRIMES:
            qs = str(q)
            r22 = s22["scales"][sc]["moduli"][qs]
            r26 = s26["scales"][sc]["moduli"][qs]
            for fld in ("tot", "pure_QR", "add_avoid", "solved"):
                if r22[fld] != r26[fld]:
                    mismatches += 1
    assert mismatches == 0, f"Stage 22 vs Stage 26 parity mismatches: {mismatches}"

    per_q_pooled: dict[str, Any] = {}
    print("=== PART A: |K_Sigma(M_q)| ON 5,500,000 (p, q) PAIRS (EXACT PARITY WITH STAGE 22) ===")
    print(f"{'q':>2s} {'safe':>4s} | {'add_tot':>7s} | {'|K|=1%':>7s} {'|K|>1%':>7s} | {'r1|add':>7s} {'r1|>=4':>7s} | {'nontr>=4':>8s} | {'k_sig add_hist'}")
    print("-" * 98)
    for q in QS_PRIMES:
        qs = str(q)
        add_tot = 0
        k_add: Counter[int] = Counter()
        kd_add: Counter[int] = Counter()
        has_r1 = 0
        om4_tot = 0
        om4_r1 = 0
        om4_nt = 0
        triv_r1 = 0
        nt_r1 = 0
        mean_cos_num = 0.0
        mean_off_num = 0.0
        for sc in SCALES:
            m = s26["scales"][sc]["moduli"][qs]
            na = m["add_avoid"]
            add_tot += na
            for k, v in m["k_sigma_add_avoid"].items():
                k_add[int(k)] += v
            for k, v in m["k_diff_add_avoid"].items():
                kd_add[int(k)] += v
            st = m["add_avoid_stats"]
            has_r1 += st["has_r1"]
            om4_tot += st["om_ge4_tot"]
            om4_r1 += st["om_ge4_has_r1"]
            om4_nt += st["om_ge4_nontriv_k"]
            triv_r1 += st["triv_k_has_r1"]
            nt_r1 += st["nontriv_k_has_r1"]
            mean_cos_num += na * st["mean_cosets"]
            mean_off_num += na * st["mean_omega_off"]
        k1 = k_add[1]
        kgt1 = add_tot - k1
        if add_tot > 0:
            p_k1 = 100.0 * k1 / add_tot
            p_gt1 = 100.0 * kgt1 / add_tot
            p_r1 = 100.0 * has_r1 / add_tot
            p_om4_r1 = 100.0 * om4_r1 / om4_tot if om4_tot else 0.0
            p_om4_nt = 100.0 * om4_nt / om4_tot if om4_tot else 0.0
            m_cos = mean_cos_num / add_tot
            m_off = mean_off_num / add_tot
        else:
            p_k1 = p_gt1 = p_r1 = p_om4_r1 = p_om4_nt = m_cos = m_off = 0.0
        per_q_pooled[qs] = {
            "is_safe_prime": q in SAFE_QS,
            "add_avoid_tot": add_tot,
            "k_sigma_eq_1": k1,
            "k_sigma_gt_1": kgt1,
            "k_sigma_eq_1_pct": round(p_k1, 2),
            "k_sigma_gt_1_pct": round(p_gt1, 2),
            "has_r1_pct": round(p_r1, 2),
            "triv_k_has_r1": triv_r1,
            "nontriv_k_has_r1": nt_r1,
            "om_ge4_tot": om4_tot,
            "om_ge4_has_r1_pct": round(p_om4_r1, 2),
            "om_ge4_nontriv_k_pct": round(p_om4_nt, 2),
            "mean_cosets": round(m_cos, 4),
            "mean_omega_off": round(m_off, 4),
            "k_sigma_add_hist": {str(k): k_add[k] for k in sorted(k_add)},
            "k_diff_add_hist": {str(k): kd_add[k] for k in sorted(kd_add)},
        }
        hist_str = ", ".join(f"{k}:{k_add[k]}" for k in sorted(k_add))
        print(f"{q:2d} {'yes' if q in SAFE_QS else 'no':>4s} | {add_tot:7d} | {p_k1:6.2f}% {p_gt1:6.2f}% | {p_r1:6.2f}% {p_om4_r1:6.2f}% | {p_om4_nt:7.2f}% | {{{hist_str}}}")

    q23_t46 = sum(s26["scales"][sc]["moduli"]["23"]["thm46_hits"] for sc in SCALES)
    q23_12 = s26["invariants"]["q23_12dvd_hits"]
    print(f"Parity mismatches vs Stage 22: {mismatches} | q=23 coverage: 32|M ({q23_t46:,}) -> 12|M ({q23_12:,}, {q23_12/max(q23_t46,1):.2f}x)")
    return {
        "stage22_parity_mismatches": mismatches,
        "global_invariants": s26["invariants"],
        "q23_thm46_32dvd_hits": q23_t46,
        "q23_thm58_12dvd_hits": q23_12,
        "q23_coverage_gain_x": round(q23_12 / max(q23_t46, 1), 3),
        "per_q_pooled_5m5": per_q_pooled,
    }


def _load_all_titan_cohorts(lab: Path) -> list[tuple[str, list[tuple[int, int]]]]:
    s5 = json.loads((lab / "stage5_sieve_1e14.json").read_text(encoding="utf-8"))
    s2 = json.loads((lab / "stage2_monsters.json").read_text(encoding="utf-8"))
    c14 = [(int(s["p"]), int(s["min_e"])) for s in s5["top_survivors"]]
    for tp in (118801, 8803369):
        for key in ("top_global", "top_e2", "top_e1"):
            hit = next((m for m in s2[key] if int(m["p"]) == tp), None)
            if hit:
                c14.append((int(hit["p"]), int(hit["min_e"])))
                break
    s13 = json.loads((lab / "stage13_theory_and_titans.json").read_text(encoding="utf-8"))
    c15 = [(int(t["p"]), int(t["min_e"])) for t in s13["part_b_titans_anatomy"]["titans"]]
    s16 = json.loads((lab / "stage16_1e19_titans_anatomy.json").read_text(encoding="utf-8"))
    r18 = next(x for x in s16["resolved_21"] if x["cohort"] == "1e18_#1")
    c18 = [(int(r18["p"]), int(r18["min_e_joint"]))]
    r19 = sorted([x for x in s16["resolved_21"] if x["cohort"] == "1e19_top20"], key=lambda x: (-x["min_e_joint"], int(x["p"])))[:5]
    c19 = [(int(x["p"]), int(x["min_e_joint"])) for x in r19]
    s21b = json.loads((lab / "stage21b_1e20_titans_anatomy.json").read_text(encoding="utf-8"))
    c20 = [(int(t["p"]), int(t["min_e_joint"])) for t in s21b["titans"]]
    return [
        ("10^10-10^14 (22)", c14),
        ("10^15 Top 3", c15),
        ("10^18 #1", c18),
        ("10^19 Top 5", c19),
        ("10^20 Top 9", c20),
    ]


def part_b_titan_kneser_census(lab: Path, units_map: dict[int, list[int]]) -> dict[str, Any]:
    cohorts = _load_all_titan_cohorts(lab)
    print("\n=== PART B: 5-SCALE TITAN |K(M_e)| & TWISTED JACOBI KERNEL H_CRT(e) CENSUS ===")
    print(f"{'Cohort':18s} | {'cases':>5s} | {'CRT_blk':>13s} | {'H_CRT|CRT':>12s} | {'K_sig dist (CRT)'}")
    print("-" * 92)
    cohort_rows = []
    by_e_tot: dict[int, Counter[str]] = {e: Counter() for e in COMPOSITE_ES}
    by_e_twist: dict[int, Counter[str]] = {e: Counter() for e in COMPOSITE_ES}
    e_lists_per_cohort: dict[str, Counter[int]] = {}

    for cname, primes in cohorts:
        mech_cnt: Counter[str] = Counter()
        crt_twist = 0
        crt_scarcity = 0
        k_sig_crt: Counter[int] = Counter()
        e_hist: Counter[int] = Counter()
        for p, min_e in primes:
            for e in COMPOSITE_ES:
                if e >= min_e:
                    continue
                e_hist[e] += 2
                for wt in ("I", "II"):
                    info = _classify_composite_case(p, e, wt, units_map)
                    assert not info["solved"], f"Unexpected sol p={p}, e={e}, type={wt}"
                    m = info["mech"]
                    mech_cnt[m] += 1
                    by_e_tot[e][m] += 1
                    if m == "crt_cross_blocking":
                        k_sig_crt[info["k_sigma"]] += 1
                        if info["is_twisted_jacobi_kernel"]:
                            crt_twist += 1
                            by_e_twist[e]["twisted_kernel"] += 1
                        else:
                            crt_scarcity += 1
                            by_e_twist[e]["kneser_scarcity"] += 1
        e_lists_per_cohort[cname] = e_hist
        tot = sum(mech_cnt.values())
        ncrt = mech_cnt["crt_cross_blocking"]
        crt_pct = 100.0 * ncrt / tot
        tw_pct = 100.0 * crt_twist / ncrt if ncrt else 0.0
        ks_str = ", ".join(f"{k}:{k_sig_crt[k]}" for k in sorted(k_sig_crt))
        print(f"{cname:18s} | {tot:5d} | {ncrt:3d}/{tot:<3d} ({crt_pct:4.1f}%) | {crt_twist:3d}/{ncrt:<3d} ({tw_pct:4.1f}%) | {{{ks_str}}}")
        cohort_rows.append({
            "cohort": cname,
            "total_cases": tot,
            "mechanisms": dict(mech_cnt),
            "crt_cross_blocking": ncrt,
            "crt_pct": round(crt_pct, 2),
            "crt_in_twisted_jacobi_kernel": crt_twist,
            "crt_kneser_scarcity": crt_scarcity,
            "twisted_share_of_crt_pct": round(tw_pct, 2),
            "k_sigma_crt_dist": {str(k): k_sig_crt[k] for k in sorted(k_sig_crt)},
            "e_case_counts": {str(e): e_hist[e] for e in sorted(e_hist)},
        })

    print("\n  Pooled across all 5 Titan cohorts by composite e:")
    by_e_out = {}
    for e in COMPOSITE_ES:
        c = by_e_tot[e]
        tot = sum(c.values())
        if tot == 0:
            continue
        nc = c["crt_cross_blocking"]
        tw = by_e_twist[e]["twisted_kernel"]
        sc = by_e_twist[e]["kneser_scarcity"]
        print(f"    e={e:2d} (n={tot:3d}): CRT={nc:3d} ({100*nc/tot:5.1f}%) [H_CRT={tw}, scarcity={sc}] | {dict(c)}")
        by_e_out[str(e)] = {
            "n": tot,
            "mechanisms": dict(c),
            "crt_pct": round(100.0 * nc / tot, 2),
            "crt_twisted_kernel": tw,
            "crt_kneser_scarcity": sc,
        }
    return {"cohorts": cohort_rows, "by_e_pooled": by_e_out, "_e_lists": e_lists_per_cohort}


def _exact_v_dist(e: int, wtype: str, prime_base: int, max_pow: int) -> list[tuple[int, float]]:
    """Exact distribution of v_{prime_base}(M_e) for p ≡ 1 (mod 24) uniform in (Z/prime_base^max_pow Z)*."""
    step = 8 if prime_base == 2 else 3
    mod = prime_base ** max_pow
    cnt: Counter[int] = Counter()
    tot = 0
    for p in range(1, mod, step):
        val = (p * e + 1) // 4 if wtype == "I" else (p + e) // 4
        v = 0
        while val % prime_base == 0 and v < max_pow:
            val //= prime_base
            v += 1
        cnt[v] += 1
        tot += 1
    return [(v, cnt[v] / tot) for v in sorted(cnt)]


def _zero_param_mc_for_e(e: int, ln_M: float, units: list[int], n_mc: int, seed: int) -> dict[str, Any]:
    """Zero-free-parameter Poisson-Mertens model with exact Mordell-840 (v_2, v_3)
    and exact Type I congruence 4 * M_e ≡ 1 (mod e) conditioning (50/50 Type I + II)."""
    rng = random.Random(seed)
    efac = _flint_factor(e)
    q3s = sorted(q for q in efac if q % 4 == 3)
    q1s = sorted(r for r in efac if r % 4 == 1)
    supp_e = sorted(efac.keys())

    # Exact (v_2, v_3) distributions for Type I and Type II
    v2_dists = {"I": _exact_v_dist(e, "I", 2, 12), "II": _exact_v_dist(e, "II", 2, 12)}
    v3_dists = {"I": _exact_v_dist(e, "I", 3, 8), "II": _exact_v_dist(e, "II", 3, 8)}

    def sample_dist(dist: list[tuple[int, float]]) -> int:
        u = rng.random()
        acc = 0.0
        for val, pr in dist:
            acc += pr
            if u <= acc:
                return val
        return dist[-1][0]

    # Exact 4*M_e ≡ 1 (mod e) target residue for Type I
    target_t1 = pow(4, -1, e)

    # Excluded primes from Poisson mean: {2, 3} union supp(e)
    excluded = {2, 3} | set(supp_e)
    mu_rem = math.log(ln_M) + MERTENS_B1 - sum(1.0 / p for p in excluded)
    mu_rem = max(0.05, mu_rem)

    u_idx = {u: i for i, u in enumerate(units)}
    n_u = len(units)
    mul_tab = [[u_idx[(u * v) % e] for v in units] for u in units]
    inv_tab = [u_idx[pow(u, -1, e)] for u in units]
    full_mask = (1 << n_u) - 1

    # Note: Type II has 4*M_e ≡ p (mod e) with gcd(p, e) = 1 (all units equally likely except p=1 mod 3 etc.)
    def make_sol_check(mod_m: int) -> list[int]:
        arr = []
        for u in units:
            m = 0
            for j, v in enumerate(units):
                if (u + v) % mod_m == 0:
                    m |= (1 << j)
            arr.append(m)
        return arr

    sol_masks_q3 = {q: make_sol_check(q) for q in q3s}
    sol_masks_q1 = {r: make_sol_check(r) for r in q1s}
    sol_masks_e = make_sol_check(e)
    qr_q3 = {
        q: set(u for u in units if int(gmpy2.legendre(u, q)) == 1)
        for q in q3s
    }

    def has_pair(sig: int, sarr: list[int]) -> bool:
        m = sig
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            if sig & sarr[i]:
                return True
            m ^= lsb
        return False

    idx_2 = u_idx.get(2 % e) if (2 not in efac) else None
    idx_3 = u_idx.get(3 % e) if (3 not in efac) else None
    pow_idx_2 = [0]
    if idx_2 is not None:
        cur = 0
        for _ in range(14):
            cur = mul_tab[cur][idx_2]
            pow_idx_2.append(cur)
    pow_idx_3 = [0]
    if idx_3 is not None:
        cur = 0
        for _ in range(10):
            cur = mul_tab[cur][idx_3]
            pow_idx_3.append(cur)

    def mul_step(sig: int, idx_p: int, ex: int) -> int:
        if ex <= 0 or idx_p == 0 or sig == full_mask:
            return sig
        row = mul_tab[idx_p]
        nxt = sig
        cur_p = idx_p
        for _ in range(ex):
            m = sig
            r_cur = mul_tab[cur_p]
            while m:
                lsb = m & -m
                i = lsb.bit_length() - 1
                nxt |= (1 << r_cur[i])
                m ^= lsb
            if nxt == full_mask:
                return full_mask
            cur_p = row[cur_p]
        return nxt

    exp_neg_mu = math.exp(-mu_rem)

    def sample_poisson() -> int:
        if mu_rem < 30.0:
            L = exp_neg_mu
            k = 0
            p_prod = 1.0
            while p_prod > L:
                k += 1
                p_prod *= rng.random()
            return k - 1
        return max(0, int(round(rng.gauss(mu_rem, math.sqrt(mu_rem)))))

    target_t1_idx = u_idx[target_t1]
    # Exact Mordell-840 allowed Type II residues: 4*M_e^II ≡ p (mod e), where
    # p mod 3 = 1, p mod 5 ∈ {1, 4}, p mod 7 ∈ {1, 2, 4} (zero fitted parameters!).
    inv4_e = pow(4, -1, e)
    t2_targets: list[int] = []
    for u in units:
        p_res = (4 * u) % e
        if (e % 3 == 0) and (p_res % 3 != 1):
            continue
        if (e % 5 == 0) and (p_res % 5 not in (1, 4)):
            continue
        if (e % 7 == 0) and (p_res % 7 not in (1, 2, 4)):
            continue
        t2_targets.append(u_idx[u])
    if not t2_targets:
        t2_targets = [u_idx[(inv4_e * u) % e] for u in units]

    cnt: Counter[str] = Counter()
    twist_crt = 0
    for trial in range(n_mc):
        wtype = "I" if (trial & 1) == 0 else "II"
        v2 = sample_dist(v2_dists[wtype])
        v3 = sample_dist(v3_dists[wtype])
        om = sample_poisson()
        if om == 0:
            om = 1

        sig = 1
        factors_u: list[int] = []
        prod_idx = 0
        if v2 > 0 and idx_2 is not None:
            sig = mul_step(sig, idx_2, v2)
            factors_u.append(2 % e)
            prod_idx = mul_tab[prod_idx][pow_idx_2[v2]]
        if v3 > 0 and idx_3 is not None:
            sig = mul_step(sig, idx_3, v3)
            factors_u.append(3 % e)
            prod_idx = mul_tab[prod_idx][pow_idx_3[v3]]

        t_idx = target_t1_idx if wtype == "I" else t2_targets[rng.randrange(len(t2_targets))]
        # Exact conditional measure given 4*M_e ≡ 1 (Type I) or 4*M_e ≡ p mod e (Type II, Mordell-840)
        for _ in range(om - 1):
            ri = rng.randrange(n_u)
            sig = mul_step(sig, ri, 1)
            factors_u.append(units[ri])
            prod_idx = mul_tab[prod_idx][ri]
        last_idx = mul_tab[t_idx][inv_tab[prod_idx]]
        sig = mul_step(sig, last_idx, 1)
        factors_u.append(units[last_idx])

        if has_pair(sig, sol_masks_e):
            cnt["solved"] += 1
            continue

        q3_pure = q3_add = False
        for q in q3s:
            pure_qr = all(u in qr_q3[q] for u in factors_u)
            ok_q = False if pure_qr else has_pair(sig, sol_masks_q3[q])
            if not ok_q:
                if pure_qr:
                    q3_pure = True
                else:
                    q3_add = True
        if q3_pure:
            cnt["inherited_3mod4_pure_QR"] += 1
        elif q3_add:
            cnt["inherited_3mod4_additive"] += 1
        elif len(efac) == 1:
            cnt["prime_power_lift_obstruction"] += 1
        elif any(not has_pair(sig, sol_masks_q1[r]) for r in q1s):
            cnt["killed_by_1mod4_factor"] += 1
        else:
            cnt["crt_cross_blocking"] += 1
            if len(q3s) == 1 and len(q1s) == 1:
                q, r = q3s[0], q1s[0]
                if all(int(gmpy2.legendre(u, q)) == int(gmpy2.legendre(u, r)) for u in factors_u):
                    twist_crt += 1

    n_fail = n_mc - cnt["solved"]
    p_fail = n_fail / n_mc
    cond = {
        k: (cnt[k] / n_fail if n_fail else 0.0)
        for k in (
            "inherited_3mod4_pure_QR",
            "inherited_3mod4_additive",
            "prime_power_lift_obstruction",
            "killed_by_1mod4_factor",
            "crt_cross_blocking",
        )
    }
    return {
        "e": e,
        "ln_M": round(ln_M, 3),
        "v2_forced": 1 if (e + 1) % 8 == 0 else 0,
        "v3_forced": 1 if (e + 1) % 3 == 0 else 0,
        "mu_rem": round(mu_rem, 4),
        "n_mc": n_mc,
        "n_fail": n_fail,
        "P_fail": round(p_fail, 6),
        "P_CRT_uncond": round(cnt["crt_cross_blocking"] / n_mc, 6),
        "cond_shares": {k: round(v, 4) for k, v in cond.items()},
        "twisted_share_of_CRT": round(twist_crt / cnt["crt_cross_blocking"], 4) if cnt["crt_cross_blocking"] else 0.0,
    }


def _sample_primes_1mod24(start: int, count: int) -> list[int]:
    out = []
    p = int(gmpy2.next_prime(start))
    while len(out) < count:
        if p % 24 == 1:
            out.append(p)
        p = int(gmpy2.next_prime(p))
    return out


def part_c_zero_param_crt_model(lab: Path, units_map: dict[int, list[int]], part_b: dict[str, Any]) -> dict[str, Any]:
    print("\n=== PART C: ZERO-PARAMETER ANALYTIC COMPOSITE-e CRT CROSS-BLOCKING MODEL ===")
    # 1. Empirical validation on 5,000 unbiased Mordell-840 primes at 10^14 and 10^18
    emp_scales: dict[str, dict[str, Any]] = {}
    mc_scales: dict[str, dict[str, Any]] = {}
    for label, start, n_p in [("1e14", 10**14, 5000), ("1e18", 10**18, 5000)]:
        ps = _sample_primes_1mod24(start, n_p)
        ln_X = math.log(start)
        print(f"\n  [Scale {label}: {n_p:,} unbiased Mordell-840 primes vs 50,000 zero-param MC draws]")
        print(f"  {'e':>2s} {'v2,v3':>5s} | {'emp P_f':>7s} {'mc P_f':>7s} | {'emp CRT|f':>9s} {'mc CRT|f':>8s} | {'emp tw':>6s} {'mc tw':>6s}")
        print("  " + "-" * 72)
        emp_scales[label] = {}
        mc_scales[label] = {}
        for idx_e, e in enumerate(COMPOSITE_ES):
            cnt: Counter[str] = Counter()
            tw = 0
            for p in ps:
                for wt in ("I", "II"):
                    info = _classify_composite_case(p, e, wt, units_map)
                    if info["solved"]:
                        cnt["solved"] += 1
                    else:
                        cnt[info["mech"]] += 1
                        if info["mech"] == "crt_cross_blocking" and info["is_twisted_jacobi_kernel"]:
                            tw += 1
            tot = 2 * n_p
            nf = tot - cnt["solved"]
            ep_f = nf / tot
            ecrt = cnt["crt_cross_blocking"] / nf if nf else 0.0
            etw = tw / cnt["crt_cross_blocking"] if cnt["crt_cross_blocking"] else 0.0

            # Zero-param prediction at mean ln M_e = 0.5*(ln(X*e/4) + ln(X/4))
            ln_M_avg = ln_X - math.log(4.0) + 0.5 * math.log(e)
            mc = _zero_param_mc_for_e(e, ln_M_avg, units_map[e], 50000, seed=2026 + idx_e * 97 + int(ln_X * 10))
            emp_scales[label][str(e)] = {
                "tot": tot,
                "n_fail": nf,
                "P_fail": round(ep_f, 6),
                "cond_CRT": round(ecrt, 4),
                "twisted_share_of_CRT": round(etw, 4),
                "mechanisms": dict(cnt),
            }
            mc_scales[label][str(e)] = mc
            print(
                f"  {e:2d} ({mc['v2_forced']},{mc['v3_forced']}) | {ep_f:7.4f} {mc['P_fail']:7.4f} | "
                f"{100*ecrt:8.1f}% {100*mc['cond_shares']['crt_cross_blocking']:7.1f}% | "
                f"{100*etw:5.1f}% {100*mc['twisted_share_of_CRT']:5.1f}%"
            )

    # 2. Zero-parameter prediction for each Titan cohort weighted by its exact dodged-e spectrum
    print("\n  [Zero-parameter Titan-cohort weighted prediction vs Observed 5-Scale Invariance]")
    print(f"  {'Cohort':18s} | {'Obs CRT%':>8s} {'Pred CRT%':>9s} {'ratio':>6s} | {'Obs tw%':>7s} {'Pred tw%':>8s}")
    print("  " + "-" * 72)
    cohort_preds = []
    # Choose characteristic ln X per cohort
    cohort_lnX = {
        "10^10-10^14 (22)": math.log(10**13),
        "10^15 Top 3": math.log(10**15),
        "10^18 #1": math.log(2.35e17),
        "10^19 Top 5": math.log(7e18),
        "10^20 Top 9": math.log(5e19),
    }
    for row in part_b["cohorts"]:
        cname = row["cohort"]
        e_counts = part_b["_e_lists"][cname]
        ln_X = cohort_lnX[cname]
        pred_crt_num = 0.0
        pred_tw_num = 0.0
        pred_tot = 0.0
        for e, weight in sorted(e_counts.items()):
            ln_M = ln_X - math.log(4.0) + 0.5 * math.log(e)
            mc = _zero_param_mc_for_e(e, ln_M, units_map[e], 40000, seed=9000 + e + int(ln_X))
            c_sh = mc["cond_shares"]["crt_cross_blocking"]
            pred_crt_num += weight * c_sh
            pred_tw_num += weight * c_sh * mc["twisted_share_of_CRT"]
            pred_tot += weight
        p_crt = 100.0 * pred_crt_num / pred_tot
        p_tw = 100.0 * pred_tw_num / pred_crt_num if pred_crt_num > 0 else 0.0
        o_crt = row["crt_pct"]
        o_tw = row["twisted_share_of_crt_pct"]
        rat = o_crt / p_crt if p_crt > 0 else 0.0
        print(f"  {cname:18s} | {o_crt:7.1f}% {p_crt:8.1f}% {rat:6.3f} | {o_tw:6.1f}% {p_tw:7.1f}%")
        cohort_preds.append({
            "cohort": cname,
            "obs_crt_pct": o_crt,
            "pred_zero_param_crt_pct": round(p_crt, 2),
            "obs_over_pred_ratio": round(rat, 4),
            "obs_twisted_pct_of_crt": o_tw,
            "pred_twisted_pct_of_crt": round(p_tw, 2),
        })

    # 3. Asymptotic extrapolation ln ln M in {3.5, 5.0, 8.0, 12.0} (e in {15,27,35,39,51,55,63})
    print("\n  [Asymptotic Zero-Parameter CRT Share (equal weight over e ∈ {15,27,35,39,51,55,63})]")
    asym_rows = []
    for ln_ln_M in (3.5, 5.0, 8.0, 12.0):
        ln_M = math.exp(ln_ln_M)
        per_e = {}
        crt_vals = []
        tw_vals = []
        for e in COMPOSITE_ES:
            mc = _zero_param_mc_for_e(e, ln_M, units_map[e], 25000, seed=40000 + e + int(ln_ln_M * 100))
            per_e[str(e)] = {
                "P_fail": mc["P_fail"],
                "cond_CRT": mc["cond_shares"]["crt_cross_blocking"],
                "cond_inh_QR": mc["cond_shares"]["inherited_3mod4_pure_QR"],
                "twisted_of_CRT": mc["twisted_share_of_CRT"],
            }
            crt_vals.append(mc["cond_shares"]["crt_cross_blocking"])
            tw_vals.append(mc["twisted_share_of_CRT"])
        avg_crt = 100.0 * sum(crt_vals) / len(crt_vals)
        print(f"    ln ln M = {ln_ln_M:4.1f}: avg CRT|fail = {avg_crt:5.1f}% | e=15:{100*per_e['15']['cond_CRT']:.1f}% e=35:{100*per_e['35']['cond_CRT']:.1f}% e=39:{100*per_e['39']['cond_CRT']:.1f}% e=51:{100*per_e['51']['cond_CRT']:.1f}% e=55:{100*per_e['55']['cond_CRT']:.1f}% e=63:{100*per_e['63']['cond_CRT']:.1f}%")
        asym_rows.append({"ln_ln_M": ln_ln_M, "avg_cond_CRT_pct": round(avg_crt, 2), "per_e": per_e})

    return {
        "mertens_B1": MERTENS_B1,
        "empirical_unbiased": emp_scales,
        "zero_param_mc": mc_scales,
        "titan_cohort_validation": cohort_preds,
        "asymptotic_extrapolation": asym_rows,
    }


def main() -> None:
    t0 = time.perf_counter()
    lab = data_dir(Path(__file__).resolve().parent)
    units_map = {e: _group_units(e) for e in COMPOSITE_ES}

    pa = part_a_kneser_unification(lab)
    pb = part_b_titan_kneser_census(lab, units_map)
    pc = part_c_zero_param_crt_model(lab, units_map, pb)
    pb.pop("_e_lists", None)

    elapsed = round(time.perf_counter() - t0, 2)
    out = {
        "stage": "26B",
        "elapsed_s": elapsed,
        "part_a_kneser_5m5_unification": pa,
        "part_b_titan_kneser_census": pb,
        "part_c_zero_param_crt_model": pc,
    }
    out_path = lab / "stage26_kneser_crt_titans_model.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved -> {out_path} ({elapsed:.2f} s)")


if __name__ == "__main__":
    main()
