"""Stage 19 (Track 2): Unified Two-Track Additive-Avoidance Analytic & Empirical Model.

Analyzes the second prime-e Type I obstruction barrier (non-QR additive avoidance)
for M_q = (p*q + 1) / 4, p ≡ 1 (mod 24), q ≡ 3 (mod 4), across 80,000 real primes
(40,000 at 10^8 and 40,000 at 10^11) and 10 moduli q ∈ {7,11,19,23,31,43,47,59,67,71}
(800,000 (p, q) pairs total).

Tests:
  1. Exact semiprime law (split by l_1 < q deterministic lock-in vs l_1 > q uniform 1 - 4/(q - 1),
     plus 2-3 QR conspiracy exclusion of 7 moduli and q=7 zero additive-avoidance theorem).
  2. Double-exponential cutoff across squarefree (2u, s) classes vs exp(-2*N_pairs/(q-1)),
     plus trivial-QR (r ≡ 1 mod q) collapse adjustment N_pairs_active explaining high-lambda tail.
  3. Unified two-track failure rate (P_QR + P_add), pure-QR share, and
     scale separation 10^8 -> 10^11 ((ln X)^(-1/2) vs faster additive-avoidance decay).
"""

from __future__ import annotations

import json
import math
import time
from collections import Counter
from pathlib import Path
from typing import Any

import flint
import gmpy2

QS = [7, 11, 19, 23, 31, 43, 47, 59, 67, 71]
TARGET_CLASSES = [(2, 0), (2, 1), (2, 2), (2, 3), (4, 0), (4, 1)]


def _flint_factor(n: int) -> dict[int, int]:
    return {int(p): int(e) for p, e in flint.fmpz(n).factor()}


def sample_primes_1mod24(start: int, count: int) -> list[int]:
    primes: list[int] = []
    p = int(gmpy2.next_prime(start))
    while len(primes) < count:
        if p % 24 == 1:
            primes.append(p)
        p = int(gmpy2.next_prime(p))
    return primes


def build_tables() -> tuple[dict[int, list[int]], dict[int, list[int]]]:
    inv_mod: dict[int, list[int]] = {}
    leg_tab: dict[int, list[int]] = {}
    for q in QS:
        invs = [0] * q
        legs = [0] * q
        for r in range(1, q):
            invs[r] = pow(r, -1, q)
            legs[r] = int(gmpy2.legendre(r, q))
        inv_mod[q] = invs
        leg_tab[q] = legs
    return inv_mod, leg_tab


def has_typeI_sol(fac: dict[int, int], q: int, invs: list[int]) -> bool:
    """Exact coprime-ratio DP over (Z/qZ)*:
    exists a, b > 0 with a*b | M_q and q | (a + b) iff -1 (= q-1) is reachable
    as prod_i ell_i^{k_i} (mod q) with |k_i| <= e_i.
    """
    target = q - 1
    reachable = {1}
    for ell, ex in fac.items():
        lm = ell % q
        li = invs[lm]
        mults: list[int] = []
        p_fwd = 1
        p_bwd = 1
        seen_m = {1}
        for _ in range(ex):
            p_fwd = (p_fwd * lm) % q
            p_bwd = (p_bwd * li) % q
            if p_fwd not in seen_m:
                seen_m.add(p_fwd)
                mults.append(p_fwd)
            if p_bwd not in seen_m:
                seen_m.add(p_bwd)
                mults.append(p_bwd)
        if not mults:
            continue
        new_states: set[int] = set()
        for r in reachable:
            for m in mults:
                val = (r * m) % q
                if val == target:
                    return True
                new_states.add(val)
        reachable.update(new_states)
        if len(reachable) == q - 1:
            return True
    return target in reachable


def n_pairs_squarefree(two_u: int, s: int) -> int:
    return ((3**two_u - 1) // 4) * (3**s)


def main() -> None:
    t0 = time.perf_counter()
    from es_paths import data_dir
    lab = data_dir(Path(__file__).resolve().parent)
    st17 = json.loads((lab / "stage17_qr_analytic_bounds.json").read_text(encoding="utf-8"))
    c_m24: dict[int, float] = {int(k): float(v["C_m24"]) for k, v in st17["analytic_constants"].items()}

    inv_mod, leg_tab = build_tables()
    scales = [("1e8", 10**8, 40000), ("1e11", 10**11, 40000)]

    q_div_violations = 0
    odd_qnr_violations = 0
    pure_qr_solved_violations = 0
    total_pairs = 0

    # Per (scale, q) accumulators
    scale_data: dict[str, dict[int, dict[str, Any]]] = {sc[0]: {} for sc in scales}

    # Class accumulators: (q, two_u, s) pooled across 80k and per scale
    cls_tot_pool: Counter[tuple[int, int, int]] = Counter()
    cls_fail_pool: Counter[tuple[int, int, int]] = Counter()
    cls_tot_sc: Counter[tuple[str, int, int, int]] = Counter()
    cls_fail_sc: Counter[tuple[str, int, int, int]] = Counter()
    cls_fail_has_r1: Counter[tuple[int, int, int]] = Counter()
    cls_tot_has_r1: Counter[tuple[int, int, int]] = Counter()
    cls_exp_active_sum: dict[tuple[int, int, int], float] = Counter()

    # Test 1 split: l_1 < q (small-QNR lock-in) vs l_1 > q (asymptotic uniform)
    semi_small_tot: Counter[int] = Counter()
    semi_small_fail: Counter[int] = Counter()
    semi_small_hit_tot: Counter[int] = Counter()
    semi_small_hit_fail: Counter[int] = Counter()
    semi_big_tot: Counter[int] = Counter()
    semi_big_fail: Counter[int] = Counter()
    semi_big_sc_tot: Counter[tuple[str, int]] = Counter()
    semi_big_sc_fail: Counter[tuple[str, int]] = Counter()
    neg4inv = {q: pow(-4, -1, q) for q in QS}
    small_qnr_map = {
        q: [ell for ell in range(5, q) if gmpy2.is_prime(ell) and int(gmpy2.legendre(ell, q)) == -1]
        for q in QS
    }

    for label, start, n_p in scales:
        ts = time.perf_counter()
        ps = sample_primes_1mod24(start, n_p)

        tot = Counter()
        qr_fail = Counter()
        add_fail = Counter()
        ln_m_sum = Counter()
        add_pred_active_sum = Counter()
        add_pred_naive_sum = Counter()

        for p in ps:
            for q in QS:
                invs = inv_mod[q]
                legs = leg_tab[q]
                Mq = (p * q + 1) // 4
                fac = _flint_factor(Mq)
                total_pairs += 1

                if q in fac:
                    q_div_violations += 1
                    continue

                is_sqfree = True
                omega_qnr = 0
                omega_qr = 0
                prod_qnr = 1
                prod_qr = 1
                prod_qr_active = 1
                has_r1 = False

                for ell, ex in fac.items():
                    if ex > 1:
                        is_sqfree = False
                    rmod = ell % q
                    lg = legs[rmod]
                    if lg == -1:
                        omega_qnr += ex
                        prod_qnr *= (2 * ex + 1)
                    else:
                        omega_qr += ex
                        prod_qr *= (2 * ex + 1)
                        if rmod == 1:
                            has_r1 = True
                        else:
                            prod_qr_active *= (2 * ex + 1)

                if omega_qnr & 1:
                    odd_qnr_violations += 1

                is_pure_qr = (omega_qnr == 0)
                solved = has_typeI_sol(fac, q, invs) if not is_pure_qr else False
                if is_pure_qr and has_typeI_sol(fac, q, invs):
                    pure_qr_solved_violations += 1

                tot[q] += 1
                ln_m_sum[q] += math.log(Mq)

                if is_pure_qr:
                    qr_fail[q] += 1
                else:
                    n_pairs_naive = ((prod_qnr - 1) // 4) * prod_qr
                    n_pairs_active = ((prod_qnr - 1) // 4) * prod_qr_active
                    p_naive = math.exp(-2.0 * n_pairs_naive / (q - 1.0))
                    p_act = math.exp(-2.0 * n_pairs_active / (q - 1.0))
                    add_pred_naive_sum[q] += p_naive

                    if q == 7:
                        add_pred_active_sum[q] += 0.0
                    elif is_sqfree and omega_qnr == 2 and omega_qr == 0:
                        l1 = min(fac.keys())
                        if l1 < q:
                            if l1 % q == neg4inv[q]:
                                semi_small_hit_tot[q] += 1
                                if not solved:
                                    semi_small_hit_fail[q] += 1
                                add_pred_active_sum[q] += 0.0
                            else:
                                semi_small_tot[q] += 1
                                if not solved:
                                    semi_small_fail[q] += 1
                                add_pred_active_sum[q] += 1.0
                        else:
                            semi_big_tot[q] += 1
                            semi_big_sc_tot[(label, q)] += 1
                            if not solved:
                                semi_big_fail[q] += 1
                                semi_big_sc_fail[(label, q)] += 1
                            add_pred_active_sum[q] += 1.0 - 4.0 / (q - 1.0)
                    else:
                        add_pred_active_sum[q] += p_act

                    if not solved:
                        add_fail[q] += 1

                    if is_sqfree:
                        key_p = (q, omega_qnr, omega_qr)
                        key_s = (label, q, omega_qnr, omega_qr)
                        cls_tot_pool[key_p] += 1
                        cls_tot_sc[key_s] += 1
                        cls_exp_active_sum[key_p] += p_act
                        if has_r1:
                            cls_tot_has_r1[key_p] += 1
                        if not solved:
                            cls_fail_pool[key_p] += 1
                            cls_fail_sc[key_s] += 1
                            if has_r1:
                                cls_fail_has_r1[key_p] += 1

        for q in QS:
            n_t = tot[q]
            mean_lnM = ln_m_sum[q] / n_t
            p_qr_obs = qr_fail[q] / n_t
            p_add_obs = add_fail[q] / n_t
            p_tot_obs = p_qr_obs + p_add_obs
            p_qr_pred = c_m24[q] / math.sqrt(mean_lnM)
            p_add_pred_active = add_pred_active_sum[q] / n_t
            p_add_pred_naive = add_pred_naive_sum[q] / n_t
            p_tot_pred = p_qr_pred + p_add_pred_active
            qr_share_obs = p_qr_obs / p_tot_obs if p_tot_obs > 0 else 0.0
            qr_share_pred = p_qr_pred / p_tot_pred if p_tot_pred > 0 else 0.0
            scale_data[label][q] = {
                "q": q,
                "n_tot": n_t,
                "mean_lnM": round(mean_lnM, 6),
                "qr_fail": qr_fail[q],
                "add_fail": add_fail[q],
                "tot_fail": qr_fail[q] + add_fail[q],
                "P_QR_obs": round(p_qr_obs, 6),
                "P_QR_pred": round(p_qr_pred, 6),
                "QR_ratio": round(p_qr_obs / p_qr_pred, 4),
                "P_add_obs": round(p_add_obs, 6),
                "P_add_pred_active": round(p_add_pred_active, 6),
                "P_add_pred_naive": round(p_add_pred_naive, 6),
                "add_ratio_active": round(p_add_obs / p_add_pred_active, 4) if p_add_pred_active > 0 else None,
                "P_tot_obs": round(p_tot_obs, 6),
                "P_tot_pred": round(p_tot_pred, 6),
                "tot_ratio": round(p_tot_obs / p_tot_pred, 4),
                "QR_share_obs": round(qr_share_obs, 4),
                "QR_share_pred": round(qr_share_pred, 4),
            }
        print(f"[scale {label}] processed {n_p:,} primes x {len(QS)} q in {time.perf_counter() - ts:.2f}s")

    print("\n" + "=" * 92)
    print(f"INVARIANTS CHECKED ON {total_pairs:,} (p, q) PAIRS:")
    print(f"  q_div_violations          = {q_div_violations}")
    print(f"  odd_qnr_violations        = {odd_qnr_violations}")
    print(f"  pure_qr_solved_violations = {pure_qr_solved_violations}")
    print("=" * 92)

    assert q_div_violations == 0
    assert odd_qnr_violations == 0
    assert pure_qr_solved_violations == 0

    # TEST 1: Exact Semiprime Law (sf, 2u=2, s=0) split by l_1 < q vs l_1 > q
    print("\nTEST 1: EXACT SEMIPRIME LAW P(add_avoid | sf, 2u=2, s=0) SPLIT BY l_1 < q VS l_1 > q (pooled 80k)")
    print("  (7 moduli with q ≢ 19 mod 24 are excluded by the 2-3 QR Conspiracy: s >= 1 identically)")
    print(f"  {'q':>2s} | {'l1<q lock-in':>14s} | {'l1>q fail/tot':>13s} | {'P_big':>7s} | {'1-4/(q-1)':>9s} | {'ratio':>6s} | {'z_big':>7s} | {'small_QNR':s}")
    print("  " + "-" * 96)
    test1_rows: list[dict[str, Any]] = []
    for q in QS:
        tot_p = cls_tot_pool[(q, 2, 0)]
        fail_p = cls_fail_pool[(q, 2, 0)]
        p_exact = 1.0 - 4.0 / (q - 1.0)
        if tot_p == 0:
            test1_rows.append({
                "q": q,
                "mod24": q % 24,
                "excluded_by_conspiracy": True,
                "tot_pool": 0,
                "fail_pool": 0,
            })
            continue
        sf_t, sf_f = semi_small_tot[q], semi_small_fail[q]
        sh_t, sh_f = semi_small_hit_tot[q], semi_small_hit_fail[q]
        bg_t, bg_f = semi_big_tot[q], semi_big_fail[q]
        p_big = bg_f / bg_t if bg_t > 0 else float("nan")
        se_big = math.sqrt(p_exact * (1.0 - p_exact) / bg_t) if bg_t > 0 else float("nan")
        z_big = (p_big - p_exact) / se_big if (bg_t > 0 and se_big > 0) else 0.0
        t8, f8 = semi_big_sc_tot[("1e8", q)], semi_big_sc_fail[("1e8", q)]
        t11, f11 = semi_big_sc_tot[("1e11", q)], semi_big_sc_fail[("1e11", q)]
        row = {
            "q": q,
            "mod24": q % 24,
            "excluded_by_conspiracy": False,
            "neg4_inv": neg4inv[q],
            "small_qnr": small_qnr_map[q],
            "tot_pool": tot_p,
            "fail_pool": fail_p,
            "P_pool": round(fail_p / tot_p, 6),
            "l1_lt_q_fail": sf_f,
            "l1_lt_q_tot": sf_t,
            "l1_lt_q_rate": round(sf_f / sf_t, 6) if sf_t else None,
            "l1_lt_q_hit_neg4inv": {"fail": sh_f, "tot": sh_t},
            "l1_gt_q_fail": bg_f,
            "l1_gt_q_tot": bg_t,
            "P_big": round(p_big, 6),
            "P_exact": round(p_exact, 6),
            "ratio_big": round(p_big / p_exact, 4),
            "z_big": round(z_big, 2),
            "l1_gt_q_1e8": {"fail": f8, "tot": t8, "P_obs": round(f8 / t8, 6) if t8 else None},
            "l1_gt_q_1e11": {"fail": f11, "tot": t11, "P_obs": round(f11 / t11, 6) if t11 else None},
        }
        test1_rows.append(row)
        print(
            f"  {q:2d} | {sf_f:5d}/{sf_t:<6d}   | {bg_f:5d}/{bg_t:<7d} | {p_big:7.4f} | {p_exact:9.4f} | "
            f"{p_big / p_exact:6.4f} | {z_big:+7.2f} | {small_qnr_map[q]}"
        )
    print(f"  q=7 exact zero additive-avoidance theorem: add_fail = {scale_data['1e8'][7]['add_fail'] + scale_data['1e11'][7]['add_fail']} / 80,000")

    # TEST 2: Double-exponential cutoff across (2u, s) classes + trivial-QR collapse (r ≡ 1 mod q)
    print("\nTEST 2: DOUBLE-EXPONENTIAL CUTOFF & TRIVIAL-QR (r ≡ 1 mod q) COLLAPSE (pooled 80k)")
    print(f"  {'q':>2s} | {'(2u,s)':>6s} | {'N_p':>3s} | {'lam':>6s} | {'fail/tot':>11s} | {'P_obs':>7s} | {'exp(-lam)':>9s} | {'exp_act':>7s} | {'obs/act':>7s} | {'r1|fail':>7s} | {'r1|all':>6s}")
    print("  " + "-" * 102)
    test2_rows: list[dict[str, Any]] = []
    for q in QS:
        for two_u, s in TARGET_CLASSES:
            key_p = (q, two_u, s)
            tot_c = cls_tot_pool[key_p]
            fail_c = cls_fail_pool[key_p]
            if tot_c < 20:
                continue
            np_val = n_pairs_squarefree(two_u, s)
            lam = 2.0 * np_val / (q - 1.0)
            p_obs = fail_c / tot_c
            p_exp = math.exp(-lam)
            p_exp_act = cls_exp_active_sum[key_p] / tot_c
            p_bin = (1.0 - 2.0 / (q - 1.0)) ** np_val
            ratio_e = p_obs / p_exp if p_exp > 1e-15 else None
            ratio_act = p_obs / p_exp_act if p_exp_act > 1e-15 else None
            frac_r1_fail = cls_fail_has_r1[key_p] / fail_c if fail_c > 0 else None
            frac_r1_all = cls_tot_has_r1[key_p] / tot_c
            row = {
                "q": q,
                "class": [two_u, s],
                "N_pairs": np_val,
                "lambda": round(lam, 4),
                "fail": fail_c,
                "tot": tot_c,
                "P_obs": round(p_obs, 6),
                "P_exp": round(p_exp, 6),
                "P_exp_active": round(p_exp_act, 6),
                "P_binom": round(p_bin, 6),
                "obs_over_exp": round(ratio_e, 4) if ratio_e is not None else None,
                "obs_over_exp_active": round(ratio_act, 4) if ratio_act is not None else None,
                "frac_fail_has_r1modq": round(frac_r1_fail, 4) if frac_r1_fail is not None else None,
                "frac_all_has_r1modq": round(frac_r1_all, 4),
            }
            test2_rows.append(row)
            ra_str = f"{ratio_act:7.3f}" if ratio_act is not None else "    n/a"
            rf_str = f"{100*frac_r1_fail:6.1f}%" if frac_r1_fail is not None else "    n/a"
            print(
                f"  {q:2d} | ({two_u},{s})  | {np_val:3d} | {lam:6.3f} | "
                f"{fail_c:4d}/{tot_c:<6d} | {p_obs:7.4f} | {p_exp:9.4f} | {p_exp_act:7.4f} | {ra_str} | {rf_str} | {100*frac_r1_all:5.1f}%"
            )

    # TEST 3: Unified two-track failure rate, pure-QR share & 10^8 -> 10^11 scale separation
    print("\nTEST 3A: UNIFIED TWO-TRACK FAILURE RATE & PURE-QR SHARE (X = 10^11, 40k primes)")
    print(f"  {'q':>2s} | {'P_QR obs/pred':>15s} | {'P_add obs/act':>15s} | {'P_add naive':>11s} | {'P_tot obs/pred':>15s} | {'tot_rat':>7s} | {'QR_sh obs/pred':>14s}")
    print("  " + "-" * 98)
    for q in QS:
        r = scale_data["1e11"][q]
        print(
            f"  {q:2d} | {r['P_QR_obs']:.4f} / {r['P_QR_pred']:.4f} | "
            f"{r['P_add_obs']:.4f} / {r['P_add_pred_active']:.4f} | {r['P_add_pred_naive']:11.4f} | "
            f"{r['P_tot_obs']:.4f} / {r['P_tot_pred']:.4f} | {r['tot_ratio']:7.4f} | "
            f"{100*r['QR_share_obs']:5.1f}% / {100*r['QR_share_pred']:5.1f}%"
        )

    print("\nTEST 3B: SCALE SEPARATION 10^8 -> 10^11 (decay ratio = P(10^11) / P(10^8))")
    print(f"  {'q':>2s} | {'QR_1e8':>7s} {'QR_1e11':>7s} {'dec_QR':>6s} | {'add_1e8':>7s} {'add_1e11':>8s} {'dec_add':>7s} | {'sh_1e8':>6s} {'sh_1e11':>7s} {'d_share':>7s}")
    print("  " + "-" * 88)
    separation_rows: list[dict[str, Any]] = []
    for q in QS:
        r8 = scale_data["1e8"][q]
        r11 = scale_data["1e11"][q]
        dec_qr = r11["P_QR_obs"] / r8["P_QR_obs"]
        dec_add = r11["P_add_obs"] / r8["P_add_obs"] if r8["P_add_obs"] > 0 else None
        d_sh = r11["QR_share_obs"] - r8["QR_share_obs"]
        dec_add_str = f"{dec_add:7.4f}" if dec_add is not None else "exact 0"
        separation_rows.append({
            "q": q,
            "QR_1e8": r8["P_QR_obs"],
            "QR_1e11": r11["P_QR_obs"],
            "decay_QR": round(dec_qr, 4),
            "add_1e8": r8["P_add_obs"],
            "add_1e11": r11["P_add_obs"],
            "decay_add": round(dec_add, 4) if dec_add is not None else None,
            "QR_share_1e8": r8["QR_share_obs"],
            "QR_share_1e11": r11["QR_share_obs"],
            "delta_QR_share": round(d_sh, 4),
            "add_decays_faster": (dec_add < dec_qr) if dec_add is not None else "exact_zero",
        })
        print(
            f"  {q:2d} | {r8['P_QR_obs']:7.4f} {r11['P_QR_obs']:7.4f} {dec_qr:6.4f} | "
            f"{r8['P_add_obs']:7.4f} {r11['P_add_obs']:8.4f} {dec_add_str} | "
            f"{100*r8['QR_share_obs']:5.1f}% {100*r11['QR_share_obs']:6.1f}% {100*d_sh:+6.2f}%"
        )

    elapsed = time.perf_counter() - t0
    summary = {
        "stage": 19,
        "track": "unified_two_track_additive_avoidance",
        "elapsed_s": round(elapsed, 2),
        "total_pairs": total_pairs,
        "invariants": {
            "q_div_violations": q_div_violations,
            "odd_qnr_violations": odd_qnr_violations,
            "pure_qr_solved_violations": pure_qr_solved_violations,
        },
        "test1_exact_semiprime_2_0": test1_rows,
        "test2_double_exp_cutoff": test2_rows,
        "test3_scale_results": scale_data,
        "test3_scale_separation": separation_rows,
    }
    out_path = lab / "stage19_additive_avoidance.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path} in {elapsed:.2f}s")


if __name__ == "__main__":
    main()
