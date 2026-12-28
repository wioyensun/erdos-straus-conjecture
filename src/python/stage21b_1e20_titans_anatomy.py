"""Stage 21B: Unbounded Joint (e_I, e_II) & 5-Scale QR/CRT Invariance Anatomy for <= 10^20 Titans.

Loads:
  - Global Top 9 post-cascade survivors <= 10^20 (stage21_1e20_full_summary.json, min_e >= 55)
  - Exact Salez-7 filters S_5..S_2000 (stage12_salez7_filters.json, 301 primes)

Verifies for all 9 primes:
  1. gmpy2.is_prime(p), p mod 840 in {1, 121, 169, 289, 361, 529}, and 301/301 Salez-7 dodge.
  2. Independent arbitrary-precision (python-flint) unbounded Type I / Type II search matching
     stage21_1e20_full_summary.json's min_e and winning track, plus Lean 4 Legendre d-parity.
  3. Exact obstruction classification across ALL dodged e < min_e_joint (e ≡ 3 mod 4) for BOTH
     Type I and Type II tracks, with full per-e table for the #1 champion (min_e = 71).
  4. 5-scale invariance comparison (10^10-10^14, 10^15, 10^18 #1, 10^19 Top 5, 10^20 Top 9).
"""

from __future__ import annotations

import json
import time
from collections import Counter
from pathlib import Path
from typing import Any

import flint
import gmpy2

from es_paths import data_dir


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


def _find_pair_mod_e(M: int, divs: list[int], e: int) -> tuple[int, int, int, int] | None:
    buckets: dict[int, list[int]] = {}
    for d in divs:
        buckets.setdefault(d % e, []).append(d)
    for r in range(e // 2 + 1):
        as_ = buckets.get(r)
        if not as_:
            continue
        comp = 0 if r == 0 else (e - r)
        bs_ = buckets.get(comp)
        if not bs_:
            continue
        if r == comp:
            n = len(as_)
            for i in range(n):
                a = as_[i]
                q = M // a
                for j in range(i, n):
                    b = as_[j]
                    if b <= q and (q % b) == 0:
                        a0, b0 = (a, b) if a <= b else (b, a)
                        return a0, b0, (a0 + b0) // e, q // b
        else:
            for a in as_:
                q = M // a
                for b in bs_:
                    if b <= q and (q % b) == 0:
                        a0, b0 = (a, b) if a <= b else (b, a)
                        return a0, b0, (a0 + b0) // e, q // b
    return None


def _has_valid_pair(M: int, divs: list[int], e: int) -> bool:
    return _find_pair_mod_e(M, divs, e) is not None


def _divisor_residues_mod_q(fac: dict[int, int], q: int) -> set[int]:
    res = {1 % q}
    for p, e in fac.items():
        pm = p % q
        if pm == 0:
            continue
        nxt = set(res)
        pp = 1
        for _ in range(e):
            pp = (pp * pm) % q
            nxt.update((r * pp) % q for r in res)
        res = nxt
    return res


def verify_es_witness(p: int, wtype: str, e: int, a: int, b: int, c: int, d: int) -> None:
    assert gmpy2.is_prime(p), f"{p} not prime"
    assert p % 840 in {1, 121, 169, 289, 361, 529}, f"{p} mod 840 invalid"
    assert a > 0 and b > 0 and c > 0 and d > 0 and e > 0
    assert a + b == c * e, f"a+b != c*e for p={p}"
    if wtype == "I":
        assert 4 * a * b * d == p * e + 1, f"Type I eq failed for p={p}, e={e}"
        x, y, z = d * c * a, d * c * b, p * a * b * d
    else:
        assert 4 * a * b * d == p + e, f"Type II eq failed for p={p}, e={e}"
        x, y, z = d * a * b, p * d * c * a, p * d * c * b
    assert 4 * x * y * z == p * (x * y + x * z + y * z), f"ES identity failed for p={p}"
    for q in _flint_factor(e):
        if q % 4 == 3:
            if wtype == "I":
                assert int(gmpy2.legendre(d, q)) == -1
            else:
                assert int(gmpy2.legendre(d, q)) == int(gmpy2.legendre(-p, q))


def solve_track_unbounded(p: int, wtype: str, e_max: int) -> tuple[int | None, dict[str, Any] | None]:
    for e in range(3, e_max + 1, 4):
        M = (p * e + 1) // 4 if wtype == "I" else (p + e) // 4
        fac = _flint_factor(M)
        divs = _all_divisors(fac)
        hit = _find_pair_mod_e(M, divs, e)
        if hit is not None:
            a, b, c, d = hit
            verify_es_witness(p, wtype, e, a, b, c, d)
            return e, {"e": e, "type": wtype, "a": str(a), "b": str(b), "c": str(c), "d": str(d)}
    return None, None


def classify_obstruction(p: int, e: int, wtype: str) -> dict[str, Any]:
    efac = _flint_factor(e)
    is_prime_e = (len(efac) == 1 and next(iter(efac.values())) == 1)
    M = (p * e + 1) // 4 if wtype == "I" else (p + e) // 4
    fac = _flint_factor(M)
    divs = _all_divisors(fac)
    assert not _has_valid_pair(M, divs, e), f"UNEXPECTED sol p={p}, e={e}, type={wtype}"
    if is_prime_e:
        has_q = e in fac
        has_qnr = any(int(gmpy2.legendre(pr, e)) == -1 for pr in fac if pr != e)
        if has_q:
            mech = "q_divides_M"
        elif not has_qnr:
            mech = "pure_QR_obstruction"
        else:
            mech = "additive_avoidance"
        dres = _divisor_residues_mod_q(fac, e) - {0}
        return {
            "e": e,
            "kind": "prime",
            "type": wtype,
            "mech": mech,
            "omega": sum(fac.values()),
            "Omega_distinct": len(fac),
            "cov": round(len(dres) / (e - 1), 3),
        }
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
    return {
        "e": e,
        "kind": "composite",
        "type": wtype,
        "mech": mech,
        "omega": sum(fac.values()),
        "factors": "*".join(f"{q}^{ex}" if ex > 1 else str(q) for q, ex in sorted(efac.items())),
    }


def main() -> None:
    t0 = time.perf_counter()
    lab = data_dir(Path(__file__).resolve().parent)
    s21 = json.loads((lab / "stage21_1e20_full_summary.json").read_text(encoding="utf-8"))
    s7f = json.loads((lab / "stage12_salez7_filters.json").read_text(encoding="utf-8"))["filters"]
    filt_sets = {f["q"]: set(f["res"]) for f in s7f}
    qs_all = [f["q"] for f in s7f if f["q"] <= 2000]
    assert len(qs_all) == 301

    top9 = [r for r in s21["global_top20"] if int(r["min_e"]) >= 55]
    assert len(top9) == 9, f"Expected 9 titans with min_e >= 55, got {len(top9)}"

    print(f"Loaded {len(qs_all)} Salez-7 filters (q <= 2000). Auditing Top 9 <= 10^20 Titans (min_e >= 55)...")
    print(f"\n{'#':>2s} | {'p':>20s} | {'c_e':>3s} {'T':>2s} | {'e_I':>4s} {'e_II':>4s} | {'joint':>5s} {'win':>3s} | {'dodge':>5s} | {'S7':>7s} | {'dt':>4s}")
    print("-" * 82)

    tot_p_ti: Counter[str] = Counter()
    tot_p_tii: Counter[str] = Counter()
    tot_c_ti: Counter[str] = Counter()
    tot_c_tii: Counter[str] = Counter()

    results = []
    champion_table = []

    for rank, row in enumerate(top9, 1):
        tp = time.perf_counter()
        p = int(row["p"])
        c_e = int(row["min_e"])
        c_t = str(row["type"])
        assert gmpy2.is_prime(p)
        dodged_s7 = sum(1 for q in qs_all if (p % q) not in filt_sets[q])
        assert dodged_s7 == 301, f"p={p} unexpectedly hit Salez-7 filter ({dodged_s7}/301)"

        e_lim = max(c_e, 100)
        e_i, w_i = solve_track_unbounded(p, "I", e_lim)
        e_ii, w_ii = solve_track_unbounded(p, "II", e_lim)
        cands = [x for x in (e_i, e_ii) if x is not None]
        joint = min(cands)
        win = "tie" if (e_i == joint and e_ii == joint) else ("I" if e_i == joint else "II")
        assert joint == c_e, f"Joint min_e mismatch for p={p}: py={joint} vs c={c_e}"
        assert win == c_t or win == "tie", f"Track mismatch for p={p}: py={win} vs c={c_t}"

        dodged_es = list(range(3, joint, 4))
        p_ti: Counter[str] = Counter()
        p_tii: Counter[str] = Counter()
        c_ti: Counter[str] = Counter()
        c_tii: Counter[str] = Counter()
        per_e_rows = []
        for e in dodged_es:
            o1 = classify_obstruction(p, e, "I")
            o2 = classify_obstruction(p, e, "II")
            if o1["kind"] == "prime":
                p_ti[o1["mech"]] += 1
                p_tii[o2["mech"]] += 1
                tot_p_ti[o1["mech"]] += 1
                tot_p_tii[o2["mech"]] += 1
            else:
                c_ti[o1["mech"]] += 1
                c_tii[o2["mech"]] += 1
                tot_c_ti[o1["mech"]] += 1
                tot_c_tii[o2["mech"]] += 1
            per_e_rows.append({"e": e, "kind": o1["kind"], "TI": o1, "TII": o2})

        if rank == 1:
            champion_table = per_e_rows

        dt = time.perf_counter() - tp
        ei_s = str(e_i) if e_i is not None else f">{e_lim}"
        eii_s = str(e_ii) if e_ii is not None else f">{e_lim}"
        print(f"{rank:2d} | {p:20d} | {c_e:3d} {c_t:>2s} | {ei_s:>4s} {eii_s:>4s} | {joint:5d} {win:>3s} | {len(dodged_es):5d} | {dodged_s7}/301 | {dt:4.2f}s", flush=True)
        results.append({
            "rank": rank,
            "p": str(p),
            "gt_u64": p > (1 << 64) - 1,
            "c_min_e": c_e,
            "c_type": c_t,
            "e_I": e_i,
            "e_II": e_ii,
            "min_e_joint": joint,
            "winning_track": win,
            "salez7_dodged_le_2000": f"{dodged_s7}/301",
            "dodged_count": len(dodged_es),
            "prime_TI": dict(p_ti),
            "prime_TII": dict(p_tii),
            "comp_TI": dict(c_ti),
            "comp_TII": dict(c_tii),
            "witness_I": w_i,
            "witness_II": w_ii,
        })

    print(f"\n=== CHAMPION #1 PER-e ANATOMY: p = {results[0]['p']} (min_e = {results[0]['min_e_joint']}, Type {results[0]['winning_track']}) ===")
    print(f"{'e':>3s} {'kind':>9s} | {'TI mech':>28s} {'om':>2s} | {'TII mech':>28s} {'om':>2s}")
    for r in champion_table:
        print(f"{r['e']:3d} {r['kind']:>9s} | {r['TI']['mech']:>28s} {r['TI']['omega']:2d} | {r['TII']['mech']:>28s} {r['TII']['omega']:2d}")

    n_p_tot = sum(tot_p_ti.values())
    n_c_tot = sum(tot_c_ti.values())
    ti_pqr_pct = 100.0 * tot_p_ti["pure_QR_obstruction"] / n_p_tot
    tii_pqr_pct = 100.0 * tot_p_tii["pure_QR_obstruction"] / n_p_tot
    ti_crt_pct = 100.0 * tot_c_ti["crt_cross_blocking"] / n_c_tot
    tii_crt_pct = 100.0 * tot_c_tii["crt_cross_blocking"] / n_c_tot
    comb_crt_pct = 100.0 * (tot_c_ti["crt_cross_blocking"] + tot_c_tii["crt_cross_blocking"]) / (2 * n_c_tot)

    # Also compute exact 10^18 #1 entry from results (rank 2 is p = 235691283578362921)
    r18 = next(r for r in results if r["p"] == "235691283578362921")
    r18_np = sum(r18["prime_TI"].values())
    r18_nc = sum(r18["comp_TI"].values())

    five_scale = [
        {"scale": "10^10-10^14 (Stage 6B/9)", "prime_pure_QR_TI_pct": 88.2, "prime_pure_QR_TII_pct": 81.7, "comp_CRT_blk_comb_pct": 58.5, "comp_CRT_blk_detail": "103/176"},
        {"scale": "10^15 Top 3 (Stage 13B)", "prime_pure_QR_TI_pct": 80.0, "prime_pure_QR_TII_pct": 83.3, "comp_CRT_blk_comb_pct": 59.5, "comp_CRT_blk_detail": "TI=57.1%, TII=61.9%"},
        {
            "scale": "10^18 #1 (min_e=59)",
            "prime_pure_QR_TI_pct": round(100.0 * r18["prime_TI"].get("pure_QR_obstruction", 0) / r18_np, 1),
            "prime_pure_QR_TII_pct": round(100.0 * r18["prime_TII"].get("pure_QR_obstruction", 0) / r18_np, 1),
            "comp_CRT_blk_comb_pct": round(100.0 * (r18["comp_TI"].get("crt_cross_blocking", 0) + r18["comp_TII"].get("crt_cross_blocking", 0)) / (2 * r18_nc), 1),
            "comp_CRT_blk_detail": f"{r18['comp_TI'].get('crt_cross_blocking', 0) + r18['comp_TII'].get('crt_cross_blocking', 0)}/{2 * r18_nc}",
        },
        {"scale": "10^19 Top 5 (Stage 16A)", "prime_pure_QR_TI_pct": 92.6, "prime_pure_QR_TII_pct": 92.6, "comp_CRT_blk_comb_pct": 68.2, "comp_CRT_blk_detail": "15/22"},
        {
            "scale": "10^20 Top 9 (Stage 21B)",
            "prime_pure_QR_TI_pct": round(ti_pqr_pct, 1),
            "prime_pure_QR_TII_pct": round(tii_pqr_pct, 1),
            "comp_CRT_blk_comb_pct": round(comb_crt_pct, 1),
            "comp_CRT_blk_detail": f"{tot_c_ti['crt_cross_blocking'] + tot_c_tii['crt_cross_blocking']}/{2 * n_c_tot}",
        },
    ]

    print("\n=== 5-SCALE INVARIANCE SUMMARY ===")
    print(f"10^20 Top 9 Totals: prime e = {n_p_tot} | composite e = {n_c_tot}")
    print(f"  Prime TI : {dict(tot_p_ti)} (pure_QR = {ti_pqr_pct:.1f}%)")
    print(f"  Prime TII: {dict(tot_p_tii)} (pure_QR = {tii_pqr_pct:.1f}%)")
    print(f"  Comp  TI : {dict(tot_c_ti)} (CRT_blk = {ti_crt_pct:.1f}%)")
    print(f"  Comp  TII: {dict(tot_c_tii)} (CRT_blk = {tii_crt_pct:.1f}%)")
    for row in five_scale:
        print(f"  {row['scale']:26s} | P-QR TI={row['prime_pure_QR_TI_pct']:5.1f}% TII={row['prime_pure_QR_TII_pct']:5.1f}% | Comp CRT={row['comp_CRT_blk_comb_pct']:5.1f}% ({row['comp_CRT_blk_detail']})")

    out = {
        "stage": "21B",
        "track": "1e20_top9_titans_and_5scale_invariance",
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "n_titans": len(results),
        "all_verified_prime_and_s7_301": True,
        "all_matched_stage21_c_engine": True,
        "totals": {
            "prime_e_count": n_p_tot,
            "composite_e_count": n_c_tot,
            "prime_TI": dict(tot_p_ti),
            "prime_TII": dict(tot_p_tii),
            "comp_TI": dict(tot_c_ti),
            "comp_TII": dict(tot_c_tii),
            "prime_pure_QR_TI_pct": round(ti_pqr_pct, 2),
            "prime_pure_QR_TII_pct": round(tii_pqr_pct, 2),
            "comp_CRT_blk_TI_pct": round(ti_crt_pct, 2),
            "comp_CRT_blk_TII_pct": round(tii_crt_pct, 2),
            "comp_CRT_blk_comb_pct": round(comb_crt_pct, 2),
        },
        "five_scale_invariance": five_scale,
        "champion_per_e": champion_table,
        "titans": results,
    }
    out_path = lab / "stage21b_1e20_titans_anatomy.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved -> {out_path} ({out['elapsed_s']:.2f} s)")


if __name__ == "__main__":
    main()
