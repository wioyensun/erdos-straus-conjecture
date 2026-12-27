"""Stage 16A: Unbounded Joint (e_I, e_II) Resolution & 4-Scale QR/CRT Invariance Anatomy.

Loads:
  - Global Top 20 post-cascade survivors <= 10^19 (stage15_1e19_full_summary.json)
  - Global #1 post-cascade survivor <= 10^18 (stage14_1e18_full_summary.json)

For all 21 primes:
  1. Uses arbitrary-precision python-flint factoring (no 64-bit cap!) to find exact
     minimal Type I e_I and Type II e_II (e = 3, 7, 11, ...), plus exact witnesses.
  2. Verifies every witness via gmpy2.is_prime(p), p mod 840, a+b == c*e,
     4abd == pe+1 (or p+e), 4xyz == p(xy+xz+yz), and Lean 4 Legendre d-parity.
  3. Verifies all 21 primes dodge 301/301 Salez-7 filters in stage12_salez7_filters.json (q <= 2000).
  4. Runs Stage 13B exact obstruction classifier across ALL dodged e < min_e_joint
     (both Type I and Type II) on the Top 5 true joint 10^19 titans + 10^18 #1.
  5. Compares 4-scale invariance (10^10-10^14 vs 10^15 vs 10^18 #1 vs 10^19 Top 5).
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
        r = d % e
        buckets.setdefault(r, []).append(d)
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


def verify_es_witness(p: int, wtype: str, e: int, a: int, b: int, c: int, d: int) -> dict[str, int]:
    assert gmpy2.is_prime(p), f"{p} not prime"
    assert p % 840 in {1, 121, 169, 289, 361, 529}, f"{p} mod 840 invalid"
    assert a > 0 and b > 0 and c > 0 and d > 0 and e > 0
    assert a + b == c * e, f"a+b != c*e for p={p}"
    if wtype == "I":
        assert 4 * a * b * d == p * e + 1, f"Type I eq failed for p={p}, e={e}"
        x, y, z = d * c * a, d * c * b, p * a * b * d
    elif wtype == "II":
        assert 4 * a * b * d == p + e, f"Type II eq failed for p={p}, e={e}"
        x, y, z = d * a * b, p * d * c * a, p * d * c * b
    else:
        raise ValueError(wtype)
    assert 4 * x * y * z == p * (x * y + x * z + y * z), f"ES identity failed for p={p}"
    # Verify Lean 4 Legendre d-parity for every prime q | e with q ≡ 3 (mod 4)
    for q in _flint_factor(e):
        if q % 4 == 3:
            if wtype == "I":
                assert int(gmpy2.legendre(d, q)) == -1, f"Lean TI d-parity failed p={p}, e={e}, q={q}"
            else:
                assert int(gmpy2.legendre(d, q)) == int(gmpy2.legendre(-p, q)), f"Lean TII d-parity failed p={p}, e={e}, q={q}"
    return {"x": x, "y": y, "z": z}


def solve_track_unbounded(p: int, wtype: str, e_max: int) -> tuple[int | None, dict[str, Any] | None]:
    for e in range(3, e_max + 1, 4):
        M = (p * e + 1) // 4 if wtype == "I" else (p + e) // 4
        fac = _flint_factor(M)
        divs = _all_divisors(fac)
        hit = _find_pair_mod_e(M, divs, e)
        if hit is not None:
            a, b, c, d = hit
            xyz = verify_es_witness(p, wtype, e, a, b, c, d)
            return e, {"e": e, "type": wtype, "a": a, "b": b, "c": c, "d": d, **xyz}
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
        return {"e": e, "kind": "prime", "type": wtype, "mech": mech, "omega": sum(fac.values()), "cov": round(len(dres) / (e - 1), 3)}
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
    return {"e": e, "kind": "composite", "type": wtype, "mech": mech, "omega": sum(fac.values())}


def main() -> None:
    t0 = time.perf_counter()
    from es_paths import data_dir
    lab = data_dir(Path(__file__).resolve().parent)
    s15 = json.loads((lab / "stage15_1e19_full_summary.json").read_text(encoding="utf-8"))
    s14 = json.loads((lab / "stage14_1e18_full_summary.json").read_text(encoding="utf-8"))
    s7f = json.loads((lab / "stage12_salez7_filters.json").read_text(encoding="utf-8"))["filters"]
    filt_sets = {f["q"]: set(f["res"]) for f in s7f}
    qs_all = [f["q"] for f in s7f if f["q"] <= 2000]
    print(f"Loaded {len(qs_all)} Salez-7 filters (q <= 2000) for dodge verification.")

    targets: list[dict[str, Any]] = []
    for i, r in enumerate(s15["global_top20"], 1):
        targets.append({"cohort": "1e19_top20", "orig_rank": i, "p": int(r["p"]), "c_min_e": int(r["min_e"]), "c_type": r["type"]})
    r18 = s14["global_top20"][0]
    targets.append({"cohort": "1e18_#1", "orig_rank": 1, "p": int(r18["p"]), "c_min_e": int(r18["min_e"]), "c_type": r18["type"]})

    print(f"\n{'Cohort':10s} {'#':>2s} | {'p':>19s} | {'c_e':>3s} {'c_T':>3s} | {'e_I':>4s} {'e_II':>4s} | {'joint':>5s} {'win':>4s} | {'S7_dodge':>9s} | {'dt_s':>5s}")
    print("-" * 92)

    resolved = []
    for t in targets:
        tp = time.perf_counter()
        p = t["p"]
        # Verify Salez-7 dodge (q <= 2000)
        dodged_cnt = sum(1 for q in qs_all if (p % q) not in filt_sets[q])
        assert dodged_cnt == len(qs_all), f"p={p} unexpectedly hit Salez-7 filter <= 2000 ({dodged_cnt}/{len(qs_all)})"

        # Confirm exact Type II up to max(c_min_e, 120) and exact Type I up to max(c_min_e, 120)
        e_lim = max(t["c_min_e"], 120)
        e_ii, w_ii = solve_track_unbounded(p, "II", e_lim)
        # If c_type == 'II', C engine checked all e_II <= c_min_e, so e_ii must equal c_min_e
        if t["c_type"] == "II":
            assert e_ii == t["c_min_e"], f"Type II mismatch for p={p}: py={e_ii} vs c={t['c_min_e']}"
        # Search Type I up to e_ii (if we only need exact joint min_e) AND up to e_lim for full e_I report
        e_i, w_i = solve_track_unbounded(p, "I", e_lim)
        if t["c_type"] == "I":
            assert e_i == t["c_min_e"], f"Type I mismatch for p={p}: py={e_i} vs c={t['c_min_e']}"

        cand_es = [x for x in (e_i, e_ii) if x is not None]
        joint = min(cand_es)
        if e_i == joint and e_ii == joint:
            win = "tie"
        elif e_i == joint:
            win = "I"
        else:
            win = "II"

        dt_p = time.perf_counter() - tp
        ei_s = str(e_i) if e_i is not None else f">{e_lim}"
        eii_s = str(e_ii) if e_ii is not None else f">{e_lim}"
        print(f"{t['cohort']:10s} {t['orig_rank']:2d} | {p:19d} | {t['c_min_e']:3d} {t['c_type']:>3s} | {ei_s:>4s} {eii_s:>4s} | {joint:5d} {win:>4s} | {dodged_cnt:3d}/{len(qs_all):3d}   | {dt_p:5.2f}", flush=True)
        resolved.append({
            **t,
            "p_str": str(p),
            "salez7_dodged_le_2000": f"{dodged_cnt}/{len(qs_all)}",
            "e_I": e_i,
            "e_II": e_ii,
            "min_e_joint": joint,
            "winning_track": win,
            "witness_I": {k: str(v) if isinstance(v, int) and v > 10**15 else v for k, v in w_i.items()} if w_i else None,
            "witness_II": {k: str(v) if isinstance(v, int) and v > 10**15 else v for k, v in w_ii.items()} if w_ii else None,
            "shifted_by_typeI": (t["c_type"] == "II" and win == "I"),
        })

    # Summary of shifts across the 20 10^19 primes
    r19 = [x for x in resolved if x["cohort"] == "1e19_top20"]
    shifted = sum(1 for x in r19 if x["shifted_by_typeI"])
    win_cnt = Counter(x["winning_track"] for x in r19)
    print(f"\n10^19 Top 20 unbounded summary: Type I lowered min_e on {shifted}/20 primes | win_tracks={dict(win_cnt)}")

    # Select Top 5 true joint 10^19 titans + 10^18 #1 for full obstruction anatomy
    r19_sorted = sorted(r19, key=lambda x: (-x["min_e_joint"], x["p"]))
    anatomy_targets = r19_sorted[:5] + [x for x in resolved if x["cohort"] == "1e18_#1"]

    print("\n" + "=" * 92)
    print("FULL QR/CRT OBSTRUCTION ANATOMY (TOP 5 TRUE JOINT 10^19 TITANS + 10^18 #1)")
    print("=" * 92)
    agg19_prime = {"I": Counter(), "II": Counter()}
    agg19_comp = {"I": Counter(), "II": Counter()}
    anatomy_rows = []

    for item in anatomy_targets:
        p = item["p"]
        joint = item["min_e_joint"]
        dodged_es = [e for e in range(3, joint, 4)]
        tp_cnt = {"I": Counter(), "II": Counter()}
        tc_cnt = {"I": Counter(), "II": Counter()}
        per_e = []
        for e in dodged_es:
            for wt in ("I", "II"):
                rec = classify_obstruction(p, e, wt)
                per_e.append(rec)
                if rec["kind"] == "prime":
                    tp_cnt[wt][rec["mech"]] += 1
                    if item["cohort"] == "1e19_top20":
                        agg19_prime[wt][rec["mech"]] += 1
                else:
                    tc_cnt[wt][rec["mech"]] += 1
                    if item["cohort"] == "1e19_top20":
                        agg19_comp[wt][rec["mech"]] += 1
        n_pr = sum(tp_cnt["I"].values())
        n_cp = sum(tc_cnt["I"].values())
        print(f"\n  [{item['cohort']}] p={p} | joint min_e={joint} (e_I={item['e_I']}, e_II={item['e_II']}, win={item['winning_track']}) | dodged={len(dodged_es)} ({n_pr}p + {n_cp}c)")
        print(f"    Prime e: TI={dict(tp_cnt['I'])} | TII={dict(tp_cnt['II'])}")
        print(f"    Comp  e: TI={dict(tc_cnt['I'])} | TII={dict(tc_cnt['II'])}")
        anatomy_rows.append({
            "cohort": item["cohort"], "p": str(p), "min_e_joint": joint,
            "e_I": item["e_I"], "e_II": item["e_II"], "winning_track": item["winning_track"],
            "n_dodged_e": len(dodged_es), "n_prime_e": n_pr, "n_comp_e": n_cp,
            "prime_summary": {w: dict(tp_cnt[w]) for w in ("I", "II")},
            "comp_summary": {w: dict(tc_cnt[w]) for w in ("I", "II")},
            "per_e": per_e,
        })

    def pct(cnt: Counter, key: str) -> tuple[int, int, float]:
        tot = sum(cnt.values())
        v = cnt.get(key, 0)
        return v, tot, (100.0 * v / tot if tot else 0.0)

    pI = pct(agg19_prime["I"], "pure_QR_obstruction")
    pII = pct(agg19_prime["II"], "pure_QR_obstruction")
    cI = pct(agg19_comp["I"], "crt_cross_blocking")
    cII = pct(agg19_comp["II"], "crt_cross_blocking")
    c_tot_v = cI[0] + cII[0]
    c_tot_n = cI[1] + cII[1]
    c_tot_pct = 100.0 * c_tot_v / c_tot_n if c_tot_n else 0.0

    print("\n" + "=" * 92)
    print("4-SCALE INVARIANCE SUMMARY")
    print("=" * 92)
    print(f"  10^19 Top 5 Joint Titans:")
    print(f"    Prime e pure QR : TI = {pI[0]}/{pI[1]} ({pI[2]:.1f}%) | TII = {pII[0]}/{pII[1]} ({pII[2]:.1f}%)")
    print(f"    Comp  e CRT-blk : TI = {cI[0]}/{cI[1]} ({cI[2]:.1f}%) | TII = {cII[0]}/{cII[1]} ({cII[2]:.1f}%) | combined = {c_tot_v}/{c_tot_n} ({c_tot_pct:.1f}%)")
    print("  Comparison vs prior scales:")
    print("    10^10-10^14 (Stage 6B / 9) : Prime pure QR TI=88.2%, TII=81.7% | Comp CRT-blk=58.5% (103/176)")
    print("    10^15 Top 3 (Stage 13B)    : Prime pure QR TI=80.0%, TII=83.3% | Comp CRT-blk TI=57.1%, TII=61.9% (59.5%)")
    print(f"    10^19 Top 5 (Stage 16A)    : Prime pure QR TI={pI[2]:.1f}%, TII={pII[2]:.1f}% | Comp CRT-blk TI={cI[2]:.1f}%, TII={cII[2]:.1f}% ({c_tot_pct:.1f}%)")

    # Strip non-string big ints before writing JSON cleanly
    out = {
        "n_primes_resolved": len(resolved),
        "salez7_filters_checked": len(qs_all),
        "shifted_by_typeI_in_1e19_top20": shifted,
        "winning_track_counts_1e19_top20": dict(win_cnt),
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "resolved_21": [{k: (str(v) if k == "p" else v) for k, v in x.items()} for x in resolved],
        "aggregate_1e19_top5": {
            "prime_e": {"I": dict(agg19_prime["I"]), "II": dict(agg19_prime["II"]), "pure_QR_pct_I": round(pI[2], 2), "pure_QR_pct_II": round(pII[2], 2)},
            "comp_e": {"I": dict(agg19_comp["I"]), "II": dict(agg19_comp["II"]), "crt_blk_pct_I": round(cI[2], 2), "crt_blk_pct_II": round(cII[2], 2), "crt_blk_pct_combined": round(c_tot_pct, 2)},
        },
        "anatomy_targets": anatomy_rows,
    }
    out_path = lab / "stage16_1e19_titans_anatomy.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\nSaved -> {out_path} ({time.perf_counter() - t0:.2f} s)")


if __name__ == "__main__":
    main()
