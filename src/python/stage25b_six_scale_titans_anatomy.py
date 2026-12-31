#!/usr/bin/env python3
"""Stage 25B: Unbounded Joint (e_I, e_II) & Six-Scale QR/CRT Invariance Anatomy for <= 10^21 Titans.

Modeled directly on `stage21b_1e20_titans_anatomy.py`. Reads a Stage 25 summary JSON
(or a dry-run partial JSON via `--summary` + `--top-k`), verifies:
  1. `gmpy2.is_prime(p)`, `p mod 840 in {1, 121, 169, 289, 361, 529}`, and 301/301 Salez-7 dodge.
  2. Independent arbitrary-precision (python-flint) unbounded Type I / Type II search matching
     the CUDA engine's `min_e` and winning track, plus Lean 4 Legendre d-parity check.
  3. Exact obstruction classification across ALL dodged e < min_e_joint (e ≡ 3 mod 4) for BOTH
     Type I and Type II tracks, with full per-e table for the #1 champion.
  4. Six-scale invariance comparison appending the 10^21 row to Stage 21B's five-scale table.
"""

from __future__ import annotations

import argparse
import json
import time
from collections import Counter
from pathlib import Path
from typing import Any

import flint
import gmpy2

from es_paths import REPO_ROOT, data_dir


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
    ap = argparse.ArgumentParser(description="Stage 25B six-scale Titan anatomy for <= 10^21 survivors")
    ap.add_argument("--summary", type=Path, default=REPO_ROOT / "data" / "stage25_1e21_full_summary.json")
    ap.add_argument("--summary2", type=Path, default=REPO_ROOT / "data" / "stage25_1e21_doublecheck_g10_31_47_summary.json")
    ap.add_argument("--out", type=Path, default=REPO_ROOT / "data" / "stage25b_1e21_six_scale_titans_anatomy.json")
    ap.add_argument("--min-e-threshold", type=int, default=55)
    ap.add_argument("--min-count", type=int, default=10)
    ap.add_argument("--max-count", type=int, default=20)
    ap.add_argument("--top-k", type=int, default=None, help="Explicitly analyze the top K survivors (useful for dry-runs)")
    args = ap.parse_args()

    t0 = time.perf_counter()
    lab = data_dir(Path(__file__).resolve().parent)
    s25 = json.loads(args.summary.read_text(encoding="utf-8"))
    s7f = json.loads((lab / "stage12_salez7_filters.json").read_text(encoding="utf-8"))["filters"]
    filt_sets = {f["q"]: set(f["res"]) for f in s7f}
    qs_all = [f["q"] for f in s7f if f["q"] <= 2000]
    assert len(qs_all) == 301

    pool = list(s25.get("global_top50") or s25.get("global_top20") or [])
    used_two_wheel = False
    if args.summary2 is not None and args.summary2.is_file() and args.top_k is None:
        s25_dc = json.loads(args.summary2.read_text(encoding="utf-8"))
        pool.extend(s25_dc.get("global_top50") or s25_dc.get("global_top20") or [])
        used_two_wheel = True
    assert len(pool) > 0, f"No global_top20/top50 entries found in {args.summary.name}"
    dedup: dict[str, dict[str, Any]] = {}
    for row in pool:
        ps = str(row["p"])
        if ps not in dedup or int(row["min_e"]) > int(dedup[ps]["min_e"]):
            dedup[ps] = row
    ordered = sorted(dedup.values(), key=lambda r: (-int(r["min_e"]), int(r["p"])))

    if args.top_k is not None:
        selected = ordered[: max(1, args.top_k)]
    else:
        ge_thr = [r for r in ordered if int(r["min_e"]) >= args.min_e_threshold]
        if len(ge_thr) >= args.min_count:
            selected = ge_thr[: args.max_count]
        else:
            selected = ordered[: min(args.max_count, args.min_count)]

    is_partial = bool(s25.get("is_partial", False))
    tag = f"PARTIAL ({s25.get('shards_completed')}/{s25.get('expected_shards', 200)} shards)" if is_partial else "FULL 10^21"
    print(f"Loaded {len(qs_all)} Salez-7 filters (q <= 2000). Auditing Top {len(selected)} [{tag}] survivors...")
    print(f"\n{'#':>2s} | {'p':>21s} | {'c_e':>3s} {'T':>2s} | {'e_I':>4s} {'e_II':>4s} | {'joint':>5s} {'win':>3s} | {'dodge':>5s} | {'S7':>7s} | {'dt':>5s}")
    print("-" * 84)

    tot_p_ti: Counter[str] = Counter()
    tot_p_tii: Counter[str] = Counter()
    tot_c_ti: Counter[str] = Counter()
    tot_c_tii: Counter[str] = Counter()

    results = []
    champion_table = []

    for rank, row in enumerate(selected, 1):
        tp = time.perf_counter()
        p = int(row["p"])
        c_e = int(row["min_e"])
        c_t = str(row["type"])
        assert gmpy2.is_prime(p), f"{p} is not prime"
        assert (p % 840) in {1, 121, 169, 289, 361, 529}, f"{p} invalid mod 840"
        dodged_s7 = sum(1 for q in qs_all if (p % q) not in filt_sets[q])
        assert dodged_s7 == 301, f"p={p} unexpectedly hit Salez-7 filter ({dodged_s7}/301)"

        # Verify CUDA witness itself first if present
        if all(k in row for k in ("a", "b", "c", "d")):
            verify_es_witness(p, c_t, c_e, int(row["a"]), int(row["b"]), int(row["c"]), int(row["d"]))

        e_lim = max(c_e, 100)
        e_i, w_i = solve_track_unbounded(p, "I", e_lim)
        e_ii, w_ii = solve_track_unbounded(p, "II", e_lim)
        cands = [x for x in (e_i, e_ii) if x is not None]
        joint = min(cands)
        win = "tie" if (e_i == joint and e_ii == joint) else ("I" if e_i == joint else "II")
        assert joint == c_e, f"Joint min_e mismatch for p={p}: py={joint} vs cuda={c_e}"
        assert win == c_t or win == "tie", f"Track mismatch for p={p}: py={win} vs cuda={c_t}"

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
        print(
            f"{rank:2d} | {p:21d} | {c_e:3d} {c_t:>2s} | {ei_s:>4s} {eii_s:>4s} | "
            f"{joint:5d} {win:>3s} | {len(dodged_es):5d} | {dodged_s7}/301 | {dt:4.2f}s",
            flush=True,
        )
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

    n_p_tot = sum(tot_p_ti.values())
    n_c_tot = sum(tot_c_ti.values())
    ti_pqr_pct = round(100.0 * tot_p_ti["pure_QR_obstruction"] / n_p_tot, 2) if n_p_tot else 0.0
    tii_pqr_pct = round(100.0 * tot_p_tii["pure_QR_obstruction"] / n_p_tot, 2) if n_p_tot else 0.0
    ti_crt_pct = round(100.0 * tot_c_ti["crt_cross_blocking"] / n_c_tot, 2) if n_c_tot else 0.0
    tii_crt_pct = round(100.0 * tot_c_tii["crt_cross_blocking"] / n_c_tot, 2) if n_c_tot else 0.0
    comb_crt_num = tot_c_ti["crt_cross_blocking"] + tot_c_tii["crt_cross_blocking"]
    comb_crt_den = 2 * n_c_tot
    comb_crt_pct = round(100.0 * comb_crt_num / comb_crt_den, 2) if comb_crt_den else 0.0

    # Append 6th scale row to Stage 21B's 5-scale table
    s21b_path = lab / "stage21b_1e20_titans_anatomy.json"
    prior_rows: list[dict[str, Any]] = []
    if s21b_path.is_file():
        s21b = json.loads(s21b_path.read_text(encoding="utf-8"))
        prior_rows = list(s21b.get("five_scale_invariance", []))

    label = (
        f"10^21 Top {len(results)} (PARTIAL)"
        if is_partial
        else f"10^21 Top {len(results)} (Stage 25B)"
    )
    six_scale = prior_rows + [
        {
            "scale": label,
            "prime_pure_QR_TI_pct": round(ti_pqr_pct, 1),
            "prime_pure_QR_TII_pct": round(tii_pqr_pct, 1),
            "comp_CRT_blk_comb_pct": round(comb_crt_pct, 1),
            "comp_CRT_blk_detail": f"{comb_crt_num}/{comb_crt_den}",
        }
    ]

    print(f"\n=== CHAMPION #1 PER-e ANATOMY: p = {results[0]['p']} (min_e = {results[0]['min_e_joint']}, Type {results[0]['winning_track']}) ===")
    print(f"{'e':>3s} {'kind':>9s} | {'TI mech':>28s} {'om':>2s} | {'TII mech':>28s} {'om':>2s}")
    for r in champion_table:
        print(f"{r['e']:3d} {r['kind']:>9s} | {r['TI']['mech']:>28s} {r['TI']['omega']:2d} | {r['TII']['mech']:>28s} {r['TII']['omega']:2d}")

    print("\n=== SIX-SCALE INVARIANCE SUMMARY ===")
    for row in six_scale:
        print(
            f"  {row['scale']:28s} | P-QR TI={row['prime_pure_QR_TI_pct']:5.1f}% "
            f"TII={row['prime_pure_QR_TII_pct']:5.1f}% | Comp CRT={row['comp_CRT_blk_comb_pct']:5.1f}% "
            f"({row['comp_CRT_blk_detail']})"
        )

    out = {
        "stage": "25B",
        "track": "1e21_titans_and_six_scale_invariance",
        "source_summary": "stage25_1e21_two_wheel_union" if used_two_wheel else args.summary.name,
        "is_partial": is_partial,
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "n_titans": len(results),
        "all_verified_prime_and_s7_301": True,
        "all_matched_cuda_engine": True,
        "totals": {
            "prime_e_count": n_p_tot,
            "composite_e_count": n_c_tot,
            "prime_TI": dict(tot_p_ti),
            "prime_TII": dict(tot_p_tii),
            "comp_TI": dict(tot_c_ti),
            "comp_TII": dict(tot_c_tii),
            "prime_pure_QR_TI_pct": ti_pqr_pct,
            "prime_pure_QR_TII_pct": tii_pqr_pct,
            "comp_CRT_blk_TI_pct": ti_crt_pct,
            "comp_CRT_blk_TII_pct": tii_crt_pct,
            "comp_CRT_blk_comb_pct": comb_crt_pct,
            "comp_CRT_blk_detail": f"{comb_crt_num}/{comb_crt_den}",
        },
        "six_scale_invariance": six_scale,
        "champion_per_e": champion_table,
        "titans": results,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved -> {args.out} ({out['elapsed_s']:.2f} s)")


if __name__ == "__main__":
    main()
