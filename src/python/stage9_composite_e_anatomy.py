"""Stage 9: Composite-e (e in {15, 27, 35, 39, 51, 55}) Escape Anatomy.

Dissects whether composite e < min_e obstructions on all 22 monster primes
(Top 20 10^14 survivors + p=118801, p=8803369) are:
  - inherited_3mod4_pure_QR      : q | e (q == 3 mod 4), q !| M, all r|M satisfy (r|q)=+1
                                   (directly covered by Lean 4 Theorem #21)
  - inherited_3mod4_additive     : q | e (q == 3 mod 4), has QNR prime factor, yet fails mod q
  - prime_power_lift_obstruction : for e=27=3^3, passes mod 3, fails mod 9 or mod 27
  - killed_by_1mod4_factor       : passes mod q, fails mod r (r == 1 mod 4, r in {5,13,17})
  - crt_cross_blocking           : passes mod q AND mod r individually, yet fails mod q*r
"""

from __future__ import annotations

import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

import flint
import gmpy2

COMPOSITE_ES = (15, 27, 35, 39, 51, 55)


def _flint_factor(n: int) -> dict[int, int]:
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


def _has_valid_pair(M: int, divs: list[int], mod_m: int) -> bool:
    """Exact check: exist a, b in divs with a*b | M and (a+b) % mod_m == 0."""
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


def _load_monsters(lab_dir: Path) -> list[dict[str, Any]]:
    s5 = json.loads((lab_dir / "stage5_sieve_1e14.json").read_text(encoding="utf-8"))
    s2 = json.loads((lab_dir / "stage2_monsters.json").read_text(encoding="utf-8"))
    monsters: list[dict[str, Any]] = []
    for s in s5["top_survivors"]:
        monsters.append({
            "source": "stage5_1e14",
            "p": int(s["p"]),
            "min_e": int(s["min_e"]),
            "type": s["type"],
        })
    for target_p in (118801, 8803369):
        for key in ("top_global", "top_e2", "top_e1"):
            hit = next((m for m in s2[key] if int(m["p"]) == target_p), None)
            if hit:
                monsters.append({
                    "source": "stage2_global",
                    "p": int(hit["p"]),
                    "min_e": int(hit["min_e"]),
                    "type": "II" if hit["e_II"] <= hit["e_I"] else "I",
                })
                break
    return monsters


def _analyze_case(p: int, e: int, wtype: str) -> dict[str, Any]:
    M = (p * e + 1) // 4 if wtype == "I" else (p + e) // 4
    fac = _flint_factor(M)
    divs = _all_divisors(fac)
    assert not _has_valid_pair(M, divs, e), f"Unexpected solution for p={p} e={e} type={wtype}"

    efac = _flint_factor(e)
    q3_list = sorted(q for q in efac if q % 4 == 3)
    q1_list = sorted(r for r in efac if r % 4 == 1)

    mod_status: dict[str, Any] = {}
    q3_blocked_pure = False
    q3_blocked_add = False
    q3_prime_failed = None
    for q in q3_list:
        has_q = q in fac
        has_qnr = any(int(gmpy2.legendre(pr, q)) == -1 for pr in fac if pr != q)
        pure_qr = (not has_q) and (not has_qnr)
        ok_q = False if pure_qr else _has_valid_pair(M, divs, q)
        mod_status[f"q3={q}"] = {
            "pass": ok_q,
            "pure_QR": pure_qr,
            "q_divides_M": has_q,
            "has_qnr": has_qnr,
        }
        if not ok_q:
            q3_prime_failed = q
            if pure_qr:
                q3_blocked_pure = True
            else:
                q3_blocked_add = True

    lift_detail = None
    if e == 27:
        ok3 = mod_status["q3=3"]["pass"]
        ok9 = _has_valid_pair(M, divs, 9) if ok3 else False
        ok27 = False
        lift_detail = {"pass_3": ok3, "pass_9": ok9, "pass_27": ok27}

    q1_status: dict[str, bool] = {}
    for r in q1_list:
        q1_status[f"q1={r}"] = _has_valid_pair(M, divs, r)

    # Classify primary mechanism
    if q3_blocked_pure:
        mech = "inherited_3mod4_pure_QR"
    elif q3_blocked_add:
        mech = "inherited_3mod4_additive"
    elif e == 27:
        mech = "prime_power_lift_obstruction"
    else:
        assert len(q1_list) == 1
        r = q1_list[0]
        if not q1_status[f"q1={r}"]:
            mech = "killed_by_1mod4_factor"
        else:
            mech = "crt_cross_blocking"

    # Also measure standalone mod-r failure rate across ALL cases (even when q already blocked)
    q1_standalone_pass = {str(r): q1_status[f"q1={r}"] for r in q1_list}

    return {
        "p": str(p),
        "e": e,
        "type": wtype,
        "omega_M": sum(fac.values()),
        "n_divs": len(divs),
        "mechanism": mech,
        "q3_prime_failed": q3_prime_failed,
        "mod_status": mod_status,
        "lift_detail": lift_detail,
        "q1_standalone_pass": q1_standalone_pass,
    }


def main() -> None:
    from es_paths import data_dir
    lab_dir = data_dir(Path(__file__).resolve().parent)
    monsters = _load_monsters(lab_dir)
    print("=" * 78)
    print("STAGE 9: COMPOSITE-e ESCAPE ANATOMY (22 MONSTER PRIMES)")
    print("=" * 78)

    rows: list[dict[str, Any]] = []
    by_type: dict[str, Counter[str]] = {"I": Counter(), "II": Counter()}
    by_e: dict[int, Counter[str]] = {e: Counter() for e in COMPOSITE_ES}
    by_e_type: dict[str, Counter[str]] = {}
    q1_indep_stats: dict[str, dict[str, int]] = defaultdict(lambda: {"pass": 0, "fail": 0})
    featured_ps = {"73595740969921", "64359830256121", "118801"}
    featured_rows: dict[str, list[dict[str, Any]]] = defaultdict(list)

    for m in monsters:
        p, min_e = m["p"], m["min_e"]
        for e in COMPOSITE_ES:
            if e >= min_e:
                continue
            for wt in ("I", "II"):
                info = _analyze_case(p, e, wt)
                rows.append(info)
                by_type[wt][info["mechanism"]] += 1
                by_e[e][info["mechanism"]] += 1
                k = f"{e}_T{wt}"
                by_e_type.setdefault(k, Counter())[info["mechanism"]] += 1
                for r_str, ok_r in info["q1_standalone_pass"].items():
                    q1_indep_stats[f"r={r_str}_T{wt}"]["pass" if ok_r else "fail"] += 1
                if str(p) in featured_ps:
                    featured_rows[str(p)].append(info)

    mechs = [
        "inherited_3mod4_pure_QR",
        "inherited_3mod4_additive",
        "prime_power_lift_obstruction",
        "killed_by_1mod4_factor",
        "crt_cross_blocking",
    ]
    print(f"Total (p, e, type) cases inspected: {len(rows)}\n")

    print("By Type:")
    for wt in ("I", "II"):
        c = by_type[wt]
        tot = sum(c.values())
        parts = [f"{mk}={c[mk]} ({100*c[mk]/max(tot,1):.1f}%)" for mk in mechs if c[mk]]
        print(f"  Type {wt:2s} (n={tot:3d}): " + " | ".join(parts))

    print("\nOverall:")
    tot_all = Counter()
    for wt in ("I", "II"):
        tot_all.update(by_type[wt])
    nall = sum(tot_all.values())
    for mk in mechs:
        print(f"  {mk:30s}: {tot_all[mk]:3d} ({100*tot_all[mk]/max(nall,1):5.1f}%)")

    print("\nBy Composite e:")
    for e in COMPOSITE_ES:
        c = by_e[e]
        tot = sum(c.values())
        if tot == 0:
            continue
        parts = [f"{mk}={c[mk]}" for mk in mechs if c[mk]]
        print(f"  e={e:2d} (n={tot:2d}): " + ", ".join(parts))

    print("\nStandalone 1 mod 4 factor pass/fail rates:")
    for k in sorted(q1_indep_stats):
        st = q1_indep_stats[k]
        tot = st["pass"] + st["fail"]
        print(f"  {k:10s}: pass={st['pass']:2d}, fail={st['fail']:2d} (fail rate={100*st['fail']/max(tot,1):5.1f}%)")

    print("\nFeatured Champions:")
    for ps in ("73595740969921", "64359830256121", "118801"):
        print(f"  p = {ps}:")
        for r in featured_rows[ps]:
            extra = ""
            if r["lift_detail"]:
                ld = r["lift_detail"]
                extra = f" lift(3={ld['pass_3']},9={ld['pass_9']})"
            elif r["q1_standalone_pass"]:
                extra = f" q1_pass={r['q1_standalone_pass']}"
            print(
                f"    e={r['e']:2d} Type {r['type']:2s}: {r['mechanism']:30s} "
                f"omega={r['omega_M']:2d} divs={r['n_divs']:4d}{extra}"
            )

    # Collect concrete CRT cross-blocking & 1mod4 examples if any
    crt_examples = [r for r in rows if r["mechanism"] == "crt_cross_blocking"][:10]
    q1_examples = [r for r in rows if r["mechanism"] == "killed_by_1mod4_factor"][:10]
    lift_examples = [r for r in rows if r["mechanism"] == "prime_power_lift_obstruction"][:10]

    out = {
        "n_monsters": len(monsters),
        "total_cases": len(rows),
        "overall_counts": dict(tot_all),
        "by_type": {wt: dict(by_type[wt]) for wt in ("I", "II")},
        "by_e": {str(e): dict(by_e[e]) for e in COMPOSITE_ES if sum(by_e[e].values()) > 0},
        "by_e_type": {k: dict(v) for k, v in sorted(by_e_type.items())},
        "q1_standalone_stats": dict(q1_indep_stats),
        "featured_champions": dict(featured_rows),
        "crt_cross_blocking_examples": crt_examples,
        "killed_by_1mod4_examples": q1_examples,
        "prime_power_lift_examples": lift_examples,
    }
    out_path = lab_dir / "stage9_composite_e.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\nSaved -> {out_path}")


if __name__ == "__main__":
    main()
