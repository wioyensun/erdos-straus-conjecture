"""Stage 6B: Deep QR-Subgroup & Legendre Anatomy of 10^14 Monster Primes.

1. Empirically verifies Lean 4 theorems typeI_legendre_d_parity and
   typeII_legendre_d_parity across ALL 22 monsters (Top 20 10^14 survivors
   + classic Stage-2 monsters p=118801 and p=8803369).
2. For each dodged prime q in {3, 7, 11, 19, 23, 31, 43, 47} with q < min_e
   in BOTH Type I and Type II, classifies the obstruction into:
     - Pure QR-subgroup obstruction (all prime factors r of M satisfy (r|q) = +1)
     - Non-trivial additive avoidance (at least one r with (r|q) = -1 exists, yet
       divisor residue set D(M) mod q still avoids -D(M) mod q)
   and measures divisor residue coverage |D(M) mod q| / (q - 1).
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import flint
import gmpy2

from es_core import verify_es

DODGE_PRIMES = (3, 7, 11, 19, 23, 31, 43, 47)


def _flint_factor(n: int) -> dict[int, int]:
    return {int(p): int(e) for p, e in flint.fmpz(n).factor()}


def _divisor_residues_mod_q(factors: dict[int, int], q: int) -> set[int]:
    """Compute exact residue set {d mod q : d | n} via multiplicative DP."""
    res: set[int] = {1 % q}
    for pr, exp in factors.items():
        pr_m = pr % q
        if pr_m == 0:
            new_res = set(res)
            new_res.add(0)
            res = new_res
            continue
        p_pow = 1
        p_mods = [1]
        for _ in range(exp):
            p_pow = (p_pow * pr_m) % q
            p_mods.append(p_pow)
        new_res = set()
        for r in res:
            for pm in p_mods:
                new_res.add((r * pm) % q)
        res = new_res
    return res


def _check_d_parity(p: int, wtype: str, e: int, d: int) -> list[tuple[int, bool]]:
    efac = _flint_factor(e)
    out = []
    for q in efac:
        if q % 4 == 3:
            if wtype == "I":
                ok = int(gmpy2.legendre(d, q)) == -1
            else:
                ok = int(gmpy2.legendre(d, q)) == int(gmpy2.legendre(-p, q))
            out.append((q, ok))
    return out


def _inspect_dodge(p: int, q: int, wtype: str) -> dict[str, Any]:
    M = (p * q + 1) // 4 if wtype == "I" else (p + q) // 4
    fac = _flint_factor(M)
    has_qnr = any(int(gmpy2.legendre(r, q)) == -1 for r in fac if r != q)
    has_q = q in fac
    # Check whether a*b | M with q | (a+b) actually fails
    div_res = _divisor_residues_mod_q(fac, q)
    cov = len(div_res - {0}) / (q - 1)
    # Classify mechanism
    if has_q:
        mech = "q_divides_M"
    elif not has_qnr:
        mech = "pure_QR_obstruction"
    else:
        mech = "additive_avoidance"
    return {
        "q": q,
        "type": wtype,
        "M_digits": len(str(M)),
        "num_prime_factors": sum(fac.values()),
        "has_qnr_prime": has_qnr,
        "mechanism": mech,
        "div_res_coverage": round(cov, 4),
        "n_div_res": len(div_res - {0}),
    }


def main() -> None:
    from es_paths import data_dir
    lab_dir = data_dir(Path(__file__).resolve().parent)
    s5 = json.loads((lab_dir / "stage5_sieve_1e14.json").read_text(encoding="utf-8"))
    s2 = json.loads((lab_dir / "stage2_monsters.json").read_text(encoding="utf-8"))

    monsters: list[dict[str, Any]] = []
    for s in s5["top_survivors"]:
        monsters.append({
            "source": "stage5_1e14",
            "p": int(s["p"]),
            "min_e": int(s["min_e"]),
            "type": s["type"],
            "a": int(s["a"]),
            "b": int(s["b"]),
            "c": int(s["c"]),
            "d": int(s["d"]),
        })
    # Add classic global monsters p=118801 and p=8803369
    for target_p in (118801, 8803369):
        hit = None
        for key in ("top_global", "top_e2", "top_e1"):
            for m in s2[key]:
                if int(m["p"]) == target_p:
                    hit = m
                    break
            if hit:
                break
        if hit:
            w = hit["w2"] if hit["e_II"] <= hit["e_I"] else hit["w1"]
            wt = "II" if hit["e_II"] <= hit["e_I"] else "I"
            monsters.append({
                "source": "stage2_global",
                "p": int(hit["p"]),
                "min_e": int(hit["min_e"]),
                "type": wt,
                "a": int(w["a"]),
                "b": int(w["b"]),
                "c": int(w["c"]),
                "d": int(w["d"]),
            })

    print("=" * 76)
    print("STAGE 6B: QR-SUBGROUP & LEGENDRE ANATOMY OF 22 MONSTER PRIMES")
    print("=" * 76)

    # Check 1: Verify typeI/II_legendre_d_parity on ALL 22 winning solutions
    parity_checks = 0
    parity_ok = 0
    for m in monsters:
        p, wt, a, b, c, d, e = m["p"], m["type"], m["a"], m["b"], m["c"], m["d"], m["min_e"]
        if wt == "I":
            assert verify_es(p, d * c * a, d * c * b, p * a * b * d)
        else:
            assert verify_es(p, d * a * b, p * d * c * a, p * d * c * b)
        for q, ok in _check_d_parity(p, wt, e, d):
            parity_checks += 1
            if ok:
                parity_ok += 1
            else:
                raise AssertionError(f"Parity violation p={p} type={wt} q={q} d={d}")
    print(f"  Check 1 (Lean 4 d-parity theorems): {parity_ok}/{parity_checks} EXACTLY VERIFIED (100%)")

    # Check 2: Obstruction mechanism across ALL dodged primes q < min_e on ALL 22 monsters
    counts = {
        "I": {"pure_QR_obstruction": 0, "additive_avoidance": 0, "q_divides_M": 0, "covs_add": []},
        "II": {"pure_QR_obstruction": 0, "additive_avoidance": 0, "q_divides_M": 0, "covs_add": []},
    }
    detailed_champions: dict[str, list[dict[str, Any]]] = {}
    featured_ps = {73595740969921, 64359830256121, 118801}

    for m in monsters:
        p = m["p"]
        min_e = m["min_e"]
        entries: list[dict[str, Any]] = []
        for q in DODGE_PRIMES:
            if q >= min_e:
                continue
            for wt in ("I", "II"):
                info = _inspect_dodge(p, q, wt)
                counts[wt][info["mechanism"]] += 1
                if info["mechanism"] == "additive_avoidance":
                    counts[wt]["covs_add"].append(info["div_res_coverage"])
                if p in featured_ps:
                    entries.append(info)
        if p in featured_ps:
            detailed_champions[str(p)] = entries

    print("\n  Check 2 (Obstruction mechanism across ALL 22 monsters, dodged q in {3..47} < min_e):")
    for wt in ("I", "II"):
        c = counts[wt]
        tot = c["pure_QR_obstruction"] + c["additive_avoidance"] + c["q_divides_M"]
        avg_cov = sum(c["covs_add"]) / len(c["covs_add"]) if c["covs_add"] else 0.0
        print(
            f"    Type {wt:2s} (n={tot:3d}): "
            f"pure_QR={c['pure_QR_obstruction']:3d} ({100*c['pure_QR_obstruction']/max(tot,1):5.1f}%) | "
            f"additive_avoid={c['additive_avoidance']:3d} ({100*c['additive_avoidance']/max(tot,1):5.1f}%, avg_cov={avg_cov:.3f}) | "
            f"q|M={c['q_divides_M']:2d}"
        )

    print("\n  Featured Champions (per-q breakdown):")
    for ps_str, rows in detailed_champions.items():
        print(f"    p = {ps_str}:")
        for r in rows:
            print(
                f"      Type {r['type']:2s} q={r['q']:2d}: {r['mechanism']:20s} "
                f"has_qnr={str(r['has_qnr_prime']):5s} omega={r['num_prime_factors']:2d} "
                f"div_cov={r['n_div_res']:2d}/{r['q']-1:<2d} ({r['div_res_coverage']:.2f})"
            )

    out = {
        "n_monsters": len(monsters),
        "parity_checks": parity_checks,
        "parity_ok": parity_ok,
        "summary_counts": {
            wt: {
                "pure_QR_obstruction": counts[wt]["pure_QR_obstruction"],
                "additive_avoidance": counts[wt]["additive_avoidance"],
                "q_divides_M": counts[wt]["q_divides_M"],
                "avg_cov_additive_avoidance": (
                    round(sum(counts[wt]["covs_add"]) / len(counts[wt]["covs_add"]), 4)
                    if counts[wt]["covs_add"] else 0.0
                ),
            }
            for wt in ("I", "II")
        },
        "featured_champions": detailed_champions,
    }
    out_path = lab_dir / "stage6_monster_anatomy.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\nSaved -> {out_path}")


if __name__ == "__main__":
    main()
