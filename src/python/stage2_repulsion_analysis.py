"""Stage 2B: Exact Legendre-Repulsion Decomposition of Route 1's actual / E_rand drop.

Explains quantitatively why actual / E_rand drops from 0.599 (baseline) to 0.399 (Mordell-hard):
For every x in (p/4, (p+1)/3] with e = 4*x - p:
  - Class R (Legendre-Repelled): e has >= 1 odd prime factor q ≡ 3 (mod 4) with (-p|q) == -1
    (equivalently (p|q) == +1, so x = (p+e)/4 cannot easily generate e-complementary divisors).
  - Class E (Legendre-Allowed): every odd prime factor q | e has (-p|q) == +1 (or q == p).
Breaks down actual, E_rand, actual/E_rand for Class R vs E, d==1 vs d>1, and per prime q.
"""

from __future__ import annotations

import json
from collections import defaultdict
from pathlib import Path
from typing import Any

import gmpy2
from sympy import factorint

from es_core import _generate_divisors_from_factors, verify_es
from es_sumprod_probe import _select_sumprod_samples


def _is_legendre_repelled(p: int, e_factors: dict[int, int]) -> bool:
    for q in e_factors:
        if q == 2 or q == p:
            continue
        if q % 4 == 3 and gmpy2.legendre(-p, q) == -1:
            return True
    return False


def analyze_group(primes: list[int], group_name: str) -> dict[str, Any]:
    cls_stats = {
        "R": {"x_cnt": 0, "E_rand": 0.0, "actual": 0, "d1": 0, "dgt1": 0},
        "E": {"x_cnt": 0, "E_rand": 0.0, "actual": 0, "d1": 0, "dgt1": 0},
    }
    small_qs = (3, 5, 7, 11, 13, 17, 19, 23)
    per_q: dict[int, dict[str, Any]] = {
        q: {
            "neg": {"x_cnt": 0, "E_rand": 0.0, "actual": 0},  # (-p|q) == -1
            "pos": {"x_cnt": 0, "E_rand": 0.0, "actual": 0},  # (-p|q) == +1
        }
        for q in small_qs
    }

    for p in primes:
        x_lo = p // 4 + 1
        x_hi = (p + 1) // 3
        leg_neg_p = {q: int(gmpy2.legendre(-p, q)) for q in small_qs}

        for x in range(x_lo, x_hi + 1):
            e = 4 * x - p
            efac = factorint(e)
            cls = "R" if _is_legendre_repelled(p, efac) else "E"

            xfac = factorint(x)
            divs, _ = _generate_divisors_from_factors(xfac, max_divisors=20000)
            divs.sort()
            nd = len(divs)

            S_x: set[int] = set()
            hits_total = 0
            hits_d1 = 0
            hits_dgt1 = 0
            for i in range(nd):
                a = divs[i]
                q_div = x // a
                for j in range(i, nd):
                    b = divs[j]
                    if b > q_div:
                        break
                    if q_div % b != 0:
                        continue
                    s = a + b
                    S_x.add(s)
                    if s % e == 0:
                        d_val = q_div // b
                        c_val = s // e
                        assert verify_es(p, d_val * a * b, p * d_val * c_val * a, p * d_val * c_val * b)
                        hits_total += 1
                        if d_val == 1:
                            hits_d1 += 1
                        else:
                            hits_dgt1 += 1

            e_rand = len(S_x) / e
            cs = cls_stats[cls]
            cs["x_cnt"] += 1
            cs["E_rand"] += e_rand
            cs["actual"] += hits_total
            cs["d1"] += hits_d1
            cs["dgt1"] += hits_dgt1

            for q in small_qs:
                if e % q == 0:
                    bucket = "neg" if leg_neg_p[q] == -1 else ("pos" if leg_neg_p[q] == 1 else None)
                    if bucket:
                        pq = per_q[q][bucket]
                        pq["x_cnt"] += 1
                        pq["E_rand"] += e_rand
                        pq["actual"] += hits_total

    def finalize_cls(d: dict[str, Any]) -> dict[str, Any]:
        return {
            **d,
            "E_rand": round(d["E_rand"], 3),
            "ratio": round(d["actual"] / d["E_rand"], 4) if d["E_rand"] > 0 else 0.0,
        }

    tot_act = cls_stats["R"]["actual"] + cls_stats["E"]["actual"]
    tot_er = cls_stats["R"]["E_rand"] + cls_stats["E"]["E_rand"]
    per_q_out = {}
    for q in small_qs:
        per_q_out[str(q)] = {
            "neg": finalize_cls(per_q[q]["neg"]),
            "pos": finalize_cls(per_q[q]["pos"]),
        }

    return {
        "group": group_name,
        "n_primes": len(primes),
        "total_actual": tot_act,
        "total_E_rand": round(tot_er, 3),
        "total_ratio": round(tot_act / tot_er, 4) if tot_er > 0 else 0.0,
        "class_R_repelled": finalize_cls(cls_stats["R"]),
        "class_E_allowed": finalize_cls(cls_stats["E"]),
        "per_prime_q": per_q_out,
    }


def main() -> None:
    base_ps, hard_ps = _select_sumprod_samples(lo=20_000, hi=120_000, count=30)
    print("=" * 74)
    print("STAGE 2B: LEGENDRE-REPULSION DECOMPOSITION (Route 1 actual / E_rand)")
    print("=" * 74)
    base_res = analyze_group(base_ps, "baseline")
    hard_res = analyze_group(hard_ps, "hard")

    for r in (base_res, hard_res):
        print(f"\n[{r['group'].upper()}] n={r['n_primes']} | TOTAL actual={r['total_actual']}, "
              f"E_rand={r['total_E_rand']:.2f}, ratio={r['total_ratio']:.4f}")
        for cname, key in (("Class R (repelled)", "class_R_repelled"), ("Class E (allowed) ", "class_E_allowed")):
            c = r[key]
            print(f"  {cname}: x={c['x_cnt']:6d}  actual={c['actual']:4d} (d=1:{c['d1']:3d}, d>1:{c['dgt1']:4d})  "
                  f"E_rand={c['E_rand']:7.2f}  actual/E_rand={c['ratio']:.4f}")
        print("  Per-prime q | (-p|q)=-1 (actual/E_rand)  vs  (-p|q)=+1 (actual/E_rand):")
        for q_s, qd in r["per_prime_q"].items():
            neg, pos = qd["neg"], qd["pos"]
            print(f"    q={int(q_s):2d} | neg: {neg['actual']:4d}/{neg['E_rand']:6.1f} ({neg['ratio']:.3f})  "
                  f"vs  pos: {pos['actual']:4d}/{pos['E_rand']:6.1f} ({pos['ratio']:.3f})")

    out = {"baseline": base_res, "hard": hard_res}
    from es_paths import data_dir
    out_path = data_dir(Path(__file__).resolve().parent) / "stage2_repulsion.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\nSaved -> {out_path}")


if __name__ == "__main__":
    main()
