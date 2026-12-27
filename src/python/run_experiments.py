"""Parallel Orchestrator for the Dual-Route Erdős–Straus Experimental Workbench.

Experiment 1 (Route 6): CRT Adversarial Prime Breeding & Type I / Type II Escape Dissection
Experiment 2 (Route 5): Exact Howgrave-Graham / Coppersmith LLL Lattice Recovery
Experiment 3 (Route 1): Full-Interval Sum-Product Collision & Type I/II Complementarity
"""

from __future__ import annotations

import json
import os
import statistics
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

from es_core import (
    breed_all_qr_primes,
    breed_baseline_primes,
    breed_filter_killer_primes,
    solve_type1_by_e,
    solve_type2_by_cd,
    solve_type2_by_e,
    verify_es,
)
from es_lll_probe import (
    compute_coppersmith_metrics,
    lll_blind_grid_search,
    lll_recover_type2,
)
from es_sumprod_probe import run_sumprod_experiment


def _dissect_single_prime(args: tuple[int, str, str, int, int, int | None]) -> dict[str, Any]:
    """Worker: dissect one prime p across Type I, Type II (by e), and Type II (by c,d)."""
    p, scale_label, group, e_max, cd_max, factor_limit = args
    t0 = time.perf_counter()

    # Fast pass if factor_limit is given (for extreme 10^19-10^20 primes)
    s1 = solve_type1_by_e(p, e_max=e_max, factor_limit=factor_limit)
    s2 = solve_type2_by_e(p, e_max=e_max, factor_limit=factor_limit)

    # Fallback: full factorization up to smaller e if fast pass missed either
    if factor_limit is not None and s1 is None and s2 is None:
        s1 = solve_type1_by_e(p, e_max=120, factor_limit=None)
        s2 = solve_type2_by_e(p, e_max=120, factor_limit=None)

    scd = None
    if cd_max > 0:
        scd = solve_type2_by_cd(p, cd_max=cd_max, factor_limit=factor_limit)
        if factor_limit is not None and s1 is None and s2 is None and scd is None:
            scd = solve_type2_by_cd(p, cd_max=40, factor_limit=None)

    # Final safety expansion if still unresolved
    if s1 is None and s2 is None and scd is None:
        s1 = solve_type1_by_e(p, e_max=2000, factor_limit=None)
        s2 = solve_type2_by_e(p, e_max=2000, factor_limit=None)
        scd = solve_type2_by_cd(p, cd_max=200, factor_limit=None)

    # Exact verification assertion on every hit
    for hit in (s1, s2, scd):
        if hit is not None:
            assert verify_es(p, hit["x"], hit["y"], hit["z"])

    escaped = (s1 is not None) or (s2 is not None) or (scd is not None)
    e1 = s1["e"] if s1 is not None else None
    e2 = s2["e"] if s2 is not None else None

    if e1 is not None and e2 is not None:
        winner = "I" if e1 < e2 else ("II" if e2 < e1 else "tie")
        min_e = min(e1, e2)
    elif e1 is not None:
        winner = "I_only"
        min_e = e1
    elif e2 is not None:
        winner = "II_only"
        min_e = e2
    else:
        winner = "cd_only" if scd is not None else "UNRESOLVED"
        min_e = scd["e"] if scd is not None else None

    elapsed = time.perf_counter() - t0
    return {
        "p": str(p),
        "p_digits": len(str(p)),
        "scale": scale_label,
        "group": group,
        "escaped": escaped,
        "winner": winner,
        "min_e": min_e,
        "e_I": e1,
        "e_II": e2,
        "t1": s1,
        "t2": s2,
        "t2_cd": scd,
        "elapsed_s": round(elapsed, 4),
    }


def _summarize_group(rows: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(rows)
    esc = sum(1 for r in rows if r["escaped"])
    e1s = [r["e_I"] for r in rows if r["e_I"] is not None]
    e2s = [r["e_II"] for r in rows if r["e_II"] is not None]
    mines = [r["min_e"] for r in rows if r["min_e"] is not None]
    t1_wins = sum(1 for r in rows if r["winner"] in ("I", "I_only"))
    t2_wins = sum(1 for r in rows if r["winner"] in ("II", "II_only"))
    ties = sum(1 for r in rows if r["winner"] == "tie")
    cd_vals = [r["t2_cd"]["c"] * r["t2_cd"]["d"] for r in rows if r["t2_cd"] is not None]
    return {
        "count": n,
        "escaped": esc,
        "escape_rate": esc / n if n else 0.0,
        "e_I_found": len(e1s),
        "e_I_mean": round(statistics.mean(e1s), 2) if e1s else None,
        "e_I_median": round(statistics.median(e1s), 2) if e1s else None,
        "e_I_max": max(e1s) if e1s else None,
        "e_II_found": len(e2s),
        "e_II_mean": round(statistics.mean(e2s), 2) if e2s else None,
        "e_II_median": round(statistics.median(e2s), 2) if e2s else None,
        "e_II_max": max(e2s) if e2s else None,
        "min_e_mean": round(statistics.mean(mines), 2) if mines else None,
        "min_e_max": max(mines) if mines else None,
        "t1_beats_t2_frac": round(t1_wins / n, 3) if n else 0.0,
        "t1_wins": t1_wins,
        "t2_wins": t2_wins,
        "ties": ties,
        "cd_found": len(cd_vals),
        "cd_mean": round(statistics.mean(cd_vals), 2) if cd_vals else None,
        "cd_max": max(cd_vals) if cd_vals else None,
        "avg_elapsed_s": round(statistics.mean(r["elapsed_s"] for r in rows), 4) if rows else 0.0,
    }


def run_experiment_1(max_workers: int = 12) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    print("=" * 72)
    print("EXPERIMENT 1 (Route 6): CRT Adversarial Prime Breeding & Escape Anatomy")
    print("=" * 72)
    t_all = time.perf_counter()

    specs = [
        ("10^10", 10**10, 30, 30, 30, 600, 80, None, 29),
        ("10^13", 10**13, 20, 20, 20, 600, 80, None, 37),
        ("10^16", 10**16, 15, 15, 15, 600, 80, None, 41),
    ]

    breeding_meta: dict[str, Any] = {}
    tasks: list[tuple[int, str, str, int, int, int | None]] = []

    for label, scale, n_c0, n_a1, n_a2, e_max, cd_max, flim, q_max in specs:
        c0 = breed_baseline_primes(scale, n_c0, seed=101 + int(scale % 997))
        a1, m1 = breed_all_qr_primes(scale, n_a1, q_max=q_max, seed=202 + int(scale % 997))
        a2, m2 = breed_filter_killer_primes(scale, n_a2, q_max=q_max, seed=303 + int(scale % 997))
        breeding_meta[f"{label}_A1"] = m1
        breeding_meta[f"{label}_A2"] = m2
        for p in c0:
            tasks.append((p, label, "C0_baseline", e_max, cd_max, flim))
        for p in a1:
            tasks.append((p, label, "A1_all_qr", e_max, cd_max, flim))
        for p in a2:
            tasks.append((p, label, "A2_filter_killer", e_max, cd_max, flim))
        print(
            f"  Bred {label}: C0={len(c0)}, A1={len(a1)} (CRT q<={max(m1['crt_primes'])}, "
            f"mod {m1['modulus_digits']}d, 1modM={m1['one_mod_M_count']}), "
            f"A2={len(a2)} (CRT q<={max(m2['crt_primes'])}, mod {m2['modulus_digits']}d)"
        )

    # Group A3 (Extreme Scale): 10 Filter-Killer primes near 10^19
    a3_scale = 10**19
    a3, m3 = breed_filter_killer_primes(a3_scale, 10, q_max=43, seed=909)
    breeding_meta["10^19_A3"] = m3
    for p in a3:
        tasks.append((p, "10^19", "A3_extreme_killer", 400, 60, 200_000))
    print(
        f"  Bred 10^19 A3: {len(a3)} primes (CRT q<={max(m3['crt_primes'])}, "
        f"mod {m3['modulus_digits']}d)"
    )

    print(f"  Dispatching {len(tasks)} primes across {max_workers} worker processes...")
    with ProcessPoolExecutor(max_workers=max_workers) as pool:
        all_rows = list(pool.map(_dissect_single_prime, tasks))

    # Group summaries
    groups_summary: dict[str, Any] = {}
    for s_label in ("10^10", "10^13", "10^16", "10^19"):
        for g_label in ("C0_baseline", "A1_all_qr", "A2_filter_killer", "A3_extreme_killer"):
            sub = [r for r in all_rows if r["scale"] == s_label and r["group"] == g_label]
            if sub:
                key = f"{s_label}|{g_label}"
                groups_summary[key] = _summarize_group(sub)
                gs = groups_summary[key]
                print(
                    f"  [{key:24s}] esc={gs['escaped']}/{gs['count']} "
                    f"e_I(med/max)={gs['e_I_median']}/{gs['e_I_max']} "
                    f"e_II(med/max)={gs['e_II_median']}/{gs['e_II_max']} "
                    f"min_e(mean/max)={gs['min_e_mean']}/{gs['min_e_max']} "
                    f"T1>T2={gs['t1_beats_t2_frac']:.1%} "
                    f"cd(mean/max)={gs['cd_mean']}/{gs['cd_max']}"
                )

    # Top hardest individual primes (largest min_e, and largest e_II where T1 saved)
    by_min_e = sorted(
        [r for r in all_rows if r["min_e"] is not None],
        key=lambda r: -r["min_e"],
    )[:8]
    t1_saves = sorted(
        [r for r in all_rows if r["e_II"] is not None and r["e_I"] is not None and r["e_I"] < r["e_II"]],
        key=lambda r: -(r["e_II"] - r["e_I"]),
    )[:8]
    t2_misses = [r for r in all_rows if r["e_II"] is None]

    print(f"  Completed Experiment 1 in {time.perf_counter() - t_all:.2f}s "
          f"(unresolved={sum(1 for r in all_rows if not r['escaped'])}, e_II_none={len(t2_misses)})")
    return {
        "breeding_meta": breeding_meta,
        "groups_summary": groups_summary,
        "hardest_by_min_e": by_min_e,
        "biggest_t1_rescues": t1_saves,
        "e_II_none_count": len(t2_misses),
        "e_II_none_samples": t2_misses[:10],
        "total_elapsed_s": round(time.perf_counter() - t_all, 2),
    }, all_rows


def _run_single_lll(args: tuple[int, int, int, int, int, bool]) -> dict[str, Any]:
    p, c, d, u, v, do_blind = args
    metrics = compute_coppersmith_metrics(p, c, d, u, v)
    b_big = int(metrics["b_big"])
    X = max(4, 2 * b_big)
    res_33 = lll_recover_type2(p, c, d, X=X, m=3, t=3)
    res_44 = None
    if not res_33["recovered"]:
        res_44 = lll_recover_type2(p, c, d, X=X, m=4, t=4)
    blind = lll_blind_grid_search(p, c, d, m=3, t=3) if do_blind else None
    return {
        "p": str(p),
        "p_digits": len(str(p)),
        "c": c,
        "d": d,
        "cd": c * d,
        "u": str(u),
        "v": str(v),
        "beta": round(metrics["beta"], 4),
        "rho": round(metrics["rho"], 4),
        "within_coppersmith": metrics["within_coppersmith"],
        "M_over_N_thresh": round(metrics["M_over_N_thresh"], 4),
        "m3t3_recovered": res_33["recovered"],
        "m3t3_minkowski": float(res_33["minkowski_ratio"]),
        "m3t3_trivial_power": bool(res_33.get("shortest_is_trivial_power", False)),
        "m3t3_row": res_33["row_idx"],
        "m4t4_recovered": res_44["recovered"] if res_44 else None,
        "m4t4_minkowski": float(res_44["minkowski_ratio"]) if res_44 else None,
        "blind_recovered": blind["recovered"] if blind else None,
        "blind_tries": blind["grid_tries"] if blind else None,
    }


def run_experiment_2(all_rows: list[dict[str, Any]], max_workers: int = 12) -> dict[str, Any]:
    print("\n" + "=" * 72)
    print("EXPERIMENT 2 (Route 5): Exact Coppersmith / LLL Lattice Recovery")
    print("=" * 72)
    t_all = time.perf_counter()

    # Mandatory self-test on p = 73
    st = lll_recover_type2(p=73, c=3, d=1, X=25, m=3, t=3)
    assert st["recovered"] and (st["x"], st["y"], st["z"]) == (20, 219, 4380)
    print(f"  Self-test p=73 (c=3, d=1, X=25): RECOVERED {(st['x'], st['y'], st['z'])}, "
          f"minkowski={st['minkowski_ratio']:.4f}")

    # Pick up to 24 Type II (c, d) hits from adversarial primes across 10^10, 10^13, 10^16
    selected: list[dict[str, Any]] = []
    for scale in ("10^10", "10^13", "10^16"):
        pool = [
            r for r in all_rows
            if r["scale"] == scale
            and r["group"] in ("A1_all_qr", "A2_filter_killer")
            and r["t2_cd"] is not None
        ]
        # Prefer diverse rho values (mix of easy small-b and harder large-b)
        scored = []
        for r in pool:
            cdh = r["t2_cd"]
            m = compute_coppersmith_metrics(int(r["p"]), cdh["c"], cdh["d"], cdh["u"], cdh["v"])
            scored.append((m["rho"], r))
        scored.sort(key=lambda t: t[0])
        # Take 4 smallest rho + 4 largest rho per scale (up to 8 per scale)
        pick = scored[:4] + scored[-4:] if len(scored) > 8 else scored
        seen_p: set[str] = set()
        for _, r in pick:
            if r["p"] not in seen_p:
                seen_p.add(r["p"])
                selected.append(r)

    tasks: list[tuple[int, int, int, int, int, bool]] = []
    for idx, r in enumerate(selected):
        cdh = r["t2_cd"]
        # Run blind grid search on first 6 smaller/diverse cases for speed
        do_blind = (r["scale"] == "10^10" and idx < 6)
        tasks.append((int(r["p"]), cdh["c"], cdh["d"], cdh["u"], cdh["v"], do_blind))

    with ProcessPoolExecutor(max_workers=max_workers) as pool:
        lll_rows = list(pool.map(_run_single_lll, tasks))

    in_bound = [r for r in lll_rows if r["within_coppersmith"]]
    out_bound = [r for r in lll_rows if not r["within_coppersmith"]]
    in_rec = sum(1 for r in in_bound if r["m3t3_recovered"] or r["m4t4_recovered"])
    out_rec = sum(1 for r in out_bound if r["m3t3_recovered"] or r["m4t4_recovered"])
    blind_tested = [r for r in lll_rows if r["blind_recovered"] is not None]
    blind_ok = sum(1 for r in blind_tested if r["blind_recovered"])

    for r in lll_rows:
        rec_flag = "OK(3,3)" if r["m3t3_recovered"] else ("OK(4,4)" if r["m4t4_recovered"] else "FAIL")
        blind_str = "" if r["blind_recovered"] is None else f" blind={r['blind_recovered']}({r['blind_tries']}t)"
        print(
            f"  p({r['p_digits']:2d}d) cd={r['cd']:2d}({r['c']},{r['d']}) "
            f"beta={r['beta']:.3f} rho={r['rho']:.3f} ({'IN ' if r['within_coppersmith'] else 'OUT'}) "
            f"-> {rec_flag:7s} mink={r['m3t3_minkowski']:.2e} "
            f"triv={( 'Y' if r['m3t3_trivial_power'] else 'N' )}{blind_str}"
        )

    print(
        f"  Summary: rho<1 recovered {in_rec}/{len(in_bound)}, "
        f"rho>=1 recovered {out_rec}/{len(out_bound)}, "
        f"blind grid {blind_ok}/{len(blind_tested)} "
        f"in {time.perf_counter() - t_all:.2f}s"
    )
    return {
        "self_test_p73": st,
        "cases_total": len(lll_rows),
        "rho_lt_1_total": len(in_bound),
        "rho_lt_1_recovered": in_rec,
        "rho_ge_1_total": len(out_bound),
        "rho_ge_1_recovered": out_rec,
        "blind_tested": len(blind_tested),
        "blind_recovered": blind_ok,
        "rows": lll_rows,
        "total_elapsed_s": round(time.perf_counter() - t_all, 2),
    }


def run_experiment_3() -> dict[str, Any]:
    print("\n" + "=" * 72)
    print("EXPERIMENT 3 (Route 1): Full-Interval Sum-Product & Complementarity")
    print("=" * 72)
    t_all = time.perf_counter()
    res = run_sumprod_experiment(lo=20_000, hi=120_000, count=30)
    bs = res["baseline_summary"]
    hs = res["hard_summary"]
    print(
        f"  Baseline (n={bs['count']}, p in [{bs['p_min']},{bs['p_max']}]): "
        f"f_II mean={bs['f_II_mean']:.2f} med={bs['f_II_median']:.1f} min={bs['f_II_min']} "
        f"zero={bs['f_II_zero_count']} actual/E_rand={bs['collision_ratio_mean']:.3f} "
        f"pos<=0.25={bs['rel_pos_frac_le_025']:.1%}"
    )
    print(
        f"  Hard     (n={hs['count']}, p in [{hs['p_min']},{hs['p_max']}]): "
        f"f_II mean={hs['f_II_mean']:.2f} med={hs['f_II_median']:.1f} min={hs['f_II_min']} "
        f"zero={hs['f_II_zero_count']} actual/E_rand={hs['collision_ratio_mean']:.3f} "
        f"pos<=0.25={hs['rel_pos_frac_le_025']:.1%}"
    )
    print(f"  Bottom-10% / f_II==0 rescues (thresh f_II<={res['bottom_thresh_f_II']}):")
    for rc in res["rescues"]:
        print(
            f"    [{rc['group']:8s}] p={rc['p']:6d} f_II={rc['f_II']:2d} "
            f"min_e_II={str(rc['min_e_II']):>5s} -> Type I rescue e_I={rc['min_e_I']}"
        )
    res["total_elapsed_s"] = round(time.perf_counter() - t_all, 2)
    print(f"  Completed Experiment 3 in {res['total_elapsed_s']:.2f}s")
    return res


def main() -> None:
    t0 = time.perf_counter()
    workers = min(12, os.cpu_count() or 4)
    exp1, all_rows = run_experiment_1(max_workers=workers)
    exp2 = run_experiment_2(all_rows, max_workers=workers)
    exp3 = run_experiment_3()

    from es_paths import data_dir
    out_path = data_dir(Path(__file__).resolve().parent) / "results.json"
    payload = {
        "meta": {
            "workers": workers,
            "total_elapsed_s": round(time.perf_counter() - t0, 2),
        },
        "experiment_1_crt_adversarial": exp1,
        "experiment_2_lll_lattice": exp2,
        "experiment_3_sum_product": exp3,
    }
    out_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")
    print("\n" + "=" * 72)
    print(f"ALL EXPERIMENTS COMPLETE in {payload['meta']['total_elapsed_s']:.2f}s")
    print(f"Saved results to: {out_path}")
    print("=" * 72)


if __name__ == "__main__":
    main()
