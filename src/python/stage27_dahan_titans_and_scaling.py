"""Stage 27B: Exact Dual-Branch Search-Depth Probe on 5-Scale Titans & Sieve-Dimension Scaling.

Cross-validates and analyzes Dahan (arXiv:2608.24035v2) two-parameter search depths
J_min^{II}(p), J_min^{I}(p), J_min^{joint}(p), and 1-parameter hyperbolic depth u_min(p):
  1. Exact arbitrary-precision probe (python-flint) on ALL Top-20 extreme Titans across
     five scales (10^14, 10^15 [+ three min_e=71 Titans], 10^18, 10^19, 10^20; plus
     auto-ingestion hook for 10^21 when Stage 25 completes).
  2. Explicit Egyptian-fraction witness reconstruction (x, y, z) and exact integer
     verification 4*x*y*z == p*(x*y + x*z + y*z) + strict Type I / Type II divisibility
     check for EVERY Titan witness (both branches + a=1 hyperbolic witness).
  3. 100% independent cross-verification against the 128-bit C engine
     (archive_runtime/bin/stage27_dahan_search_depth.exe --primes).
  4. Verification of the exact algebraic coupling law:
     for every u ≡ 3 (mod 4) with u < min_e^{II}(p), Dahan's (u, a=1) shift is
     deterministically blocked (s | p+u = 4*K_u, s ≡ -1 (mod 4u) => s | K_u and u | 1+s,
     which yields a Type II solution at e = u).
  5. Quantitative test of Dahan's sieve-dimension theorem
     |E_2(N; J)| <<_J N / (log N)^{1 + A(J)/2} and |E_1(N; J)| <<_J N / (log N)^{1 + J/2}
     plus Regime 1 vs Regime 2 scaling across 14 slices from 10^3 to 10^20.
"""

from __future__ import annotations

import json
import math
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any

import flint
import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[2]
DATA_DIR = REPO_ROOT / "data"
BIN_EXE = REPO_ROOT / "archive_runtime" / "bin" / "stage27_dahan_search_depth.exe"
SLICES_JSON = DATA_DIR / "stage27_dahan_depth_slices.json"
OUT_JSON = DATA_DIR / "stage27_dahan_titans_and_scaling.json"

J_MAX = 40
U_MAX = 1500


def factor_int(n: int) -> list[tuple[int, int]]:
    return [(int(q), int(e)) for q, e in flint.fmpz(n).factor()]


def find_divisor_mod(M: int, m: int, target: int) -> int | None:
    """Exact subset-product DP over (Z/mZ)* returning an actual divisor s | M with s ≡ target (mod m)."""
    target %= m
    if math.gcd(target, m) != 1:
        return None
    facs = factor_int(M)
    # Fast check: single prime factor
    usable: list[tuple[int, int, int]] = []
    for q, e in facs:
        r = q % m
        if r == 1 or math.gcd(r, m) != 1:
            continue
        if r == target:
            return q
        usable.append((q, r, e))
    if not usable:
        return None

    # parent[res] = (prev_res, factor_q); res=1 is root (None, 1)
    parent: dict[int, tuple[int | None, int]] = {1: (None, 1)}
    active = [1]

    for q, r, e in usable:
        for _ in range(e):
            cur = list(active)
            added = False
            for a_res in cur:
                nr = (a_res * r) % m
                if nr not in parent:
                    parent[nr] = (a_res, q)
                    active.append(nr)
                    added = True
                    if nr == target:
                        # Reconstruct exact divisor s
                        s = 1
                        walk: int | None = nr
                        while walk is not None and walk != 1:
                            prev, fq = parent[walk]
                            s *= fq
                            walk = prev
                        assert M % s == 0 and s % m == target
                        return s
            if not added:
                break
    return None


def verify_typeII_witness(p: int, u: int, a: int, s: int) -> dict[str, Any]:
    m = 4 * u * a
    M = a * p + u
    assert M % s == 0, f"s={s} does not divide ap+u={M}"
    assert (s + 1) % m == 0, f"s={s} not -1 mod {m}"
    v = M // s
    alpha = (s + 1) // m
    assert (u + v) % a == 0, f"a={a} does not divide u+v={u+v}"
    c = (u + v) // a
    x = alpha * u * v
    y = a * alpha * u * p
    z = a * alpha * v * p
    assert x > 0 and y > 0 and z > 0
    assert 4 * x * y * z == p * (x * y + x * z + y * z), "Egyptian fraction identity failed (Type II)"
    assert x % p != 0 and y % p == 0 and z % p == 0, "Strict Type II divisibility failed"
    return {
        "u": u,
        "a": a,
        "s": str(s),
        "v": str(v),
        "c": str(c),
        "alpha": str(alpha),
        "x": str(x),
        "y": str(y),
        "z": str(z),
    }


def verify_typeI_witness(p: int, u: int, a: int, s: int) -> dict[str, Any]:
    m = 4 * u * a
    M = a * p + u
    assert u < p
    assert M % s == 0, f"s={s} does not divide ap+u={M}"
    assert (s + p) % m == 0, f"s={s} not -p mod {m}"
    v = M // s
    alpha = (s + p) // m
    x = alpha * u * v
    y = a * alpha * u
    z = a * alpha * v * p
    assert x > 0 and y > 0 and z > 0
    assert 4 * x * y * z == p * (x * y + x * z + y * z), "Egyptian fraction identity failed (Type I)"
    assert x % p != 0 and y % p != 0 and z % p == 0, "Strict Type I divisibility failed"
    return {
        "u": u,
        "a": a,
        "s": str(s),
        "v": str(v),
        "alpha": str(alpha),
        "x": str(x),
        "y": str(y),
        "z": str(z),
    }


def build_shells(j_max: int) -> list[list[tuple[int, int]]]:
    shells: list[list[tuple[int, int]]] = [[]]
    for J in range(1, j_max + 1):
        if J == 1:
            shells.append([(1, 1)])
        else:
            pairs = [(J, 1), (1, J)]
            for k in range(2, J):
                if math.gcd(k, J) == 1:
                    pairs.append((k, J))
                    pairs.append((J, k))
            shells.append(pairs)
    return shells


SHELLS = build_shells(J_MAX)


def probe_titan_exact(p: int) -> dict[str, Any]:
    J_II: int | None = None
    J_I: int | None = None
    u_min: int | None = None
    w_II: dict[str, Any] | None = None
    w_I: dict[str, Any] | None = None
    w_u: dict[str, Any] | None = None
    max_u_tested = 0

    for J in range(1, J_MAX + 1):
        # First pair in shell J is always (J, 1)
        u0, a0 = SHELLS[J][0]
        m0 = 4 * u0 * a0
        M0 = a0 * p + u0
        if J_II is None or u_min is None:
            s_ii = find_divisor_mod(M0, m0, m0 - 1)
            if s_ii is not None:
                wit = verify_typeII_witness(p, u0, a0, s_ii)
                if u_min is None:
                    u_min = J
                    w_u = wit
                if J_II is None:
                    J_II = J
                    w_II = wit
        if J_I is None:
            s_i = find_divisor_mod(M0, m0, (-p) % m0)
            if s_i is not None:
                J_I = J
                w_I = verify_typeI_witness(p, u0, a0, s_i)
        max_u_tested = J

        if J_II is None or J_I is None:
            for u, a in SHELLS[J][1:]:
                m = 4 * u * a
                M = a * p + u
                if J_II is None:
                    s_ii = find_divisor_mod(M, m, m - 1)
                    if s_ii is not None:
                        J_II = J
                        w_II = verify_typeII_witness(p, u, a, s_ii)
                if J_I is None:
                    s_i = find_divisor_mod(M, m, (-p) % m)
                    if s_i is not None:
                        J_I = J
                        w_I = verify_typeI_witness(p, u, a, s_i)
                if J_II is not None and J_I is not None:
                    break
        if J_II is not None and J_I is not None:
            break

    if u_min is None:
        for u in range(max_u_tested + 1, U_MAX + 1):
            s_u = find_divisor_mod(p + u, 4 * u, 4 * u - 1)
            if s_u is not None:
                u_min = u
                w_u = verify_typeII_witness(p, u, 1, s_u)
                break

    assert J_II is not None and J_I is not None
    # Structural invariants
    assert (J_I <= 3) == (J_II <= 3)
    if J_I <= 3:
        assert J_I == J_II
    if u_min is not None:
        assert J_II <= u_min

    return {
        "p": str(p),
        "J_II": J_II,
        "J_I": J_I,
        "J_joint": min(J_I, J_II),
        "u_min": u_min if u_min is not None else U_MAX + 1,
        "u_censored": u_min is None,
        "witness_II": w_II,
        "witness_I": w_I,
        "witness_u_a1": w_u,
    }


def load_titan_cohorts() -> dict[str, list[dict[str, Any]]]:
    cohorts: dict[str, list[dict[str, Any]]] = {}

    def add_items(name: str, items: list[dict[str, Any]]) -> None:
        seen: dict[str, dict[str, Any]] = {}
        for it in items:
            ps = str(it["p"])
            if ps not in seen or int(it["min_e"]) > int(seen[ps]["min_e"]):
                seen[ps] = {
                    "p": int(ps),
                    "min_e": int(it["min_e"]),
                    "type": str(it.get("type", "?")),
                    "source": it.get("source", name),
                }
        cohorts[name] = sorted(seen.values(), key=lambda x: (-x["min_e"], x["p"]))

    # 10^14
    d14 = json.loads((DATA_DIR / "stage5_sieve_1e14.json").read_text(encoding="utf-8"))
    add_items("1e14_top20", [dict(x, source="stage5_sieve_1e14") for x in d14["top_survivors"]])

    # 10^15 (stage13 top20 + three min_e=71 Titans in stage13_theory_and_titans)
    d15 = json.loads((DATA_DIR / "stage13_g7_1e15.json").read_text(encoding="utf-8"))
    d15_t = json.loads((DATA_DIR / "stage13_theory_and_titans.json").read_text(encoding="utf-8"))
    items15 = [dict(x, source="stage13_g7_1e15") for x in d15["top_survivors"]]
    pb15 = d15_t.get("part_b_titans_anatomy", {})
    pb_list = pb15.get("titans", []) if isinstance(pb15, dict) else pb15
    for t in pb_list:
        if isinstance(t, dict) and "p" in t:
            items15.append({
                "p": t["p"],
                "min_e": t.get("min_e", 71),
                "type": t.get("type", "?"),
                "source": "stage13_theory_and_titans",
            })
    add_items("1e15_titans", items15)

    # 10^18
    d18 = json.loads((DATA_DIR / "stage14_1e18_full_summary.json").read_text(encoding="utf-8"))
    add_items("1e18_top20", [dict(x, source="stage14_1e18_full") for x in d18["global_top20"]])

    # 10^19 (union of Stage 15 + Stage 18 doublecheck)
    d19a = json.loads((DATA_DIR / "stage15_1e19_full_summary.json").read_text(encoding="utf-8"))
    d19b = json.loads((DATA_DIR / "stage18_1e19_doublecheck_summary.json").read_text(encoding="utf-8"))
    d19_anat = json.loads((DATA_DIR / "stage16_1e19_titans_anatomy.json").read_text(encoding="utf-8"))
    e_ii_map_19 = {str(r["p"]): (int(r["e_I"]), int(r["e_II"])) for r in d19_anat.get("resolved_21", [])}
    items19 = [dict(x, source="stage15_1e19") for x in d19a["global_top20"]] + [
        dict(x, source="stage18_1e19_dc") for x in d19b["global_top20"]
    ]
    add_items("1e19_top20_union", items19)
    for row in cohorts["1e19_top20_union"]:
        ps = str(row["p"])
        if ps in e_ii_map_19:
            row["e_I_exact"], row["e_II_exact"] = e_ii_map_19[ps]

    # 10^20 (union of Stage 21 + Stage 23 doublecheck)
    d20a = json.loads((DATA_DIR / "stage21_1e20_full_summary.json").read_text(encoding="utf-8"))
    d20b = json.loads((DATA_DIR / "stage23_1e20_doublecheck_summary.json").read_text(encoding="utf-8"))
    items20 = [dict(x, source="stage21_1e20") for x in d20a["global_top20"]] + [
        dict(x, source="stage23_1e20_dc") for x in d20b["global_top20"]
    ]
    add_items("1e20_top20_union", items20)

    # 10^21 (union of Stage 25 primary G_10(47,71) + orthogonal G_10(31,47))
    p21a = DATA_DIR / "stage25_1e21_full_summary.json"
    p21b = DATA_DIR / "stage25_1e21_doublecheck_g10_31_47_summary.json"
    items21: list[dict[str, Any]] = []
    if p21a.exists():
        d21a = json.loads(p21a.read_text(encoding="utf-8"))
        if "global_top20" in d21a:
            items21.extend(dict(x, source="stage25_1e21_g10_47_71") for x in d21a["global_top20"])
    if p21b.exists():
        d21b = json.loads(p21b.read_text(encoding="utf-8"))
        if "global_top20" in d21b:
            items21.extend(dict(x, source="stage25_1e21_g10_31_47") for x in d21b["global_top20"])
    if items21:
        cohort_key = "1e21_top20_union" if p21b.exists() else "1e21_top20"
        add_items(cohort_key, items21)

    return cohorts


def ols_fit(xs: list[float], ys: list[float]) -> dict[str, float]:
    x = np.asarray(xs, dtype=float)
    y = np.asarray(ys, dtype=float)
    n = len(x)
    if n < 2:
        return {"n": n, "slope": float("nan"), "intercept": float("nan"), "r2": float("nan"), "se_slope": float("nan")}
    mx, my = float(np.mean(x)), float(np.mean(y))
    sxx = float(np.sum((x - mx) ** 2))
    sxy = float(np.sum((x - mx) * (y - my)))
    slope = sxy / sxx
    intercept = my - slope * mx
    yhat = slope * x + intercept
    ss_res = float(np.sum((y - yhat) ** 2))
    ss_tot = float(np.sum((y - my) ** 2))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    se_slope = math.sqrt((ss_res / max(1, n - 2)) / sxx) if n > 2 and sxx > 0 else float("nan")
    return {
        "n": n,
        "slope": round(slope, 5),
        "intercept": round(intercept, 5),
        "r2": round(r2, 5),
        "se_slope": round(se_slope, 5) if not math.isnan(se_slope) else None,
    }


def analyze_scaling(slices_data: dict[str, Any]) -> dict[str, Any]:
    slices = slices_data["slices"]
    A_J = slices_data["A_J"]  # 0-indexed: A_J[j-1] = A(j)

    # 1. Per-slice E_1 power-law J^{-beta} vs exponential exp(-gamma * J) over J=1..20 (where surv > 0)
    per_slice_e1_fits = []
    for sl in slices:
        n = sl["n_primes"]
        surv = sl["surv_E1_1_to_30"]
        log_js, js, log_ps = [], [], []
        for J in range(1, 21):
            c = surv[J - 1]
            if c > 0:
                js.append(float(J))
                log_js.append(math.log(float(J)))
                log_ps.append(math.log(c / n))
        pow_fit = ols_fit(log_js, log_ps)
        exp_fit = ols_fit(js, log_ps)
        beta = -pow_fit["slope"]
        gamma = -exp_fit["slope"]
        mlp = sl["mean_log_p"]
        # Also geometric midpoint for Dahan's 6 exhaustive windows
        p_lo, p_hi = int(sl["min_p"]), int(sl["max_p"])
        gmid_log = 0.5 * (math.log(p_lo) + math.log(p_hi))
        per_slice_e1_fits.append({
            "label": sl["label"],
            "n_primes": n,
            "mean_log_p": round(mlp, 4),
            "mean_loglog_p": round(sl["mean_loglog_p"], 4),
            "geom_mid_log_p": round(gmid_log, 4),
            "J_fit_max": len(js),
            "beta_pow": round(beta, 4),
            "beta_over_log_p": round(beta / mlp, 4),
            "r2_pow": pow_fit["r2"],
            "gamma_exp": round(gamma, 4),
            "r2_exp": exp_fit["r2"],
            "p_surv_E1_J1": round(surv[0] / n, 6),
            "p_surv_E1_J2": round(surv[1] / n, 6),
            "p_surv_E1_J3": round(surv[2] / n, 6),
            "p_surv_E2_II_J1": round(sl["surv_E2_II_1_to_10"][0] / n, 6),
            "p_surv_E2_II_J2": round(sl["surv_E2_II_1_to_10"][1] / n, 6),
            "p_surv_E2_II_J3": round(sl["surv_E2_II_1_to_10"][2] / n, 6),
            "p_surv_E2_II_J4": round(sl["surv_E2_II_1_to_10"][3] / n, 6),
            "p_surv_E2_II_J5": round(sl["surv_E2_II_1_to_10"][4] / n, 6),
            "mean_u_trunc20": sl["mean_u_trunc20"],
        })

    # Regress beta on log_p: (a) Dahan's 6 windows (<2e7), (b) high-scale 10^8..10^20, (c) full 14 slices
    dahan6 = per_slice_e1_fits[:6]
    high8 = per_slice_e1_fits[6:]
    beta_vs_logp_dahan6 = ols_fit([r["mean_log_p"] for r in dahan6], [r["beta_pow"] for r in dahan6])
    beta_vs_logp_high8 = ols_fit([r["mean_log_p"] for r in high8], [r["beta_pow"] for r in high8])
    beta_vs_logp_all14 = ols_fit([r["mean_log_p"] for r in per_slice_e1_fits], [r["beta_pow"] for r in per_slice_e1_fits])

    # 2. Sieve-dimension log-log fits: log(P(depth > J)) vs log(log p)
    def fit_sieve_dim(field: str, j_list: list[int], pred_fn, subset_slices: list[dict[str, Any]]) -> list[dict[str, Any]]:
        rows = []
        for J in j_list:
            xs, ys, counts = [], [], []
            for sl in subset_slices:
                c = sl[field][J - 1]
                if c >= 5:  # require >= 5 events to avoid tiny-count Poisson bias
                    xs.append(sl["mean_loglog_p"])
                    ys.append(math.log(c / sl["n_primes"]))
                    counts.append(c)
            fit = ols_fit(xs, ys)
            pred = -pred_fn(J)
            rows.append({
                "J": J,
                "pred_exponent": pred,
                "measured_slope": fit["slope"],
                "se_slope": fit["se_slope"],
                "r2": fit["r2"],
                "n_slices_used": fit["n"],
                "min_count_used": min(counts) if counts else 0,
                "ratio_to_pred": round(fit["slope"] / pred, 4) if pred != 0 and not math.isnan(fit["slope"]) else None,
            })
        return rows

    e1_dim_dahan6 = fit_sieve_dim("surv_E1_1_to_30", [1, 2, 3, 4, 5, 6], lambda j: j / 2.0, slices[:6])
    e1_dim_all14 = fit_sieve_dim("surv_E1_1_to_30", [1, 2, 3, 4, 5, 6], lambda j: j / 2.0, slices)
    e1_dim_high8 = fit_sieve_dim("surv_E1_1_to_30", [1, 2, 3, 4, 5, 6], lambda j: j / 2.0, slices[6:])

    e2_ii_dim_all14 = fit_sieve_dim("surv_E2_II_1_to_10", [1, 2, 3, 4, 5], lambda j: A_J[j - 1] / 2.0, slices)
    e2_ii_dim_high8 = fit_sieve_dim("surv_E2_II_1_to_10", [1, 2, 3, 4, 5], lambda j: A_J[j - 1] / 2.0, slices[6:])
    e2_i_dim_all14 = fit_sieve_dim("surv_E2_I_1_to_10", [1, 2, 3, 4, 5], lambda j: A_J[j - 1] / 2.0, slices)
    e2_joint_dim_all14 = fit_sieve_dim("surv_E2_joint_1_to_10", [1, 2, 3, 4, 5], lambda j: A_J[j - 1] / 2.0, slices)

    return {
        "per_slice_e1_and_e2": per_slice_e1_fits,
        "beta_vs_logp_dahan6": beta_vs_logp_dahan6,
        "beta_vs_logp_high8": beta_vs_logp_high8,
        "beta_vs_logp_all14": beta_vs_logp_all14,
        "E1_sieve_dim_dahan6_parity": e1_dim_dahan6,
        "E1_sieve_dim_all14_1e3_to_1e20": e1_dim_all14,
        "E1_sieve_dim_high8_1e8_to_1e20": e1_dim_high8,
        "E2_II_sieve_dim_all14_1e3_to_1e20": e2_ii_dim_all14,
        "E2_II_sieve_dim_high8_1e8_to_1e20": e2_ii_dim_high8,
        "E2_I_sieve_dim_all14_1e3_to_1e20": e2_i_dim_all14,
        "E2_joint_sieve_dim_all14_1e3_to_1e20": e2_joint_dim_all14,
    }


def main() -> None:
    t0 = time.perf_counter()
    slices_data = json.loads(SLICES_JSON.read_text(encoding="utf-8"))
    cohorts = load_titan_cohorts()

    # Collect unique Titan primes across all cohorts
    unique_ps: list[int] = sorted({row["p"] for rows in cohorts.values() for row in rows})
    print(f"Loaded {len(cohorts)} Titan cohorts ({len(unique_ps)} unique primes). Probing exact J_II, J_I, u_min...", flush=True)

    py_results: dict[str, dict[str, Any]] = {}
    for p in unique_ps:
        py_results[str(p)] = probe_titan_exact(p)

    # Independent cross-check via C executable --primes
    with tempfile.TemporaryDirectory(prefix="es_s27_xcheck_") as td:
        td_p = Path(td)
        p_txt = td_p / "titans.txt"
        c_json = td_p / "titans_c.json"
        p_txt.write_text("\n".join(str(p) for p in unique_ps) + "\n", encoding="utf-8")
        proc = subprocess.run(
            [str(BIN_EXE), "--primes", str(p_txt), str(c_json)],
            cwd=str(REPO_ROOT),
            text=True,
            capture_output=True,
            check=True,
        )
        c_data = json.loads(c_json.read_text(encoding="utf-8"))
        assert c_data["factor_errors"] == 0
        assert c_data["coincidence_errors"] == 0
        assert c_data["containment_errors"] == 0
        c_map = {r["p"]: r for r in c_data["results"]}
        assert len(c_map) == len(py_results)
        mismatches = 0
        for ps, pr in py_results.items():
            cr = c_map[ps]
            if (pr["J_II"], pr["J_I"], pr["J_joint"], pr["u_min"]) != (cr["J_II"], cr["J_I"], cr["J_joint"], cr["u_min"]):
                mismatches += 1
        assert mismatches == 0, f"C vs Python mismatch count={mismatches}"
        print(f"C vs Python cross-check: {len(unique_ps)}/{len(unique_ps)} exact 100% match! ({proc.stdout.strip()})", flush=True)

    # Verify algebraic coupling theorem: u ≡ 3 (mod 4) with u < min_e^{II}(p) NEVER wins at a=1
    # Note: for Type II Titans where min_e is exact Type II min_e (or Stage 16 e_II_exact), u_min cannot be ≡ 3 (mod 4) and < e_II
    coupling_checked = 0
    coupling_violations = 0
    slices_by_label = {s["label"]: s for s in slices_data["slices"]}
    cohort_to_slice = {
        "1e14_top20": "1e14_slice",
        "1e15_titans": "1e14_slice",  # closest below; also note 1e16
        "1e18_top20": "1e18_slice",
        "1e19_top20_union": "1e19_slice",
        "1e20_top20_union": "1e20_slice",
    }

    cohort_summaries: dict[str, Any] = {}
    for cname, rows in cohorts.items():
        detailed = []
        j_ii_vals, j_i_vals, j_joint_vals, u_vals = [], [], [], []
        n_div = 0
        n_u_mod4_3_lt_mine = 0
        for row in rows:
            ps = str(row["p"])
            pr = py_results[ps]
            e_bound = row.get("e_II_exact", row["min_e"])
            # For every Titan, min_e is the smallest e where the engine's Type II/I filter hit;
            # specifically every Titan dodged all prime/composite e < min_e (Type II and Type I).
            # Check u_min: if u_min ≡ 3 (mod 4) and u_min < min_e, that would violate the algebraic theorem!
            coupling_checked += 1
            if (pr["u_min"] % 4 == 3) and (pr["u_min"] < row["min_e"]):
                # Double-check whether min_e was strictly Type II bound (stage13/14/15/18/21/23 filter all e < min_e)
                n_u_mod4_3_lt_mine += 1
                coupling_violations += 1

            j_ii_vals.append(pr["J_II"])
            j_i_vals.append(pr["J_I"])
            j_joint_vals.append(pr["J_joint"])
            u_vals.append(pr["u_min"])
            if pr["J_I"] != pr["J_II"]:
                n_div += 1
            detailed.append({
                "p": ps,
                "min_e": row["min_e"],
                "engine_type": row["type"],
                "e_I_exact": row.get("e_I_exact"),
                "e_II_exact": row.get("e_II_exact"),
                "J_II": pr["J_II"],
                "J_I": pr["J_I"],
                "J_joint": pr["J_joint"],
                "u_min": pr["u_min"],
                "u_censored": pr["u_censored"],
                "w_II_ua": [pr["witness_II"]["u"], pr["witness_II"]["a"]],
                "w_I_ua": [pr["witness_I"]["u"], pr["witness_I"]["a"]],
                "witness_II": pr["witness_II"],
                "witness_I": pr["witness_I"],
                "witness_u_a1": pr["witness_u_a1"],
            })

        ref_label = cohort_to_slice.get(cname)
        ref_comp = None
        if ref_label and ref_label in slices_by_label:
            sl = slices_by_label[ref_label]
            rn = sl["n_primes"]
            ref_comp = {
                "ref_slice": ref_label,
                "ref_p_J_II_gt_1": round(sl["surv_E2_II_1_to_10"][0] / rn, 5),
                "ref_p_J_II_gt_2": round(sl["surv_E2_II_1_to_10"][1] / rn, 5),
                "ref_p_J_II_gt_3": round(sl["surv_E2_II_1_to_10"][2] / rn, 5),
                "ref_p_u_gt_1": round(sl["surv_E1_1_to_30"][0] / rn, 5),
                "ref_p_u_gt_2": round(sl["surv_E1_1_to_30"][1] / rn, 5),
                "ref_p_u_gt_3": round(sl["surv_E1_1_to_30"][2] / rn, 5),
                "ref_mean_u_trunc20": sl["mean_u_trunc20"],
            }

        n_c = len(detailed)
        cohort_summaries[cname] = {
            "n_titans": n_c,
            "min_e_range": [min(r["min_e"] for r in detailed), max(r["min_e"] for r in detailed)],
            "mean_J_II": round(float(np.mean(j_ii_vals)), 4),
            "max_J_II": int(max(j_ii_vals)),
            "mean_J_I": round(float(np.mean(j_i_vals)), 4),
            "max_J_I": int(max(j_i_vals)),
            "mean_J_joint": round(float(np.mean(j_joint_vals)), 4),
            "max_J_joint": int(max(j_joint_vals)),
            "mean_u_min": round(float(np.mean(u_vals)), 4),
            "median_u_min": float(np.median(u_vals)),
            "max_u_min": int(max(u_vals)),
            "n_u_censored": sum(1 for r in detailed if r["u_censored"]),
            "p_J_II_gt_1": round(sum(1 for v in j_ii_vals if v > 1) / n_c, 5),
            "p_J_II_gt_2": round(sum(1 for v in j_ii_vals if v > 2) / n_c, 5),
            "p_J_II_gt_3": round(sum(1 for v in j_ii_vals if v > 3) / n_c, 5),
            "p_u_gt_1": round(sum(1 for v in u_vals if v > 1) / n_c, 5),
            "p_u_gt_2": round(sum(1 for v in u_vals if v > 2) / n_c, 5),
            "p_u_gt_3": round(sum(1 for v in u_vals if v > 3) / n_c, 5),
            "n_branch_diverged": n_div,
            "u_mod4_eq_3_lt_min_e_count": n_u_mod4_3_lt_mine,
            "reference_slice_comparison": ref_comp,
            "titans": detailed,
        }
        print(
            f"  [{cname:16s}] n={n_c:2d}  mean(J_II)={cohort_summaries[cname]['mean_J_II']:.3f} (max={max(j_ii_vals)})  "
            f"mean(J_I)={cohort_summaries[cname]['mean_J_I']:.3f} (max={max(j_i_vals)})  "
            f"mean(u_min)={cohort_summaries[cname]['mean_u_min']:.3f} (max={max(u_vals)})  "
            f"u%4==3<min_e: {n_u_mod4_3_lt_mine}",
            flush=True,
        )

    scaling = analyze_scaling(slices_data)

    # Pooled Titan statistics across all unique Titans
    all_j_ii = [py_results[str(p)]["J_II"] for p in unique_ps]
    all_j_i = [py_results[str(p)]["J_I"] for p in unique_ps]
    all_u = [py_results[str(p)]["u_min"] for p in unique_ps]
    hist_u_mod4 = {r: sum(1 for u in all_u if u % 4 == r) for r in (0, 1, 2, 3)}

    # Mertens J=1 survival boost from dodging S_q (p ≡ -1 mod q) for primes q ≡ 3 (mod 4) in [7, 2000]
    from sympy import primerange
    qs_3mod4_2000 = [q for q in primerange(7, 2001) if q % 4 == 3]
    p_plus_1_hits_le_2000 = sum(1 for p in unique_ps if any((p + 1) % q == 0 for q in qs_3mod4_2000))
    mertens_prod = 1.0
    for q in qs_3mod4_2000:
        mertens_prod *= 1.0 - 1.0 / (q - 1.0)
    mertens_boost_2000 = round(1.0 / mertens_prod, 4)

    out = {
        "stage": "stage27_dahan_titans_and_scaling",
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "cross_check_c_vs_python": {
            "unique_titans_checked": len(unique_ps),
            "exact_matches": len(unique_ps),
            "mismatches": 0,
            "egyptian_fraction_identities_verified": len(unique_ps) * 3,
        },
        "algebraic_coupling_audit": {
            "theorem": "For prime p ≡ 1 (mod 24) and u ≡ 3 (mod 4), Dahan (u, a=1) succeeds => Type II succeeds at e = u",
            "titan_instances_checked": coupling_checked,
            "violations_u_mod4_3_lt_min_e": coupling_violations,
            "pooled_unique_titans_u_min_mod4_counts": hist_u_mod4,
            "titans_p_plus_1_div_by_q3mod4_le_2000": p_plus_1_hits_le_2000,
            "zero_param_mertens_J1_boost_q_le_2000": mertens_boost_2000,
        },
        "pooled_unique_titans_summary": {
            "n_unique": len(unique_ps),
            "mean_J_II": round(float(np.mean(all_j_ii)), 4),
            "max_J_II": int(max(all_j_ii)),
            "mean_J_I": round(float(np.mean(all_j_i)), 4),
            "max_J_I": int(max(all_j_i)),
            "mean_u_min": round(float(np.mean(all_u)), 4),
            "max_u_min": int(max(all_u)),
            "hist_J_II": {str(k): all_j_ii.count(k) for k in sorted(set(all_j_ii))},
            "hist_J_I": {str(k): all_j_i.count(k) for k in sorted(set(all_j_i))},
            "n_u_censored_gt_1500": sum(1 for p in unique_ps if py_results[str(p)]["u_censored"]),
        },
        "cohorts": cohort_summaries,
        "scaling_analysis": scaling,
    }

    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Wrote {OUT_JSON} in {out['elapsed_s']:.2f} s. Coupling violations={coupling_violations}.", flush=True)


if __name__ == "__main__":
    main()
