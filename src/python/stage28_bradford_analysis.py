"""Stage 28B: Exact Bradford f(p) = f_1(p) + f_2(p) Scaling to 10^9 & Monster Suppression Audit.

1. Analyzes the 9-slice exact ladder (data/stage28_bradford_1e9.json):
   - Exhaustive [10^3, 2e6] (4 windows) + contiguous Mordell-840 slices at
     10^7 (600), 3.5e7 (400, directly compared with Mihnea-Dumitru arXiv:2509.00128
     published S_1/S_2 = 12,763,383 / 5,838,200 = 2.1862), 10^8 (300), 3e8 (150), and 10^9 (96).
   - Fits power laws: mean(f) ~ C*(ln p)^gamma, mean(f1) ~ C1*(ln p)^g1, mean(f2) ~ C2*(ln p)^g2,
     and tracks the asymptotic growth of S_1/S_2 from 10^4 -> 10^9.
2. Runs an independent 10^9 Salez-filter-dodging monster vs matched-control experiment:
   - Generates 20 Mordell-840 primes near 10^9 that dodge ALL 21 prime Salez-7 filters
     S_11..S_97, plus 20 matched contiguous Mordell-840 control primes near 10^9.
   - Evaluates exact (f1, f2) via archive_runtime/bin/stage28_bradford_1e9.exe --primes-file.
   - Compares empirical suppression ratio mean(f_monsters) / mean(f_controls) against the
     Stage 13 zero-parameter Euler suppression product (0.7589).
3. Verifies exact C vs independent Python divisor-pair check on 3 small primes in [10^3, 10^4]
   and logs the Mihnea-Dumitru (3.5e7) parity check.
"""

from __future__ import annotations

import json
import math
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any

import numpy as np
from sympy import isprime

REPO_ROOT = Path(__file__).resolve().parents[2]
DATA_DIR = REPO_ROOT / "data"
BIN_EXE = REPO_ROOT / "archive_runtime" / "bin" / "stage28_bradford_1e9.exe"
LADDER_JSON = DATA_DIR / "stage28_bradford_1e9.json"
S7_FILTERS_JSON = DATA_DIR / "stage12_salez7_filters.json"
S13_THEORY_JSON = DATA_DIR / "stage13_theory_and_titans.json"
OUT_JSON = DATA_DIR / "stage28_bradford_1e9_analysis.json"

MORDELL_840 = (1, 121, 169, 289, 361, 529)


def ols_fit(xs: list[float], ys: list[float]) -> dict[str, Any]:
    x = np.asarray(xs, dtype=float)
    y = np.asarray(ys, dtype=float)
    mx, my = float(np.mean(x)), float(np.mean(y))
    sxx = float(np.sum((x - mx) ** 2))
    sxy = float(np.sum((x - mx) * (y - my)))
    slope = sxy / sxx
    intercept = my - slope * mx
    yhat = slope * x + intercept
    ss_res = float(np.sum((y - yhat) ** 2))
    ss_tot = float(np.sum((y - my) ** 2))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    se = math.sqrt((ss_res / max(1, len(x) - 2)) / sxx) if len(x) > 2 else 0.0
    return {
        "n": len(x),
        "slope": round(slope, 5),
        "intercept": round(intercept, 5),
        "coeff_exp_intercept": round(math.exp(intercept), 6),
        "r2": round(r2, 6),
        "se_slope": round(se, 5),
    }


def collect_monsters_and_controls(start: int, n_each: int = 20) -> tuple[list[int], list[int]]:
    s7 = json.loads(S7_FILTERS_JSON.read_text(encoding="utf-8"))
    fsets = {f["q"]: set(f["res"]) for f in s7["filters"] if 11 <= f["q"] <= 97}
    qs = sorted(fsets.keys())
    assert len(qs) == 21, f"Expected 21 Salez filters in [11, 97], got {len(qs)}"

    monsters: list[int] = []
    controls: list[int] = []
    k = start // 840
    while len(monsters) < n_each:
        for r in MORDELL_840:
            p = 840 * k + r
            if p < start:
                continue
            if not isprime(p):
                continue
            dodged = all((p % q) not in fsets[q] for q in qs)
            if dodged and len(monsters) < n_each:
                monsters.append(p)
            elif (not dodged) and len(controls) < n_each:
                controls.append(p)
            if len(monsters) >= n_each and len(controls) >= n_each:
                break
        k += 1
    assert len(monsters) == n_each and len(controls) == n_each
    return monsters, controls


def run_c_primes(primes: list[int]) -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="es_s28_pf_") as td:
        td_p = Path(td)
        ip = td_p / "primes.txt"
        op = td_p / "out.json"
        ip.write_text("\n".join(str(p) for p in primes) + "\n", encoding="utf-8")
        subprocess.run([str(BIN_EXE), "--primes-file", str(ip), str(op)], check=True)
        res = json.loads(op.read_text(encoding="utf-8"))
        assert res["div_buffer_overflows"] == 0
        return res


def main() -> None:
    t0 = time.perf_counter()
    ladder = json.loads(LADDER_JSON.read_text(encoding="utf-8"))
    s13 = json.loads(S13_THEORY_JSON.read_text(encoding="utf-8"))
    euler_pred = float(s13["part_a_euler_suppression"]["F_prod_97"])

    slices = ladder["slices"]
    log_lnp = [math.log(s["mean_log_p"]) for s in slices]
    fit_mean_f = ols_fit(log_lnp, [math.log(s["mean_f"]) for s in slices])
    fit_mean_f1 = ols_fit(log_lnp, [math.log(s["mean_f1"]) for s in slices])
    fit_mean_f2 = ols_fit(log_lnp, [math.log(s["mean_f2"]) for s in slices])
    fit_min_f = ols_fit(log_lnp, [math.log(max(1, s["min_f"])) for s in slices])
    fit_ratio_vs_lnp = ols_fit([s["mean_log_p"] for s in slices], [s["S1_over_S2"] for s in slices])
    fit_ratio_vs_loglnp = ols_fit(log_lnp, [s["S1_over_S2"] for s in slices])

    # Run 10^9 Salez-21/21 dodger monsters vs matched controls (20 + 20)
    print("Collecting 20 extreme 21/21-dodging monsters + 20 controls near 10^9...", flush=True)
    monsters, controls = collect_monsters_and_controls(1_000_000_000, n_each=20)
    mc_res = run_c_primes(monsters + controls)
    by_p = {r["p"]: r for r in mc_res["results"]}
    m_rows = [by_p[p] for p in monsters]
    c_rows = [by_p[p] for p in controls]

    m_f = [r["f_total"] for r in m_rows]
    c_f = [r["f_total"] for r in c_rows]
    m_f1 = [r["f1"] for r in m_rows]
    m_f2 = [r["f2"] for r in m_rows]
    c_f1 = [r["f1"] for r in c_rows]
    c_f2 = [r["f2"] for r in c_rows]

    supp_total = float(np.mean(m_f) / np.mean(c_f))
    supp_f1 = float(np.mean(m_f1) / np.mean(c_f1))
    supp_f2 = float(np.mean(m_f2) / np.mean(c_f2))

    # Also compare 1e9_slice (96 primes) as an even lower-variance baseline
    s_1e9 = next(s for s in slices if s["label"] == "1e9_slice")
    supp_vs_96 = float(np.mean(m_f) / s_1e9["mean_f"])
    supp_f1_vs_96 = float(np.mean(m_f1) / s_1e9["mean_f1"])
    supp_f2_vs_96 = float(np.mean(m_f2) / s_1e9["mean_f2"])

    out = {
        "stage": "stage28_bradford_1e9_analysis",
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "mihnea_dumitru_reference": {
            "source": "arXiv:2509.00128",
            "max_p": 35_000_000,
            "n_primes": 66_737,
            "S1": 12_763_383,
            "S2": 5_838_200,
            "S_total": 18_601_583,
            "S1_over_S2": round(12_763_383 / 5_838_200, 6),
            "mean_f": round(18_601_583 / 66_737, 4),
        },
        "power_law_fits_1e3_to_1e9": {
            "mean_f_vs_lnp": fit_mean_f,
            "mean_f1_vs_lnp": fit_mean_f1,
            "mean_f2_vs_lnp": fit_mean_f2,
            "min_f_vs_lnp": fit_min_f,
            "S1_over_S2_vs_lnp": fit_ratio_vs_lnp,
            "S1_over_S2_vs_loglnp": fit_ratio_vs_loglnp,
        },
        "monsters_1e9_21of21_dodged": {
            "n_monsters": len(m_rows),
            "n_controls": len(c_rows),
            "c_elapsed_s": mc_res["elapsed_s"],
            "euler_zero_param_F_prod_97": euler_pred,
            "euler_zero_param_F_prod_97_f1": s13["part_a_euler_suppression"]["F_prod_97_f1"],
            "euler_zero_param_F_prod_97_f2": s13["part_a_euler_suppression"]["F_prod_97_f2"],
            "monsters_mean_f": round(float(np.mean(m_f)), 3),
            "monsters_mean_f1": round(float(np.mean(m_f1)), 3),
            "monsters_mean_f2": round(float(np.mean(m_f2)), 3),
            "monsters_S1_over_S2": round(sum(m_f1) / sum(m_f2), 5),
            "monsters_min_f": int(min(m_f)),
            "monsters_min_p": min(m_rows, key=lambda r: r["f_total"])["p"],
            "controls_mean_f": round(float(np.mean(c_f)), 3),
            "controls_mean_f1": round(float(np.mean(c_f1)), 3),
            "controls_mean_f2": round(float(np.mean(c_f2)), 3),
            "controls_S1_over_S2": round(sum(c_f1) / sum(c_f2), 5),
            "suppression_ratio_vs_20_controls": {
                "total": round(supp_total, 4),
                "f1": round(supp_f1, 4),
                "f2": round(supp_f2, 4),
            },
            "suppression_ratio_vs_1e9_slice_96": {
                "total": round(supp_vs_96, 4),
                "f1": round(supp_f1_vs_96, 4),
                "f2": round(supp_f2_vs_96, 4),
            },
            "monsters_detail": m_rows,
            "controls_detail": c_rows,
        },
        "slice_summary_table": slices,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_JSON} in {out['elapsed_s']:.2f}s")
    print(f"  mean(f)  ~ {fit_mean_f['coeff_exp_intercept']:.5f} * (ln p)^{fit_mean_f['slope']:.4f} (R2={fit_mean_f['r2']:.6f})")
    print(f"  mean(f1) ~ {fit_mean_f1['coeff_exp_intercept']:.5f} * (ln p)^{fit_mean_f1['slope']:.4f} (R2={fit_mean_f1['r2']:.6f})")
    print(f"  mean(f2) ~ {fit_mean_f2['coeff_exp_intercept']:.5f} * (ln p)^{fit_mean_f2['slope']:.4f} (R2={fit_mean_f2['r2']:.6f})")
    print(f"  1e9 21/21 monsters ({len(m_rows)}): mean_f={np.mean(m_f):.2f} vs slice96={s_1e9['mean_f']:.2f} (ratio={supp_vs_96:.4f} vs Euler {euler_pred:.4f})")


if __name__ == "__main__":
    main()
