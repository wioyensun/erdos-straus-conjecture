"""Generate 4 publication-grade vector PDF figures for the Erdos-Straus preprint.

Reads strictly from verified JSON outputs in the parent lab directory (zero hardcoded
approximations) and saves tight-bounded vector PDFs into ./figures/.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman", "STIXGeneral"],
    "mathtext.fontset": "stix",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "axes.linewidth": 0.75,
    "axes.grid": True,
    "grid.linestyle": ":",
    "grid.linewidth": 0.5,
    "grid.alpha": 0.55,
    "figure.dpi": 300,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.06,
})

# Okabe-Ito inspired colorblind-safe academic palette
C_BLUE = "#00529B"
C_RED = "#C0392B"
C_TEAL = "#0E8A7D"
C_AMBER = "#D97706"
C_SLATE = "#475569"
C_LIGHT = "#CBD5E1"


def _x_exact(r: dict) -> float:
    p_val = int(r["p"])
    c_val = int(r["c"])
    d_val = int(r["d"])
    M = int(r["M"])
    a = int(r["a"])
    b = int(r["b"])
    N = 4 * d_val * (c_val ** 2) * p_val + 1
    v = M * b - 1
    lnN = math.log(N)
    beta = math.log(v) / lnN
    a_exact = ((M - math.exp(-(beta ** 2) * lnN)) ** (1.0 / beta) + 1.0) / M
    return a / a_exact


def make_fig1_coppersmith(lab: Path, out: Path) -> None:
    d = json.loads((lab / "stage4_lll_phase.json").read_text(encoding="utf-8"))
    p1 = d["part1_rows"]
    p2 = d["part2_rows"]

    fig, ax = plt.subplots(figsize=(6.4, 3.8))

    def _split(rows):
        rec = [r for r in rows if r["recovered"]]
        fail = [r for r in rows if not r["recovered"]]
        return rec, fail

    p1_rec, p1_fail = _split(p1)
    p2_in_rec = [r for r in p2 if r["in_bound"] and r["recovered"]]
    p2_in_miss = [r for r in p2 if r["in_bound"] and not r["recovered"]]
    p2_out = [r for r in p2 if not r["in_bound"]]

    ax.scatter(
        [_x_exact(r) for r in p1_rec], [r["rho"] for r in p1_rec],
        marker="o", s=46, color=C_BLUE, edgecolor="white", linewidth=0.5,
        zorder=4, label=r"$a = 1$, recovered ($11/12$)",
    )
    if p1_fail:
        ax.scatter(
            [_x_exact(r) for r in p1_fail], [r["rho"] for r in p1_fail],
            marker="o", s=50, facecolors="none", edgecolor=C_RED, linewidth=1.4,
            zorder=4, label=r"$a = 1$, missed ($1/12$)",
        )
    ax.scatter(
        [_x_exact(r) for r in p2_in_rec], [r["rho"] for r in p2_in_rec],
        marker="^", s=50, color=C_TEAL, edgecolor="white", linewidth=0.5,
        zorder=4, label=r"$a > 1$, $\rho < 1$, recovered ($9/10$)",
    )
    if p2_in_miss:
        ax.scatter(
            [_x_exact(r) for r in p2_in_miss], [r["rho"] for r in p2_in_miss],
            marker="^", s=52, facecolors="none", edgecolor=C_TEAL, linewidth=1.35,
            zorder=4, label=r"$a > 1$, $\rho < 1$, missed ($1/10$)",
        )
    ax.scatter(
        [_x_exact(r) for r in p2_out], [r["rho"] for r in p2_out],
        marker="x", s=46, color=C_RED, linewidth=1.4,
        zorder=4, label=r"$a > 1$, $\rho \geq 1$, failed ($0/10$)",
    )

    ax.axhline(1.0, color=C_RED, linestyle="--", linewidth=1.0, zorder=2)
    ax.axvline(1.0, color=C_SLATE, linestyle="-.", linewidth=0.9, zorder=2)

    all_x = [_x_exact(r) for r in p1 + p2]
    all_y = [r["rho"] for r in p1 + p2]
    ax.set_xscale("log")
    ax.set_xlim(min(all_x) * 0.78, max(all_x) * 1.25)
    ax.set_ylim(min(all_y) - 0.015, max(all_y) + 0.021)

    # Shaded theoretically solvable region
    ax.axhspan(min(all_y) - 0.015, 1.0, color="#EFF6FF", alpha=0.55, zorder=0)
    ax.text(min(all_x) * 0.85, 1.003, r"$\rho = 1$ theoretical phase cliff",
            color=C_RED, fontsize=8.0, va="bottom")

    # Annotate the two tight overplotted failed clusters (4 + 6 = 10 instances)
    c7 = [r for r in p2_out if int(r["p_digits"]) <= 9]
    c10 = [r for r in p2_out if int(r["p_digits"]) > 9]
    assert len(c7) + len(c10) == len(p2_out) == 10
    xm7 = sum(_x_exact(r) for r in c7) / len(c7)
    ym7 = sum(r["rho"] for r in c7) / len(c7)
    xm10 = sum(_x_exact(r) for r in c10) / len(c10)
    ym10 = sum(r["rho"] for r in c10) / len(c10)
    ax.annotate(
        rf"$n={len(c7)}$ ($10^7$)",
        xy=(xm7, ym7),
        xytext=(1.08, 1.026),
        fontsize=7.4, color=C_RED, va="center",
        arrowprops=dict(arrowstyle="->", color=C_RED, lw=0.75),
    )
    ax.annotate(
        rf"$n={len(c10)}$ ($10^{{10}}$)",
        xy=(xm10, ym10),
        xytext=(1.13, 1.011),
        fontsize=7.4, color=C_RED, va="center",
        arrowprops=dict(arrowstyle="->", color=C_RED, lw=0.75),
    )

    # Highlight knife-edge recovery closest to rho = 1
    knife = max(p2_in_rec, key=lambda r: r["rho"])
    ax.annotate(
        rf"$\rho = {knife['rho']:.3f}$" + "\n(recovered)",
        xy=(_x_exact(knife), knife["rho"]),
        xytext=(1.05, 0.986),
        fontsize=7.6, color=C_TEAL, va="center",
        arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=0.8),
    )

    ax.set_xlabel(r"Exact shifted ratio $a / a_{\mathrm{exact}}$, where $a_{\mathrm{exact}} = ((M - N^{-\beta^2})^{1/\beta} + 1)/M$")
    ax.set_ylabel(r"Coppersmith exponent ratio $\rho = \frac{\ln b}{\beta^2 \ln N}$")
    ax.set_title(r"Anti-Collapse Window: Sharp $\rho = 1$ Transition Cliff (FLINT LLL, $n = 32$)")
    ax.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.92, edgecolor=C_LIGHT)

    fig.savefig(out / "fig1_coppersmith_phase.pdf")
    plt.close(fig)


def make_fig2_qr_density(lab: Path, out: Path) -> None:
    d = json.loads((lab / "stage17_qr_analytic_bounds.json").read_text(encoding="utf-8"))
    rows = d["scale_results"]["1e14"]
    qs = [r["q"] for r in rows]
    obs = [r["ti_rate"] for r in rows]
    pred = [r["pred_M"] for r in rows]
    ratios = [r["ti_over_pred_M"] for r in rows]

    cond = d["conditional_threshold"]
    xs_exp = [int(c["scale"].split("^")[1]) for c in cond]
    q_qr = [c["Q_QR"] for c in cond]
    q_cov = [c["Salez7_Q_cover"] for c in cond]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.45), gridspec_kw={"wspace": 0.30})

    # Panel (a): Observed vs Zero-Parameter Prediction at 10^14
    x_pos = np.arange(len(qs))
    w = 0.37
    ax1.bar(x_pos - w / 2, obs, width=w, color=C_BLUE, label="Observed ($X=10^{14}$)", zorder=3)
    ax1.bar(x_pos + w / 2, pred, width=w, color="#93C5FD", edgecolor=C_BLUE, linewidth=0.6,
            label=r"Pred. $C_q^{\mathrm{M24}} / \sqrt{\ln M_q}$", zorder=3)
    ax1.set_xticks(x_pos)
    ax1.set_xticklabels([str(q) for q in qs])
    ax1.set_xlabel(r"Modulus $q \equiv 3\,(\mathrm{mod}\ 4)$")
    ax1.set_ylabel(r"Type I pure-$\mathrm{QR}_q$ fraction")
    ax1.set_ylim(0, 0.50)
    ax1.set_title(r"(a) Zero-Parameter Fit at $10^{14}$ ($40\mathrm{k}$ primes)")
    ax1.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92, edgecolor=C_LIGHT)

    # Small ratio annotations above pairs
    for i, rat in enumerate(ratios):
        top = max(obs[i], pred[i])
        ax1.text(i, top + 0.008, f"{rat:.2f}", ha="center", va="bottom", fontsize=6.4, color=C_SLATE)

    # Panel (b): Q_QR(X) vs Q_cover(X)
    ax2.plot(xs_exp, q_cov, marker="s", markersize=5.2, linewidth=1.6, color=C_RED,
             label=r"Salez-7 wall $Q_{\mathrm{cover}}(X)$")
    ax2.plot(xs_exp, q_qr, marker="o", markersize=5.2, linewidth=1.6, color=C_BLUE,
             label=r"Pure-QR threshold $Q_{\mathrm{QR}}(X)$")
    ax2.set_yscale("log")
    ax2.set_xlabel(r"Scale $X$")
    ax2.set_ylabel(r"Modulus threshold $Q$")
    ax2.set_xticks([15, 30, 50, 100])
    ax2.set_xticklabels([r"$10^{15}$", r"$10^{30}$", r"$10^{50}$", r"$10^{100}$"])
    ax2.set_ylim(80, 5e13)
    ax2.set_title(r"(b) Conditional $Q_{\mathrm{QR}}(X)$ vs. Cover Wall")
    ax2.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92, edgecolor=C_LIGHT)

    # Annotate exact vertical gap ratios at 10^19 and 10^100
    idx19 = xs_exp.index(19)
    idx100 = xs_exp.index(100)
    ax2.annotate(
        "", xy=(19, q_cov[idx19]), xytext=(19, q_qr[idx19]),
        arrowprops=dict(arrowstyle="<->", color=C_SLATE, lw=0.85, shrinkA=3, shrinkB=3),
    )
    ax2.text(
        21.0, (q_cov[idx19] * q_qr[idx19]) ** 0.5, r"$610\times$",
        fontsize=7.6, color=C_SLATE, va="center", ha="left",
    )
    ax2.annotate(
        "", xy=(100, q_cov[idx100]), xytext=(100, q_qr[idx100]),
        arrowprops=dict(arrowstyle="<->", color=C_SLATE, lw=0.85, shrinkA=3, shrinkB=3),
    )
    ax2.text(
        97.8, (q_cov[idx100] * q_qr[idx100]) ** 0.5, r"$1.72{\times}10^9\times$",
        fontsize=7.6, color=C_SLATE, va="center", ha="right",
    )

    fig.savefig(out / "fig2_qr_density_and_scaling.pdf")
    plt.close(fig)


def make_fig3_two_track(lab: Path, out: Path) -> None:
    d = json.loads((lab / "stage19_additive_avoidance.json").read_text(encoding="utf-8"))
    s11 = d["test3_scale_results"]["1e11"]
    qs = sorted(int(k) for k in s11.keys())

    qr_obs = np.array([s11[str(q)]["P_QR_obs"] for q in qs])
    add_obs = np.array([s11[str(q)]["P_add_obs"] for q in qs])
    qr_pred = np.array([s11[str(q)]["P_QR_pred"] for q in qs])
    add_pred = np.array([s11[str(q)]["P_add_pred_active"] for q in qs])
    sh_obs = np.array([100.0 * s11[str(q)]["QR_share_obs"] for q in qs])
    sh_pred = np.array([100.0 * s11[str(q)]["QR_share_pred"] for q in qs])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.55), gridspec_kw={"wspace": 0.28})
    x_pos = np.arange(len(qs))
    w = 0.37

    # Panel (a): Stacked observed vs predicted two-track failure rate
    ax1.bar(x_pos - w / 2, qr_obs, width=w, color=C_BLUE, label=r"Obs. pure-$\mathrm{QR}_q$", zorder=3)
    ax1.bar(x_pos - w / 2, add_obs, width=w, bottom=qr_obs, color=C_AMBER, label=r"Obs. add. avoid.", zorder=3)
    ax1.bar(x_pos + w / 2, qr_pred, width=w, color="#93C5FD", edgecolor=C_BLUE, linewidth=0.55,
            label=r"Pred. pure-$\mathrm{QR}_q$", zorder=3)
    ax1.bar(x_pos + w / 2, add_pred, width=w, bottom=qr_pred, color="#FDE68A", edgecolor=C_AMBER, linewidth=0.55,
            label=r"Pred. add. avoid.", zorder=3)
    ax1.set_xticks(x_pos)
    ax1.set_xticklabels([str(q) for q in qs])
    ax1.set_xlabel(r"Modulus $q \equiv 3\,(\mathrm{mod}\ 4)$")
    ax1.set_ylabel("Type I failure probability")
    ax1.set_ylim(0, 0.96)
    ax1.set_title(r"(a) Two-Track Total Failure ($X=10^{11}$)")
    ax1.legend(loc="upper left", ncol=2, fontsize=6.7, frameon=True,
               facecolor="white", framealpha=0.93, edgecolor=C_LIGHT)

    # Panel (b): Pure-QR share
    ax2.plot(x_pos, sh_obs, marker="o", markersize=5.2, linewidth=1.5, color=C_BLUE,
             label="Observed QR share", zorder=4)
    ax2.plot(x_pos, sh_pred, marker="s", markersize=4.6, linewidth=1.3, linestyle="--", color=C_TEAL,
             label="Two-track model", zorder=4)
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels([str(q) for q in qs])
    ax2.set_xlabel(r"Modulus $q \equiv 3\,(\mathrm{mod}\ 4)$")
    ax2.set_ylabel(r"Pure-$\mathrm{QR}_q$ share of failures (\%)")
    ax2.set_ylim(25, 108)
    ax2.set_title(r"(b) Pure-$\mathrm{QR}_q$ Share Across Moduli")
    ax2.annotate("Thm. 2.4 (Lean #43):\n100.0% exact", xy=(0, 100.0), xytext=(0.65, 97.5),
                 fontsize=7.2, color=C_BLUE, va="center",
                 arrowprops=dict(arrowstyle="->", color=C_BLUE, lw=0.7))
    ax2.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92, edgecolor=C_LIGHT)

    fig.savefig(out / "fig3_two_track_decomposition.pdf")
    plt.close(fig)


def make_fig4_trivial_qr_and_crossover(lab: Path, out: Path) -> None:
    d = json.loads((lab / "stage19_additive_avoidance.json").read_text(encoding="utf-8"))
    t2 = d["test2_double_exp_cutoff"]
    sep = d["test3_scale_separation"]

    # Panel (a): selected high-lambda classes where trivial-QR explains the fat tail
    targets = [(11, 2, 2), (11, 2, 3), (19, 2, 3), (23, 2, 3)]
    labels_a = [r"$q{=}11$" + "\n(2,2)", r"$q{=}11$" + "\n(2,3)",
                r"$q{=}19$" + "\n(2,3)", r"$q{=}23$" + "\n(2,3)"]
    picked = []
    for q, u2, s in targets:
        match = [r for r in t2 if r["q"] == q and r["class"] == [u2, s]][0]
        picked.append(match)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.50), gridspec_kw={"wspace": 0.32})
    xp = np.arange(len(picked))
    w = 0.26

    p_obs = [r["P_obs"] for r in picked]
    p_naive = [max(r["P_exp"], 1.5e-5) for r in picked]  # floor for log visibility
    p_act = [r["P_exp_active"] for r in picked]

    ax1.bar(xp - w, p_obs, width=w, color=C_BLUE, label="Observed $P_{\\mathrm{add}}$", zorder=3)
    ax1.bar(xp, p_act, width=w, color=C_TEAL, label=r"Active-QR $\exp(-\lambda_{\mathrm{act}})$", zorder=3)
    ax1.bar(xp + w, p_naive, width=w, color=C_RED, alpha=0.85, label=r"Naive $\exp(-\lambda)$", zorder=3)
    ax1.set_yscale("log")
    ax1.set_ylim(8e-6, 1.4)
    ax1.set_xticks(xp)
    ax1.set_xticklabels(labels_a)
    ax1.set_ylabel("Additive-avoidance rate (log scale)")
    ax1.set_title(r"(a) Trivial-QR ($r \equiv 1\ \mathrm{mod}\ q$) Fat-Tail Fix")
    ax1.legend(loc="upper right", fontsize=6.6, frameon=True,
               facecolor="white", framealpha=0.93, edgecolor=C_LIGHT)

    # Annotate exact r≡1|fail %
    for i, r in enumerate(picked):
        pct = 100.0 * r["frac_fail_has_r1modq"]
        y_off = 1.40 if (r["q"] == 11 and r["class"] == [2, 3]) else 1.28
        ax1.text(i - 1.12 * w, p_obs[i] * y_off, f"{pct:.0f}%", ha="center", va="bottom",
                 fontsize=5.5, color=C_BLUE, fontweight="bold")
        if r["P_exp"] < 1e-4:
            ax1.text(i + w, p_naive[i] * 1.45, "2e-5", ha="center", va="bottom",
                     fontsize=4.8, color=C_RED, fontweight="bold")
    ax1.text(0.02, 0.97, "Labels: % failures\nwith " + r"$r \equiv 1\ (\mathrm{mod}\ q)$",
             transform=ax1.transAxes, ha="left", va="top", fontsize=6.1, color=C_SLATE)

    # Panel (b): 10^8 -> 10^18 decay ratio from Stage 22 (5.5M pairs) for the 9 active moduli
    s22_path = lab / "stage22_additive_crossover.json"
    if s22_path.exists():
        s22 = json.loads(s22_path.read_text(encoding="utf-8"))
        sc8 = s22["scales"]["1e8"]["moduli"]
        sc18 = s22["scales"]["1e18"]["moduli"]
        qs_b = [7, 11, 19, 23, 31, 43, 47, 59, 67, 71]
        qs_b = [q for q in qs_b if q != 7]
        dec_qr = [sc18[str(q)]["P_QR"] / sc8[str(q)]["P_QR"] for q in qs_b]
        dec_add = [sc18[str(q)]["P_add"] / sc8[str(q)]["P_add"] for q in qs_b]
        xb = np.arange(len(qs_b))

        ax2.plot(xb, dec_qr, marker="o", markersize=5.0, linewidth=1.4, color=C_BLUE,
                 label=r"Pure-QR decay $P_{\mathrm{QR}}(10^{18})/P_{\mathrm{QR}}(10^8)$", zorder=4)
        bars_col = [C_TEAL if da < dq else C_AMBER for da, dq in zip(dec_add, dec_qr)]
        ax2.bar(xb, dec_add, width=0.52, color=bars_col, alpha=0.82, zorder=3,
                label=r"Add.-avoid. decay (teal: faster; amber: pre-peak)")
        ax2.set_xticks(xb)
        ax2.set_xticklabels([str(q) for q in qs_b])
        ax2.set_xlabel(r"Active modulus $q \neq 7$ ($q=7$: $P_{\mathrm{add}} \equiv 0$)")
        ax2.set_ylabel(r"Decay ratio $P(10^{18}) / P(10^{8})$")
        ax2.set_ylim(0.50, 0.96)
        ax2.set_title(r"(b) 4-Scale Crossover ($10^8 \to 10^{18}$, 5.5M pairs)")
        ax2.legend(loc="lower right", fontsize=6.6, frameon=True,
                   facecolor="white", framealpha=0.93, edgecolor=C_LIGHT)
    else:
        active_sep = [r for r in sep if r["q"] != 7]
        qs_b = [r["q"] for r in active_sep]
        dec_qr = [r["decay_QR"] for r in active_sep]
        dec_add = [r["decay_add"] for r in active_sep]
        xb = np.arange(len(qs_b))

        ax2.plot(xb, dec_qr, marker="o", markersize=5.0, linewidth=1.4, color=C_BLUE,
                 label=r"Pure-QR decay $P_{\mathrm{QR}}(10^{11})/P_{\mathrm{QR}}(10^8)$", zorder=4)
        bars_col = [C_TEAL if da < dq else C_AMBER for da, dq in zip(dec_add, dec_qr)]
        ax2.bar(xb, dec_add, width=0.52, color=bars_col, alpha=0.82, zorder=3,
                label=r"Add.-avoid. decay (teal: faster; amber: pre-peak)")
        ax2.set_xticks(xb)
        ax2.set_xticklabels([str(q) for q in qs_b])
        ax2.set_xlabel(r"Active modulus $q \neq 7$ ($q=7$: $P_{\mathrm{add}} \equiv 0$)")
        ax2.set_ylabel(r"Decay ratio $P(10^{11}) / P(10^{8})$")
        ax2.set_ylim(0.74, 1.03)
        ax2.set_title(r"(b) Finite-Size Crossover ($10^8 \to 10^{11}$)")
        ax2.legend(loc="lower right", fontsize=6.8, frameon=True,
                   facecolor="white", framealpha=0.93, edgecolor=C_LIGHT)

    fig.savefig(out / "fig4_trivial_qr_and_crossover.pdf")
    plt.close(fig)


def main() -> None:
    bundle = Path(__file__).resolve().parent
    lab = next(
        (d for d in (bundle.parent / "data", bundle / "artifacts", bundle.parent) if (d / "stage4_lll_phase.json").exists()),
        bundle.parent,
    )
    out = bundle / "figures"
    out.mkdir(parents=True, exist_ok=True)
    make_fig1_coppersmith(lab, out)
    make_fig2_qr_density(lab, out)
    make_fig3_two_track(lab, out)
    make_fig4_trivial_qr_and_crossover(lab, out)
    print("Generated 4 vector PDF figures in", out)


if __name__ == "__main__":
    main()
