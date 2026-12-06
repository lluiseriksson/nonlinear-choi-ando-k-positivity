#!/srv/venv/science/bin/python3
"""
Generate 3 publication-grade 300-DPI figures for:
  "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity
   Staircases, and Shattering of Choi's k=n Barrier for
   U(n)-Covariant Quadratic Matrix Maps"

Zero overlapping labels; clean vector-like typography for 5-page LaTeX PDF.
"""
from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def make_fig1():
    """Fig 1: Exact k-Positivity Staircases — Linear-like Saturation at k=n vs Shattering at k=2n."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), constrained_layout=True)

    # Panel A: h_c(X) = c*(tr X)^2 I_n - X^2 -> c_k^-(n) = (min(k,n)+1)/2
    ks = np.arange(1, 9)
    colors = {2: "#1f77b4", 3: "#d62728", 4: "#2ca02c"}
    markers = {2: "o", 3: "s", 4: "^"}
    for n in (2, 3, 4):
        vals = [(min(k, n) + 1) / 2.0 for k in ks]
        ax1.step(ks, vals, where="mid", color=colors[n], lw=2.0, label=f"$n={n}$ (saturates at $k={n}$, $c_\\infty^-={(n+1)/2:g}$)")
        ax1.plot(ks, vals, markers[n], color=colors[n], ms=5.5)
        ax1.axvline(n, color=colors[n], ls=":", lw=1.0, alpha=0.55)
    ax1.set_title(r"(a) $h_c(X)=c(\mathrm{tr}\,X)^2 I_n - X^2$: Exact Saturation at $k=n$")
    ax1.set_xlabel(r"Amplification order $k$")
    ax1.set_ylabel(r"Exact threshold $c_k^-(n) = (\min(k,n)+1)/2$")
    ax1.set_xticks(ks)
    ax1.set_ylim(0.75, 2.85)
    ax1.grid(True, ls="--", alpha=0.3)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel B: p_c(X) = c*(tr X)^2 I_n + X^2 -> SHATTERS k=n! Saturates at k=2n!
    # Visually separate PROVED exact thresholds (filled markers), PROVED k=2 bounds [1/8, 1/4] & [1/8, 1/2],
    # and UNPROVED numerical L-BFGS-B lower bounds (hollow upward triangles, dotted guide lines only).
    ks_p = np.arange(1, 9)

    # Proved exact points:
    # n=2: k=1 (0) and k=4..8 (1/2)
    ax2.plot([1], [0.0], "o", color="#1f77b4", ms=6.0, zorder=5)
    ax2.plot([4, 5, 6, 7, 8], [0.5] * 5, "-o", color="#1f77b4", lw=2.0, ms=5.8, zorder=5,
             label=r"$n=2$ proved exact ($k=1$, $k\geq 4$: $c_\infty^+=1/2$)")
    # n=3: k=1 (0) and k=6..8 (1)
    ax2.plot([1], [0.0], "s", color="#d62728", ms=5.2, zorder=4)
    ax2.plot([6, 7, 8], [1.0] * 3, "-s", color="#d62728", lw=2.0, ms=5.8, zorder=5,
             label=r"$n=3$ proved exact ($k=1$, $k\geq 6$: $c_\infty^+=1$)")

    # Proved k=2 interval brackets: [1/8, 1/4] for n=2 (at x=1.92) and [1/8, 1/2] for n=3 (at x=2.08)
    ax2.vlines(1.92, 0.125, 0.25, colors="#1f77b4", lw=2.8, zorder=4)
    ax2.plot([1.92, 1.92], [0.125, 0.25], "_", color="#1f77b4", ms=8, mew=2.0, zorder=5)
    ax2.vlines(2.08, 0.125, 0.50, colors="#d62728", lw=2.8, alpha=0.85, zorder=4)
    ax2.plot([2.08, 2.08], [0.125, 0.50], "_", color="#d62728", ms=8, mew=2.0, zorder=5)
    ax2.annotate(r"Proved $c_2^+(2)\in[\frac{1}{8},\frac{1}{4}]$",
                 xy=(1.90, 0.25), xytext=(2.45, 0.08),
                 fontsize=7.7, color="#1f77b4",
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#1f77b4", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=1.0))

    # Numerical L-BFGS-B lower bounds (hollow upward triangles, NOT solid lines!)
    ax2.plot([3], [0.2881269], "^", mfc="white", mec="#1f77b4", mew=1.6, ms=6.8, zorder=6,
             label=r"Numerical LB (L-BFGS-B, unproved)")
    ax2.plot([3, 4, 5], [0.2881269, 0.5, 0.7325569], "^", mfc="white", mec="#d62728", mew=1.5, ms=6.4, zorder=5)
    # Light dotted visual guide only
    ax2.plot([1, 1.92, 3, 4], [0.0, 0.125, 0.2881269, 0.5], ":", color="#1f77b4", lw=1.0, alpha=0.65)
    ax2.plot([1, 2.08, 3, 4, 5, 6], [0.0, 0.125, 0.2881269, 0.5, 0.7325569, 1.0], ":", color="#d62728", lw=1.0, alpha=0.65)

    # Shattering integer witness at n=2, k=4, eps=1/2 -> 1/3 > 1/4
    ax2.plot([4], [1 / 3], "D", color="#9467bd", ms=7.2, zorder=7,
             label=r"Integer witness ($n=2,k=4$): $1/3 > 1/4$")
    ax2.axvline(2, color="#1f77b4", ls=":", lw=1.0, alpha=0.45)
    ax2.axvline(3, color="#d62728", ls=":", lw=1.0, alpha=0.45)
    ax2.text(2.04, -0.045, r"$k=2$", fontsize=7.6, color="#1f77b4")
    ax2.text(3.04, -0.045, r"$k=3$", fontsize=7.6, color="#d62728")
    ax2.set_title(r"(b) $p_c(X)=c(\mathrm{tr}\,X)^2 I_n + X^2$: Shattering Choi's $k=n$ Barrier")
    ax2.set_xlabel(r"Amplification order $k$")
    ax2.set_ylabel(r"Threshold $c_k^+(n)$")
    ax2.set_xticks(ks_p)
    ax2.set_ylim(-0.08, 1.18)
    ax2.grid(True, ls="--", alpha=0.3)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.3)

    fig.savefig(FIG_DIR / "fig1_k_positivity_staircase_and_shattering.png", dpi=300)
    plt.close(fig)


def make_fig2():
    """Fig 2: 2D Cross-Sections of the 4-Facet Schur-Weyl NL-CP Polyhedral Cone & n=2 Exception."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), constrained_layout=True)

    # Panel A: (alpha, beta) slice at gamma=2, delta=0 showing n=2 vs n=3 cone!
    # Facets at gamma=2, delta=0:
    #   F1: alpha + beta >= 0   => beta >= -alpha
    #   F2 (n>=3): alpha - beta >= 0 => beta <= alpha
    #   F3: alpha + beta + (n+1) >= 0 (redundant with F1)
    #   F4: alpha - beta + (n-1) >= 0 => beta <= alpha + (n-1)
    a = np.linspace(-1.5, 4.0, 400)
    f1 = -a
    f2_n3 = a
    f4_n2 = a + 1.0

    # Fill n>=3 region: -a <= b <= a (for a >= 0)
    a_pos = a[a >= 0]
    ax1.fill_between(a_pos, -a_pos, a_pos, color="#2ca02c", alpha=0.22, label=r"NL-CP for all $n\geq 3$ ($F_1, F_2$ active)")
    # Fill n=2 exceptional wedge: a < b <= a + 1 AND b >= -a (so a >= -0.5)
    a_w = a[a >= -0.5]
    lo_w = np.maximum(-a_w, a_w)
    hi_w = a_w + 1.0
    ax1.fill_between(a_w, lo_w, hi_w, color="#ff7f0e", alpha=0.35, label=r"Cayley–Hamilton $n=2$ exception ($\alpha-\beta < 0$)")
    ax1.plot(a, f1, "k-", lw=1.6, label=r"$F_1$: $\alpha+\beta=0$")
    ax1.plot(a, f2_n3, "g--", lw=1.6, label=r"$F_2$ ($n\geq 3$): $\alpha-\beta=0$")
    ax1.plot(a, f4_n2, color="#d62728", ls="-.", lw=1.6, label=r"$F_4$ ($n=2$): $\alpha-\beta+1=0$")
    ax1.plot([1.0], [2.0], "*", color="#d62728", ms=11, zorder=6)
    ax1.annotate(r"Witness $(\alpha,\beta)=(1,2)$" + "\n" + r"(NL-CP at $n=2$, fails $n\geq 3$)",
                 xy=(1.0, 2.0), xytext=(-0.92, 3.05), fontsize=7.8, color="#9e1b1b",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#d62728", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#d62728", lw=1.1))
    ax1.set_xlim(-1.0, 3.6)
    ax1.set_ylim(-2.2, 4.0)
    ax1.set_title(r"(a) $(\alpha,\beta)$ Cone Slice at $(\gamma,\delta)=(2,0)$: $n=2$ Exception")
    ax1.set_xlabel(r"$\alpha$ (coeff. of $(\mathrm{tr}\,X)^2 I_n$)")
    ax1.set_ylabel(r"$\beta$ (coeff. of $\mathrm{tr}(X^2) I_n$)")
    ax1.grid(True, ls="--", alpha=0.3)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.5)

    # Panel B: (gamma, delta) slice at alpha=1, beta=0 for n=2, 3, 4:
    #   F3: 1 + (n+1)/2 * (g + d) >= 0  => g + d >= -2/(n+1)
    #   F4: 1 + (n-1)/2 * (g - d) >= 0  => g - d >= -2/(n-1)
    g = np.linspace(-1.5, 2.2, 400)
    for n, col in [(2, "#1f77b4"), (3, "#d62728"), (4, "#2ca02c")]:
        # Region: d >= -g - 2/(n+1) AND d <= g + 2/(n-1)
        g_min = -1.0 / (n + 1) - 1.0 / (n - 1)
        gg = g[g >= g_min]
        lo = -gg - 2.0 / (n + 1)
        hi = gg + 2.0 / (n - 1)
        ax2.fill_between(gg, lo, hi, color=col, alpha=0.14)
        ax2.plot(gg, lo, color=col, lw=1.6, label=f"$n={n}$ cone ($V_+, V_-$ facets)")
        ax2.plot(gg, hi, color=col, lw=1.6)
    # Mark canonical boundary points on alpha=1, beta=0:
    # h_c boundary at g=0, d = -2/(n+1); p_c boundary at g=0, d = +2/(n-1)
    ax2.plot([0, 0], [-2 / 3, 2.0], "o", color="#1f77b4", ms=6.0)
    ax2.plot([0, 0], [-0.5, 1.0], "s", color="#d62728", ms=5.5)
    ax2.annotate(r"$(\mathrm{tr}\,X)^2 I_2 + 2 X^2$" + "\n" + r"($p_{1/2}$ tight)", xy=(0, 2.0), xytext=(-1.28, 1.92),
                 fontsize=7.8, color="#1f77b4",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#1f77b4", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=1.0))
    ax2.annotate(r"$(\mathrm{tr}\,X)^2 I_2 - \frac{2}{3} X^2$" + "\n" + r"($h_{3/2}$ tight)", xy=(0, -2 / 3), xytext=(0.68, -0.35),
                 fontsize=7.8, color="#1f77b4",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#1f77b4", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=1.0))
    ax2.set_xlim(-1.4, 2.1)
    ax2.set_ylim(-2.1, 2.6)
    ax2.set_title(r"(b) $(\gamma,\delta)$ Cone Slice at $(\alpha,\beta)=(1,0)$ Across $n=2,3,4$")
    ax2.set_xlabel(r"$\gamma$ (coeff. of $(\mathrm{tr}\,X) X$)")
    ax2.set_ylabel(r"$\delta$ (coeff. of $X^2$)")
    ax2.grid(True, ls="--", alpha=0.3)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.8)

    fig.savefig(FIG_DIR / "fig2_schur_weyl_cone_and_n2_exception.png", dpi=300)
    plt.close(fig)


def make_fig3():
    """Fig 3: Exact 2n-Duplex Convergence & Pauli-3 / Pauli-4 Exact Spectral Obstructions."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), constrained_layout=True)

    # Panel A: Duplex ratio R(n, eps) = ((n-1) - eps^2) / (2 + eps^2) vs eps
    eps = np.linspace(0.0, 0.85, 300)
    for n, col in [(2, "#1f77b4"), (3, "#d62728"), (4, "#2ca02c"), (5, "#9467bd")]:
        y = ((n - 1) - eps ** 2) / (2.0 + eps ** 2)
        ax1.plot(eps, y, color=col, lw=2.0, label=f"$n={n}$ ($k={2*n}$): limit ${(n-1)/2:g}$")
        ax1.axhline((n - 1) / 2.0, color=col, ls=":", lw=1.0, alpha=0.55)
    # Mark explicit exact shattering point at n=2, eps=1/2 -> 1/3 > 1/4
    ax1.plot([0.5], [1 / 3], "D", color="#1f77b4", ms=7.5, zorder=6)
    ax1.axhline(0.25, color="#555555", ls="--", lw=1.2)
    ax1.annotate(r"Exact integer witness" + "\n" + r"$\varepsilon=\frac{1}{2}\Rightarrow \frac{1}{3} > \frac{1}{4}$",
                 xy=(0.5, 1 / 3), xytext=(0.03, 0.04), fontsize=7.8, color="#1f77b4",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#1f77b4", alpha=0.95),
                 arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=1.1))
    ax1.text(0.61, 0.275, r"$c_2^+(2)\leq 1/4$", fontsize=7.7, color="#444444")
    ax1.set_title(r"(a) Exact $2n$-Block Zero-Sum Duplex: $R(n,\varepsilon)=\frac{(n-1)-\varepsilon^2}{2+\varepsilon^2}$")
    ax1.set_xlabel(r"Perturbation parameter $\varepsilon$")
    ax1.set_ylabel(r"Certified lower bound on $c_{2n}^+(n)$")
    ax1.set_xlim(0.0, 0.85)
    ax1.set_ylim(0.0, 2.2)
    ax1.grid(True, ls="--", alpha=0.3)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.6)

    # Panel B: Scalar quadratic map psi_c(X) = c*(tr X)^2 + tr(X^2) exact thresholds k=1,2,3,4
    labels = ["$k=1$\n($n=2$)", "$k=2$\n(all $n$)", "$k=3$\n(Pauli-3)", "$k=4$\n(Pauli-4)", "$k=\\infty$\n(NL-CP)"]
    x = np.arange(len(labels))
    vals = [-0.5, 0.0, 0.5, 1.0, 1.0]
    bar_cols = ["#7f7f7f", "#2ca02c", "#ff7f0e", "#d62728", "#1f77b4"]
    bars = ax2.bar(x, vals, color=bar_cols, width=0.58, edgecolor="black", linewidth=0.7)
    ax2.axhline(0.0, color="black", lw=0.9)
    for bar, v_num, txt in zip(bars, vals, [r"$-\frac{1}{2}$", r"$0$ (exact)", r"$\geq \frac{1}{2}$ ($\det=-32$)", r"$1$ (exact!)", r"$1$ ($C_S+C_H$)"]):
        y_pos = v_num + 0.06 if v_num >= 0 else v_num - 0.14
        ax2.text(bar.get_x() + bar.get_width() / 2.0, y_pos, txt, ha="center", va="bottom" if v_num >= 0 else "top", fontsize=7.8)
    ax2.set_title(r"(b) Polynomial Choi–Ando Hierarchy for $c(\mathrm{tr}\,X)^2 + \mathrm{tr}(X^2)$")
    ax2.set_ylabel(r"Minimal $c$ for $k$-positivity")
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_ylim(-0.75, 1.32)
    ax2.grid(True, axis="y", ls="--", alpha=0.3)

    fig.savefig(FIG_DIR / "fig3_pauli_and_duplex_convergence.png", dpi=300)
    plt.close(fig)


def main():
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", FIG_DIR)


if __name__ == "__main__":
    main()
