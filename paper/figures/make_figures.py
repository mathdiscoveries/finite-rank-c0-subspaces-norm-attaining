"""Standalone figure generator for finite-rank-c0-subspaces-norm-attaining (Draft 3).

Generates three crisp, publication-grade 300-DPI graphics inside figures/:
  1. hero_graphic.png: Wide 3.72:1 Page-1 graphical abstract (never duplicated in body).
  2. discovery_architecture.png: Zero-crossing planar proof & 21-module Lean 4 architecture.
  3. twoscale_and_dyadic.png: Section 5 two-scale curvature trap and dyadic budget/witness panel.
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import numpy as np


OUTDIR = Path(__file__).resolve().parent


def set_base_style() -> None:
    plt.rcParams.update({
        'font.family': 'serif',
        'mathtext.fontset': 'cm',
        'axes.spines.top': False,
        'axes.spines.right': False,
        'figure.facecolor': 'white',
        'axes.facecolor': 'white',
    })


def make_hero_graphic() -> None:
    """Wide Page-1 hero graphic: 6.85in x 1.68in (aspect ratio ~4.0:1) at 300 DPI."""
    set_base_style()
    fig, ax = plt.subplots(figsize=(6.85, 1.68))
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 27)
    ax.axis('off')

    panels = [
        (0.6, 2.0, 29.8, 23.2, '#f0f7ff', '#1d4ed8', '#1e3a8a',
         '1. Arbitrary Closed Subspace',
         r'Closed $X \subseteq c_0(\Gamma,\mathbb{R})$, any $\Gamma$',
         r'Finite-rank $T : X \to Y$',
         'No AP, basis, or proximinality'),
        (35.1, 2.0, 29.8, 23.2, '#f0fdf4', '#0f766e', '#115e59',
         '2. Two-Scale Gaussian Field',
         r'Common finite head $J \subset \Gamma$',
         r'$p = r_\iota(R+Tu, P_\tau p)$',
         r'Dyadic budget $23/128 < 1/2$'),
        (69.6, 2.0, 29.8, 23.2, '#f5f3ff', '#6d28d9', '#4c1d95',
         '3. Range-Preserving Limit',
         r'$\frac{3}{4}$-annihilator $\Rightarrow$ attains in $X$',
         r'$S \in \mathrm{NA}(X,Y)$, $\mathrm{im}(S) \subseteq \mathrm{im}(T)$',
         '2 main thms, 2 forms, 2 cors (Lean 4)'),
    ]

    for x, y, w, h, fc, ec, hc, title, line1, line2, line3 in panels:
        box = FancyBboxPatch(
            (x, y), w, h,
            boxstyle='round,pad=0.32,rounding_size=1.3',
            facecolor=fc, edgecolor=ec, linewidth=1.35,
        )
        ax.add_patch(box)
        hdr = FancyBboxPatch(
            (x + 0.55, y + h - 5.5), w - 1.1, 4.9,
            boxstyle='round,pad=0.14,rounding_size=0.85',
            facecolor=ec, edgecolor='none', alpha=0.12,
        )
        ax.add_patch(hdr)
        ax.text(x + w / 2, y + h - 3.0, title, ha='center', va='center',
                fontsize=7.9, fontweight='bold', color=hc)
        ax.text(x + w / 2, y + 12.8, line1, ha='center', va='center',
                fontsize=8.1, color='#0f172a')
        ax.text(x + w / 2, y + 7.8, line2, ha='center', va='center',
                fontsize=8.1, color='#0f172a')
        ax.text(x + w / 2, y + 3.1, line3, ha='center', va='center',
                fontsize=6.8, style='italic', color='#334155')

    for x0, x1 in [(30.9, 34.6), (65.4, 69.1)]:
        ax.annotate(
            '', xy=(x1, 13.6), xytext=(x0, 13.6),
            arrowprops=dict(arrowstyle='-|>,head_width=0.32,head_length=0.42',
                            color='#334155', lw=1.55),
        )

    fig.subplots_adjust(left=0.005, right=0.995, top=0.99, bottom=0.01)
    fig.savefig(OUTDIR / 'hero_graphic.png', dpi=300, bbox_inches='tight', pad_inches=0.04)
    plt.close(fig)


def make_discovery_architecture() -> None:
    """Zero-crossing planar proof & 21-module Lean 4 architecture diagram."""
    set_base_style()
    fig, ax = plt.subplots(figsize=(9.8, 4.35))
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 56)
    ax.axis('off')

    ax.text(50, 53.8, 'Pure-Kernel Proof & 21-Module Lean 4 Architecture (2 Main Theorems, 2 Formulations, 2 Corollaries)',
            ha='center', va='center', fontsize=10.0, fontweight='bold', color='#0f172a')

    def draw_box(x, y, w, h, fc, ec, title, sub, title_fs=8.4, sub_fs=7.4, ty=0.69, sy=0.28):
        patch = FancyBboxPatch(
            (x, y), w, h,
            boxstyle='round,pad=0.28,rounding_size=1.05',
            facecolor=fc, edgecolor=ec, linewidth=1.35,
        )
        ax.add_patch(patch)
        ax.text(x + w / 2, y + h * ty, title, ha='center', va='center',
                fontsize=title_fs, fontweight='bold', color='#0f172a')
        ax.text(x + w / 2, y + h * sy, sub, ha='center', va='center',
                fontsize=sub_fs, color='#334155')

    # Top row (y=38.0..50.2): High-dimensional finite-rank track (C1-C5)
    draw_box(1.5, 38.0, 28.5, 12.2, '#f0fdf4', '#0f766e',
             'High-Dim Two-Scale Contact (§3)',
             'HighDimContact, LocalGaussian\n'
             + r'Positive measure tilt set $K$' + '\n'
             + r'$2d$-ball cover $\Rightarrow$ caps $A$ vs. $l/2$',
             ty=0.77, sy=0.33)
    draw_box(34.5, 38.0, 31.0, 12.2, '#fffbeb', '#d97706',
             'Gaussian Price Equilibrium (§4–5)',
             'GaussianMoments, GaussianPriceField,\nGaussianSlopeLimit\n'
             + r'Dyadic ladder $s=2^{-n}$, budget $23/128 < 1/2$',
             ty=0.77, sy=0.33)
    draw_box(70.0, 38.0, 28.5, 12.2, '#f5f3ff', '#6d28d9',
             'Main Finite-Rank & Euclidean Results',
             'KLMW313FiniteRank\n'
             + r'Thms 2–4: $\mathrm{im}(S)\subseteq\mathrm{im}(T)$ ($c_0(\Gamma)$, $C_0(\Gamma)$)' + '\n'
             + r'Cor 5: Approximable $\overline{\mathcal{F}}$ · Cor 6: $\ell_2^k$',
             title_fs=8.1, sub_fs=7.1, ty=0.77, sy=0.33)

    # Middle row (y=22.5..33.0): Shared pure-kernel foundations (zero crossings!)
    draw_box(1.5, 22.8, 28.5, 10.2, '#eff6ff', '#2563eb',
             'Shared Splitting & Finite Head (§3)',
             'C0Splitting, CommonHead\n'
             + r'$\ell^1(\Gamma)$ lifts · $\frac{3}{4}$-bidual attainment')
    draw_box(34.5, 22.8, 31.0, 10.2, '#eff6ff', '#2563eb',
             'Pure-Kernel Brouwer (§4)',
             'Brouwer (Kuhn–Sperner)\nOdd rainbow parity + Hilbert retraction')
    draw_box(70.0, 22.8, 28.5, 10.2, '#f8fafc', '#475569',
             'Range Reduction & Radius (§2)',
             'SecondOrder, ContactMap, RowNorm,\nRangeReduction, LocalDual, BishopPhelps',
             sub_fs=7.1)

    # Bottom track (y=8.2..18.2): Standalone 1D Plane track (C6)
    draw_box(1.5, 8.2, 64.0, 10.0, '#fdf2f8', '#be185d',
             'Standalone 1D Angular Price Curve Track (§6 — Zero Completeness Required)',
             'ContactMeasure, AngularMesh, AngularPrices\n'
             + r'1D dilation ($\lambda=8$) + mesh convexity + opposite secants ($\delta=2/3$, budget $5/6 < 1$)',
             ty=0.69, sy=0.29)
    draw_box(70.0, 8.2, 28.5, 10.0, '#fdf2f8', '#9d174d',
             'Non-Complete Plane Theorem (Thm 7)',
             'KLMW313Plane\n'
             + r'$\mathrm{NA}(X, \ell_2^2)$ dense in $\mathcal{L}(X, \ell_2^2)$',
             title_fs=8.1, sub_fs=7.4)

    # Bottom kernel verification bar
    draw_box(1.5, 0.7, 97.0, 5.2, '#ecfdf5', '#059669',
             'Pure-Kernel Lean 4 Verification: FiniteRankC0Subspaces Proof Library · Solution.lean · Sanity.lean (12 checks) · Verify.lean',
             'Proof library: 0 sorry · 0 native_decide · 0 external hypotheses · 337 axiom queries (standard 3 only) · 6 theorem signatures & 4 definitions matched to Challenge.lean',
             title_fs=7.6, sub_fs=7.0)

    akw = dict(arrowstyle='-|>,head_width=0.28,head_length=0.40', color='#334155', lw=1.45)
    # Strictly horizontal & strictly vertical zero-crossing arrows!
    # Top row: Two-Scale -> Gaussian -> C1-C5
    ax.annotate('', xy=(34.0, 44.1), xytext=(30.4, 44.1), arrowprops=akw)
    ax.annotate('', xy=(69.5, 44.1), xytext=(65.9, 44.1), arrowprops=akw)
    # Vertical UP from Middle row to Top row
    ax.annotate('', xy=(15.75, 37.5), xytext=(15.75, 33.4), arrowprops=akw)
    ax.annotate('', xy=(50.0, 37.5), xytext=(50.0, 33.4), arrowprops=akw)
    ax.annotate('', xy=(84.25, 37.5), xytext=(84.25, 33.4), arrowprops=akw)
    # Vertical DOWN from Middle row to Bottom 1D track
    ax.annotate('', xy=(15.75, 18.7), xytext=(15.75, 22.4), arrowprops=akw)
    ax.annotate('', xy=(50.0, 18.7), xytext=(50.0, 22.4), arrowprops=akw)
    # Bottom row: 1D Angular -> C6
    ax.annotate('', xy=(69.5, 13.2), xytext=(65.9, 13.2), arrowprops=akw)

    fig.subplots_adjust(left=0.01, right=0.99, top=0.98, bottom=0.01)
    fig.savefig(OUTDIR / 'discovery_architecture.png', dpi=300, bbox_inches='tight', pad_inches=0.05)
    plt.close(fig)


def make_twoscale_and_dyadic() -> None:
    """Section 5 rescaled two-scale schematic (a) and quantitative dyadic/budget panel (b)."""
    set_base_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.45), gridspec_kw={'width_ratios': [1.08, 1.0]})

    # Panel (a): Rescaled schematic (l << A compressed so all three zones remain visible)
    h_out = np.linspace(-0.50, 0.50, 400)
    a0 = 0.12  # Schematic pinning radius (in Theorem 15, a_0 < min(1/8, r/8))
    h_in = np.linspace(-2.0 * a0, 2.0 * a0, 200)
    # Rescaled schematic upper envelopes (not to raw l/A scale; in Section 5, l = A/(512 d C_d^2) << A)
    outer = 1.0 + 1.45 * h_out ** 2
    inner = 1.0 + 0.14 * h_in ** 2
    envelope = 1.0 + 0.28 * h_out ** 2 + 2.1 * h_out ** 4

    ax1.plot(h_out, outer, '--', color='#dc2626', lw=1.8,
             label=r'Outer cap: $\|R\| + \frac{A}{2}\|h\|^2$ ($\|h\| \leq r/2$)')
    ax1.plot(h_in, inner, '-.', color='#0f766e', lw=2.0,
             label=r'Inner cap: $\|R\| + \frac{l}{4}\|h\|^2$ (only $\|h\| \leq 2a_0$)')
    ax1.plot(h_out, envelope, '-', color='#1d4ed8', lw=2.1,
             label=r'Quartic upper bound (Lemma 18, $l \ll A$)')
    ax1.fill_between(h_in, inner, 1.0 + 1.45 * h_in ** 2, color='#dbeafe', alpha=0.30)
    ax1.axvspan(-a0, a0, color='#ccfbf1', alpha=0.45, label=r'Pinning zone $\|u_*\| < a_0 < \frac{1}{8}$')
    for xmark in (-2.0 * a0, 2.0 * a0):
        ax1.axvline(xmark, color='#0f766e', ls=':', lw=0.9, alpha=0.65)
    ax1.scatter([0.0], [1.0], s=56, color='#1d4ed8', edgecolors='white', lw=1.2, zorder=5)
    ax1.annotate(r'Pinned $u_* \to$ attaining limit $U$' + '\n' + r'(via $\frac{3}{4}$-annihilator gap)',
                 xy=(0.0, 1.006), xytext=(0.0, 1.155),
                 ha='center', va='center',
                 fontsize=7.4, color='#1e3a8a',
                 bbox=dict(boxstyle='round,pad=0.25', facecolor='#eff6ff', edgecolor='#93c5fd'),
                 arrowprops=dict(arrowstyle='->', color='#1e3a8a', lw=1.0))
    ax1.set_xlim(-0.52, 0.52)
    ax1.set_ylim(0.97, 1.62)
    ax1.set_xticks([-0.5, -0.24, -0.12, 0.0, 0.12, 0.24, 0.5])
    ax1.set_xticklabels([r'$-r/2$', r'$-2a_0$', r'$-a_0$', r'$0$', r'$a_0$', r'$2a_0$', r'$r/2$'], fontsize=7.6)
    ax1.set_yticks([])
    ax1.set_xlabel(r'Perturbation $h$ (shifted by $\langle m, h \rangle$; schematic scale)')
    ax1.set_ylabel(r'Dual norm upper bounds (rescaled, $l \ll A$)')
    ax1.set_title(r'(a) Rescaled schematic: two-scale curvature trap', fontsize=9.5, fontweight='bold')
    ax1.legend(loc='upper center', fontsize=7.1, frameon=True, framealpha=0.96, edgecolor='#cbd5e1', ncol=1)
    ax1.grid(True, axis='x', alpha=0.20, lw=0.6)

    ns = np.arange(1, 13)
    gaps = 2.0 ** (-ns)
    ax2.semilogy(ns, gaps, 'o-', color='#6d28d9', lw=2.0, ms=5.0,
                 label=r'Dyadic functional gap $1 - \varphi(u^{(N)}) = 2^{-N}$')
    ax2.axhline(1.0 / 1024.0, color='#94a3b8', ls=':', lw=1.1)
    ax2.text(1.3, 1.25 / 1024.0, r'$N=10$: $\varphi(u^{(10)}) = 1023/1024$',
             fontsize=7.6, color='#475569', va='bottom')

    summary_txt = (
        'Exact Curvature Budget (compute.py)\n'
        r'$\bullet$ Dyadic step: $4x \leq 3y$ ($16 < 18$)' + '\n'
        r'$\bullet$ Signed-density factor: $2 + 2(4+18) = 46$' + '\n'
        r'$\bullet$ Scale selection: $92/512 = 23/128 < 1/2$' + '\n'
        r'$\bullet$ Plane ($\delta = 2/3$): $\frac{5}{2}\cdot\frac{1}{3} = 5/6 < 1$'
    )
    ax2.text(0.97, 0.96, summary_txt, transform=ax2.transAxes,
             ha='right', va='top', fontsize=7.5, color='#0f172a',
             bbox=dict(boxstyle='round,pad=0.35', facecolor='#f8fafc', edgecolor='#cbd5e1'))

    ax2.set_xlim(0.6, 12.4)
    ax2.set_ylim(1.5e-4, 0.85)
    ax2.set_xticks(ns)
    ax2.set_xlabel(r'Truncation index $N$ of test vector $u^{(N)} = \mathbf{1}_{\{0,\dots,N-1\}} \in B_{c_0(\mathbb{N})}$')
    ax2.set_ylabel(r'Gap to unit norm $1 - \varphi(u^{(N)})$ (log scale)')
    ax2.set_title(r'(b) Non-attaining witness & exact budget constants', fontsize=9.8, fontweight='bold')
    ax2.legend(loc='lower left', fontsize=7.6, frameon=True, framealpha=0.92, edgecolor='#cbd5e1')
    ax2.grid(True, which='both', alpha=0.22, lw=0.6)

    fig.tight_layout(pad=1.2)
    fig.savefig(OUTDIR / 'twoscale_and_dyadic.png', dpi=300, bbox_inches='tight', pad_inches=0.05)
    plt.close(fig)


if __name__ == '__main__':
    make_hero_graphic()
    make_discovery_architecture()
    make_twoscale_and_dyadic()
    print('GENERATED:', sorted(p.name for p in OUTDIR.glob('*.png')))
