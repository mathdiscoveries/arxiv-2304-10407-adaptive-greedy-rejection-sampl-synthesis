"""Generate publication-grade figures for the Gaussian AGRS manuscript."""

import math
import os
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

# Reuse exact computational routines from compute.py
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
PAPER_DIR = os.path.dirname(SCRIPT_DIR)
sys.path.insert(0, PAPER_DIR)
import compute as comp  # noqa: E402


NAVY = '#1B365D'
TEAL = '#0E7C7B'
CORAL = '#D64933'
GOLD = '#D49A2A'
SLATE = '#4A5568'
LIGHT_BG = '#F8FAFC'
GRID_COLOR = '#E2E8F0'

plt.rcParams.update({
    'font.family': 'DejaVu Serif',
    'axes.edgecolor': '#CBD5E1',
    'axes.linewidth': 0.8,
    'grid.color': GRID_COLOR,
    'grid.linewidth': 0.6,
    'xtick.color': '#334155',
    'ytick.color': '#334155',
    'text.color': '#1E293B',
})


def make_hero() -> None:
    """Wide-banner 3-panel pure-mathematics hero figure (aspect ~3.6:1)."""
    fig, axes = plt.subplots(1, 3, figsize=(13.8, 3.8), dpi=300)
    fig.patch.set_facecolor('white')

    # Panel A: 1D Shifted-CDF Nested Covering Geometry
    ax = axes[0]
    ax.set_facecolor(LIGHT_BG)
    i_val = 1.2
    m_val = 1.0
    t = math.exp(-i_val)
    one_m_t2 = -math.expm1(-2.0 * i_val)
    lam = one_m_t2 / (t * t)
    w_list, _ = comp.centered_1d_sequence(i_val, max_k=12)
    l_list, u_list, s_list, r_list, a, r_max_log = comp.shifted_1d_sequence(
        i_val, m_val, w_list, max_k=10
    )
    nu = a
    xs = np.linspace(-1.5, 4.2, 500)
    rs = np.exp(r_max_log - 0.5 * lam * (xs - nu) ** 2)
    ax.plot(xs, rs, color=NAVY, lw=2.0, label=r'$r_\mu(x)=dQ_\mu/dP$')
    ax.fill_between(xs, 0, rs, color=NAVY, alpha=0.08)

    colors_k = [TEAL, GOLD, CORAL]
    # Compute midpoint CDF bounds B_k for k=2,3,4
    ell_prev, r_prev = 0.0, 1.0
    for k in range(2, 5):
        rk = r_list[k - 1]
        pk = comp.phi_cdf(nu - rk)
        qk = comp.phi_cdf(nu + rk)
        wk = w_list[k - 1]
        lo = max(ell_prev, qk - wk)
        hi = min(pk, r_prev - wk)
        ell_k = 0.5 * (lo + hi)
        rk_win = ell_k + wk
        ell_prev, r_prev = ell_k, rk_win
        # Invert Phi via bisection
        def inv_phi(p):
            lo_x, hi_x = -8.0, 8.0
            for _ in range(60):
                mid = 0.5 * (lo_x + hi_x)
                if comp.phi_cdf(mid) < p:
                    lo_x = mid
                else:
                    hi_x = mid
            return 0.5 * (lo_x + hi_x)

        b_lo, b_hi = inv_phi(ell_k), inv_phi(rk_win)
        h_lo, h_hi = nu - rk, nu + rk
        lk = l_list[k - 1]
        col = colors_k[k - 2]
        ax.hlines(lk, h_lo, h_hi, color=col, lw=2.6, label=rf'$\mathcal{{H}}_{k-1}^\mu \subseteq B_{k}^{{\mathrm{{cdf}}}}$')
        ax.plot([b_lo, b_hi], [lk, lk], color=col, lw=1.2, ls='--', alpha=0.85)
        ax.plot([b_lo, b_hi], [lk, lk], '|', color=col, ms=7, mew=1.4)

    ax.set_xlim(-1.2, 4.0)
    ax.set_ylim(0, min(float(np.max(rs)) * 1.12, 11.5))
    ax.set_xlabel(r'Normalized coordinate $x / s_P$', fontsize=9)
    ax.set_ylabel(r'Density ratio $r_\mu(x)$', fontsize=9)
    ax.set_title(r'(a) 1D Nested Shifted-CDF Covers', fontsize=10, fontweight='bold', color=NAVY)
    ax.grid(True, alpha=0.6)
    ax.legend(fontsize=7.2, loc='upper left', frameon=True, facecolor='white', framealpha=0.92)

    # Panel B: Multivariate sharp slope 1/gamma_d
    ax = axes[1]
    ax.set_facecolor(LIGHT_BG)
    ds = np.arange(1, 31)
    slopes = np.array([1.0 / (0.5 * d * math.log(1.0 + 2.0 / d)) for d in ds])
    ax.plot(ds, slopes, color=NAVY, lw=2.2, marker='o', ms=3.5, markevery=2, label=r'Exact slope $1/\gamma_d$')
    ax.axhline(1.0, color=SLATE, lw=1.2, ls='--', label=r'High-dim limit $1$')
    ax.axhline(2.0 / math.log(3.0), color=CORAL, lw=1.1, ls=':', label=r'$d=1$: $2/\ln 3 \approx 1.820$')
    ax.scatter([1, 2, 3, 5, 10], [slopes[0], slopes[1], slopes[2], slopes[4], slopes[9]],
               color=CORAL, s=26, zorder=5)
    ax.annotate(r'$2/\ln 3$', xy=(1, slopes[0]), xytext=(3.5, 1.68),
                fontsize=8, color=CORAL, arrowprops=dict(arrowstyle='->', color=CORAL, lw=0.9))
    ax.annotate(r'$1/\ln 2$', xy=(2, slopes[1]), xytext=(5.5, 1.49),
                fontsize=8, color=NAVY, arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.9))
    ax.set_xlim(0.5, 30.5)
    ax.set_ylim(0.95, 1.92)
    ax.set_xlabel(r'Dimension $d$', fontsize=9)
    ax.set_ylabel(r'Large-shift slope $\lim\,\mathbb{E}[K\mid\mu]/D_{\mathrm{KL}}$', fontsize=8.5)
    ax.set_title(r'(b) Sharp Multivariate Slope $1/\gamma_d$', fontsize=10, fontweight='bold', color=NAVY)
    ax.grid(True, alpha=0.6)
    ax.legend(fontsize=8, loc='upper right', bbox_to_anchor=(1, 0.85),
              frameon=False)

    # Panel C: Iterated-log runtime vs Bounded Marginal Entropy
    ax = axes[2]
    ax.set_facecolor(LIGHT_BG)
    i_vals = [0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0]
    ek_vals = []
    h_vals = []
    ls_vals = []
    for iv in i_vals:
        s = comp.prior_summary_1d(iv, max_k=55, n_z=81)
        ek_vals.append(s['ek_prior'])
        h_vals.append(s['h_marg'])
        ls_vals.append(s['log_star'])

    ax.semilogx(i_vals, ek_vals, color=NAVY, lw=2.2, marker='s', ms=4.5, label=r'Prior runtime $\mathbb{E}[K]$')
    ax.semilogx(i_vals, ls_vals, color=GOLD, lw=1.6, ls='--', marker='^', ms=4.0, label=r'$\log^*(e^I)$')
    ax.semilogx(i_vals, h_vals, color=TEAL, lw=2.2, marker='o', ms=4.5, label=r'Marginal entropy $H[K]$ (nats)')
    ax.axhline(4.3, color=CORAL, lw=1.2, ls=':', label=r'Uniform bound $H[K] < 4.3$')
    ax.set_xlabel(r'Channel mutual information $I = \ln(1/t)$ (nats)', fontsize=8.8)
    ax.set_ylabel(r'Proposals / Entropy (nats)', fontsize=9)
    ax.set_ylim(0.5, 6.8)
    ax.set_title(r'(c) $\log^*$ Runtime vs. Bounded $H[K]$', fontsize=10, fontweight='bold', color=NAVY)
    ax.grid(True, alpha=0.6)
    ax.legend(fontsize=8, loc='upper left', frameon=False)

    plt.tight_layout(pad=1.2, w_pad=1.6)
    out = os.path.join(SCRIPT_DIR, 'hero_gaussian_agrs.png')
    fig.savefig(out, dpi=300, bbox_inches='tight')
    plt.close(fig)
    print(f'Saved {out}')


def make_fig1() -> None:
    """Figure 1: Multivariate contraction, rescaled mass C_*, and radial monotonicity."""
    fig, axes = plt.subplots(1, 2, figsize=(10.5, 4.1), dpi=300)
    fig.patch.set_facecolor('white')

    # Panel A: e^{gamma_d k} w_k -> C_*(d, lambda)
    ax = axes[0]
    ax.set_facecolor(LIGHT_BG)
    lam = 3.0
    palette = {1: NAVY, 2: TEAL, 3: GOLD, 5: CORAL}
    for d in [1, 2, 3, 5]:
        w_d, _ = comp.centered_d_sequence(d, lam, steps=20)
        gd = 0.5 * d * math.log(1.0 + 2.0 / d)
        ks = np.arange(1, len(w_d))
        rescaled = np.array([math.exp(gd * k) * w_d[k] for k in ks])
        ax.plot(ks, rescaled, color=palette[d], lw=2.0, marker='o', ms=3.5, label=rf'$d={d}$ ($\gamma_{d}={gd:.3f}$)')
        ax.axhline(rescaled[-1], color=palette[d], lw=0.8, ls=':', alpha=0.6)
    ax.set_xlabel(r'Iteration index $k$', fontsize=9.5)
    ax.set_ylabel(r'Rescaled centered mass $e^{\gamma_d k} w_k$', fontsize=9.5)
    ax.set_title(r'(a) Convergence $e^{\gamma_d k} w_k \to C_*(d, \lambda)$ ($\lambda=3$)', fontsize=10, fontweight='bold', color=NAVY)
    ax.set_ylim(0.18, 0.94)
    ax.grid(True, alpha=0.6)
    ax.legend(fontsize=7.4, loc='center right', bbox_to_anchor=(0.99, 0.22), frameon=True, facecolor='white', framealpha=0.95)

    # Panel B: Strict radial monotonicity u_k^mu / w_k vs shift a = ||mu|| s_P / sigma^2
    ax = axes[1]
    ax.set_facecolor(LIGHT_BG)
    d = 3
    lam = 2.0
    w_d, _ = comp.centered_d_sequence(d, lam, steps=8)
    a_vals = np.linspace(0.0, 3.2, 25)
    for k, col in [(1, NAVY), (2, TEAL), (4, GOLD), (6, CORAL)]:
        ratios = []
        for a in a_vals:
            r_max_log = 0.5 * d * math.log1p(lam) + 0.5 * (lam / (1.0 + lam)) * a * a
            l_val = 0.0
            s_val = 1.0
            uk = 1.0
            for j in range(1, k + 1):
                l_val += s_val / w_d[j - 1]
                r2 = (2.0 / lam) * (r_max_log - math.log(l_val))
                uk = comp.ncx2_cdf(r2, d, a * a)
                qk = comp.ncx2_cdf((1.0 + lam) * r2, d, (a * a) / (1.0 + lam))
                s_val = qk - l_val * uk
            ratios.append(uk / w_d[k])
        ax.plot(a_vals, ratios, color=col, lw=2.0, label=rf'Step $k={k}$')
    ax.axhline(1.0, color=SLATE, lw=1.0, ls='--', alpha=0.7)
    ax.set_xlabel(r'Normalized mode shift $a = \|\mu\| s_P / \sigma^2$', fontsize=9.5)
    ax.set_ylabel(r'Superlevel mass ratio $P(\mathcal{H}_k^\mu) / w_k$', fontsize=9.5)
    ax.set_title(r'(b) Strict Radial Monotonicity in $\mathbb{R}^3$ ($\lambda=2$)', fontsize=10, fontweight='bold', color=NAVY)
    ax.set_ylim(0.0, 1.06)
    ax.grid(True, alpha=0.6)
    ax.legend(fontsize=8.0, loc='lower left', frameon=True, facecolor='white', framealpha=0.92)

    plt.tight_layout(pad=1.2, w_pad=1.8)
    out = os.path.join(SCRIPT_DIR, 'fig1_multivariate_scaling.png')
    fig.savefig(out, dpi=300, bbox_inches='tight')
    plt.close(fig)
    print(f'Saved {out}')


def make_fig2() -> None:
    """Figure 2: Four-term excess decomposition and small-KL lower barrier."""
    fig, axes = plt.subplots(1, 2, figsize=(10.5, 4.1), dpi=300)
    fig.patch.set_facecolor('white')

    # Panel A: Stacked bar chart of the 4-term excess decomposition
    ax = axes[0]
    ax.set_facecolor(LIGHT_BG)
    i_vals = [1.0, 2.0, 5.0, 10.0, 20.0, 50.0]
    labels = [rf'$I={int(iv)}$' for iv in i_vals]
    t1, t2, t3, t4 = [], [], [], []
    for iv in i_vals:
        s = comp.prior_summary_1d(iv, max_k=60, n_z=101)
        t1.append(s['i_k_mu'])
        t2.append(s['i_xk_k'])
        t3.append(s['neg_log_surv'])
        t4.append(s['neg_log_beta'])
    x = np.arange(len(i_vals))
    w_bar = 0.56
    t1 = np.array(t1)
    t2 = np.array(t2)
    t3 = np.array(t3)
    t4 = np.array(t4)
    ax.bar(x, t1, width=w_bar, color=NAVY, label=r'$I(K;\mu)$')
    ax.bar(x, t2, width=w_bar, bottom=t1, color=TEAL, label=r'$I(X_K;K\mid\mu)$')
    ax.bar(x, t3, width=w_bar, bottom=t1 + t2, color=GOLD, label=r'$\mathbb{E}[-\ln S_K^\mu]$')
    ax.bar(x, t4, width=w_bar, bottom=t1 + t2 + t3, color=CORAL, label=r'$\mathbb{E}[-\ln \beta_K^\mu(X_K)]$')
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=8.5)
    ax.set_ylabel(r'Ideal coding-cost excess (nats)', fontsize=9.5)
    ax.set_title(r'(a) Exact Four-Term Excess Decomposition ($d=1$)', fontsize=10, fontweight='bold', color=NAVY)
    ax.set_ylim(0.0, max(t1 + t2 + t3 + t4) * 1.25)
    ax.grid(True, axis='y', alpha=0.6)
    ax.legend(fontsize=7.6, loc='upper right', ncol=2, frameon=True, facecolor='white', framealpha=0.92)

    # Panel B: Small-KL lower barrier as t -> 1^-
    ax = axes[1]
    ax.set_facecolor(LIGHT_BG)
    eps_vals = np.logspace(-4, -0.3, 45)
    ratios = []
    rescaled = []
    barrier_const = math.sqrt(2.0 / (math.pi * math.e))
    for eps in eps_vals:
        t = 1.0 - eps
        lam = (1.0 - t * t) / (t * t)
        r1 = math.sqrt(math.log1p(lam) / lam)
        s2 = math.erf(r1 / (t * comp.SQRT2)) - math.erf(r1 / comp.SQRT2)
        dkl = 0.5 * (math.log1p(lam) - lam / (1.0 + lam))
        ratios.append(s2 / dkl)
        rescaled.append(eps * s2 / dkl)

    ax.loglog(eps_vals, ratios, color=NAVY, lw=2.2, label=r'$S_2^0 / D_{\mathrm{KL}}[Q_0\|P]$')
    ax.loglog(eps_vals, barrier_const / eps_vals, color=CORAL, lw=1.6, ls='--',
              label=r'Asymptote $\sqrt{2/(\pi e)}\,(1-t)^{-1}$')
    ax.invert_xaxis()
    ax.set_xlabel(r'Noise-ratio gap $1 - t$ (decreasing to $0$)', fontsize=9.5)
    ax.set_ylabel(r'Centered ratio lower bound $(\mathbb{E}[K|0]-1)/D_{\mathrm{KL}}$', fontsize=8.8)
    ax.set_title(r'(b) Small-KL Lower Barrier as $t \uparrow 1$', fontsize=10, fontweight='bold', color=NAVY)
    ax.grid(True, which='both', alpha=0.5)
    ax.legend(fontsize=8.0, loc='upper left', frameon=True, facecolor='white', framealpha=0.92)

    plt.tight_layout(pad=1.2, w_pad=1.8)
    out = os.path.join(SCRIPT_DIR, 'fig2_iterated_log_and_entropy.png')
    fig.savefig(out, dpi=300, bbox_inches='tight')
    plt.close(fig)
    print(f'Saved {out}')


def main() -> None:
    make_hero()
    make_fig1()
    make_fig2()


if __name__ == '__main__':
    main()
