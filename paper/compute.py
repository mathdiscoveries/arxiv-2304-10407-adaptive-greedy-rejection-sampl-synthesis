"""Hermetic pure-stdlib computation and verification script for Gaussian AGRS.

Checks selected rational inequalities and numerical examples related to
Theorems 1-4 using Python's standard library. The Lean library proves the
general statements.
"""

from bisect import bisect_right
from fractions import Fraction
import math

from ouropen_emit import Emitter


SQRT2 = math.sqrt(2.0)
SQRT_2_OVER_PI = math.sqrt(2.0 / math.pi)
LN3 = math.log(3.0)


def gammainc_p(a: float, x: float) -> float:
    """Regularized lower incomplete gamma P(a, x) via series / Lentz CF."""
    if x <= 0.0:
        return 0.0
    if x < a + 1.0:
        ap = a
        term = 1.0 / a
        total = term
        for _ in range(300):
            ap += 1.0
            term *= x / ap
            total += term
            if abs(term) <= abs(total) * 1e-16:
                break
        return total * math.exp(-x + a * math.log(x) - math.lgamma(a))
    # Lentz continued fraction for Q(a, x) = 1 - P(a, x)
    fpmin = 1e-300
    b = x + 1.0 - a
    c = 1.0 / fpmin
    d = 1.0 / b
    h = d
    for i in range(1, 300):
        an = -i * (i - a)
        b += 2.0
        d = an * d + b
        if abs(d) < fpmin:
            d = fpmin
        c = b + an / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-15:
            break
    q_val = math.exp(-x + a * math.log(x) - math.lgamma(a)) * h
    return max(0.0, min(1.0, 1.0 - q_val))


def ncx2_cdf(x: float, d: int, nc: float) -> float:
    """Noncentral chi-square CDF P(chi^2(d, nc) <= x) via Poisson mixture."""
    if x <= 0.0:
        return 0.0
    if nc <= 0.0:
        return gammainc_p(0.5 * d, 0.5 * x)
    lam = 0.5 * nc
    j0 = int(lam)
    log_w0 = -lam + j0 * math.log(lam) - math.lgamma(j0 + 1)
    w0 = math.exp(log_w0)
    total = w0 * gammainc_p(0.5 * d + j0, 0.5 * x)
    w_sum = w0
    # Downward from j0
    w = w0
    for j in range(j0, 0, -1):
        w = w * j / lam
        w_sum += w
        total += w * gammainc_p(0.5 * d + (j - 1), 0.5 * x)
        if w < 1e-17 and (j0 - j) > 10:
            break
    # Upward from j0
    w = w0
    j = j0
    while True:
        j += 1
        w = w * lam / j
        w_sum += w
        total += w * gammainc_p(0.5 * d + j, 0.5 * x)
        if w < 1e-17 and (j - j0) > 10:
            break
        if j > j0 + 5000:
            break
    if abs(1.0 - w_sum) > 1e-12:
        raise RuntimeError(f'Poisson mixture tail too large: {1.0 - w_sum}')
    return max(0.0, min(1.0, total))


def erf_accurate(z: float) -> float:
    """High-accuracy erf(z) avoiding cancellation for tiny z >= 0."""
    if z < 1e-4:
        z2 = z * z
        return (2.0 / math.sqrt(math.pi)) * z * (
            1.0 - z2 / 3.0 + z2 * z2 / 10.0 - z2 * z2 * z2 / 42.0
        )
    return math.erf(z)


def log_star_from_I(i_val: float) -> int:
    """Uses the identity log*(exp(I)) = 1 + log*(I) for I > 0.

    Floating-point logarithms can round across a threshold.
    """
    c = 1
    x = i_val
    while x > 1.0:
        x = math.log(x)
        c += 1
    return c


def centered_d_sequence(d: int, lam: float, steps: int):
    """Centered d-dimensional Gaussian AGRS sequence (w_k, R_k^2).

    For (1 + lam) * R_k^2 / 2 < 2, use a series for the numerator difference
    D - N to reduce cancellation at small radii. Corresponding terms can
    still nearly cancel when lam is small.
    """
    a = 0.5 * d
    r2 = d * math.log1p(lam) / lam
    w_list = [1.0]
    r2_list = [None]
    for _ in range(steps):
        x = 0.5 * r2
        wk = gammainc_p(a, x)
        w_list.append(wk)
        r2_list.append(r2)
        if (1.0 + lam) * x < 2.0:
            # Exact series for (D - N) / D where D = sum (-x)^n/(n!(a+n)),
            # N = sum (-(1+lam)x)^n/(n!(a+n))
            denom = 0.0
            diff_num = 0.0
            neg_x_pow = 1.0
            neg_lx_pow = 1.0
            fact = 1.0
            for n in range(40):
                if n > 0:
                    fact *= n
                    neg_x_pow *= -x
                    neg_lx_pow *= -(1.0 + lam) * x
                term_d = neg_x_pow / (fact * (a + n))
                denom += term_d
                if n > 0:
                    term_n = neg_lx_pow / (fact * (a + n))
                    diff_num += term_d - term_n
                if n > 4 and abs(term_d) < 1e-17 * abs(denom):
                    break
            one_minus_exp = diff_num / denom
            r2_next = (-2.0 / lam) * math.log1p(-one_minus_exp)
        else:
            qk = gammainc_p(a, (1.0 + lam) * x)
            ratio = qk / wk
            r2_next = (d * math.log1p(lam) - 2.0 * math.log(ratio)) / lam
        if r2_next <= 0.0:
            break
        r2 = r2_next
    return w_list, r2_list


def centered_1d_sequence(i_val: float, max_k: int = 80):
    """Centered 1D sequence (w_k, y_k = R_k / t) parameterized by I = ln(1/t)."""
    t = math.exp(-i_val)
    one_m_t2 = -math.expm1(-2.0 * i_val)
    y = math.sqrt(2.0 * i_val / one_m_t2)
    w_list = [1.0]
    y_list = [None]
    for _ in range(max_k):
        ty = t * y
        wk = erf_accurate(ty / SQRT2)
        w_list.append(wk)
        y_list.append(y)
        if y < 1.2:
            # This series for 1 - D(y) / N_t(y) reduces cancellation for small y.
            # Subtracting terms can still lose precision when t is near 1.
            # N_t(y)/y = sum_{n>=0} (-(t*y)^2/2)^n / (n! (2n+1))
            # D(y)/y   = sum_{n>=0} (-y^2/2)^n / (n! (2n+1))
            nt_val = 0.0
            diff_val = 0.0
            u_pow = 1.0
            tu_pow = 1.0
            fact = 1.0
            half_y2 = 0.5 * y * y
            half_ty2 = 0.5 * ty * ty
            for n in range(40):
                if n > 0:
                    fact *= n
                    u_pow *= -half_y2
                    tu_pow *= -half_ty2
                tn = tu_pow / (fact * (2 * n + 1))
                td = u_pow / (fact * (2 * n + 1))
                nt_val += tn
                if n > 0:
                    diff_val += tn - td
                if n > 4 and abs(td) < 1e-17 * abs(nt_val):
                    break
            one_minus_exp = diff_val / nt_val
            y2_next = (-2.0 / one_m_t2) * math.log1p(-one_minus_exp)
        else:
            qk = erf_accurate(y / SQRT2)
            ln_wk_over_t = math.log(wk) + i_val
            y2_next = 2.0 * (ln_wk_over_t - math.log(qk)) / one_m_t2
        if y2_next <= 0.0:
            break
        y = math.sqrt(y2_next)
    return w_list, y_list


def phi_interval(center: float, radius: float) -> float:
    """Approximate P(|Z - center| <= radius) for Z ~ N(0, 1).

    Use a small-radius series or an erfc difference for the nonnegative
    centers used here. Callers should reflect negative centers before
    using the erfc difference.
    """
    if radius <= 0.0:
        return 0.0
    if radius < 1e-3:
        # Taylor expansion of int_{-r}^{r} phi(a + u) du through r^7.
        # Terms of order r^9 and higher are omitted.
        a = center
        a2 = a * a
        r2 = radius * radius
        c2 = (a2 - 1.0) / 6.0
        c4 = (a2 * a2 - 6.0 * a2 + 3.0) / 120.0
        c6 = (a2**3 - 15.0 * a2 * a2 + 45.0 * a2 - 15.0) / 5040.0
        return (
            SQRT_2_OVER_PI
            * radius
            * math.exp(-0.5 * a2)
            * (1.0 + r2 * (c2 + r2 * (c4 + r2 * c6)))
        )
    return 0.5 * (
        math.erfc((center - radius) / SQRT2)
        - math.erfc((center + radius) / SQRT2)
    )


def shifted_1d_sequence(i_val: float, m_val: float, w_list, max_k: int = 80):
    """Shifted 1D AGRS sequence (L_k, u_k, S_{k+1}, R_k^mu) at given (I, m)."""
    t = math.exp(-i_val)
    one_m_t2 = -math.expm1(-2.0 * i_val)
    a = abs(m_val) / one_m_t2
    r_max_log = i_val + 0.5 * one_m_t2 * a * a
    l_val = 0.0
    s_val = 1.0
    l_list = [0.0]
    s_list = [1.0]
    u_list = [1.0]
    r_list = [None]
    for k in range(1, min(max_k, len(w_list))):
        l_val = l_val + s_val / w_list[k - 1]
        log_gap = r_max_log - math.log(l_val)
        if log_gap <= 0.0:
            break
        # y_a = R_k^mu / t = sqrt(2 * log_gap / (1 - t^2)), ra = t * y_a
        ya = math.sqrt(2.0 * log_gap / one_m_t2)
        ra = t * ya
        uk = phi_interval(a, ra)
        qk = phi_interval(a * t, ya)
        sk1 = qk - l_val * uk
        if sk1 <= 0.0:
            sk1 = 0.0
        l_list.append(l_val)
        u_list.append(uk)
        s_list.append(sk1)
        r_list.append(ra)
        s_val = sk1
        if s_val < 1e-15:
            break
    return l_list, u_list, s_list, r_list, a, r_max_log


def phi_cdf(x: float) -> float:
    return 0.5 * math.erfc(-x / SQRT2)


def verify_1d_midpoint_cdf(i_val: float, m_val: float, w_list, steps: int = 18):
    """Verify the explicit Theorem 1(4) midpoint shifted-CDF construction."""
    l_list, u_list, s_list, r_list, a, _ = shifted_1d_sequence(
        i_val, m_val, w_list, max_k=steps + 1
    )
    nu = (1.0 if m_val >= 0.0 else -1.0) * a
    ell_prev = 0.0
    r_prev = 1.0
    ok = True
    checked = 0
    for k in range(2, min(steps + 1, len(r_list))):
        rk = r_list[k - 1]
        if rk is None:
            break
        pk = phi_cdf(nu - rk)
        qk = phi_cdf(nu + rk)
        wk = w_list[k - 1]
        if qk - pk > wk + 1e-10:
            ok = False
        lo = max(ell_prev, qk - wk)
        hi = min(pk, r_prev - wk)
        if lo > hi + 1e-10:
            ok = False
        ell_k = 0.5 * (lo + hi)
        rk_win = ell_k + wk
        # Check coverage, nesting, interiority, and equal mass
        if not (
            0.0 < ell_k < rk_win < 1.0
            and ell_k <= pk + 1e-10
            and qk <= rk_win + 1e-10
            and ell_prev <= ell_k + 1e-10
            and rk_win <= r_prev + 1e-10
        ):
            ok = False
        ell_prev, r_prev = ell_k, rk_win
        checked += 1
    return ok, checked


def layer_nodes(center, radii, t, resolution):
    """Tanh-sinh nodes in target coordinates, split at every level."""
    # x = |m| + t*z, so x = a +/- R_k gives z = a*t +/- R_k/t.
    cuts = {-9.0, 0.0, 9.0}
    for radius in radii[1:]:
        for z in (center - radius / t, center + radius / t):
            if -9.0 < z < 9.0:
                cuts.add(z)
    edges = sorted(cuts)
    rule = []
    for j in range(-3 * resolution, 3 * resolution + 1):
        u = j / resolution
        v = math.pi / 2 * math.sinh(u)
        weight = math.pi / 2 * math.cosh(u) / math.cosh(v)**2
        rule.append((math.tanh(v), weight / resolution))
    for left, right in zip(edges, edges[1:]):
        mid = (left + right) / 2
        half = (right - left) / 2
        for node, weight in rule:
            z = mid + half * node
            yield z, half * weight * math.exp(-z*z/2) / math.sqrt(2*math.pi)


def pointwise_excess_1d(i_val, m_val, w_list, max_k=55, resolution=16):
    """Compute the two logarithmic integrals on each smooth interval."""
    t = math.exp(-i_val)
    one_m_t2 = -math.expm1(-2.0 * i_val)
    dkl = i_val + 0.5 * (m_val * m_val - one_m_t2)
    l_list, _, s_list, r_list, a, _ = shifted_1d_sequence(
        i_val, m_val, w_list, max_k=max_k
    )
    k_max = len(s_list) - 1
    p_list = []
    for k in range(1, k_max + 1):
        pk = max(0.0, s_list[k - 1] - s_list[k])
        p_list.append(pk)
    p_sum = sum(p_list)
    h_cond = 0.0
    neg_log_mass = 0.0
    neg_log_surv = 0.0
    for idx, pk in enumerate(p_list):
        if pk <= 1e-300:
            continue
        k = idx + 1
        h_cond += -pk * math.log(pk)
        neg_log_mass += pk * (-math.log(w_list[k - 1]))
        neg_log_surv += pk * (-math.log(s_list[k - 1]))

    # At r in [L_j, L_{j+1}), layers 1 through j have beta = 1.
    # Cache sum(alpha) and sum(alpha log(alpha/p)) for those layers.
    # Only the next layer can contribute to the beta integral.
    mass = [0.0]
    moment = [0.0]
    slopes = []
    for k, pk in enumerate(p_list):
        slope = s_list[k] / w_list[k]
        slopes.append(slope)
        alpha = slope if pk > 1e-300 else 0.0
        term = alpha * math.log(alpha / pk) if alpha else 0.0
        mass.append(mass[-1] + alpha)
        moment.append(moment[-1] + term)

    i_xk_k = 0.0
    neg_log_beta = 0.0
    for z, weight_q in layer_nodes(a * t, r_list, t, resolution):
        x = abs(m_val) + t * z
        log_r = i_val + 0.5 * x * x - 0.5 * z * z
        r = math.exp(log_r) if log_r <= 700.0 else math.inf
        j = bisect_right(l_list, r) - 1
        weight_p = weight_q * math.exp(-log_r)
        i_xk_k += weight_p * (moment[j] - mass[j] * log_r)
        if j < k_max and p_list[j] > 1e-300 and r > l_list[j]:
            alpha = min(r - l_list[j], slopes[j])
            i_xk_k += weight_p * alpha * (math.log(alpha / p_list[j]) - log_r)
            neg_log_beta -= weight_p * alpha * math.log(alpha / slopes[j])

    lhs = h_cond + neg_log_mass - dkl
    rhs = i_xk_k + neg_log_surv + neg_log_beta
    return {
        'dkl': dkl,
        'ek': sum(s_list),
        'p_list': p_list,
        'p_sum': p_sum,
        'h_cond': h_cond,
        'neg_log_mass': neg_log_mass,
        'neg_log_surv': neg_log_surv,
        'neg_log_beta': neg_log_beta,
        'i_xk_k': i_xk_k,
        'lhs': lhs,
        'rhs': rhs,
        'err': abs(lhs - rhs),
    }


def prior_summary_1d(i_val: float, max_k: int = 60, n_z: int = 121,
                     resolution: int = 16):
    """Gaussian-prior averages (mu ~ N(0, sigma^2)) by trapezoidal quadrature."""
    t = math.exp(-i_val)
    s_m = math.sqrt(-math.expm1(-2.0 * i_val))
    w_list, y_list = centered_1d_sequence(i_val, max_k=max_k)
    j_cross = next(j for j in range(1, len(y_list)) if y_list[j] <= 2.0)

    z_max = 6.5
    dz = 2.0 * z_max / (n_z - 1)
    marg_p = [0.0] * max_k
    ek_prior = 0.0
    l1_prior = 0.0
    neg_log_mass_prior = 0.0
    h_cond_prior = 0.0
    i_xk_k_prior = 0.0
    neg_log_surv_prior = 0.0
    neg_log_beta_prior = 0.0
    max_pt_err = 0.0

    # Exploit symmetry m <-> -m: integrate z in [0, z_max] with factor 2
    half_n = (n_z - 1) // 2
    for iz in range(half_n + 1):
        z = iz * dz
        w_q = (math.exp(-0.5 * z * z) / math.sqrt(2.0 * math.pi)) * dz
        if iz == 0:
            w_q *= 1.0  # midpoint of symmetric interval
        elif iz == half_n:
            w_q *= 1.0  # 2 * 0.5
        else:
            w_q *= 2.0
        m_val = s_m * z
        res = pointwise_excess_1d(i_val, m_val, w_list, max_k, resolution)
        max_pt_err = max(max_pt_err, res['err'])
        ek_prior += w_q * res['ek']
        l1_val = sum(
            abs((idx + 1) - j_cross) * pk
            for idx, pk in enumerate(res['p_list'])
        )
        l1_prior += w_q * l1_val
        neg_log_mass_prior += w_q * res['neg_log_mass']
        h_cond_prior += w_q * res['h_cond']
        i_xk_k_prior += w_q * res['i_xk_k']
        neg_log_surv_prior += w_q * res['neg_log_surv']
        neg_log_beta_prior += w_q * res['neg_log_beta']
        for idx, pk in enumerate(res['p_list']):
            marg_p[idx] += w_q * pk

    h_marg = sum(-p * math.log(p) for p in marg_p if p > 1e-300)
    i_k_mu = h_marg - h_cond_prior
    lhs_marg = h_marg + neg_log_mass_prior - i_val
    rhs_marg = (
        i_k_mu + i_xk_k_prior + neg_log_surv_prior + neg_log_beta_prior
    )
    return {
        'I': i_val,
        'log_star': log_star_from_I(i_val),
        'J': j_cross,
        'ek_prior': ek_prior,
        'l1_prior': l1_prior,
        'h_marg': h_marg,
        'neg_log_mass_prior': neg_log_mass_prior,
        'total_cost': h_marg + neg_log_mass_prior,
        'total_excess': lhs_marg,
        'i_k_mu': i_k_mu,
        'i_xk_k': i_xk_k_prior,
        'neg_log_surv': neg_log_surv_prior,
        'neg_log_beta': neg_log_beta_prior,
        'decomp_err': abs(lhs_marg - rhs_marg),
        'max_pt_err': max_pt_err,
    }


def main() -> None:
    e = Emitter()

    # ------------------------------------------------------------------
    # 1. Exact rational verification of elementary proof inequalities
    # ------------------------------------------------------------------
    e_lo = Fraction(2718, 1000)
    e_hi = Fraction(272, 100)
    pi_lo = Fraction(314, 100)
    pi_hi = Fraction(315, 100)
    sqrt2_lo = Fraction(141, 100)

    e.check('rat_lem31_sqrt_e', 324 * e_hi < 961)
    e.check('rat_lem31_81_pi_e', 81 * pi_hi * e_hi < 800)
    e.check('rat_lem31_upper_8_5', 256 * pi_lo > 800)
    e.check('rat_lem31_e_4_9', 3**4 * 3**9 < 5**9)
    e.check('rat_thm31_D2_gt_1', Fraction(41, 272) + Fraction(1, 13) > Fraction(1, 6))
    e.check('rat_lem32_33_10', 23820 < 24156)
    e.check('rat_lem32_363_pi_e', Fraction(363, 100) * pi_hi * e_hi < 36)
    e.check('rat_lem32_484_3', Fraction(484, 3) < 169)
    e.check('rat_lem33_e3_81_4', e_hi**3 < Fraction(81, 4))
    e.check(
        'rat_thm44_e12_33',
        sum(Fraction(12, 10) ** j / math.factorial(j) for j in range(6))
        > Fraction(33, 10),
    )
    e.check(
        'rat_thm42_e33_262',
        (e_lo**3) * (1 + Fraction(3, 10) + Fraction(9, 200) + Fraction(9, 2000))
        > Fraction(262, 10),
    )
    e.check(
        'rat_thm44_e35_32',
        (e_lo**3) * Fraction(1648, 1000) > 32
        and Fraction(1648, 1000) ** 2 < e_lo,
    )
    count = sum(c['name'].startswith('rat_') for c in e.checks)
    e.emit('rational_cert_count', count,
           note='Exact rational proof-constant certificates')

    # Cross-check pure-stdlib incomplete gamma against erf and exponential
    e.check(
        'gammainc_d1_exact',
        abs(gammainc_p(0.5, 0.5 * 1.3**2) - math.erf(1.3 / SQRT2)) < 1e-14,
    )
    e.check(
        'gammainc_d2_exact',
        abs(gammainc_p(1.0, 0.5 * 1.7**2) - (1.0 - math.exp(-0.5 * 1.7**2)))
        < 1e-14,
    )

    # ------------------------------------------------------------------
    # 2. Multivariate contraction rates gamma_d & sharp slopes 1/gamma_d
    # ------------------------------------------------------------------
    dims = [1, 2, 3, 4, 5, 10, 50, 100]
    gammas = {d: 0.5 * d * math.log(1.0 + 2.0 / d) for d in dims}
    slopes = {d: 1.0 / gammas[d] for d in dims}
    e.check(
        'slopes_strictly_decreasing',
        all(slopes[dims[i]] > slopes[dims[i + 1]] > 1.0 for i in range(len(dims) - 1)),
    )
    e.emit('gamma_d1', round(gammas[1], 6), note='1D contraction rate gamma_1 = (ln 3)/2')
    e.emit('slope_d1', round(slopes[1], 6), note='1D sharp large-shift slope 2/ln 3')
    e.emit('slope_d2', round(slopes[2], 6), note='2D sharp large-shift slope 1/ln 2')
    e.emit('slope_d3', round(slopes[3], 6), note='3D sharp large-shift slope 1/gamma_3')
    e.emit('slope_d5', round(slopes[5], 6), note='5D sharp large-shift slope 1/gamma_5')
    e.emit('slope_d10', round(slopes[10], 6), note='10D sharp large-shift slope 1/gamma_10')
    e.emit('slope_d100', round(slopes[100], 6), note='100D sharp large-shift slope 1/gamma_100')

    c1_intercept = 3.0 + 2.0 * (1.0 + math.exp(-1.0)) / LN3
    e.emit('affine_intercept_d1', c1_intercept, fmt='.5f', note='1D affine bound intercept 3 + 2(1 + e^-1)/ln 3')

    # Check centered contraction and the mass upper bound through step 22
    # on the test grid, then check that the last rescaled mass is positive.
    cstar_checks = True
    cstar_vals = {}
    for d in [1, 2, 3, 5]:
        lam = 3.0
        w_d, r2_d = centered_d_sequence(d, lam, steps=22)
        gd = gammas[d]
        md = ((0.5 * d) ** (0.5 * d)) / math.gamma(0.5 * d + 1.0)
        factor = (math.log1p(lam) / lam) ** (0.5 * d)
        if not (r2_d[1] < d):
            cstar_checks = False
        for k in range(1, len(r2_d) - 1):
            if not (r2_d[k + 1] < (d / (d + 2.0)) * r2_d[k]):
                cstar_checks = False
        for k in range(1, len(w_d)):
            if not (w_d[k] < md * factor * math.exp(-gd * (k - 1))):
                cstar_checks = False
        cstar_vals[d] = math.exp(gd * (len(w_d) - 1)) * w_d[-1]
        if not (cstar_vals[d] > 0.0):
            cstar_checks = False
    e.check('thm2_centered_contraction_d1_2_3_5', cstar_checks)
    e.emit('cstar_d1_lam3', round(cstar_vals[1], 6), note='Scaled mass at step 22 for (d, lambda) = (1, 3)')
    e.emit('cstar_d2_lam3', round(cstar_vals[2], 6), note='Scaled mass at step 22 for (d, lambda) = (2, 3)')
    e.emit('cstar_d3_lam3', round(cstar_vals[3], 6), note='Scaled mass at step 22 for (d, lambda) = (3, 3)')
    e.emit('cstar_d5_lam3', round(cstar_vals[5], 6), note='Scaled mass at step 22 for (d, lambda) = (5, 3)')

    # ------------------------------------------------------------------
    # 3. Multivariate strict radial monotonicity u_k^{mu_2} < u_k^{mu_1} <= w_k
    # ------------------------------------------------------------------
    rad_mono_ok = True
    rad_cases = 0
    for d in [1, 2, 3, 5]:
        lam = 2.0
        w_d, _ = centered_d_sequence(d, lam, steps=12)
        a_grid = [0.0, 0.5, 1.5, 3.0]
        u_by_a = []
        for a in a_grid:
            r_max_log = 0.5 * d * math.log1p(lam) + 0.5 * (lam / (1.0 + lam)) * a * a
            l_val = 0.0
            s_val = 1.0
            u_seq = [1.0]
            for k in range(1, 9):
                l_val += s_val / w_d[k - 1]
                r2 = (2.0 / lam) * (r_max_log - math.log(l_val))
                uk = ncx2_cdf(r2, d, a * a)
                qk = ncx2_cdf((1.0 + lam) * r2, d, (a * a) / (1.0 + lam))
                s_val = qk - l_val * uk
                if a == 0.0:
                    if not (abs(uk - w_d[k]) < 1e-10 and s_val > 0.0):
                        rad_mono_ok = False
                else:
                    if not (0.0 < uk < w_d[k] and s_val > 0.0):
                        rad_mono_ok = False
                u_seq.append(uk)
            u_by_a.append(u_seq)
        for k in range(1, 9):
            for idx in range(len(a_grid) - 1):
                if not (u_by_a[idx + 1][k] < u_by_a[idx][k]):
                    rad_mono_ok = False
                rad_cases += 1
    e.check('thm1_strict_radial_monotonicity_multidim', rad_mono_ok)
    e.emit('radial_mono_comparisons', rad_cases, note='Strict radial monotonicity pairs verified across d in {1,2,3,5}')

    # Verify explicit 1D midpoint shifted-CDF bounds (Theorem 1(4))
    cdf_ok = True
    cdf_steps_checked = 0
    for i_val in [0.5, 1.5, 4.0, 10.0]:
        w_1d, _ = centered_1d_sequence(i_val, max_k=30)
        for m_val in [-2.0, -0.5, 0.0, 0.5, 1.5, 2.5]:
            ok_pair, cnt = verify_1d_midpoint_cdf(i_val, m_val, w_1d, steps=12)
            if not ok_pair:
                cdf_ok = False
            cdf_steps_checked += cnt
    e.check('thm1_shifted_cdf_midpoint_construction', cdf_ok)
    e.emit('cdf_bound_checks', cdf_steps_checked, note='1D midpoint shifted-CDF bound steps verified')

    # ------------------------------------------------------------------
    # 4. Theorem 3: Crossover J(t), iterated-log law, large-shift & small-KL
    # ------------------------------------------------------------------
    i_grid = [0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0]
    j_bounds_ok = True
    prior_law_ok = True
    entropy_ok = True
    mass_bounds_ok = True
    decomp_ok = True

    columns = ('ek_prior', 'l1_prior', 'h_marg', 'neg_log_mass_prior',
               'i_k_mu', 'i_xk_k', 'neg_log_surv', 'neg_log_beta')
    changes = {key: 0.0 for key in columns}
    summaries = {}
    for i_val in i_grid:
        coarse = prior_summary_1d(i_val, max_k=65, n_z=91, resolution=8)
        s = prior_summary_1d(i_val, max_k=65, n_z=181, resolution=16)
        for key in columns:
            delta = abs(s[key] - coarse[key])
            changes[key] = max(changes[key], delta)
            e.check(f'refine_{key}_I{i_val:g}',
                    delta < 1e-8 and round(s[key], 4) == round(coarse[key], 4),
                    detail=f'Absolute change {delta:.3g}')
        summaries[i_val] = s
        if not (s['log_star'] - 2 <= s['J'] <= s['log_star'] + 1):
            j_bounds_ok = False
        if not (s['log_star'] - 16.0 < s['ek_prior'] < s['log_star'] + 8.0):
            prior_law_ok = False
        if not (s['l1_prior'] < 12.6 and s['h_marg'] < 4.3):
            entropy_ok = False
        if not (
            i_val - 2.2 < s['neg_log_mass_prior'] < i_val + 5.5
            and i_val < s['total_cost'] < i_val + 9.8
        ):
            mass_bounds_ok = False
        if not (
            s['decomp_err'] < 1e-4
            and s['max_pt_err'] < 3e-3
            and s['i_k_mu'] >= -1e-12
            and s['i_xk_k'] >= -1e-12
            and s['neg_log_surv'] > 0.0
            and s['neg_log_beta'] > 0.0
        ):
            decomp_ok = False

    e.check('thm3_crossover_logstar_bounds', j_bounds_ok)
    e.check('thm3_prior_iterated_log_law', prior_law_ok)
    e.check('thm4_l1_and_marginal_entropy_lt_4_3', entropy_ok)
    e.check('thm4_ideal_bound_mass_and_total_cost', mass_bounds_ok)
    e.check('thm4_four_term_excess_identity', decomp_ok)

    # Emit table values for I = 1, 2, 5, 10, 20, 50 nats
    for i_key, tag in [(1.0, 'I1'), (2.0, 'I2'), (5.0, 'I5'), (10.0, 'I10'), (20.0, 'I20'), (50.0, 'I50')]:
        s = summaries[i_key]
        e.emit(f'logstar_{tag}', s['log_star'], note=f'log*(exp({i_key}))')
        e.emit(f'J_{tag}', s['J'], note=f'Crossover index J(t) at I={i_key}')
        e.emit(f'ek_prior_{tag}', round(s['ek_prior'], 4), fmt='.4f', note=f'Prior mean runtime E[K] at I={i_key}')
        e.emit(f'l1_prior_{tag}', round(s['l1_prior'], 4), fmt='.4f', note=f'Prior L1 deviation E[|K-J|] at I={i_key}')
        e.emit(f'hmarg_{tag}', round(s['h_marg'], 4), fmt='.4f', note=f'Marginal index entropy H[K] (nats) at I={i_key}')
        e.emit(f'mass_cost_{tag}', round(s['neg_log_mass_prior'], 4), fmt='.4f', note=f'Ideal bound-mass cost E[-ln P(B_K)] at I={i_key}')
        e.emit(f'excess_{tag}', round(s['total_excess'], 4), fmt='.4f', note=f'Total ideal excess H[K]+E[-ln P(B_K)]-I at I={i_key}')
        e.emit(f'ikmu_{tag}', round(s['i_k_mu'], 4), fmt='.4f', note=f'Excess term I(K;mu) at I={i_key}')
        e.emit(f'ixkk_{tag}', round(s['i_xk_k'], 4), fmt='.4f', note=f'Excess term I(X_K;K|mu) at I={i_key}')
        e.emit(f'surv_{tag}', round(s['neg_log_surv'], 4), fmt='.4f', note=f'Excess term E[-ln S_K] at I={i_key}')
        e.emit(f'beta_{tag}', round(s['neg_log_beta'], 4), fmt='.4f', note=f'Excess term E[-ln beta_K] at I={i_key}')

    max_hmarg_grid = max(summaries[i]['h_marg'] for i in i_grid)
    max_decomp_err = max(summaries[i]['decomp_err'] for i in i_grid)
    e.emit('max_hmarg_grid', round(max_hmarg_grid, 4), note='Maximum observed H[K] across I in [0.5, 50] nats')
    # Round both observed maxima upwards, before any table rounding.
    change = math.ceil(Fraction(max(changes.values())) * 10**9)
    e.emit('max_column_change', f'{change / 10**9:.9f}',
           note='Upper bound on the largest absolute change on refinement')
    units = math.ceil(Fraction(max_decomp_err) * 10**8)
    e.emit('max_decomp_err', f'{units / 10**8:.8f}',
           note='Upper bound on the maximum computed quadrature residual')

    # Large-shift 1D slope convergence at I = 2.0, m = 15.0
    w_i2, _ = centered_1d_sequence(2.0, max_k=320)
    _, _, s_big, _, _, _ = shifted_1d_sequence(2.0, 15.0, w_i2, max_k=300)
    ek_big = sum(s_big)
    dkl_big = 2.0 + 0.5 * (15.0**2 - (-math.expm1(-4.0)))
    ratio_big = ek_big / dkl_big
    e.check('thm2_large_shift_slope_1d', abs(ratio_big - slopes[1]) < 0.06)
    e.emit('large_shift_dkl', round(dkl_big, 4), note='D_KL at I=2, m=15')
    e.emit('large_shift_ek', round(ek_big, 4), note='E[K|mu] at I=2, m=15')
    e.emit('large_shift_ratio', round(ratio_big, 4), note='E[K|mu]/D_KL at I=2, m=15 approaching 2/ln 3')

    # Small-KL lower barrier as t -> 1^- at mu = 0
    barrier_const = math.sqrt(2.0 / (math.pi * math.e))
    t_near = 1.0 - 1e-4
    lam_near = (1.0 - t_near * t_near) / (t_near * t_near)
    r1_near = math.sqrt(math.log1p(lam_near) / lam_near)
    s2_near = math.erf(r1_near / (t_near * SQRT2)) - math.erf(r1_near / SQRT2)
    dkl_near = 0.5 * (math.log1p(lam_near) - lam_near / (1.0 + lam_near))
    ratio_near = s2_near / dkl_near
    rescaled_near = (1.0 - t_near) * ratio_near
    e.check('thm3_small_kl_barrier_limit', abs(rescaled_near - barrier_const) < 1e-3)
    e.emit('barrier_const', round(barrier_const, 6), note='Small-KL limit constant sqrt(2/(pi e))')
    e.emit('small_kl_ratio_t9999', round(ratio_near, 1), note='Lower bound S_2^0/D_KL at t=0.9999')
    e.emit('small_kl_rescaled_t9999', round(rescaled_near, 6), note='(1-t) S_2^0/D_KL at t=0.9999')

    # Preserve w_1 by moving the omitted annulus into both outer tails.
    t = math.exp(-1.0)
    radius = t * math.sqrt(2.0 / (1.0 - t * t))
    w1 = math.erf(radius / SQRT2)
    core = math.erf(radius / (2.0 * SQRT2))
    accepted = w1 - core
    target = (math.erf(radius / (t * SQRT2))
              - math.erf(radius / (2.0 * t * SQRT2)))
    e.check('neg_ctrl_tail_capacity', 0 < accepted < 1.0 - w1)
    e.check('neg_ctrl_noncovering_loses_mass', accepted < target < 1.0)
    e.emit('neg_ctrl_lost_mass', round(target - accepted, 4),
           note='Target minus output probability on the omitted annulus')

    e.save()


if __name__ == '__main__':
    main()
