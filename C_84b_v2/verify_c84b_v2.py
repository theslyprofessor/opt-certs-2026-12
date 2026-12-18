#!/usr/bin/env python3
"""
Standalone zero-float, zero-assert, pure-stdlib verifier for:
    C_84b <= 1898940 / 1000000 = 94947 / 50000 = 1.898940.

Certifies a new strict upper bound on the real sum-product exponent C_84b,
beating the live record 1.898969* ([SDP2026c]), open PR #1060 (1.89896792*),
and open PR #1105 (1.898963*), by replacing the fixed logistic product-shell
convex function G_0(x) = log(1 + e^x) with a Legendre-perturbed strictly
convex function:
    G(x) = log(1 + e^x) + psi(L(x)),    L(x) = 1 / (1 + e^x),
where psi(L) = sum_{j=1}^{12} d_j (P_j(2L - 1) - 1_{j even}).

By the Legendre differential equation,
    G''(x) = L(1 - L) * Q(2L - 1),
    Q(y)   = 1 - sum_{j=1}^{12} j(j+1) d_j P_j(y),
so convexity of G on all of R reduces to Q(y) > 0 on [-1, 1].
Combining G(x) with a residual radial charge phi_rem = phi_tot - psi,
exponent s = 141/125, Gamma-tail cutoff a = 1/4, and a 9-atom Gaussian
mixture on the Lean-verified arithmetic supply of [SDP2026c] certifies
C_84b <= 1.898940 in 96-bit outward-rounded integer interval arithmetic.

Zero floating-point arithmetic and zero assert statements are used anywhere
in this file (enforced by self-AST audit).
"""

import ast
import json
import math
import pathlib
import sys
import time
from fractions import Fraction

# Fixed-point scale: 2^96 (~28.9 decimal digits)
BITS = 96
SCALE = 1 << BITS


def require(cond, msg):
    """Explicit runtime check (zero assert statements anywhere in file)."""
    if not cond:
        raise ValueError(msg)


# =============================================================================
# 1. Outward-Rounded Integer Interval Arithmetic (Zero-Float)
# =============================================================================

def iv_from_int(n):
    v = n << BITS
    return (v, v)


def iv_from_frac(num, den):
    if den < 0:
        num, den = -num, -den
    s = num << BITS
    lo = s // den
    hi = -((-s) // den)
    return (lo, hi)


def iv_from_Fraction(f):
    return iv_from_frac(f.numerator, f.denominator)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_scale_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    p00 = a0 * b0
    p01 = a0 * b1
    p10 = a1 * b0
    p11 = a1 * b1
    lo_raw = min(p00, p01, p10, p11)
    hi_raw = max(p00, p01, p10, p11)
    lo = lo_raw >> BITS
    hi = -((-hi_raw) >> BITS)
    return (lo, hi)


def iv_sqr(a):
    a0, a1 = a
    if a0 >= 0:
        lo_raw = a0 * a0
        hi_raw = a1 * a1
    elif a1 <= 0:
        lo_raw = a1 * a1
        hi_raw = a0 * a0
    else:
        lo_raw = 0
        m = max(-a0, a1)
        hi_raw = m * m
    return (lo_raw >> BITS, -((-hi_raw) >> BITS))


def iv_div(a, b):
    b0, b1 = b
    if b0 <= 0 <= b1:
        raise ZeroDivisionError("Interval division across zero")
    a0, a1 = a
    q_lo = []
    q_hi = []
    for av in (a0, a1):
        for bv in (b0, b1):
            num = av << BITS
            if bv > 0:
                q_lo.append(num // bv)
                q_hi.append(-((-num) // bv))
            else:
                q_lo.append((-num) // (-bv))
                q_hi.append(-((num) // (-bv)))
    return (min(q_lo), max(q_hi))


def iv_sqrt(a):
    a0, a1 = a
    if a1 < 0:
        raise ValueError("sqrt of negative interval")
    lo_in = max(0, a0) << BITS
    hi_in = a1 << BITS
    lo = math.isqrt(lo_in)
    hi = math.isqrt(hi_in)
    if hi * hi < hi_in:
        hi += 1
    return (lo, hi)


def iv_abs_max(a):
    return max(abs(a[0]), abs(a[1]))


def iv_str(a, digits=12):
    ten_p = 10 ** digits
    lo_d = (a[0] * ten_p) // SCALE
    hi_d = -(((-a[1]) * ten_p) // SCALE)

    def fmt(v):
        sign = "-" if v < 0 else ""
        av = abs(v)
        whole = av // ten_p
        frac = av % ten_p
        return f"{sign}{whole}.{frac:0{digits}d}"

    return f"[{fmt(lo_d)}, {fmt(hi_d)}]"


# =============================================================================
# 2. Certified Transcendental Constants & Functions (Zero-Float)
# =============================================================================

def _compute_atan_inv(m, terms=35):
    """Certified interval for arctan(1/m) for integer m >= 5."""
    lo_num = 0
    hi_num = 0
    m2 = m * m
    pow_m = m
    for k in range(2 * terms):
        denom = (2 * k + 1) * pow_m
        term_lo = SCALE // denom
        term_hi = -((-SCALE) // denom)
        if k % 2 == 0:
            lo_num += term_lo
            hi_num += term_hi
        else:
            lo_num -= term_hi
            hi_num -= term_lo
        pow_m *= m2
    next_denom = (4 * terms + 1) * pow_m
    rem_hi = -((-SCALE) // next_denom)
    return (lo_num, hi_num + rem_hi)


# Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)
IV_PI = iv_sub(iv_scale_int(_compute_atan_inv(5, 32), 16),
               iv_scale_int(_compute_atan_inv(239, 12), 4))
IV_TWO_PI = iv_scale_int(IV_PI, 2)


def _compute_log_1_plus_w_over_1_minus_w(w_iv, terms=26):
    """Certified interval for log((1+w)/(1-w)) for |w| <= 1/3."""
    w2 = iv_sqr(w_iv)
    acc = (0, 0)
    wp = w_iv
    for k in range(terms):
        d = 2 * k + 1
        term = iv_div(wp, iv_from_int(d))
        acc = iv_add(acc, term)
        wp = iv_mul(wp, w2)
    w_abs = iv_abs_max(wp)
    one_minus_w2_lo = SCALE - w2[1]
    require(one_minus_w2_lo > 0, "log argument out of range")
    rem_raw = w_abs << BITS
    denom = (2 * terms + 1) * one_minus_w2_lo
    rem = -((-rem_raw) // denom)
    acc = (acc[0] - rem, acc[1] + rem)
    return iv_scale_int(acc, 2)


IV_LN2 = _compute_log_1_plus_w_over_1_minus_w(iv_from_frac(1, 3), terms=36)


def iv_log_point(x_int):
    """Certified interval for log(x_int / SCALE) for positive integer x_int."""
    require(x_int > 0, "log of non-positive value")
    bl = x_int.bit_length()
    m = bl - 1 - BITS
    if m >= 0:
        y_lo = x_int >> m
        y_hi = -((-x_int) >> m)
    else:
        y_lo = x_int << (-m)
        y_hi = y_lo
    if 3 * y_lo >= 4 * SCALE:
        m += 1
        if m >= 0:
            y_lo = x_int >> m
            y_hi = -((-x_int) >> m)
        else:
            y_lo = x_int << (-m)
            y_hi = y_lo
    y_iv = (y_lo, y_hi)
    one = iv_from_int(1)
    w_iv = iv_div(iv_sub(y_iv, one), iv_add(y_iv, one))
    ln_y = _compute_log_1_plus_w_over_1_minus_w(w_iv, terms=24)
    return iv_add(ln_y, iv_scale_int(IV_LN2, m))


def iv_log(a):
    require(a[0] > 0, "log of non-positive interval")
    return (iv_log_point(a[0])[0], iv_log_point(a[1])[1])


def iv_exp_point(x_int):
    """Certified interval for exp(x_int / SCALE)."""
    ln2_mid = (IV_LN2[0] + IV_LN2[1]) >> 1
    if x_int >= 0:
        m = (x_int + (ln2_mid >> 1)) // ln2_mid
    else:
        m = -(((-x_int) + (ln2_mid >> 1)) // ln2_mid)
    r_iv = iv_sub((x_int, x_int), iv_scale_int(IV_LN2, m))
    N = 26
    acc = iv_from_int(1)
    term = iv_from_int(1)
    fact = 1
    for k in range(1, N + 1):
        fact *= k
        term = iv_div(iv_mul(term, r_iv), iv_from_int(k))
        acc = iv_add(acc, term)
    r_max = iv_abs_max(r_iv)
    p = SCALE
    for _ in range(N + 1):
        p = -((-(p * r_max)) >> BITS)
    rem = -((-2 * p) // (fact * (N + 1)))
    res = (max(0, acc[0] - rem), acc[1] + rem)
    if m >= 0:
        return (res[0] << m, res[1] << m)
    shift = -m
    return (res[0] >> shift, -((-res[1]) >> shift))


def iv_exp(a):
    return (iv_exp_point(a[0])[0], iv_exp_point(a[1])[1])


def iv_pow_frac(a, p_num, p_den):
    return iv_exp(iv_mul(iv_from_frac(p_num, p_den), iv_log(a)))


_BERNOULLI_2K = [
    Fraction(1, 6),
    Fraction(-1, 30),
    Fraction(1, 42),
    Fraction(-1, 30),
    Fraction(5, 66),
    Fraction(-691, 2730),
    Fraction(7, 6),
]


def iv_lgamma_frac(x_frac):
    """Certified log(Gamma(x)) via shift z = x + 12 and Stirling + Stieltjes remainder."""
    N_shift = 12
    z_frac = x_frac + N_shift
    z_iv = iv_from_Fraction(z_frac)
    half = iv_from_frac(1, 2)
    res = iv_sub(iv_mul(iv_sub(z_iv, half), iv_log(z_iv)), z_iv)
    res = iv_add(res, iv_mul(half, iv_log(IV_TWO_PI)))
    inv_z = iv_div(iv_from_int(1), z_iv)
    inv_z2 = iv_sqr(inv_z)
    p = inv_z
    for idx in range(6):
        k = idx + 1
        coeff = _BERNOULLI_2K[idx] / (2 * k * (2 * k - 1))
        res = iv_add(res, iv_mul(iv_from_Fraction(coeff), p))
        p = iv_mul(p, inv_z2)
    rem_coeff = _BERNOULLI_2K[6] / (14 * 13)
    rem_hi = iv_mul(iv_from_Fraction(rem_coeff), p)[1]
    res = (res[0], res[1] + rem_hi)
    prod_frac = Fraction(1, 1)
    for j in range(N_shift):
        prod_frac *= (x_frac + j)
    res = iv_sub(res, iv_log(iv_from_Fraction(prod_frac)))
    return res


def iv_log_beta_frac(a_frac, b_frac):
    return iv_sub(iv_add(iv_lgamma_frac(a_frac), iv_lgamma_frac(b_frac)),
                  iv_lgamma_frac(a_frac + b_frac))


# =============================================================================
# 3. Legendre Polynomials, Derivatives, Convexity & Polynomial Arithmetic
# =============================================================================

def leg_to_cheb_frac(coeffs_frac):
    """
    Convert sum_{j=1}^deg c_j * (P_j(y) - (1 if j even else 0)) into exact Fraction
    coefficients in the Chebyshev basis T_0(y), T_1(y), ..., T_deg(y).
    Uses exact recurrence j P_j = (2j-1) T_1 P_{j-1} - (j-1) P_{j-2} in Chebyshev basis.
    """
    deg = len(coeffs_frac)
    P_cheb = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for j in range(2, deg + 1):
        prev1 = P_cheb[j - 1]
        prev2 = P_cheb[j - 2]
        # Multiply prev1 by T_1: T_1 * T_0 = T_1; T_1 * T_k = (T_{k+1} + T_{k-1})/2
        y_prev1 = [Fraction(0)] * (j + 1)
        for k, v in enumerate(prev1):
            if v == 0:
                continue
            if k == 0:
                y_prev1[1] += v
            else:
                half_v = v / 2
                y_prev1[k - 1] += half_v
                y_prev1[k + 1] += half_v
        c1 = Fraction(2 * j - 1, j)
        c2 = Fraction(j - 1, j)
        cur = [c1 * y_prev1[k] - (c2 * prev2[k] if k < len(prev2) else Fraction(0)) for k in range(j + 1)]
        P_cheb.append(cur)
    out = [Fraction(0)] * (deg + 1)
    for j, coeff in enumerate(coeffs_frac, 1):
        pj = P_cheb[j]
        for k, v in enumerate(pj):
            out[k] += coeff * v
        if j % 2 == 0:
            out[0] -= coeff
    return out


def cheb_mul_iv(a_iv, b_iv):
    """Multiply two interval Chebyshev series using T_i * T_j = (T_{i+j} + T_{|i-j|}) / 2."""
    n = len(a_iv)
    m = len(b_iv)
    out = [(0, 0)] * (n + m - 1)
    half = iv_from_frac(1, 2)
    for i in range(n):
        ai = a_iv[i]
        if ai == (0, 0):
            continue
        for j in range(m):
            bj = b_iv[j]
            if bj == (0, 0):
                continue
            prod_half = iv_mul(iv_mul(ai, bj), half)
            out[i + j] = iv_add(out[i + j], prod_half)
            d = i - j if i >= j else j - i
            out[d] = iv_add(out[d], prod_half)
    return out


def exact_beta_cheb_moments_iv(k_frac, c_frac, max_n):
    """Compute exact Fraction Beta(k-c, c) moments E[T_n(2L-1)] for n = 0..max_n, then convert to intervals."""
    mom_L = [Fraction(1)]
    for m in range(1, max_n + 1):
        mom_L.append(mom_L[-1] * (k_frac - c_frac + m - 1) / (k_frac + m - 1))
    t_prev2 = [1]
    t_prev1 = [-1, 2]
    out_iv = [iv_from_int(1), iv_from_Fraction(-1 + 2 * mom_L[1])]
    for n in range(2, max_n + 1):
        cur = [0] * (n + 1)
        for i, v in enumerate(t_prev1):
            cur[i] -= 2 * v
            cur[i + 1] += 4 * v
        for i, v in enumerate(t_prev2):
            cur[i] -= v
        val = sum(cur[i] * mom_L[i] for i in range(n + 1))
        out_iv.append(iv_from_Fraction(val))
        t_prev2, t_prev1 = t_prev1, cur
    return out_iv


def iv_eval_leg_sum(y_iv, coeffs_iv, subtract_even=True):
    """
    Evaluate sum_{j=1}^deg c_j * (P_j(y) - (1 if subtract_even and j even else 0))
    via the exact three-term Legendre recurrence.
    """
    deg = len(coeffs_iv)
    p_prev2 = iv_from_int(1)
    p_prev1 = y_iv
    one = iv_from_int(1)
    acc = iv_mul(coeffs_iv[0], p_prev1)
    for idx in range(1, deg):
        j = idx + 1
        t1 = iv_mul(iv_scale_int(y_iv, 2 * j - 1), p_prev1)
        t2 = iv_scale_int(p_prev2, j - 1)
        p_cur = iv_div(iv_sub(t1, t2), iv_from_int(j))
        if subtract_even and j % 2 == 0:
            term = iv_mul(coeffs_iv[idx], iv_sub(p_cur, one))
        else:
            term = iv_mul(coeffs_iv[idx], p_cur)
        acc = iv_add(acc, term)
        p_prev2, p_prev1 = p_prev1, p_cur
    return acc


def iv_eval_leg_deriv(y_iv, coeffs_iv):
    """
    Evaluate d/dy [sum_{j=1}^deg c_j P_j(y)] using the exact recurrences:
      j P_j(y) = (2j-1) y P_{j-1}(y) - (j-1) P_{j-2}(y)
      P_j'(y)  = (2j-1) P_{j-1}(y) + P_{j-2}'(y).
    """
    deg = len(coeffs_iv)
    p_prev2 = iv_from_int(1)
    p_prev1 = y_iv
    dp_prev2 = (0, 0)
    dp_prev1 = iv_from_int(1)
    acc = coeffs_iv[0]  # j=1: c_1 * P_1'(y) = c_1
    for idx in range(1, deg):
        j = idx + 1
        dp_cur = iv_add(iv_scale_int(p_prev1, 2 * j - 1), dp_prev2)
        acc = iv_add(acc, iv_mul(coeffs_iv[idx], dp_cur))
        t1 = iv_mul(iv_scale_int(y_iv, 2 * j - 1), p_prev1)
        t2 = iv_scale_int(p_prev2, j - 1)
        p_cur = iv_div(iv_sub(t1, t2), iv_from_int(j))
        p_prev2, p_prev1 = p_prev1, p_cur
        dp_prev2, dp_prev1 = dp_prev1, dp_cur
    return acc


def iv_eval_leg_deriv2(y_iv, coeffs_iv):
    """
    Evaluate d^2/dy^2 [sum_{j=1}^deg c_j P_j(y)] using the exact recurrences:
      j P_j(y) = (2j-1) y P_{j-1}(y) - (j-1) P_{j-2}(y)
      P_j'(y)  = (2j-1) P_{j-1}(y) + P_{j-2}'(y)
      P_j''(y) = (2j-1) P_{j-1}'(y) + P_{j-2}''(y).
    """
    deg = len(coeffs_iv)
    p_prev2 = iv_from_int(1)
    p_prev1 = y_iv
    dp_prev2 = (0, 0)
    dp_prev1 = iv_from_int(1)
    d2_prev2 = (0, 0)
    d2_prev1 = (0, 0)
    acc = (0, 0)
    for idx in range(1, deg):
        j = idx + 1
        d2_cur = iv_add(iv_scale_int(dp_prev1, 2 * j - 1), d2_prev2)
        acc = iv_add(acc, iv_mul(coeffs_iv[idx], d2_cur))
        dp_cur = iv_add(iv_scale_int(p_prev1, 2 * j - 1), dp_prev2)
        t1 = iv_mul(iv_scale_int(y_iv, 2 * j - 1), p_prev1)
        t2 = iv_scale_int(p_prev2, j - 1)
        p_cur = iv_div(iv_sub(t1, t2), iv_from_int(j))
        p_prev2, p_prev1 = p_prev1, p_cur
        dp_prev2, dp_prev1 = dp_prev1, dp_cur
        d2_prev2, d2_prev1 = d2_prev1, d2_cur
    return acc


def compute_leg_M1(coeffs_frac):
    """Universal upper bound on |sum c_j P_j'(y)| for y in [-1, 1]: sum |c_j| * j*(j+1)/2."""
    tot = Fraction(0)
    for idx, c in enumerate(coeffs_frac):
        j = idx + 1
        tot += abs(c) * Fraction(j * (j + 1), 2)
    return tot


def compute_leg_M2(coeffs_frac):
    """Universal upper bound on |sum c_j P_j''(y)| for y in [-1, 1]: sum |c_j| * (j-1)*j*(j+1)*(j+2)/8."""
    tot = Fraction(0)
    for idx, c in enumerate(coeffs_frac):
        j = idx + 1
        tot += abs(c) * Fraction((j - 1) * j * (j + 1) * (j + 2), 8)
    return tot


def iv_leg_mean_value(y_iv, coeffs_iv, M2_hi):
    """Tight mean-value enclosure of phi(y) on y_iv subset [-1, 1]."""
    ym = (y_iv[0] + y_iv[1]) >> 1
    dy = (y_iv[1] - y_iv[0] + 1) >> 1
    val_m = iv_eval_leg_sum((ym, ym), coeffs_iv, subtract_even=True)
    if dy == 0:
        return val_m
    deriv_m = iv_eval_leg_deriv((ym, ym), coeffs_iv)
    dmax = iv_abs_max(deriv_m) + (-((-(M2_hi * dy)) >> BITS))
    rad = -((-(dmax * dy)) >> BITS)
    return (val_m[0] - rad, val_m[1] + rad)


def iv_h_linear_on_u(u0, u1, phi_leg_iv, M2_hi):
    """
    Certified 1st-order lower bound on h(u) = log(1 + u^2) + phi_tot(u^2) for u in [u0, u1]:
      h(u) >= h_mid_lo + beta * (u - u_m) - eps * du.
    """
    one = iv_from_int(1)
    um = (u0 + u1) >> 1
    du = (u1 - u0 + 1) >> 1
    Lm_iv = iv_div(one, iv_add(one, iv_sqr((um, um))))
    ym_iv = iv_sub(iv_scale_int(Lm_iv, 2), one)
    h_mid_lo = iv_sub(iv_eval_leg_sum(ym_iv, phi_leg_iv, subtract_even=True), iv_log(Lm_iv))[0]
    if du == 0:
        return (h_mid_lo, (0, 0), 0, 0)
    u_iv = (u0, u1)
    L_lo = iv_div(one, iv_add(one, iv_sqr((u1, u1))))[0]
    L_hi = iv_div(one, iv_add(one, iv_sqr((u0, u0))))[1]
    L_iv = (L_lo, L_hi)
    y_lo = 2 * L_lo - SCALE
    y_hi = 2 * L_hi - SCALE
    ym = (y_lo + y_hi) >> 1
    dy = (y_hi - y_lo + 1) >> 1
    dp_m = iv_eval_leg_deriv((ym, ym), phi_leg_iv)
    d2_local = iv_abs_max(iv_eval_leg_deriv2((y_lo, y_hi), phi_leg_iv))
    m2_use = d2_local if d2_local < M2_hi else M2_hi
    dp_rad = -((-(m2_use * dy)) >> BITS)
    dphi_dy = (dp_m[0] - dp_rad, dp_m[1] + dp_rad)
    factor = iv_sub(one, iv_mul(iv_scale_int(L_iv, 2), dphi_dy))
    g_iv = iv_mul(iv_mul(iv_scale_int(u_iv, 2), L_iv), factor)
    beta = (g_iv[0] + g_iv[1]) >> 1
    eps = (g_iv[1] - g_iv[0] + 1) >> 1
    return (h_mid_lo, (beta, beta), eps, du)


# =============================================================================
# 4. Certified Enclosure of Majorant M(z) and Derivative -M'(z)
# =============================================================================

def iv_smooth_point(z_int, a_iv, B_iv, s_frac, gamma_s_iv):
    """Certified interval for S(z) = B * int_0^1 tau^{s-1} exp(-a*z*tau) dtau."""
    if z_int == 0:
        return iv_div(B_iv, iv_from_Fraction(s_frac))
    x_iv = iv_mul(a_iv, (z_int, z_int))
    if x_iv[1] <= (22 << BITS):
        s_num, s_den = s_frac.numerator, s_frac.denominator
        term_lo = iv_from_frac(s_den, s_num)[0]
        term_hi = iv_from_frac(s_den, s_num)[1]
        acc_lo = term_lo
        acc_hi = term_hi
        x_lo, x_hi = x_iv[0], x_iv[1]
        N_terms = 85
        for n in range(1, N_terms + 1):
            denom = s_num + n * s_den
            term_lo = ((term_lo * x_lo) >> BITS) * s_den // denom
            term_hi = -(((-(((-((-(term_hi * x_hi)) >> BITS)) * s_den))) // denom))
            acc_lo += term_lo
            acc_hi += term_hi
            if term_hi == 0:
                break
        if term_hi > 0:
            acc_hi += term_hi
        exp_neg_x = iv_exp(iv_neg(x_iv))
        lo = (((B_iv[0] * exp_neg_x[0]) >> BITS) * acc_lo) >> BITS
        hi = -(((-(((-((-(B_iv[1] * exp_neg_x[1])) >> BITS)) * acc_hi))) >> BITS))
        return (lo, hi)
    else:
        xs = iv_pow_frac(x_iv, s_frac.numerator, s_frac.denominator)
        main_iv = iv_div(iv_mul(B_iv, gamma_s_iv), xs)
        s_minus_1 = iv_from_Fraction(s_frac - 1)
        denom = iv_sub(x_iv, s_minus_1)
        err_hi = iv_mul(iv_div(B_iv, denom), iv_exp(iv_neg(x_iv)))[1]
        return (max(0, main_iv[0] - err_hi), main_iv[1])


def iv_major_and_lambda_point(z_int, a_iv, B_iv, s_frac, gamma_s_iv, rates_iv, fees_iv):
    """Certified (log_M_lo, lam_iv) at z = z_int / SCALE >= 0."""
    M_iv = iv_smooth_point(z_int, a_iv, B_iv, s_frac, gamma_s_iv)
    aB_iv = iv_mul(a_iv, B_iv)
    gamma_s1_iv = iv_mul(iv_from_Fraction(s_frac), gamma_s_iv)
    neg_Mp_iv = iv_smooth_point(z_int, a_iv, aB_iv, s_frac + 1, gamma_s1_iv)
    for r_iv, f_iv in zip(rates_iv, fees_iv):
        rz_iv = iv_mul(r_iv, (z_int, z_int))
        e_iv = iv_exp(iv_neg(rz_iv))
        fe_iv = iv_mul(f_iv, e_iv)
        M_iv = iv_add(M_iv, fe_iv)
        neg_Mp_iv = iv_add(neg_Mp_iv, iv_mul(r_iv, fe_iv))
    require(M_iv[0] > 0, "M_lo <= 0")
    log_M_lo = iv_log_point(M_iv[0])[0]
    lam_iv = iv_div(neg_Mp_iv, M_iv)
    return (log_M_lo, lam_iv)


# =============================================================================
# 5. Full Verification Pipeline (Stages 1-5)
# =============================================================================

def verify_witness(w, verbose=True):
    """
    Runs full zero-float verification of witness dict w.
    Raises ValueError if any condition fails.
    """
    c_frac = Fraction(w["c_num"], w["c_den"])
    s_frac = Fraction(w["s_num"], w["s_den"])
    a_frac = Fraction(w["a_num"], w["a_den"])
    B_frac = Fraction(w["B_num"], w["B_den"])
    R_cut = int(w["R_cut"])
    rates_frac = [Fraction(rn, w["rates_den"]) for rn in w["rates_num"]]
    fees_frac = [Fraction(fn, w["fees_den"]) for fn in w["fees_num"]]
    psi_leg_frac = [Fraction(pn, w["psi_leg_den"]) for pn in w["psi_leg_num"]]
    phi_leg_frac = [Fraction(pn, w["phi_leg_den"]) for pn in w["phi_leg_num"]]
    ext = w["external_sdp2026c"]
    log_rd_frac = Fraction(ext["log_rd_num"], ext["log_rd_den"])
    mark_in_frac = Fraction(ext["mark_in_num"], ext["mark_in_den"])
    mark_out_frac = Fraction(ext["mark_out_num"], ext["mark_out_den"])
    real_loss_frac = Fraction(ext["real_places_loss_num"], ext["real_places_loss_den"])
    reserve_frac = Fraction(ext["reserve_margin_num"], ext["reserve_margin_den"])

    require(Fraction(0) < c_frac < Fraction(1), "c must be in (0, 1)")
    require(s_frac > Fraction(1), "s must be > 1")
    require(a_frac > Fraction(0) and B_frac > Fraction(0), "a, B must be > 0")
    require(len(rates_frac) == len(fees_frac) > 0, "atoms mismatch")
    for r, f in zip(rates_frac, fees_frac):
        require(r > 0 and f >= 0, "invalid atom")
    require(len(psi_leg_frac) > 0 and len(phi_leg_frac) >= len(psi_leg_frac), "Legendre lengths invalid")

    a_iv = iv_from_Fraction(a_frac)
    B_iv = iv_from_Fraction(B_frac)
    s_iv = iv_from_Fraction(s_frac)
    rates_iv = [iv_from_Fraction(r) for r in rates_frac]
    fees_iv = [iv_from_Fraction(f) for f in fees_frac]
    phi_leg_iv = [iv_from_Fraction(p) for p in phi_leg_frac]
    M2_phi_hi = iv_from_Fraction(compute_leg_M2(phi_leg_frac))[1]
    gamma_s_iv = iv_exp(iv_lgamma_frac(s_frac))

    # -------------------------------------------------------------------------
    # STAGE 1: Exact Convexity Certification of G(x) = log(1 + e^x) + psi(L(x))
    # -------------------------------------------------------------------------
    # By Legendre's ODE, G''(x) = L(1 - L) * Q(2L - 1) where
    #   Q(y) = 1 - sum_{j=1}^{deg_psi} j(j+1) d_j P_j(y).
    # Certify Q(y) > 0 for all y in [-1, 1] by 1D adaptive interval bisection.
    q_coeffs_frac = [Fraction(-j * (j + 1)) * d for j, d in enumerate(psi_leg_frac, 1)]
    q_coeffs_iv = [iv_from_Fraction(q) for q in q_coeffs_frac]
    M2_Q_hi = iv_from_Fraction(compute_leg_M2(q_coeffs_frac))[1]

    q_stack = [(-SCALE, SCALE)]
    q_boxes = 0
    q_min_lo = SCALE * 10
    max_q_boxes = 10000
    while q_stack:
        y0, y1 = q_stack.pop()
        q_boxes += 1
        require(q_boxes <= max_q_boxes, "Convexity check exceeded box limit (G not convex!)")
        ym = (y0 + y1) >> 1
        dy = (y1 - y0 + 1) >> 1
        q_m = iv_add(iv_from_int(1), iv_eval_leg_sum((ym, ym), q_coeffs_iv, subtract_even=False))
        require(q_m[1] > 0, f"G''(x) <= 0 at y={iv_str((ym, ym), 6)}: Q={iv_str(q_m, 8)}")
        if dy == 0:
            q_lo = q_m[0]
        else:
            dq_m = iv_eval_leg_deriv((ym, ym), q_coeffs_iv)
            dmax = iv_abs_max(dq_m) + (-((-(M2_Q_hi * dy)) >> BITS))
            rad = -((-(dmax * dy)) >> BITS)
            q_lo = q_m[0] - rad
        if q_lo > 0:
            if q_lo < q_min_lo:
                q_min_lo = q_lo
            continue
        require(y1 - y0 > 4, f"Convexity Q(y) > 0 failed near y={iv_str((y0, y1), 6)}")
        q_stack.append((y0, ym))
        q_stack.append((ym, y1))

    if verbose:
        print(f"[Stage 1] Convexity G''(x) = L(1-L)*Q(2L-1) > 0 certified on [-1, 1] "
              f"in {q_boxes} intervals (min Q >= {iv_str((q_min_lo, q_min_lo), 6)})")

    # -------------------------------------------------------------------------
    # STAGE 2: Certified log Z(G), E_G[phi_rem], C_tot, and J_eff
    # -------------------------------------------------------------------------
    # Using Chebyshev-basis Taylor series e^{u(y)} = sum_{m=0}^M u(y)^m / m! + R_M(y)
    # where y = 2L - 1, u(y) = -2*c*s*psi(y), and exact Fraction Beta(k-c, c)
    # moments E[T_n(2L - 1)] (zero monomial cancellation!).
    k_frac = 2 * c_frac * s_frac
    psi_cheb_frac = leg_to_cheb_frac(psi_leg_frac)
    phi_cheb_frac = leg_to_cheb_frac(phi_leg_frac)
    rem_cheb_frac = [
        phi_cheb_frac[i] - (psi_cheb_frac[i] if i < len(psi_cheb_frac) else Fraction(0))
        for i in range(len(phi_cheb_frac))
    ]

    # Rigorous sup bounds on [-1, 1] using |T_k(y)| <= 1
    U_psi_frac = sum(abs(v) for v in psi_cheb_frac)
    U_rem_frac = sum(abs(v) for v in rem_cheb_frac)
    U_frac = k_frac * U_psi_frac  # sup |u(y)| on [-1, 1]

    # Build Chebyshev interval series E_M(y) = sum_{m=0}^M u(y)^m / m! with M = 8
    M_taylor = 8
    u_cheb_iv = [iv_from_Fraction(-k_frac * coeff) for coeff in psi_cheb_frac]
    rem_cheb_iv = [iv_from_Fraction(coeff) for coeff in rem_cheb_frac]

    E_cheb_iv = [iv_from_int(1)]
    term_cheb_iv = [iv_from_int(1)]
    fact = 1
    for m in range(1, M_taylor + 1):
        fact *= m
        term_cheb_iv = cheb_mul_iv(term_cheb_iv, u_cheb_iv)
        inv_fact_iv = iv_from_frac(1, fact)
        if len(E_cheb_iv) < len(term_cheb_iv):
            E_cheb_iv.extend([(0, 0)] * (len(term_cheb_iv) - len(E_cheb_iv)))
        for idx in range(len(term_cheb_iv)):
            E_cheb_iv[idx] = iv_add(E_cheb_iv[idx], iv_mul(term_cheb_iv[idx], inv_fact_iv))

    # Rigorous Taylor remainder: R_M <= U^{M+1} / (M+1)! * exp(U)
    U_iv = iv_from_Fraction(U_frac)
    U_pow_iv = iv_from_int(1)
    for _ in range(M_taylor + 1):
        U_pow_iv = iv_mul(U_pow_iv, U_iv)
    rem_bound_hi = iv_mul(
        iv_div(U_pow_iv, iv_from_int(fact * (M_taylor + 1))),
        iv_exp(U_iv),
    )[1]

    E_rem_cheb_iv = cheb_mul_iv(E_cheb_iv, rem_cheb_iv)
    max_deg = max(len(E_cheb_iv), len(E_rem_cheb_iv)) - 1
    moments_T_iv = exact_beta_cheb_moments_iv(k_frac, c_frac, max_deg)

    ratio_Z_iv = (0, 0)
    for idx, coeff_iv in enumerate(E_cheb_iv):
        ratio_Z_iv = iv_add(ratio_Z_iv, iv_mul(coeff_iv, moments_T_iv[idx]))
    ratio_Z_iv = (ratio_Z_iv[0] - rem_bound_hi, ratio_Z_iv[1] + rem_bound_hi)
    require(ratio_Z_iv[0] > 0, "Z(G) / Beta(c, k-c) lower bound <= 0")

    ratio_N_iv = (0, 0)
    for idx, coeff_iv in enumerate(E_rem_cheb_iv):
        ratio_N_iv = iv_add(ratio_N_iv, iv_mul(coeff_iv, moments_T_iv[idx]))
    rem_N_hi = iv_mul((rem_bound_hi, rem_bound_hi), iv_from_Fraction(U_rem_frac))[1]
    ratio_N_iv = (ratio_N_iv[0] - rem_N_hi, ratio_N_iv[1] + rem_N_hi)

    E_rem_iv = iv_div(ratio_N_iv, ratio_Z_iv)
    toll_iv = iv_mul(iv_scale_int(s_iv, 2), E_rem_iv)

    log_Beta_iv = iv_log_beta_frac(c_frac, k_frac - c_frac)
    log_Z_G_iv = iv_add(log_Beta_iv, iv_log(ratio_Z_iv))

    C_tot_exact = B_frac / (a_frac * (s_frac - 1)) + sum(
        f / r for f, r in zip(fees_frac, rates_frac)
    )
    J_eff_iv = iv_mul(iv_from_Fraction(C_tot_exact), iv_exp(toll_iv))

    if verbose:
        print(f"[Stage 2] log Z(G) = {iv_str(log_Z_G_iv, 8)}, "
              f"C_tot = {iv_str(iv_from_Fraction(C_tot_exact), 6)}, "
              f"toll = {iv_str(toll_iv, 8)}, J_eff = {iv_str(J_eff_iv, 8)}")

    # -------------------------------------------------------------------------
    # STAGE 3: Certified Margin Check
    # -------------------------------------------------------------------------
    one_minus_c_iv = iv_from_Fraction(1 - c_frac)
    two_minus_c_iv = iv_from_Fraction(2 - c_frac)
    c_iv = iv_from_Fraction(c_frac)

    term_rd = iv_mul(one_minus_c_iv, iv_sub(iv_from_Fraction(log_rd_frac), iv_log(IV_PI)))
    term_J = iv_mul(c_iv, iv_log(J_eff_iv))
    term_mark = iv_sub(
        iv_mul(two_minus_c_iv, iv_from_Fraction(mark_in_frac)),
        iv_from_Fraction(mark_out_frac),
    )
    margin_iv = iv_sub(
        iv_add(iv_sub(iv_sub(log_Z_G_iv, term_rd), term_J), term_mark),
        iv_from_Fraction(real_loss_frac),
    )
    reserve_iv = iv_from_Fraction(reserve_frac)
    require(
        margin_iv[0] > reserve_iv[1],
        f"Margin check failed: margin = {iv_str(margin_iv, 10)} <= reserve {iv_str(reserve_iv, 10)}",
    )

    if verbose:
        print(f"[Stage 3] margin = {iv_str(margin_iv, 10)} > reserve {iv_str(reserve_iv, 10)}")

    # -------------------------------------------------------------------------
    # STAGE 4: Certified Tail Proof for ALL 0 <= u <= v with u + v >= R_cut
    # -------------------------------------------------------------------------
    denom_tail = a_frac * (R_cut * R_cut) - (s_frac - 1)
    require(denom_tail > 0, "a * R_cut^2 must exceed s - 1")
    f_sub_a = sum(f for r, f in zip(rates_frac, fees_frac) if r <= a_frac)
    f0_req = B_frac / denom_tail
    require(f_sub_a >= f0_req, f"Tail domination failed: sum_{{r<=a}} f_j = {f_sub_a} < {f0_req}")

    a_pow_s_iv = iv_pow_frac(a_iv, s_frac.numerator, s_frac.denominator)
    tail_ratio_iv = iv_div(iv_mul(B_iv, gamma_s_iv), a_pow_s_iv)
    require(tail_ratio_iv[0] > SCALE, f"B*Gamma(s)/a^s <= 1: {iv_str(tail_ratio_iv, 8)}")
    gamma_tail_iv = iv_div(iv_log(tail_ratio_iv), s_iv)
    gamma_tail_lo = gamma_tail_iv[0]

    Lv_max_frac = Fraction(4, 4 + R_cut * R_cut)
    Lv_max_hi = iv_from_Fraction(Lv_max_frac)[1]
    R_cut_iv = iv_from_int(R_cut)

    stack = [(0, SCALE, 0, Lv_max_hi)]
    tail_boxes = 0
    max_tail_boxes = 25000
    while stack:
        lu0, lu1, lv0, lv1 = stack.pop()
        tail_boxes += 1
        require(tail_boxes <= max_tail_boxes, "Tail proof exceeded box limit")
        if lu0 > 0 and lv0 > 0:
            u_max_hi = iv_sqrt(iv_div((SCALE - lu0, SCALE - lu0), (lu0, lu0)))[1]
            v_max_hi = iv_sqrt(iv_div((SCALE - lv0, SCALE - lv0), (lv0, lv0)))[1]
            if u_max_hi + v_max_hi < R_cut_iv[0]:
                continue
        if lu1 < lv0:
            continue

        # Exact monotonicity of g(Lu, Lv) = sin(theta_u + theta_v) where
        # theta_u = arcsin(sqrt(1-Lu)), theta_v = arcsin(sqrt(1-Lv)) in [0, pi/2]:
        #   Lu + Lv > 1 <=> theta_u + theta_v < pi/2 => g is decreasing in both Lu, Lv (max at (lu0, lv0))
        #   Lu + Lv < 1 <=> theta_u + theta_v > pi/2 => g is increasing in both Lu, Lv (max at (lu1, lv1))
        if lu0 + lv0 > SCALE:
            t1_hi = iv_sqrt(iv_mul((lv0, lv0), (SCALE - lu0, SCALE - lu0)))[1]
            t2_hi = iv_sqrt(iv_mul((lu0, lu0), (SCALE - lv0, SCALE - lv0)))[1]
            g_hi = min(SCALE, t1_hi + t2_hi)
        elif lu1 + lv1 < SCALE:
            t1_hi = iv_sqrt(iv_mul((lv1, lv1), (SCALE - lu1, SCALE - lu1)))[1]
            t2_hi = iv_sqrt(iv_mul((lu1, lu1), (SCALE - lv1, SCALE - lv1)))[1]
            g_hi = min(SCALE, t1_hi + t2_hi)
        else:
            g_hi = SCALE
        if g_hi < SCALE:
            geom_lo = -2 * iv_log_point(g_hi)[1]
        else:
            geom_lo = 0

        yu_iv = (2 * lu0 - SCALE, 2 * lu1 - SCALE)
        yv_iv = (2 * lv0 - SCALE, 2 * lv1 - SCALE)
        phi_u_lo = iv_leg_mean_value(yu_iv, phi_leg_iv, M2_phi_hi)[0]
        phi_v_lo = iv_leg_mean_value(yv_iv, phi_leg_iv, M2_phi_hi)[0]

        if geom_lo + phi_u_lo + phi_v_lo + gamma_tail_lo >= 0:
            continue

        du = lu1 - lu0
        dv = lv1 - lv0
        require(du > 1 or dv > 1, f"Tail inequality failed near L_u in [{lu0},{lu1}], L_v in [{lv0},{lv1}]")
        if du >= dv:
            lm = (lu0 + lu1) >> 1
            stack.append((lu0, lm, lv0, lv1))
            stack.append((lm, lu1, lv0, lv1))
        else:
            lm = (lv0 + lv1) >> 1
            stack.append((lu0, lu1, lv0, lm))
            stack.append((lu0, lu1, lm, lv1))

    if verbose:
        print(f"[Stage 4] Tail certified for all u+v >= {R_cut} in {tail_boxes} boxes "
              f"(gamma_tail = {iv_str(gamma_tail_iv, 8)})")

    # -------------------------------------------------------------------------
    # STAGE 5: Certified Compact Proof for ALL 0 <= u <= v with u + v <= R_cut
    # -------------------------------------------------------------------------
    R_int = R_cut << BITS
    compact_stack = [(0, R_int, 0, R_int)]
    compact_boxes = 0
    max_compact_boxes = 250000
    M_cache = {}
    h_cache = {}
    s_lo, s_hi = s_iv
    neg_tol = -(SCALE >> 20)
    min_d = SCALE >> 18

    while compact_stack:
        u0, u1, v0, v1 = compact_stack.pop()
        if u0 > v1 or u0 + v0 > R_int:
            continue
        compact_boxes += 1
        require(compact_boxes <= max_compact_boxes, "Compact proof exceeded box limit")
        um = (u0 + u1) >> 1
        vm = (v0 + v1) >> 1
        rm = um + vm
        zm = (rm * rm) >> BITS

        m_entry = M_cache.get(zm)
        if m_entry is None:
            m_entry = iv_major_and_lambda_point(
                zm, a_iv, B_iv, s_frac, gamma_s_iv, rates_iv, fees_iv
            )
            M_cache[zm] = m_entry
        log_M_lo, (lam_lo, lam_hi) = m_entry

        hu_entry = h_cache.get((u0, u1))
        if hu_entry is None:
            hu_entry = iv_h_linear_on_u(u0, u1, phi_leg_iv, M2_phi_hi)
            h_cache[(u0, u1)] = hu_entry
        hu_mid_lo, (bu, _), eps_u, du = hu_entry

        hv_entry = h_cache.get((v0, v1))
        if hv_entry is None:
            hv_entry = iv_h_linear_on_u(v0, v1, phi_leg_iv, M2_phi_hi)
            h_cache[(v0, v1)] = hv_entry
        hv_mid_lo, (bv, _), eps_v, dv = hv_entry

        h_mid_sum = hu_mid_lo + hv_mid_lo
        s_h_lo = (s_lo * h_mid_sum) >> BITS if h_mid_sum >= 0 else (s_hi * h_mid_sum) >> BITS
        F_m_lo = log_M_lo + s_h_lo

        require(
            F_m_lo >= neg_tol,
            f"Compact inequality violated at midpoint u={iv_str((um, um), 6)}, "
            f"v={iv_str((vm, vm), 6)}: F_m_lo={iv_str((F_m_lo, F_m_lo), 8)}",
        )

        tlr_lo = (2 * lam_lo * rm) >> BITS
        tlr_hi = -((-(2 * lam_hi * rm)) >> BITS)

        if bu >= 0:
            sbu_lo = (s_lo * bu) >> BITS
            sbu_hi = -((-(s_hi * bu)) >> BITS)
        else:
            sbu_lo = (s_hi * bu) >> BITS
            sbu_hi = -((-(s_lo * bu)) >> BITS)
        gu_max = max(abs(sbu_lo - tlr_hi), abs(sbu_hi - tlr_lo))

        if bv >= 0:
            sbv_lo = (s_lo * bv) >> BITS
            sbv_hi = -((-(s_hi * bv)) >> BITS)
        else:
            sbv_lo = (s_hi * bv) >> BITS
            sbv_hi = -((-(s_lo * bv)) >> BITS)
        gv_max = max(abs(sbv_lo - tlr_hi), abs(sbv_hi - tlr_lo))

        err_u = -((-(gu_max * du)) >> BITS) + -((-(s_hi * (-((-(eps_u * du)) >> BITS)))) >> BITS)
        err_v = -((-(gv_max * dv)) >> BITS) + -((-(s_hi * (-((-(eps_v * dv)) >> BITS)))) >> BITS)
        dr = du + dv
        z_quad_err = -((-(lam_hi * (-((-(dr * dr)) >> BITS) + 2))) >> BITS)

        if F_m_lo - err_u - err_v - z_quad_err >= 0:
            continue

        require(
            du >= min_d or dv >= min_d,
            f"Compact inequality failed at u={iv_str((u0, u1), 6)}, v={iv_str((v0, v1), 6)}",
        )
        if err_u >= err_v:
            compact_stack.append((u0, um, v0, v1))
            compact_stack.append((um, u1, v0, v1))
        else:
            compact_stack.append((u0, u1, v0, vm))
            compact_stack.append((u0, u1, vm, v1))

    exp_bound = 2 - c_frac
    if verbose:
        print(f"[Stage 5] Compact region 0 <= u <= v, u+v <= {R_cut} certified in "
              f"{compact_boxes} boxes ({len(M_cache)} unique z evals)")
        print(f"[PASS] Certified C_84b <= {exp_bound.numerator}/{exp_bound.denominator} "
              f"= {iv_str(iv_from_Fraction(exp_bound), 8)}")

    return {
        "bound_frac": exp_bound,
        "q_boxes": q_boxes,
        "tail_boxes": tail_boxes,
        "compact_boxes": compact_boxes,
        "margin_iv": margin_iv,
    }


# =============================================================================
# 6. AST Zero-Float & Zero-Assert Self-Audit + 7/7 Negative Controls
# =============================================================================

def ast_audit(path):
    """Verify zero float literals, zero float() calls, zero float-math imports, zero asserts."""
    src = pathlib.Path(path).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError(f"AST audit failed: assert statement at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError(f"AST audit failed: float literal {node.value} at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise RuntimeError(f"AST audit failed: float() call at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                if node.func.value.id == "math" and node.func.attr != "isqrt":
                    raise RuntimeError(f"AST audit failed: math.{node.func.attr} at line {node.lineno}")


def run_negative_controls(base_w):
    """Run 7 planted-error negative controls; every one MUST be rejected."""
    controls = []

    # NC1: Inflate c beyond achievable margin
    w1 = json.loads(json.dumps(base_w))
    w1["c_num"] = base_w["c_num"] + 5
    controls.append(("NC1_inflated_c", w1))

    # NC2: Break convexity of G(x) by inflating psi_leg_num[0]
    w2 = json.loads(json.dumps(base_w))
    w2["psi_leg_num"][0] = base_w["psi_leg_num"][0] + 600000
    controls.append(("NC2_nonconvex_G", w2))

    # NC3: Deflate atom fees by 5% (breaks Stage 5 compact majorant)
    w3 = json.loads(json.dumps(base_w))
    w3["fees_num"] = [(f * 95) // 100 for f in base_w["fees_num"]]
    controls.append(("NC3_deflated_fees", w3))

    # NC4: Break tail cushion B * Gamma(s) / a^s <= 1
    w4 = json.loads(json.dumps(base_w))
    w4["B_num"] = (base_w["B_num"] * 99) // 100
    controls.append(("NC4_broken_tail_cushion", w4))

    # NC5: Remove all sub-cutoff atoms (breaks Stage 4 tail domination)
    w5 = json.loads(json.dumps(base_w))
    a_f = Fraction(w5["a_num"], w5["a_den"])
    for i, rn in enumerate(w5["rates_num"]):
        if Fraction(rn, w5["rates_den"]) <= a_f:
            w5["fees_num"][i] = 0
    controls.append(("NC5_removed_subcutoff_atoms", w5))

    # NC6: Corrupt radial charge phi_tot (breaks majorant)
    w6 = json.loads(json.dumps(base_w))
    w6["phi_leg_num"][1] = base_w["phi_leg_num"][1] + 80000
    controls.append(("NC6_corrupted_phi_tot", w6))

    # NC7: Worse root discriminant (breaks Stage 3 margin)
    w7 = json.loads(json.dumps(base_w))
    w7["external_sdp2026c"]["log_rd_num"] = base_w["external_sdp2026c"]["log_rd_num"] + 2000
    controls.append(("NC7_worse_root_disc", w7))

    passed = 0
    for name, w_mut in controls:
        try:
            verify_witness(w_mut, verbose=False)
        except (ValueError, ZeroDivisionError) as exc:
            passed += 1
            print(f"  [NC PASS] {name}: rejected ({exc})")
        else:
            raise RuntimeError(f"Negative control {name} unexpectedly PASSED!")
    print(f"[NC SUMMARY] {passed}/{len(controls)} planted-error negative controls rejected.")
    return passed, len(controls)


def main():
    t0 = time.monotonic()
    here = pathlib.Path(__file__).resolve()
    ast_audit(here)
    print("[AST AUDIT] PASS: 0 float literals, 0 float() calls, 0 float-math imports, 0 assert statements.")

    witness_path = here.parent / "witness_c84b_v2.json"
    with witness_path.open("r", encoding="utf-8") as f:
        w = json.load(f)

    verify_witness(w, verbose=True)
    run_negative_controls(w)
    dt_ms = int((time.monotonic() - t0) * 1000)
    print(f"[DONE] Total runtime: {dt_ms} ms")


if __name__ == "__main__":
    main()
