#!/usr/bin/env python3
"""
Exact zero-float pure-Python verifier for the Schur-Siegel-Smyth trace constant
lower bound C_86a >= 18022247003 / 10000000000 = 1.8022247003.

Properties:
- Pure Python standard library only (zero third-party dependencies).
- Zero float literals and zero float() calls anywhere in the AST.
- Zero assert statements anywhere in the AST.
- Exact integer / Fraction arithmetic for Layer A structural checks.
- Rigorous 80-bit fixed-point directed-rounding interval arithmetic (pure int)
  and Degree-4 Taylor models (in theta-coordinates on bands and desingularized
  s-coordinates on gaps) for Layer B global verification across (0, inf) plus
  exact midpoint-centered Fubini energy lower bound.
- Built-in planted-error negative control suite (7 controls, all must fail).
"""

import copy
import json
import math
import multiprocessing as mp
import os
import sys
import time
from fractions import Fraction

# ---------------------------------------------------------------------------
# Fixed-point directed-rounding interval arithmetic (scale = 2^P, P = 112)
# ---------------------------------------------------------------------------
P = 80
ONE = 1 << P
MASK = ONE - 1


def iv_const(n):
    v = n << P
    return (v, v)


def iv_from_rat(num, den):
    if den <= 0:
        raise ValueError("Non-positive denominator in iv_from_rat")
    s = num << P
    lo = s // den
    hi = -((-s) // den)
    return (lo, hi)


def iv_from_frac(f):
    return iv_from_rat(f.numerator, f.denominator)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = p1
    if p2 < lo:
        lo = p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1
    if p2 > hi:
        hi = p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return (lo >> P, (hi + MASK) >> P)


def iv_mul_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_sqr(a):
    a0, a1 = a
    if a0 >= 0:
        return ((a0 * a0) >> P, (a1 * a1 + MASK) >> P)
    if a1 <= 0:
        return ((a1 * a1) >> P, (a0 * a0 + MASK) >> P)
    m = -a0 if -a0 > a1 else a1
    return (0, (m * m + MASK) >> P)


def iv_div(a, b):
    b0, b1 = b
    if b0 <= 0 and b1 >= 0:
        raise ValueError("Division by interval containing zero")
    a0, a1 = a
    if b0 > 0:
        s0 = a0 << P
        s1 = a1 << P
        l1 = s0 // b1
        l2 = s0 // b0
        h1 = -((-s1) // b0)
        h2 = -((-s1) // b1)
        return (l1 if l1 < l2 else l2, h1 if h1 > h2 else h2)
    return iv_div((-a1, -a0), (-b1, -b0))


def iv_abs(a):
    a0, a1 = a
    if a0 >= 0:
        return a
    if a1 <= 0:
        return (-a1, -a0)
    m = -a0 if -a0 > a1 else a1
    return (0, m)


def iv_sqrt(a):
    a0, a1 = a
    if a0 < 0:
        raise ValueError("Square root of negative interval")
    s0 = a0 << P
    lo = math.isqrt(s0)
    s1 = a1 << P
    hi = math.isqrt(s1)
    if hi * hi < s1:
        hi += 1
    return (lo, hi)


SQRT2_IV = iv_sqrt((ONE << 1, ONE << 1))
SQRT2_HI = SQRT2_IV[1]


def _log_reduced_point(y):
    num = y - ONE
    den = y + ONE
    t = iv_div((num, num), (den, den))
    t2 = iv_sqr(t)
    term = t
    acc = t
    for k in range(3, 39, 2):
        term = iv_mul(term, t2)
        acc = iv_add(acc, iv_div(term, (k << P, k << P)))
    abs_term = iv_abs(term)
    one_minus_t2 = iv_sub((ONE, ONE), t2)
    if one_minus_t2[0] <= 0:
        raise ValueError("Log series divergence")
    rem = iv_div(iv_mul(abs_term, t2), iv_mul_int(one_minus_t2, 39))[1]
    return ((acc[0] - rem) << 1, (acc[1] + rem) << 1)


def _compute_log2_iv():
    t = iv_from_rat(1, 3)
    t2 = iv_from_rat(1, 9)
    term = t
    acc = t
    for k in range(3, 75, 2):
        term = iv_mul(term, t2)
        acc = iv_add(acc, iv_div(term, (k << P, k << P)))
    rem = (iv_abs(term)[1] // 600) + 2
    return ((acc[0] - rem) << 1, (acc[1] + rem) << 1)


LOG2_IV = _compute_log2_iv()


def _compute_pi_iv():
    """Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    def _atan_inv(m, terms):
        inv_m = iv_from_rat(1, m)
        inv_m2 = iv_from_rat(1, m * m)
        term = inv_m
        acc = inv_m
        for j in range(1, terms):
            term = iv_mul(term, inv_m2)
            k = 2 * j + 1
            q = iv_div(term, (k << P, k << P))
            if j & 1:
                acc = iv_sub(acc, q)
            else:
                acc = iv_add(acc, q)
        rem = iv_div(iv_mul(term, inv_m2), ((2 * terms + 1) << P, (2 * terms + 1) << P))[1] + 2
        return (acc[0] - rem, acc[1] + rem)
    return iv_sub(iv_mul_int(_atan_inv(5, 30), 16), iv_mul_int(_atan_inv(239, 12), 4))


PI_IV = _compute_pi_iv()
PI_HALF_IV = (PI_IV[0] >> 1, (PI_IV[1] + 1) >> 1)


def _cos_sin_point_iv(th_int):
    """
    Rigorous (cos(th), sin(th)) intervals for scalar int th_int in [0, PI_IV[1]].
    Reduces th > pi/2 via cos(pi - a) = -cos(a), sin(pi - a) = sin(a).
    On [0, pi/2], alternating Taylor series with 22 terms has error < (1.58)^44/44! < 2^-150.
    """
    neg_cos = False
    th_iv = (th_int, th_int)
    if th_int > PI_HALF_IV[1]:
        th_iv = iv_sub(PI_IV, th_iv)
        neg_cos = True
    th2 = iv_sqr(th_iv)
    # cos(th) = sum_{j=0}^{21} (-1)^j th^(2j) / (2j)!
    c_acc = (ONE, ONE)
    s_acc = th_iv
    c_term = (ONE, ONE)
    s_term = th_iv
    for j in range(1, 16):
        d_c = (2 * j - 1) * (2 * j)
        c_term = iv_div(iv_mul(c_term, th2), (d_c << P, d_c << P))
        d_s = (2 * j) * (2 * j + 1)
        s_term = iv_div(iv_mul(s_term, th2), (d_s << P, d_s << P))
        if j & 1:
            c_acc = iv_sub(c_acc, c_term)
            s_acc = iv_sub(s_acc, s_term)
        else:
            c_acc = iv_add(c_acc, c_term)
            s_acc = iv_add(s_acc, s_term)
    # Next-term remainder bound (alternating series with decreasing terms)
    c_rem = iv_abs(c_term)[1] + 2
    s_rem = iv_abs(s_term)[1] + 2
    c_iv = (max(-ONE, c_acc[0] - c_rem), min(ONE, c_acc[1] + c_rem))
    s_iv = (max(0, s_acc[0] - s_rem), min(ONE, s_acc[1] + s_rem))
    if neg_cos:
        c_iv = iv_neg(c_iv)
    return c_iv, s_iv


def _log_point_iv(x_int):
    if x_int <= 0:
        raise ValueError("Log of non-positive value")
    e = x_int.bit_length() - 1 - P
    if e > 0:
        y = x_int >> e
        rem_bit = 1 if (x_int & ((1 << e) - 1)) else 0
    elif e < 0:
        y = x_int << (-e)
        rem_bit = 0
    else:
        y = x_int
        rem_bit = 0
    if y > SQRT2_HI:
        e += 1
        rem_bit = rem_bit or (y & 1)
        y = y >> 1
    iv_lo = _log_reduced_point(y)
    if rem_bit:
        iv_hi = _log_reduced_point(y + 1)
        log_y = (iv_lo[0], iv_hi[1])
    else:
        log_y = iv_lo
    if e == 0:
        return log_y
    return iv_add(log_y, iv_mul_int(LOG2_IV, e))


def iv_log(a):
    a0, a1 = a
    if a0 <= 0:
        raise ValueError("Log of interval touching or below zero")
    lo = _log_point_iv(a0)[0]
    if a0 == a1:
        return (lo, _log_point_iv(a0)[1])
    hi = _log_point_iv(a1)[1]
    return (lo, hi)


def fmt_dec(v, digits=12):
    scale = 10 ** digits
    neg = v < 0
    av = -v if neg else v
    scaled = (av * scale) >> P
    ip = scaled // scale
    fp = scaled % scale
    return ("-" if neg else "") + str(ip) + "." + str(fp).zfill(digits)


def fmt_iv(iv, digits=12):
    return "[" + fmt_dec(iv[0], digits) + ", " + fmt_dec(iv[1], digits) + "]"


# ---------------------------------------------------------------------------
# Degree-4 Taylor jet arithmetic (5-element list of intervals [c0..c4])
# ---------------------------------------------------------------------------
ONE_JET = [(ONE, ONE), (0, 0), (0, 0), (0, 0), (0, 0)]


def t_add(a, b):
    return [
        iv_add(a[0], b[0]),
        iv_add(a[1], b[1]),
        iv_add(a[2], b[2]),
        iv_add(a[3], b[3]),
        iv_add(a[4], b[4]),
    ]


def t_sub(a, b):
    return [
        iv_sub(a[0], b[0]),
        iv_sub(a[1], b[1]),
        iv_sub(a[2], b[2]),
        iv_sub(a[3], b[3]),
        iv_sub(a[4], b[4]),
    ]


def t_neg(a):
    return [iv_neg(a[0]), iv_neg(a[1]), iv_neg(a[2]), iv_neg(a[3]), iv_neg(a[4])]


def t_scale_iv(a, s):
    return [
        iv_mul(a[0], s),
        iv_mul(a[1], s),
        iv_mul(a[2], s),
        iv_mul(a[3], s),
        iv_mul(a[4], s),
    ]


def t_scale_int(a, k):
    return [
        iv_mul_int(a[0], k),
        iv_mul_int(a[1], k),
        iv_mul_int(a[2], k),
        iv_mul_int(a[3], k),
        iv_mul_int(a[4], k),
    ]


def t_mul(a, b):
    c0 = iv_mul(a[0], b[0])
    c1 = iv_add(iv_mul(a[0], b[1]), iv_mul(a[1], b[0]))
    c2 = iv_add(iv_add(iv_mul(a[0], b[2]), iv_mul(a[1], b[1])), iv_mul(a[2], b[0]))
    c3 = iv_add(
        iv_add(iv_mul(a[0], b[3]), iv_mul(a[1], b[2])),
        iv_add(iv_mul(a[2], b[1]), iv_mul(a[3], b[0])),
    )
    c4 = iv_add(
        iv_add(iv_add(iv_mul(a[0], b[4]), iv_mul(a[1], b[3])), iv_mul(a[2], b[2])),
        iv_add(iv_mul(a[3], b[1]), iv_mul(a[4], b[0])),
    )
    return [c0, c1, c2, c3, c4]


def t_sqr(a):
    c0 = iv_sqr(a[0])
    c1 = iv_mul_int(iv_mul(a[0], a[1]), 2)
    c2 = iv_add(iv_mul_int(iv_mul(a[0], a[2]), 2), iv_sqr(a[1]))
    c3 = iv_mul_int(iv_add(iv_mul(a[0], a[3]), iv_mul(a[1], a[2])), 2)
    c4 = iv_add(
        iv_mul_int(iv_add(iv_mul(a[0], a[4]), iv_mul(a[1], a[3])), 2),
        iv_sqr(a[2]),
    )
    return [c0, c1, c2, c3, c4]


def t_div(a, b):
    b0 = b[0]
    c0 = iv_div(a[0], b0)
    c1 = iv_div(iv_sub(a[1], iv_mul(c0, b[1])), b0)
    c2 = iv_div(iv_sub(iv_sub(a[2], iv_mul(c0, b[2])), iv_mul(c1, b[1])), b0)
    c3 = iv_div(
        iv_sub(
            iv_sub(iv_sub(a[3], iv_mul(c0, b[3])), iv_mul(c1, b[2])),
            iv_mul(c2, b[1]),
        ),
        b0,
    )
    c4 = iv_div(
        iv_sub(
            iv_sub(
                iv_sub(iv_sub(a[4], iv_mul(c0, b[4])), iv_mul(c1, b[3])),
                iv_mul(c2, b[2]),
            ),
            iv_mul(c3, b[1]),
        ),
        b0,
    )
    return [c0, c1, c2, c3, c4]


def t_sqrt(a):
    s0 = iv_sqrt(a[0])
    two_s0 = iv_mul_int(s0, 2)
    s1 = iv_div(a[1], two_s0)
    s2 = iv_div(iv_sub(a[2], iv_sqr(s1)), two_s0)
    s3 = iv_div(iv_sub(a[3], iv_mul_int(iv_mul(s1, s2), 2)), two_s0)
    s4 = iv_div(
        iv_sub(iv_sub(a[4], iv_mul_int(iv_mul(s1, s3), 2)), iv_sqr(s2)),
        two_s0,
    )
    return [s0, s1, s2, s3, s4]


def t_log(a):
    a0 = a[0]
    l0 = iv_log(a0)
    l1 = iv_div(a[1], a0)
    l2 = iv_div(iv_sub(iv_mul_int(a[2], 2), iv_mul(l1, a[1])), iv_mul_int(a0, 2))
    l3 = iv_div(
        iv_sub(
            iv_sub(iv_mul_int(a[3], 3), iv_mul(l1, a[2])),
            iv_mul(iv_mul_int(l2, 2), a[1]),
        ),
        iv_mul_int(a0, 3),
    )
    l4 = iv_div(
        iv_sub(
            iv_sub(
                iv_sub(iv_mul_int(a[4], 4), iv_mul(l1, a[3])),
                iv_mul(iv_mul_int(l2, 2), a[2]),
            ),
            iv_mul(iv_mul_int(l3, 3), a[1]),
        ),
        iv_mul_int(a0, 4),
    )
    return [l0, l1, l2, l3, l4]


def t_compose(f_jet, dx_jet):
    """
    Compose f_jet(dx_jet(t)) where f_jet is a D=4 Taylor model on a block
    containing dx_jet(X): Horner evaluation (((f4*dx + f3)*dx + f2)*dx + f1)*dx + f0.
    """
    res = [f_jet[4], (0, 0), (0, 0), (0, 0), (0, 0)]
    for k in (3, 2, 1, 0):
        res = t_mul(res, dx_jet)
        res[0] = iv_add(res[0], f_jet[k])
    return res


def bound_t4_on_panel(jet, h_int):
    """Bound c0 + c1*t + c2*t^2 + c3*t^3 + c4*t^4 for all t in [-h_int, h_int]."""
    c0, c1, c2, c3, c4 = jet
    t1 = (-h_int, h_int)
    h2 = (h_int * h_int + MASK) >> P
    t2 = (0, h2)
    h3 = (h2 * h_int + MASK) >> P
    t3 = (-h3, h3)
    h4 = (h2 * h2 + MASK) >> P
    t4 = (0, h4)
    return iv_add(
        iv_add(iv_add(c0, iv_mul(c1, t1)), iv_mul(c2, t2)),
        iv_add(iv_mul(c3, t3), iv_mul(c4, t4)),
    )


# ---------------------------------------------------------------------------
# Exact rational polynomial evaluation and root bracket refinement
# ---------------------------------------------------------------------------

def eval_poly_exact_rat(coeffs, num, den):
    res = coeffs[0]
    den_pow = 1
    for c_k in coeffs[1:]:
        den_pow *= den
        res = res * num + c_k * den_pow
    return res


def refine_root_iv(coeffs, lo_n, lo_d, hi_n, hi_d):
    if lo_d <= 0 or hi_d <= 0:
        raise ValueError("Non-positive bracket denominator")
    if lo_n * hi_d > hi_n * lo_d:
        raise ValueError("Inverted root bracket")
    if lo_n * hi_d == hi_n * lo_d:
        if eval_poly_exact_rat(coeffs, lo_n, lo_d) != 0:
            raise ValueError("Singleton bracket is not an exact root")
        return iv_from_rat(lo_n, lo_d)
    v_lo = eval_poly_exact_rat(coeffs, lo_n, lo_d)
    v_hi = eval_poly_exact_rat(coeffs, hi_n, hi_d)
    if v_lo == 0 or v_hi == 0 or (v_lo > 0 and v_hi > 0) or (v_lo < 0 and v_hi < 0):
        raise ValueError("Root bracket endpoints do not have strict opposite signs")
    PB = P + 4
    a = (lo_n << PB) // lo_d
    b = -((-(hi_n << PB)) // hi_d)
    va = eval_poly_exact_rat(coeffs, a, 1 << PB)
    vb = eval_poly_exact_rat(coeffs, b, 1 << PB)
    if va == 0:
        return (a >> 4, (a + 15) >> 4)
    if vb == 0:
        return (b >> 4, (b + 15) >> 4)
    if (va > 0 and vb > 0) or (va < 0 and vb < 0):
        raise ValueError("Grid-rounded root bracket lost sign change")
    sign_a = 1 if va > 0 else -1
    while b - a > 1:
        mid = (a + b) >> 1
        vm = eval_poly_exact_rat(coeffs, mid, 1 << PB)
        if vm == 0:
            a = mid
            b = mid
            break
        if (vm > 0 and sign_a > 0) or (vm < 0 and sign_a < 0):
            a = mid
        else:
            b = mid
    return (a >> 4, (b + 15) >> 4)


# ---------------------------------------------------------------------------
# Band potential evaluation (point + Degree-4 Taylor models)
# ---------------------------------------------------------------------------

def compute_xi_iv(x_iv, m_iv, r_iv):
    u = iv_div(iv_sub(x_iv, m_iv), r_iv)
    if u[0] > ONE:
        sgn = 1
        au = u
    elif u[1] < -ONE:
        sgn = -1
        au = iv_neg(u)
    else:
        raise ValueError("Interval touches band in compute_xi_iv")
    u2m1 = iv_sub(iv_sqr(au), (ONE, ONE))
    if u2m1[0] <= 0:
        raise ValueError("u^2 - 1 <= 0 in compute_xi_iv")
    sq = iv_sqrt(u2m1)
    ap = iv_add(au, sq)
    xi_abs = iv_div((ONE, ONE), ap)
    xi = xi_abs if sgn > 0 else iv_neg(xi_abs)
    return xi, ap


def eval_U_band_outside_point(x_iv, band, c_ivs):
    xi, ap = compute_xi_iv(x_iv, band["m_iv"], band["r_iv"])
    res = iv_mul(band["s_iv"], iv_log(iv_mul(band["r_half_iv"], ap)))
    w_over_k = band["w_over_k_ivs"]
    tail_sums = band["tail_abs_sums"]
    K = len(w_over_k)
    acc = (0, 0)
    p_xi = xi
    thresh = 1 << (P - 68)
    for k_idx in range(K):
        acc = iv_add(acc, iv_mul(w_over_k[k_idx], p_xi))
        if k_idx + 1 < K:
            p_xi = iv_mul(p_xi, xi)
            p_hi = iv_abs(p_xi)[1]
            if ((p_hi * tail_sums[k_idx + 1]) >> P) < thresh:
                err = ((p_hi * tail_sums[k_idx + 1]) >> P) + 2
                acc = (acc[0] - err, acc[1] + err)
                break
    res = iv_sub(res, iv_mul_int(acc, 2))
    for (_, p_idx, xr_iv) in band["poles"]:
        om = iv_sub((ONE, ONE), iv_mul(xr_iv, xi))
        res = iv_sub(res, iv_mul(c_ivs[p_idx], iv_log(iv_abs(om))))
    return res


def t_compose_zero(p, z):
    """
    Compose p(z1*t + z2*t^2 + z3*t^3 + z4*t^4) where p = [p0, p1, p2, p3, p4]
    and z = [z0, z1, z2, z3, z4] (ignoring z0 since p is expanded around z0).
    """
    p0, p1, p2, p3, p4 = p
    z1, z2, z3, z4 = z[1], z[2], z[3], z[4]
    z1_2 = iv_sqr(z1)
    z1_3 = iv_mul(z1_2, z1)
    z1_4 = iv_sqr(z1_2)
    z1z2 = iv_mul(z1, z2)
    c0 = p0
    c1 = iv_mul(p1, z1)
    c2 = iv_add(iv_mul(p1, z2), iv_mul(p2, z1_2))
    c3 = iv_add(
        iv_add(iv_mul(p1, z3), iv_mul(iv_mul_int(p2, 2), z1z2)),
        iv_mul(p3, z1_3),
    )
    c4 = iv_add(
        iv_add(
            iv_mul(p1, z4),
            iv_mul(p2, iv_add(iv_mul_int(iv_mul(z1, z3), 2), iv_sqr(z2))),
        ),
        iv_add(
            iv_mul(iv_mul_int(p3, 3), iv_mul(z1_2, z2)),
            iv_mul(p4, z1_4),
        ),
    )
    return [c0, c1, c2, c3, c4]


def _eval_U_outside_jet_from_u(au_jet, sq_jet, sgn, band, c_ivs, thresh_shift):
    """Core D=4 outside-band U evaluator given au_jet (>= 1) and sq_jet = sqrt(au^2 - 1)."""
    ap_jet = t_add(au_jet, sq_jet)
    xi_abs_jet = t_div(ONE_JET, ap_jet)
    xi_jet = xi_abs_jet if sgn > 0 else t_neg(xi_abs_jet)

    res = t_scale_iv(t_log(t_scale_iv(ap_jet, band["r_half_iv"])), band["s_iv"])

    z0 = xi_jet[0]
    z0_hi = iv_abs(z0)[1]
    w_over_k = band["w_over_k_ivs"]
    max_tail_w = band["tail_max_abs"]
    K = len(w_over_k)

    k_cut = K
    tail_err = [0, 0, 0, 0, 0]
    if z0_hi < (ONE - (ONE >> 3)):
        one_m_z = ONE - z0_hi
        thresh = 1 << (P - thresh_shift)
        p_pow = z0_hi
        for k_try in range(1, K):
            p_pow = (p_pow * z0_hi + MASK) >> P
            if k_try >= 5:
                mw = max_tail_w[k_try]
                if ((p_pow * mw) >> P) < (thresh >> 16):
                    N_t = k_try + 1
                    k_cut = k_try
                    inv_omz = iv_div((ONE, ONE), (one_m_z, one_m_z))[1]
                    r_nm4 = ONE
                    base = z0_hi
                    exp = N_t - 4
                    while exp > 0:
                        if exp & 1:
                            r_nm4 = (r_nm4 * base + MASK) >> P
                        base = (base * base + MASK) >> P
                        exp >>= 1
                    r_pows = [0] * 5
                    r_pows[4] = r_nm4
                    for m_i in (3, 2, 1, 0):
                        r_pows[m_i] = (r_pows[m_i + 1] * z0_hi + MASK) >> P
                    binoms = [
                        1,
                        N_t,
                        (N_t * (N_t - 1)) // 2,
                        (N_t * (N_t - 1) * (N_t - 2)) // 6,
                        (N_t * (N_t - 1) * (N_t - 2) * (N_t - 3)) // 24,
                    ]
                    omz_pow = inv_omz
                    for m_i in range(5):
                        b_m = mw * binoms[m_i]
                        b_m = (b_m * r_pows[m_i] + MASK) >> P
                        b_m = (b_m * omz_pow + MASK) >> P
                        tail_err[m_i] = b_m + 2
                        omz_pow = (omz_pow * inv_omz + MASK) >> P
                    break

    p0 = (0, 0)
    p1 = (0, 0)
    p2 = (0, 0)
    p3 = (0, 0)
    p4 = (0, 0)
    for k_idx in range(k_cut - 1, -1, -1):
        p4 = iv_add(iv_mul(p4, z0), p3)
        p3 = iv_add(iv_mul(p3, z0), p2)
        p2 = iv_add(iv_mul(p2, z0), p1)
        p1 = iv_add(iv_mul(p1, z0), p0)
        p0 = iv_add(iv_mul(p0, z0), w_over_k[k_idx])
    p4 = iv_add(iv_mul(p4, z0), p3)
    p3 = iv_add(iv_mul(p3, z0), p2)
    p2 = iv_add(iv_mul(p2, z0), p1)
    p1 = iv_add(iv_mul(p1, z0), p0)
    p0 = iv_mul(p0, z0)

    p_jet = [
        (p0[0] - tail_err[0], p0[1] + tail_err[0]),
        (p1[0] - tail_err[1], p1[1] + tail_err[1]),
        (p2[0] - tail_err[2], p2[1] + tail_err[2]),
        (p3[0] - tail_err[3], p3[1] + tail_err[3]),
        (p4[0] - tail_err[4], p4[1] + tail_err[4]),
    ]
    cheb_jet = t_compose_zero(p_jet, xi_jet)
    res = t_sub(res, t_scale_int(cheb_jet, 2))

    for (_, p_idx, xr_iv) in band["poles"]:
        om_jet = t_sub(ONE_JET, t_scale_iv(xi_jet, xr_iv))
        if om_jet[0][0] <= 0:
            raise ValueError("1 - xr*xi <= 0 in balayage jet")
        res = t_sub(res, t_scale_iv(t_log(om_jet), c_ivs[p_idx]))
    return res


def _eval_U_outside_jet(x_jet, band, c_ivs, thresh_shift):
    u_jet = t_scale_iv(
        [iv_sub(x_jet[0], band["m_iv"]), x_jet[1], x_jet[2], x_jet[3], x_jet[4]],
        band["inv_r_iv"],
    )
    if u_jet[0][0] > ONE:
        sgn = 1
        au_jet = u_jet
    elif u_jet[0][1] < -ONE:
        sgn = -1
        au_jet = t_neg(u_jet)
    else:
        raise ValueError("Jet touches band in _eval_U_outside_jet")
    sq_jet = t_sqrt(t_sub(t_sqr(au_jet), ONE_JET))
    return _eval_U_outside_jet_from_u(au_jet, sq_jet, sgn, band, c_ivs, thresh_shift)


def eval_U_touching_band_s_pair(s_pt, s_iv, sgn, band, c_ivs):
    """
    Desingularized D=4 Taylor model of U_{g_j}(x(s)) where:
      sgn = +1: x(s) = b_j + r_j * s^2  (right edge of band j, u = 1 + s^2)
      sgn = -1: x(s) = a_j - r_j * s^2  (left edge of band j,  u = -(1 + s^2))
    In s >= 0: |u| = 1 + s^2 and sqrt(u^2 - 1) = s * sqrt(2 + s^2), analytic at s = 0!
    """
    two_jet = [(2 << P, 2 << P), (0, 0), (0, 0), (0, 0), (0, 0)]
    s2_pt = t_sqr(s_pt)
    au_pt = t_add(ONE_JET, s2_pt)
    sq_pt = t_mul(s_pt, t_sqrt(t_add(two_jet, s2_pt)))
    pt = _eval_U_outside_jet_from_u(au_pt, sq_pt, sgn, band, c_ivs, 62)

    s2_iv = t_sqr(s_iv)
    au_iv = t_add(ONE_JET, s2_iv)
    sq_iv = t_mul(s_iv, t_sqrt(t_add(two_jet, s2_iv)))
    iv = _eval_U_outside_jet_from_u(au_iv, sq_iv, sgn, band, c_ivs, 44)
    return [pt[0], pt[1], pt[2], pt[3], iv[4]]


def eval_U_band_outside_pair(x_pt_jet, x_iv_jet, band, c_ivs):
    pt = _eval_U_outside_jet(x_pt_jet, band, c_ivs, 62)
    iv = _eval_U_outside_jet(x_iv_jet, band, c_ivs, 44)
    return [pt[0], pt[1], pt[2], pt[3], iv[4]]


def eval_U_band_inside_theta(th_c_int, dth_int, band):
    """
    Evaluate D=4 Taylor model in theta around th_c_int on [th_c - dth, th_c + dth]
    for SAME-band potential:
      U_{g_j}^{cheb}(m + r*cos(th)) + bal_const
        = w_0 log(r/2) + bal_const - 2 sum_{k=1}^K (w_k/k) cos(k * th).
    Uses exact orthogonal rotation recurrence for (cos(k*th), sin(k*th)) at th_c_int:
      error <= 4*k ULPs per mode!
    Taylor coefficients in t = th - th_c:
      c0: -2 sum (w_k/k) cos(k th)
      c1: +2 sum w_k sin(k th)
      c2: +2 sum (k w_k / 2) cos(k th)
      c3: -2 sum (k^2 w_k / 6) sin(k th)
      c4(th_X): -2 sum (k^3 w_k / 24) cos(k th_c) +- c5_bound * dth
    where c5_bound = (2/24) sum |w_k| k^4 bounds |d/dth (c4)| uniformly on [0, pi]!
    """
    c1_iv, s1_iv = _cos_sin_point_iv(th_c_int)
    c1 = c1_iv[0]
    s1 = s1_iv[0]
    # Width of c1_iv, s1_iv is <= 4 ULPs
    w_base = (c1_iv[1] - c1_iv[0]) + (s1_iv[1] - s1_iv[0]) + 4

    w_over_k = band["w_over_k_ivs"]
    K = len(w_over_k)

    ck = c1
    sk = s1
    s0 = 0
    s1_acc = 0
    s2_acc = 0
    s3_acc = 0
    s4_acc = 0
    err0 = 0
    err1 = 0
    err2 = 0
    err3 = 0
    err4 = 0

    # Pure scalar inner loop for maximum speed, accumulating exact error bounds!
    w_mid = band["w_mid"]
    w_rad = band["w_rad"]
    wk_mid = band["wk_mid"]
    wk_rad = band["wk_rad"]

    for k in range(1, K + 1):
        # Error in (ck, sk) after k orthogonal steps is <= k * w_base ULPs
        ek = k * w_base
        # m = 0: (w_k / k) * cos(k th)
        wm0 = wk_mid[k - 1]
        wr0 = wk_rad[k - 1]
        s0 += (wm0 * ck) >> P
        err0 += ((abs(wm0) * ek) >> P) + wr0 + 2

        # m = 1..4 use w_k
        wm = w_mid[k]
        wr = w_rad[k]
        awm = -wm if wm < 0 else wm
        k2 = k * k
        k3 = k2 * k

        s1_acc += (wm * sk) >> P
        err1 += ((awm * ek) >> P) + wr + 2

        s2_acc += ((wm * k) * ck) >> P
        err2 += (((awm * k) * ek) >> P) + wr * k + 2

        s3_acc += ((wm * k2) * sk) >> P
        err3 += (((awm * k2) * ek) >> P) + wr * k2 + 2

        s4_acc += ((wm * k3) * ck) >> P
        err4 += (((awm * k3) * ek) >> P) + wr * k3 + 2

        if k < K:
            ck_next = ((c1 * ck - s1 * sk) >> P)
            sk_next = ((s1 * ck + c1 * sk) >> P)
            ck, sk = ck_next, sk_next

    U0 = iv_add(
        iv_sub(band["w0_log_rhalf_iv"], ((s0 - err0) << 1, (s0 + err0) << 1)),
        band["bal_const_iv"],
    )
    U1 = ((s1_acc - err1) << 1, (s1_acc + err1) << 1)
    # c2 = +(2/2) * s2_acc = s2_acc
    U2 = (s2_acc - err2, s2_acc + err2)
    # c3 = -(2/6) * s3_acc = -s3_acc / 3
    U3 = iv_div((-(s3_acc + err3), -(s3_acc - err3)), (3 << P, 3 << P))
    # c4 = -(2/24) * s4_acc = -s4_acc / 12
    U4_c = iv_div((-(s4_acc + err4), -(s4_acc - err4)), (12 << P, 12 << P))
    var4 = iv_mul(band["u5_th_over_24_iv"], (dth_int, dth_int))[1]
    U4_X = (U4_c[0] - var4, U4_c[1] + var4)
    return [U0, U1, U2, U3, U4_X]


def make_x_theta_jets(th_c_int, dth_int, band):
    """
    Build (x_pt_jet, x_iv_jet) for x(th) = m + r * cos(th) on [th_c - dth, th_c + dth].
    """
    c_iv, s_iv = _cos_sin_point_iv(th_c_int)
    r_iv = band["r_iv"]
    rc = iv_mul(r_iv, c_iv)
    rs = iv_mul(r_iv, s_iv)
    x0 = iv_add(band["m_iv"], rc)
    x1 = iv_neg(rs)
    x2 = iv_div(iv_neg(rc), (2 << P, 2 << P))
    x3 = iv_div(rs, (6 << P, 6 << P))
    x4 = iv_div(rc, (24 << P, 24 << P))
    x_pt = [x0, x1, x2, x3, x4]

    # Interval enclosure on [th_c - dth, th_c + dth]:
    # Since cos is decreasing on [0, pi], cos([th_lo, th_hi]) = [cos(th_hi), cos(th_lo)]
    th_lo = max(0, th_c_int - dth_int)
    th_hi = min(PI_IV[1], th_c_int + dth_int)
    c_lo_iv, s_lo_iv = _cos_sin_point_iv(th_lo)
    c_hi_iv, s_hi_iv = _cos_sin_point_iv(th_hi)
    cos_X = (c_hi_iv[0], c_lo_iv[1])
    # sin on [th_lo, th_hi] in [0, pi]: max is 1 if pi/2 in [th_lo, th_hi] else max(sin_lo, sin_hi)
    s_min = s_lo_iv[0] if s_lo_iv[0] < s_hi_iv[0] else s_hi_iv[0]
    if th_lo <= PI_HALF_IV[1] and th_hi >= PI_HALF_IV[0]:
        s_max = ONE
    else:
        s_max = s_lo_iv[1] if s_lo_iv[1] > s_hi_iv[1] else s_hi_iv[1]
    sin_X = (s_min, s_max)
    rc_X = iv_mul(r_iv, cos_X)
    rs_X = iv_mul(r_iv, sin_X)
    x_iv = [
        iv_add(band["m_iv"], rc_X),
        iv_neg(rs_X),
        iv_div(iv_neg(rc_X), (2 << P, 2 << P)),
        iv_div(rs_X, (6 << P, 6 << P)),
        iv_div(rc_X, (24 << P, 24 << P)),
    ]
    return x_pt, x_iv


def eval_log_roots_pair(x_pt_jet, x_iv_jet, root_entries, skip_root_indices):
    """Evaluate D=4 Taylor model of sum c_p * log|x(t) - r_p|."""
    acc = [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
    for r_idx, r_iv, c_iv in root_entries:
        if r_idx in skip_root_indices:
            continue
        # Point jet
        d0 = iv_sub(x_pt_jet[0], r_iv)
        if d0[0] > 0:
            d_pt = [d0, x_pt_jet[1], x_pt_jet[2], x_pt_jet[3], x_pt_jet[4]]
            d_iv = [iv_sub(x_iv_jet[0], r_iv), x_iv_jet[1], x_iv_jet[2], x_iv_jet[3], x_iv_jet[4]]
        elif d0[1] < 0:
            d_pt = [iv_neg(d0), iv_neg(x_pt_jet[1]), iv_neg(x_pt_jet[2]), iv_neg(x_pt_jet[3]), iv_neg(x_pt_jet[4])]
            d_iv = [iv_neg(iv_sub(x_iv_jet[0], r_iv)), iv_neg(x_iv_jet[1]), iv_neg(x_iv_jet[2]), iv_neg(x_iv_jet[3]), iv_neg(x_iv_jet[4])]
        else:
            raise ValueError("Root touched in eval_log_roots_pair")
        lp = t_log(d_pt)
        li = t_log(d_iv)
        acc[0] = iv_add(acc[0], iv_mul(c_iv, lp[0]))
        acc[1] = iv_add(acc[1], iv_mul(c_iv, lp[1]))
        acc[2] = iv_add(acc[2], iv_mul(c_iv, lp[2]))
        acc[3] = iv_add(acc[3], iv_mul(c_iv, lp[3]))
        acc[4] = iv_add(acc[4], iv_mul(c_iv, li[4]))
    return acc


def precompute_far_block_x(L_int, R_int, far_bands, far_roots, c_ivs):
    """
    Precompute combined D=4 Taylor model of (P_far(x) + 2 * U_far(x)) on [L_int, R_int].
    """
    xc = (L_int + R_int) >> 1
    x_pt = [(xc, xc), (ONE, ONE), (0, 0), (0, 0), (0, 0)]
    x_iv = [(L_int, R_int), (ONE, ONE), (0, 0), (0, 0), (0, 0)]
    U_acc = [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
    for b in far_bands:
        U_acc = t_add(U_acc, eval_U_band_outside_pair(x_pt, x_iv, b, c_ivs))
    P_acc = eval_log_roots_pair(x_pt, x_iv, far_roots, set())
    return (xc, xc), t_add(P_acc, t_scale_int(U_acc, 2))


# Module-level read-only state shared via fork for parallel band/gap checks
_SHARED = {}


def _verify_one_band(j):
    bands = _SHARED["bands"]
    root_entries = _SHARED["root_entries"]
    c_ivs = _SHARED["c_ivs"]
    band_tol = _SHARED["band_tol"]
    gap_floor = _SHARED["gap_floor"]
    b = bands[j]
    a_int = b["a_iv"][0]
    b_int = b["b_iv"][1]
    bw = b_int - a_int
    near_thresh = bw >> 1     # 0.5 * band_width
    vfar_thresh = bw << 2     # 4.0 * band_width

    near_bands = []
    mid_bands = []
    vfar_bands = []
    for l, bl in enumerate(bands):
        if l == j:
            continue
        d_bl = (a_int - bl["b_iv"][1]) if l < j else (bl["a_iv"][0] - b_int)
        if d_bl > vfar_thresh:
            vfar_bands.append(bl)
        elif d_bl > near_thresh:
            mid_bands.append(bl)
        else:
            near_bands.append(bl)

    near_roots = []
    mid_roots = []
    vfar_roots = []
    for entry in root_entries:
        g_idx, r_iv, _ = entry
        if g_idx in b["pole_set"]:
            continue
        d_r = (a_int - r_iv[1]) if r_iv[1] < a_int else (r_iv[0] - b_int)
        if d_r > vfar_thresh:
            vfar_roots.append(entry)
        elif d_r > near_thresh:
            mid_roots.append(entry)
        else:
            near_roots.append(entry)

    # Very-far block computed ONCE per band!
    vfar_blk = precompute_far_block_x(a_int, b_int, vfar_bands, vfar_roots, c_ivs)
    mid_blk_root = precompute_far_block_x(a_int, b_int, mid_bands, mid_roots, c_ivs)
    far_recomps = 2
    panels = 0
    b_min = 1 << (P + 10)
    b_max = -(1 << (P + 10))

    stack = [(0, PI_IV[1], 0, mid_blk_root, vfar_blk)]
    while stack:
        thL, thR, depth, mblk, vfblk = stack.pop()
        th_c = (thL + thR) >> 1
        dth = thR - th_c
        x_pt, x_iv = make_x_theta_jets(th_c, dth, b)

        # Check very-far error (rarely triggers!)
        vxb, vfjet = vfblk
        vmax_dx = max(abs(x_iv[0][0] - vxb[0]), abs(x_iv[0][1] - vxb[1]))
        vdx2 = (vmax_dx * vmax_dx + MASK) >> P
        vdx4 = (vdx2 * vdx2 + MASK) >> P
        if (((vfjet[4][1] - vfjet[4][0]) * vdx4) >> P) > (band_tol >> 2):
            vfblk = precompute_far_block_x(x_iv[0][0], x_iv[0][1], vfar_bands, vfar_roots, c_ivs)
            far_recomps += 1
            vxb, vfjet = vfblk

        # Check mid-band error (only ~4 bands!)
        mxb, mfjet = mblk
        mmax_dx = max(abs(x_iv[0][0] - mxb[0]), abs(x_iv[0][1] - mxb[1]))
        mdx2 = (mmax_dx * mmax_dx + MASK) >> P
        mdx4 = (mdx2 * mdx2 + MASK) >> P
        if (((mfjet[4][1] - mfjet[4][0]) * mdx4) >> P) > (band_tol >> 2):
            mblk = precompute_far_block_x(x_iv[0][0], x_iv[0][1], mid_bands, mid_roots, c_ivs)
            far_recomps += 1
            mxb, mfjet = mblk

        vdx_pt = [iv_sub(x_pt[0], vxb), x_pt[1], x_pt[2], x_pt[3], x_pt[4]]
        vdx_iv = [iv_sub(x_iv[0], vxb), x_iv[1], x_iv[2], x_iv[3], x_iv[4]]
        v_pt = t_compose(vfjet, vdx_pt)
        v_iv = t_compose(vfjet, vdx_iv)
        comb_far = [v_pt[0], v_pt[1], v_pt[2], v_pt[3], v_iv[4]]

        mdx_pt = [iv_sub(x_pt[0], mxb), x_pt[1], x_pt[2], x_pt[3], x_pt[4]]
        mdx_iv = [iv_sub(x_iv[0], mxb), x_iv[1], x_iv[2], x_iv[3], x_iv[4]]
        m_pt = t_compose(mfjet, mdx_pt)
        m_iv = t_compose(mfjet, mdx_iv)
        comb_far = t_add(comb_far, [m_pt[0], m_pt[1], m_pt[2], m_pt[3], m_iv[4]])

        U_near = eval_U_band_inside_theta(th_c, dth, b)
        for nb in near_bands:
            U_near = t_add(U_near, eval_U_band_outside_pair(x_pt, x_iv, nb, c_ivs))
        P_near = eval_log_roots_pair(x_pt, x_iv, near_roots, set())

        x_comb = [x_pt[0], x_pt[1], x_pt[2], x_pt[3], x_iv[4]]
        F_jet = t_sub(t_sub(t_sub(x_comb, comb_far), P_near), t_scale_int(U_near, 2))
        F_iv = bound_t4_on_panel(F_jet, dth)

        if (F_iv[1] - F_iv[0]) <= band_tol and F_iv[0] >= gap_floor:
            panels += 1
            if F_iv[0] < b_min:
                b_min = F_iv[0]
            if F_iv[1] > b_max:
                b_max = F_iv[1]
        else:
            if depth >= 26 or thR - thL <= 4:
                raise ValueError(
                    "Band " + str(j) + " panel failed: F0=" + fmt_iv(F_iv)
                )
            stack.append((th_c, thR, depth + 1, mblk, vfblk))
            stack.append((thL, th_c, depth + 1, mblk, vfblk))
    return j, b_min, b_max, panels, far_recomps


def _verify_one_gap(args):
    L_int, R_int, touch_left_j, touch_right_j, root_idx_opt = args
    bands = _SHARED["bands"]
    root_entries = _SHARED["root_entries"]
    c_ivs = _SHARED["c_ivs"]
    band_tol = _SHARED["band_tol"]
    gap_floor = _SHARED["gap_floor"]
    if R_int <= L_int:
        return (1 << (P + 10)), 0, 0

    g_min = 1 << (P + 10)
    panels = 0
    far_recomps = 0
    # Each sub-segment is (seg_L, seg_R, touch_band_idx_or_None, touch_sgn)
    # touch_sgn = +1 means seg_L touches b_j (use x(s) = b_j + r_j s^2)
    # touch_sgn = -1 means seg_R touches a_j (use x(s) = a_j - r_j s^2)
    sub_segs = []
    if root_idx_opt is not None:
        r_iv = root_entries[root_idx_opt][1]
        c_r_iv = root_entries[root_idx_opt][2]
        dL = r_iv[0] - L_int
        dR = R_int - r_iv[1]
        eps = (dL if dL < dR else dR) >> 3
        if eps <= 0:
            raise ValueError("Root too close to band edge in gap")
        ok_root = False
        F0_root_lo = -(1 << (P + 10))
        rl = L_int
        rr = R_int
        for _ in range(3):
            rl = r_iv[0] - eps
            rr = r_iv[1] + eps
            X_r = (rl, rr)
            max_dist = max(rr - r_iv[0], r_iv[1] - rl)
            U_r = (0, 0)
            for b in bands:
                U_r = iv_add(U_r, eval_U_band_outside_point(X_r, b, c_ivs))
            P_other = (0, 0)
            for g_idx, r2_iv, c2_iv in root_entries:
                if g_idx == root_idx_opt:
                    continue
                P_other = iv_add(P_other, iv_mul(c2_iv, iv_log(iv_abs(iv_sub(X_r, r2_iv)))))
            P_all_ub = iv_add(P_other, iv_mul(c_r_iv, iv_log((max_dist, max_dist))))
            F0_root_lo = iv_sub(iv_sub((rl, rl), P_all_ub), iv_mul_int(U_r, 2))[0]
            if F0_root_lo >= gap_floor:
                ok_root = True
                break
            eps = eps >> 3
        if not ok_root:
            raise ValueError("Root neighborhood failed in gap " + str(root_idx_opt))
        panels += 1
        if F0_root_lo < g_min:
            g_min = F0_root_lo
        sub_segs.append((L_int, rl, touch_left_j, 1))
        sub_segs.append((rr, R_int, touch_right_j, -1))
    else:
        if touch_left_j is not None:
            sub_segs.append((L_int, R_int, touch_left_j, 1))
        elif touch_right_j is not None:
            sub_segs.append((L_int, R_int, touch_right_j, -1))
        else:
            sub_segs.append((L_int, R_int, None, 0))

    for seg_L, seg_R, touch_j, touch_sgn in sub_segs:
        if seg_R <= seg_L:
            continue
        sw = seg_R - seg_L
        near_thresh = sw >> 1
        vfar_thresh = sw << 2
        near_bands = []
        mid_bands = []
        vfar_bands = []
        for bl in bands:
            if bl["j"] == touch_j:
                continue
            d_bl = (seg_L - bl["b_iv"][1]) if bl["b_iv"][1] <= seg_L else (bl["a_iv"][0] - seg_R)
            if d_bl > vfar_thresh:
                vfar_bands.append(bl)
            elif d_bl > near_thresh:
                mid_bands.append(bl)
            else:
                near_bands.append(bl)
        near_roots = []
        mid_roots = []
        vfar_roots = []
        for entry in root_entries:
            _, r_iv, _ = entry
            d_r = (seg_L - r_iv[1]) if r_iv[1] < seg_L else (r_iv[0] - seg_R)
            if d_r > vfar_thresh:
                vfar_roots.append(entry)
            elif d_r > near_thresh:
                mid_roots.append(entry)
            else:
                near_roots.append(entry)

        vfblk_root = precompute_far_block_x(seg_L, seg_R, vfar_bands, vfar_roots, c_ivs)
        mblk_root = precompute_far_block_x(seg_L, seg_R, mid_bands, mid_roots, c_ivs)
        far_recomps += 2

        # Parameterize by s >= 0 if touching a band edge!
        tb = bands[touch_j]
        if touch_sgn == 1:
            # x(s) = b_j + r_j * s^2 for s in [0, s_max] where b_j + r_j * s_max^2 >= seg_R
            s_max_sq = iv_div((seg_R - tb["b_iv"][0], seg_R - tb["b_iv"][0]), tb["r_iv"])[1]
            s_max = iv_sqrt((s_max_sq, s_max_sq))[1]
        else:
            # x(s) = a_j - r_j * s^2 for s in [0, s_max] where a_j - r_j * s_max^2 <= seg_L
            s_max_sq = iv_div((tb["a_iv"][1] - seg_L, tb["a_iv"][1] - seg_L), tb["r_iv"])[1]
            s_max = iv_sqrt((s_max_sq, s_max_sq))[1]

        stack = [(0, s_max, 0, mblk_root, vfblk_root)]
        while stack:
            sL, sR, depth, mblk, vfblk = stack.pop()
            sc = (sL + sR) >> 1
            ds = sR - sc
            s_pt = [(sc, sc), (ONE, ONE), (0, 0), (0, 0), (0, 0)]
            s_iv = [(sL, sR), (ONE, ONE), (0, 0), (0, 0), (0, 0)]

            # x(s) = b_j + r_j * s^2 (sgn=+1) or a_j - r_j * s^2 (sgn=-1)
            r_s2_pt = t_scale_iv(t_sqr(s_pt), tb["r_iv"])
            r_s2_iv = t_scale_iv(t_sqr(s_iv), tb["r_iv"])
            if touch_sgn == 1:
                x_pt = [iv_add(tb["b_iv"], r_s2_pt[0]), r_s2_pt[1], r_s2_pt[2], r_s2_pt[3], r_s2_pt[4]]
                x_iv = [iv_add(tb["b_iv"], r_s2_iv[0]), r_s2_iv[1], r_s2_iv[2], r_s2_iv[3], r_s2_iv[4]]
            else:
                x_pt = [iv_sub(tb["a_iv"], r_s2_pt[0]), iv_neg(r_s2_pt[1]), iv_neg(r_s2_pt[2]), iv_neg(r_s2_pt[3]), iv_neg(r_s2_pt[4])]
                x_iv = [iv_sub(tb["a_iv"], r_s2_iv[0]), iv_neg(r_s2_iv[1]), iv_neg(r_s2_iv[2]), iv_neg(r_s2_iv[3]), iv_neg(r_s2_iv[4])]

            # Clamp x_iv[0] inside [seg_L, seg_R] for far_blk checks (x_iv[0] covers all x in [sL, sR])
            x_lo_i = x_iv[0][0]
            x_hi_i = x_iv[0][1]

            vxb, vfjet = vfblk
            vmax_dx = max(abs(x_lo_i - vxb[0]), abs(x_hi_i - vxb[1]))
            vdx2 = (vmax_dx * vmax_dx + MASK) >> P
            vdx4 = (vdx2 * vdx2 + MASK) >> P
            if (((vfjet[4][1] - vfjet[4][0]) * vdx4) >> P) > (band_tol >> 2):
                vfblk = precompute_far_block_x(x_lo_i, x_hi_i, vfar_bands, vfar_roots, c_ivs)
                far_recomps += 1
                vxb, vfjet = vfblk

            mxb, mfjet = mblk
            mmax_dx = max(abs(x_lo_i - mxb[0]), abs(x_hi_i - mxb[1]))
            mdx2 = (mmax_dx * mmax_dx + MASK) >> P
            mdx4 = (mdx2 * mdx2 + MASK) >> P
            if (((mfjet[4][1] - mfjet[4][0]) * mdx4) >> P) > (band_tol >> 2):
                mblk = precompute_far_block_x(x_lo_i, x_hi_i, mid_bands, mid_roots, c_ivs)
                far_recomps += 1
                mxb, mfjet = mblk

            vdx_pt = [iv_sub(x_pt[0], vxb), x_pt[1], x_pt[2], x_pt[3], x_pt[4]]
            vdx_iv = [iv_sub(x_iv[0], vxb), x_iv[1], x_iv[2], x_iv[3], x_iv[4]]
            v_pt = t_compose(vfjet, vdx_pt)
            v_iv = t_compose(vfjet, vdx_iv)
            comb_far = [v_pt[0], v_pt[1], v_pt[2], v_pt[3], v_iv[4]]

            mdx_pt = [iv_sub(x_pt[0], mxb), x_pt[1], x_pt[2], x_pt[3], x_pt[4]]
            mdx_iv = [iv_sub(x_iv[0], mxb), x_iv[1], x_iv[2], x_iv[3], x_iv[4]]
            m_pt = t_compose(mfjet, mdx_pt)
            m_iv = t_compose(mfjet, mdx_iv)
            comb_far = t_add(comb_far, [m_pt[0], m_pt[1], m_pt[2], m_pt[3], m_iv[4]])

            # Desingularized touching band potential + other near bands
            U_near = eval_U_touching_band_s_pair(s_pt, s_iv, touch_sgn, tb, c_ivs)
            for nb in near_bands:
                U_near = t_add(U_near, eval_U_band_outside_pair(x_pt, x_iv, nb, c_ivs))
            P_near = eval_log_roots_pair(x_pt, x_iv, near_roots, set())
            x_comb = [x_pt[0], x_pt[1], x_pt[2], x_pt[3], x_iv[4]]
            F_jet = t_sub(t_sub(t_sub(x_comb, comb_far), P_near), t_scale_int(U_near, 2))
            F_iv = bound_t4_on_panel(F_jet, ds)
            if F_iv[0] >= gap_floor:
                panels += 1
                if F_iv[0] < g_min:
                    g_min = F_iv[0]
            else:
                if depth >= 30 or sR - sL <= 4:
                    raise ValueError(
                        "Gap touching band " + str(touch_j) + " failed: F0=" + fmt_iv(F_iv)
                    )
                stack.append((sc, sR, depth + 1, mblk, vfblk))
                stack.append((sL, sc, depth + 1, mblk, vfblk))
    return g_min, panels, far_recomps


def _verify_task_dispatch(task):
    kind = task[0]
    if kind == 0:
        return (0, _verify_one_band(task[1]))
    return (1, _verify_one_gap(task[1]))


# ---------------------------------------------------------------------------
# Main certificate verification
# ---------------------------------------------------------------------------

def verify_certificate(cert, verbose=True, parallel=True):
    t0 = time.monotonic_ns()

    if cert.get("format") != "C86A_LB_SPECTRAL_BALAYAGE_V1":
        raise ValueError("Unsupported certificate format")

    target_num = cert["target_num"]
    target_den = cert["target_den"]
    if not (isinstance(target_num, int) and isinstance(target_den, int) and target_den > 0):
        raise ValueError("Invalid target rational")
    target_frac = Fraction(target_num, target_den)
    target_iv = iv_from_frac(target_frac)

    x_L_frac = Fraction(cert["x_left_num"], cert["x_left_den"])
    x_R_frac = Fraction(cert["x_right_num"], cert["x_right_den"])
    if not (x_L_frac > 0 and x_R_frac > x_L_frac):
        raise ValueError("Invalid tail cutoffs")
    x_L_iv = iv_from_frac(x_L_frac)
    x_R_iv = iv_from_frac(x_R_frac)

    # Layer A: Exact rational & algebraic checks
    polys_raw = cert["polynomials"]
    if len(polys_raw) < 1:
        raise ValueError("No auxiliary polynomials provided")

    seen_polys = set()
    has_x = False
    c_fracs = []
    c_ivs = []
    polys_coeffs = []
    all_roots_unsorted = []

    for p_idx, p_rec in enumerate(polys_raw):
        coeffs = p_rec["coeffs"]
        if not isinstance(coeffs, list) or len(coeffs) < 2:
            raise ValueError("Invalid polynomial coefficients")
        for ck in coeffs:
            if not isinstance(ck, int):
                raise ValueError("Non-integer polynomial coefficient")
        if coeffs[0] != 1:
            raise ValueError("Auxiliary polynomial must be monic")
        g_all = 0
        for ck in coeffs:
            g_all = math.gcd(g_all, abs(ck))
        if g_all != 1:
            raise ValueError("Auxiliary polynomial is not primitive")
        key = tuple(coeffs)
        if key in seen_polys:
            raise ValueError("Duplicate auxiliary polynomial")
        seen_polys.add(key)
        if coeffs == [1, 0]:
            has_x = True

        w_num = p_rec["weight_num"]
        w_den = p_rec["weight_den"]
        if not (isinstance(w_num, int) and isinstance(w_den, int) and w_den > 0 and w_num > 0):
            raise ValueError("Polynomial weight must be strictly positive rational")
        cf = Fraction(w_num, w_den)
        c_fracs.append(cf)
        c_ivs.append(iv_from_frac(cf))
        polys_coeffs.append(coeffs)

        deg = len(coeffs) - 1
        brackets = p_rec["root_brackets"]
        if len(brackets) != deg:
            raise ValueError("Root bracket count does not equal polynomial degree")
        prev_hi = None
        for br in brackets:
            if len(br) != 4:
                raise ValueError("Malformed root bracket")
            lo_n, lo_d, hi_n, hi_d = br
            lo_f = Fraction(lo_n, lo_d)
            hi_f = Fraction(hi_n, hi_d)
            if prev_hi is not None and not (lo_f > prev_hi):
                raise ValueError("Root brackets not strictly increasing/disjoint")
            prev_hi = hi_f
            r_iv = refine_root_iv(coeffs, lo_n, lo_d, hi_n, hi_d)
            all_roots_unsorted.append((r_iv, lo_f, hi_f, p_idx))

    if not has_x:
        raise ValueError("Auxiliary polynomial set must contain Q(x) = x")

    all_roots_unsorted.sort(key=lambda t: t[1])
    total_roots = len(all_roots_unsorted)
    for k in range(total_roots - 1):
        if not (all_roots_unsorted[k][2] < all_roots_unsorted[k + 1][1]):
            raise ValueError("Global root brackets are not strictly disjoint")

    root_entries = []
    root_poly_idx = []
    root_lo_fracs = []
    root_hi_fracs = []
    for g_idx, (r_iv, lo_f, hi_f, p_idx) in enumerate(all_roots_unsorted):
        root_entries.append((g_idx, r_iv, c_ivs[p_idx]))
        root_poly_idx.append(p_idx)
        root_lo_fracs.append(lo_f)
        root_hi_fracs.append(hi_f)

    bands_raw = cert["bands"]
    if len(bands_raw) != total_roots:
        raise ValueError("Band count must equal total number of roots")

    bands = []
    s_total_frac = Fraction(0)
    prev_b = None
    for j, b_rec in enumerate(bands_raw):
        a_f = Fraction(b_rec["a_num"], b_rec["a_den"])
        b_f = Fraction(b_rec["b_num"], b_rec["b_den"])
        if not (a_f < b_f):
            raise ValueError("Band endpoints not strictly increasing")
        if not (a_f > x_L_frac and b_f < x_R_frac):
            raise ValueError("Band outside [x_left, x_right]")
        if prev_b is not None and not (a_f > prev_b):
            raise ValueError("Bands overlap or are unsorted")
        prev_b = b_f
        if not (a_f > root_hi_fracs[j]):
            raise ValueError("Band left endpoint does not exceed left root bracket")
        if j + 1 < total_roots and not (b_f < root_lo_fracs[j + 1]):
            raise ValueError("Band right endpoint does not precede right root bracket")

        w_den = b_rec["w_den"]
        w_nums = b_rec["w_nums"]
        if not (isinstance(w_den, int) and w_den > 0 and len(w_nums) >= 2):
            raise ValueError("Invalid band Chebyshev weights")
        w_fracs = [Fraction(wn, w_den) for wn in w_nums]
        w_ivs = [iv_from_frac(wf) for wf in w_fracs]
        K = len(w_fracs) - 1

        a_iv = iv_from_frac(a_f)
        b_iv = iv_from_frac(b_f)
        m_f = (a_f + b_f) / 2
        r_f = (b_f - a_f) / 2
        m_iv = iv_from_frac(m_f)
        r_iv = iv_from_frac(r_f)
        r_half_iv = iv_from_frac(r_f / 2)
        inv_r_iv = iv_from_frac(1 / r_f)

        pole_indices = b_rec["pole_root_indices"]
        expected_poles = [j] if j == total_roots - 1 else [j, j + 1]
        if pole_indices != expected_poles:
            raise ValueError("Unexpected pole_root_indices for band")

        poles = []
        s_j_frac = w_fracs[0]
        M_j_frac = abs(w_fracs[0]) + 2 * sum(abs(wf) for wf in w_fracs[1:])
        bal_const_iv = (0, 0)
        for r_idx in pole_indices:
            p_idx = root_poly_idx[r_idx]
            r_iv_pole = root_entries[r_idx][1]
            xr_iv, _ = compute_xi_iv(r_iv_pole, m_iv, r_iv)
            poles.append((r_idx, p_idx, xr_iv))
            s_j_frac -= c_fracs[p_idx] / 2
            M_j_frac += c_fracs[p_idx] / 2
            half_c_iv = iv_from_frac(c_fracs[p_idx] / 2)
            bal_const_iv = iv_sub(bal_const_iv, iv_mul(half_c_iv, iv_log(iv_abs(xr_iv))))

        if s_j_frac <= 0:
            raise ValueError("Band mass s_j must be strictly positive")
        s_total_frac += s_j_frac

        w_over_k_ivs = [iv_from_frac(w_fracs[k] / k) for k in range(1, K + 1)]
        w_mid = [(iv[0] + iv[1]) >> 1 for iv in w_ivs]
        w_rad = [((iv[1] - iv[0] + 1) >> 1) + 1 for iv in w_ivs]
        wk_mid = [(iv[0] + iv[1]) >> 1 for iv in w_over_k_ivs]
        wk_rad = [((iv[1] - iv[0] + 1) >> 1) + 1 for iv in w_over_k_ivs]

        tail_abs_sums = [0] * (K + 1)
        tail_max_abs = [0] * (K + 1)
        for k in range(K - 1, -1, -1):
            v_hi = iv_abs(w_over_k_ivs[k])[1]
            tail_abs_sums[k] = tail_abs_sums[k + 1] + v_hi
            tail_max_abs[k] = v_hi if v_hi > tail_max_abs[k + 1] else tail_max_abs[k + 1]

        # Rigorous theta-coordinate 5th-order Taylor remainder bound:
        # |U_cheb^{(5)}(th)| / 120 <= (2 / 120) sum |w_k| * k^4 = (1 / 60) sum |w_k| * k^4
        u5_th_sum = sum(abs(w_fracs[k]) * (k ** 4) for k in range(1, K + 1))
        u5_th_over_24_iv = iv_from_frac(u5_th_sum / 60)

        bands.append({
            "j": j,
            "a_f": a_f,
            "b_f": b_f,
            "a_iv": a_iv,
            "b_iv": b_iv,
            "m_f": m_f,
            "r_f": r_f,
            "m_iv": m_iv,
            "r_iv": r_iv,
            "r_half_iv": r_half_iv,
            "inv_r_iv": inv_r_iv,
            "w_fracs": w_fracs,
            "w_ivs": w_ivs,
            "w_mid": w_mid,
            "w_rad": w_rad,
            "wk_mid": wk_mid,
            "wk_rad": wk_rad,
            "w_over_k_ivs": w_over_k_ivs,
            "tail_abs_sums": tail_abs_sums,
            "tail_max_abs": tail_max_abs,
            "u5_th_over_24_iv": u5_th_over_24_iv,
            "w0_log_rhalf_iv": iv_mul(w_ivs[0], iv_log(r_half_iv)),
            "bal_const_iv": bal_const_iv,
            "poles": poles,
            "pole_set": set(pole_indices),
            "s_frac": s_j_frac,
            "s_iv": iv_from_frac(s_j_frac),
            "M_frac": M_j_frac,
            "M_iv": iv_from_frac(M_j_frac),
        })

    if s_total_frac <= 0:
        raise ValueError("Total mass s must be strictly positive")
    s_total_iv = iv_from_frac(s_total_frac)

    sum_c_deg_frac = sum(c_fracs[i] * (len(polys_coeffs[i]) - 1) for i in range(len(polys_coeffs)))
    beta_frac = 2 * s_total_frac + sum_c_deg_frac
    if not (beta_frac < x_R_frac):
        raise ValueError("Right-tail condition beta < x_right violated")

    # Layer B.1: Exact Fubini moments
    int_xg_iv = (0, 0)
    for b in bands:
        term_c = iv_from_frac(b["m_f"] * b["w_fracs"][0] + b["r_f"] * b["w_fracs"][1])
        int_xg_iv = iv_add(int_xg_iv, term_c)
        for (_, p_idx, xr_iv) in b["poles"]:
            mean_b = iv_add(b["m_iv"], iv_mul(b["r_iv"], xr_iv))
            int_xg_iv = iv_sub(int_xg_iv, iv_mul(iv_from_frac(c_fracs[p_idx] / 2), mean_b))

    sum_c_Ug_roots_iv = (0, 0)
    for g_idx, r_iv, c_iv in root_entries:
        Ug_r = (0, 0)
        for b in bands:
            Ug_r = iv_add(Ug_r, eval_U_band_outside_point(r_iv, b, c_ivs))
        sum_c_Ug_roots_iv = iv_add(sum_c_Ug_roots_iv, iv_mul(c_iv, Ug_r))

    band_tol = iv_from_rat(65, 10 ** 11)[1]
    gap_floor = iv_add(target_iv, iv_from_rat(12, 10 ** 10))[0]

    # Layer B.2: Left tail (0, x_L]
    X_left_iv = (0, x_L_iv[1])
    U_left_iv = (0, 0)
    for b in bands:
        U_left_iv = iv_add(U_left_iv, eval_U_band_outside_point(X_left_iv, b, c_ivs))
    poly_left_ub = (0, 0)
    for i, coeffs in enumerate(polys_coeffs):
        if coeffs == [1, 0]:
            poly_left_ub = iv_add(poly_left_ub, iv_mul(c_ivs[i], iv_log(x_L_iv)))
        else:
            deg = len(coeffs) - 1
            b_val = Fraction(0)
            for k, ck in enumerate(coeffs):
                b_val += abs(ck) * (x_L_frac ** (deg - k))
            poly_left_ub = iv_add(poly_left_ub, iv_mul(c_ivs[i], iv_log(iv_from_frac(b_val))))
    F0_left_lo = iv_sub(iv_neg(poly_left_ub), iv_mul_int(U_left_iv, 2))[0]

    # Layer B.3: Right tail [x_R, inf)
    C_R_ub = (0, 0)
    for i, coeffs in enumerate(polys_coeffs):
        b_val = Fraction(0)
        for k, ck in enumerate(coeffs):
            b_val += abs(ck) * (x_R_frac ** (-k))
        C_R_ub = iv_add(C_R_ub, iv_mul(c_ivs[i], iv_log(iv_from_frac(b_val))))
    for b in bands:
        xi_R, _ = compute_xi_iv(x_R_iv, b["m_iv"], b["r_iv"])
        p_xi = xi_R
        cheb_ub = (0, 0)
        for k_idx in range(len(b["w_over_k_ivs"])):
            cheb_ub = iv_add(cheb_ub, iv_mul(iv_abs(b["w_over_k_ivs"][k_idx]), p_xi))
            if k_idx + 1 < len(b["w_over_k_ivs"]):
                p_xi = iv_mul(p_xi, xi_R)
        bal_ub = (0, 0)
        for (_, p_idx, xr_iv) in b["poles"]:
            om_lo = iv_sub((ONE, ONE), iv_mul(iv_abs(xr_iv), xi_R))
            if om_lo[0] <= 0:
                raise ValueError("Right-tail balayage denominator <= 0")
            bal_ub = iv_sub(bal_ub, iv_mul(c_ivs[p_idx], iv_log((om_lo[0], om_lo[0]))))
        C_R_ub = iv_add(C_R_ub, iv_mul_int(iv_add(iv_mul_int(cheb_ub, 2), bal_ub), 2))
    beta_iv = iv_from_frac(beta_frac)
    F0_right_lo = iv_sub(iv_sub(x_R_iv, iv_mul(beta_iv, iv_log(x_R_iv))), C_R_ub)[0]

    # Layer B.4: Interior [x_L, x_R] via 2-tier far-block + parallel fork pool
    global_min_F0 = F0_left_lo if F0_left_lo < F0_right_lo else F0_right_lo
    band_min_F0 = [0] * len(bands)
    band_max_F0 = [0] * len(bands)
    total_panels = 0
    far_recomps = 0

    _SHARED["bands"] = bands
    _SHARED["root_entries"] = root_entries
    _SHARED["c_ivs"] = c_ivs
    _SHARED["band_tol"] = band_tol
    _SHARED["gap_floor"] = gap_floor

    # Order band tasks by descending K_j (LPT scheduling) to avoid parallel tail stragglers
    band_order = sorted(range(len(bands)), key=lambda idx: -len(bands[idx]["w_fracs"]))
    all_tasks = [(0, j) for j in band_order]
    all_tasks.append((1, (x_L_iv[0], bands[0]["a_iv"][1], None, 0, None)))
    for j in range(len(bands) - 1):
        all_tasks.append((1, (bands[j]["b_iv"][0], bands[j + 1]["a_iv"][1], j, j + 1, j + 1)))
    all_tasks.append((1, (bands[-1]["b_iv"][0], x_R_iv[1], len(bands) - 1, None, None)))

    use_fork = parallel and ("fork" in mp.get_all_start_methods())
    if use_fork:
        n_workers = os.cpu_count() or 1
        ctx = mp.get_context("fork")
        with ctx.Pool(processes=n_workers) as pool:
            all_results = pool.map(_verify_task_dispatch, all_tasks, chunksize=1)
    else:
        all_results = [_verify_task_dispatch(t) for t in all_tasks]

    for kind, res in all_results:
        if kind == 0:
            j, b_min, b_max, panels, frecomps = res
            total_panels += panels
            far_recomps += frecomps
            if b_min < global_min_F0:
                global_min_F0 = b_min
            band_min_F0[j] = b_min
            band_max_F0[j] = b_max
        else:
            g_min, panels, frecomps = res
            total_panels += panels
            far_recomps += frecomps
            if g_min < global_min_F0:
                global_min_F0 = g_min

    # Layer B.5: Final midpoint-centered Fubini lower bound
    # On each band j: band_min_F0[j] <= F_0(x) <= band_max_F0[j]
    # Let mu_j = (min + max)/2, rad_j = (max - min)/2 >= 0.
    # Then int_{band j} F_0 g_j dx <= mu_j * s_j + rad_j * M_j.
    f0_int_ub = (0, 0)
    err_M_ub = (0, 0)
    for j, b in enumerate(bands):
        b_lo = band_min_F0[j]
        b_hi = band_max_F0[j]
        if b_hi < b_lo:
            raise ValueError("Inverted band F0 bounds")
        mu_j_iv = ((b_lo + b_hi) >> 1, (b_lo + b_hi + 1) >> 1)
        rad_j_hi = (b_hi - b_lo + 1) >> 1
        rad_term = iv_mul((rad_j_hi, rad_j_hi), b["M_iv"])
        err_M_ub = iv_add(err_M_ub, rad_term)
        f0_int_ub = iv_add(f0_int_ub, iv_add(iv_mul(mu_j_iv, b["s_iv"]), rad_term))

    # I(g)/s >= (int_xg - sum_c_Ug_roots - f0_int_ub) / (2 * s)
    num_fub = iv_sub(iv_sub(int_xg_iv, sum_c_Ug_roots_iv), f0_int_ub)
    two_s_iv = iv_mul_int(s_total_iv, 2)
    ig_over_s_lb = iv_div(num_fub, two_s_iv)
    certified_lb_iv = iv_add((global_min_F0, global_min_F0), ig_over_s_lb)
    margin_iv = iv_sub(certified_lb_iv, target_iv)

    if margin_iv[0] <= 0:
        raise ValueError(
            "Certified lower bound " + fmt_iv(certified_lb_iv, 14)
            + " does not strictly exceed target " + fmt_iv(target_iv, 14)
        )

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    if verbose:
        print("PASS: C_86a >= " + str(target_num) + "/" + str(target_den))
        print("  Bands / roots / polys       : " + str(len(bands)) + " / " + str(total_roots) + " / " + str(len(polys_coeffs)))
        print("  Total panels (far blocks)   : " + str(total_panels) + " (" + str(far_recomps) + ")")
        print("  Left tail (0, 1/100] F0_lo  : " + fmt_dec(F0_left_lo, 9))
        print("  Right tail [8, inf) F0_lo   : " + fmt_dec(F0_right_lo, 9))
        print("  Global min F0 (mu0)         : " + fmt_dec(global_min_F0, 14))
        print("  Max band ripple (delta_max) : " + fmt_dec(max(band_max_F0) - global_min_F0, 14))
        print("  Fubini err_M / (2*s)        : " + fmt_dec(iv_div(err_M_ub, two_s_iv)[1], 14))
        print("  Certified global LB         : " + fmt_iv(certified_lb_iv, 14))
        print("  Strict margin over target   : " + fmt_dec(margin_iv[0], 14))
        print("  Elapsed                     : " + str(elapsed_ms) + " ms")
    return {
        "panels": total_panels,
        "far_recomps": far_recomps,
        "certified_lb_lo": certified_lb_iv[0],
        "margin_lo": margin_iv[0],
        "elapsed_ms": elapsed_ms,
    }


def run_negative_controls(cert):
    controls = []

    c1 = copy.deepcopy(cert)
    c1["target_num"] = cert["target_num"] + 100
    controls.append(("NC1_overclaimed_target", c1))

    c2 = copy.deepcopy(cert)
    c2["polynomials"] = [p for p in c2["polynomials"] if p["coeffs"] != [1, 0]]
    controls.append(("NC2_missing_x_poly", c2))

    c3 = copy.deepcopy(cert)
    c3["polynomials"][1]["coeffs"] = [2 * x for x in c3["polynomials"][1]["coeffs"]]
    controls.append(("NC3_non_primitive_poly", c3))

    c4 = copy.deepcopy(cert)
    br = c4["polynomials"][3]["root_brackets"][0]
    br[0] = br[2] + 1000
    br[2] = br[0] + 1000
    controls.append(("NC4_invalid_root_bracket", c4))

    c5 = copy.deepcopy(cert)
    c5["polynomials"][0]["weight_num"] += c5["polynomials"][0]["weight_den"] // 100000
    controls.append(("NC5_tampered_poly_weight", c5))

    c6 = copy.deepcopy(cert)
    c6["bands"][0]["w_nums"][0] -= c6["bands"][0]["w_den"] // 100000
    controls.append(("NC6_tampered_band_weight", c6))

    c7 = copy.deepcopy(cert)
    c7["polynomials"].append(copy.deepcopy(c7["polynomials"][0]))
    controls.append(("NC7_duplicate_poly", c7))

    passed = 0
    for name, bad_cert in controls:
        rejected = False
        reason = ""
        try:
            verify_certificate(bad_cert, verbose=False, parallel=False)
        except ValueError as exc:
            rejected = True
            reason = str(exc)
        if not rejected:
            raise ValueError("NEGATIVE CONTROL FAILED TO REJECT: " + name)
        passed += 1
        print("  [NC PASS] " + name + " -> rejected (" + reason[:70] + ")")
    print("Negative controls: " + str(passed) + "/" + str(len(controls)) + " strictly rejected.")


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "cert_c86a_lb_v2.json")
    with open(cert_path, "r") as f:
        cert = json.load(f)
    verify_certificate(cert, verbose=True)
    run_negative_controls(cert)


if __name__ == "__main__":
    main()
