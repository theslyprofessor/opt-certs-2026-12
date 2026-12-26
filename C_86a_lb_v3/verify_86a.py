#!/usr/bin/env python3
"""
Exact zero-float pure-Python verifier for the Schur-Siegel-Smyth trace constant
lower bound C_86a >= target_num / target_den.

Properties:
- Pure Python 3 standard library only (zero third-party dependencies, NO math import).
- Zero float literals, zero float() calls, zero assert statements anywhere in the AST.
- Passes ast-zero-float-check.py with 0 violations.
- Exact integer / Fraction arithmetic for Layer A structural and algebraic checks.
- Rigorous 84-bit fixed-point directed-rounding interval arithmetic (pure int)
  and Degree-6 Taylor models (in theta-coordinates on bands and desingularized
  s-coordinates on gaps) for Layer B global verification across (0, inf), plus
  rigorous band density lower-bound certification (N_j(theta) >= -eta) and exact
  midpoint-centered Fubini energy lower bound.
- Built-in planted-error negative control suite (12 controls, each checked for its exact rejection path).
"""

import copy
import json
import multiprocessing as mp
import os
import sys
import time
from fractions import Fraction

# ---------------------------------------------------------------------------
# Pure-Python exact integer and strict-JSON helpers (zero math/float imports)
# ---------------------------------------------------------------------------

def _reject_json_float(token):
    raise ValueError("Float literal forbidden in certificate JSON: " + str(token))


def _load_cert_json(fp):
    return json.load(fp, parse_float=_reject_json_float, parse_constant=_reject_json_float)


def _loads_cert_json(text):
    return json.loads(text, parse_float=_reject_json_float, parse_constant=_reject_json_float)


def _require_int(val, label):
    if type(val) is not int:
        raise ValueError("Non-integer field " + label)
    return val


def isqrt_int(n):
    if n < 0:
        raise ValueError("Integer square root of negative number")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def gcd_int(a, b):
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


# ---------------------------------------------------------------------------
# Fixed-point directed-rounding interval arithmetic (scale = 2^P, P = 84)
# Uses Python arbitrary-precision integers; 2^-84 ~= 5.17e-26 resolution.
# ---------------------------------------------------------------------------
P = 84
ONE = 1 << P
MASK = ONE - 1
Z0 = (0, 0)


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
    if a0 >= 0:
        if b0 >= 0:
            return ((a0 * b0) >> P, (a1 * b1 + MASK) >> P)
        if b1 <= 0:
            return ((a1 * b0) >> P, (a0 * b1 + MASK) >> P)
        return ((a1 * b0) >> P, (a1 * b1 + MASK) >> P)
    if a1 <= 0:
        if b0 >= 0:
            return ((a0 * b1) >> P, (a1 * b0 + MASK) >> P)
        if b1 <= 0:
            return ((a1 * b1) >> P, (a0 * b0 + MASK) >> P)
        return ((a0 * b1) >> P, (a0 * b0 + MASK) >> P)
    if b0 >= 0:
        return ((a0 * b1) >> P, (a1 * b1 + MASK) >> P)
    if b1 <= 0:
        return ((a1 * b0) >> P, (a0 * b0 + MASK) >> P)
    p1 = a0 * b1
    p2 = a1 * b0
    lo = p1 if p1 < p2 else p2
    p3 = a0 * b0
    p4 = a1 * b1
    hi = p3 if p3 > p4 else p4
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
    if b0 < 0:
        a0, a1 = -a1, -a0
        b0, b1 = -b1, -b0
    if a0 >= 0:
        return ((a0 << P) // b1, -((-(a1 << P)) // b0))
    if a1 <= 0:
        return ((a0 << P) // b0, -((-(a1 << P)) // b1))
    return ((a0 << P) // b0, -((-(a1 << P)) // b0))


def iv_inv(b):
    b0, b1 = b
    if b0 <= 0 and b1 >= 0:
        raise ValueError("Reciprocal of interval containing zero")
    s = ONE << P
    return (s // b1, -((-s) // b0))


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
    lo = isqrt_int(s0)
    s1 = a1 << P
    hi = isqrt_int(s1)
    if hi * hi < s1:
        hi += 1
    return (lo, hi)


INV_INT = [
    Z0,
    (ONE, ONE),
    iv_from_rat(1, 2),
    iv_from_rat(1, 3),
    iv_from_rat(1, 4),
    iv_from_rat(1, 5),
    iv_from_rat(1, 6),
]


def _log_reduced_point_slow(y):
    num = y - ONE
    den = y + ONE
    t = iv_div((num, num), (den, den))
    t2 = iv_sqr(t)
    term = t
    acc = t
    for k in range(3, 51, 2):
        term = iv_mul(term, t2)
        acc = iv_add(acc, iv_div(term, (k << P, k << P)))
    abs_term = iv_abs(term)
    one_minus_t2 = iv_sub((ONE, ONE), t2)
    if one_minus_t2[0] <= 0:
        raise ValueError("Log series divergence")
    rem = iv_div(iv_mul(abs_term, t2), iv_mul_int(one_minus_t2, 51))[1] + 2
    return ((acc[0] - rem) << 1, (acc[1] + rem) << 1)


def _compute_log2_iv():
    t = iv_from_rat(1, 3)
    t2 = iv_from_rat(1, 9)
    term = t
    acc = t
    for k in range(3, 67, 2):
        term = iv_mul(term, t2)
        acc = iv_add(acc, iv_div(term, (k << P, k << P)))
    one_minus_t2 = iv_sub((ONE, ONE), t2)
    rem = iv_div(iv_mul(iv_abs(term), t2), iv_mul_int(one_minus_t2, 67))[1] + 2
    return ((acc[0] - rem) << 1, (acc[1] + rem) << 1)


LOG2_IV = _compute_log2_iv()
LOG_TAB_STEP = ONE >> 4
LOG_TAB_HALF = ONE >> 5
LOG_TAB = (
    [Z0]
    + [_log_reduced_point_slow(ONE + m * LOG_TAB_STEP) for m in range(1, 16)]
    + [LOG2_IV]
)
INV_ODD_LOG = [iv_from_rat(1, k) for k in range(3, 17, 2)]


def _log_reduced_point(y):
    """Rigorous log(y * 2^-P) for integer y in [ONE, 2*ONE] via 16-entry table (|t| <= 1/65)."""
    idx = (y - ONE + LOG_TAB_HALF) >> (P - 4)
    if idx < 0:
        idx = 0
    elif idx > 16:
        idx = 16
    base = ONE + (idx << (P - 4))
    if y == base:
        return LOG_TAB[idx]
    num = y - base
    den = y + base
    t = iv_div((num, num), (den, den))
    t2 = iv_sqr(t)
    term = t
    acc = t
    for inv_k in INV_ODD_LOG:
        term = iv_mul(term, t2)
        acc = iv_add(acc, iv_mul(term, inv_k))
    abs_term = iv_abs(term)
    one_minus_t2 = iv_sub((ONE, ONE), t2)
    if one_minus_t2[0] <= 0:
        raise ValueError("Log series divergence")
    rem = iv_div(iv_mul(abs_term, t2), iv_mul_int(one_minus_t2, 17))[1] + 2
    dlog = ((acc[0] - rem) << 1, (acc[1] + rem) << 1)
    return iv_add(LOG_TAB[idx], dlog)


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
        rem = iv_div(
            iv_mul(term, inv_m2),
            ((2 * terms + 1) << P, (2 * terms + 1) << P),
        )[1] + 2
        return (acc[0] - rem, acc[1] + rem)
    return iv_sub(iv_mul_int(_atan_inv(5, 28), 16), iv_mul_int(_atan_inv(239, 12), 4))


PI_IV = _compute_pi_iv()
PI_HALF_IV = (PI_IV[0] >> 1, (PI_IV[1] + 1) >> 1)
COS_INV_FACT = [iv_from_rat(1, (2 * j - 1) * (2 * j)) for j in range(1, 17)]
SIN_INV_FACT = [iv_from_rat(1, (2 * j) * (2 * j + 1)) for j in range(1, 17)]


def _cos_sin_point_iv(th_int):
    """
    Rigorous (cos(th), sin(th)) intervals for scalar int th_int in [0, PI_IV[0]] subset [0, pi].
    Reduces th > pi/2 via cos(pi - a) = -cos(a), sin(pi - a) = sin(a), with pi - th >= 0 guaranteed.
    On [0, pi/2], alternating Taylor series with 17 terms has last included term
    |c_term| <= (pi/2)^32 / 32! < 7e-30 (strictly bounding the tail of magnitude < (pi/2)^34 / 34!).
    """
    if th_int < 0 or th_int > PI_IV[0]:
        raise ValueError("Angle outside [0, pi_lo] in _cos_sin_point_iv")
    neg_cos = False
    th_iv = (th_int, th_int)
    if th_int > PI_HALF_IV[1]:
        th_iv = iv_sub(PI_IV, th_iv)
        neg_cos = True
    th2 = iv_sqr(th_iv)
    c_acc = (ONE, ONE)
    s_acc = th_iv
    c_term = (ONE, ONE)
    s_term = th_iv
    for j in range(16):
        c_term = iv_mul(iv_mul(c_term, th2), COS_INV_FACT[j])
        s_term = iv_mul(iv_mul(s_term, th2), SIN_INV_FACT[j])
        if (j & 1) == 0:
            c_acc = iv_sub(c_acc, c_term)
            s_acc = iv_sub(s_acc, s_term)
        else:
            c_acc = iv_add(c_acc, c_term)
            s_acc = iv_add(s_acc, s_term)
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
    iv0 = _log_point_iv(a0)
    if a0 == a1:
        return iv0
    diff = a1 - a0
    if diff <= (a0 >> 42):
        # Rigorous: log(a1) - log(a0) = log(1 + diff/a0) <= diff/a0
        diff_ub = ((diff << P) + a0 - 1) // a0
        return (iv0[0], iv0[1] + diff_ub)
    hi = _log_point_iv(a1)[1]
    return (iv0[0], hi)


def fmt_dec(v, digits=14):
    scale = 10 ** digits
    neg = v < 0
    av = -v if neg else v
    scaled = (av * scale) >> P
    ip = scaled // scale
    fp = scaled % scale
    return ("-" if neg else "") + str(ip) + "." + str(fp).zfill(digits)


def fmt_iv(iv, digits=14):
    return "[" + fmt_dec(iv[0], digits) + ", " + fmt_dec(iv[1], digits) + "]"


# ---------------------------------------------------------------------------
# Degree-6 Taylor jet arithmetic (7-element list of intervals [c0..c6])
# ---------------------------------------------------------------------------
ONE_JET = [(ONE, ONE), Z0, Z0, Z0, Z0, Z0, Z0]
ZERO_JET = [Z0, Z0, Z0, Z0, Z0, Z0, Z0]


def t_add(a, b):
    return [
        iv_add(a[0], b[0]),
        iv_add(a[1], b[1]),
        iv_add(a[2], b[2]),
        iv_add(a[3], b[3]),
        iv_add(a[4], b[4]),
        iv_add(a[5], b[5]),
        iv_add(a[6], b[6]),
    ]


def t_sub(a, b):
    return [
        iv_sub(a[0], b[0]),
        iv_sub(a[1], b[1]),
        iv_sub(a[2], b[2]),
        iv_sub(a[3], b[3]),
        iv_sub(a[4], b[4]),
        iv_sub(a[5], b[5]),
        iv_sub(a[6], b[6]),
    ]


def t_neg(a):
    return [
        iv_neg(a[0]),
        iv_neg(a[1]),
        iv_neg(a[2]),
        iv_neg(a[3]),
        iv_neg(a[4]),
        iv_neg(a[5]),
        iv_neg(a[6]),
    ]


def t_scale_iv(a, s):
    return [
        iv_mul(a[0], s),
        iv_mul(a[1], s),
        iv_mul(a[2], s),
        iv_mul(a[3], s),
        iv_mul(a[4], s),
        iv_mul(a[5], s),
        iv_mul(a[6], s),
    ]


def t_scale_int(a, k):
    return [
        iv_mul_int(a[0], k),
        iv_mul_int(a[1], k),
        iv_mul_int(a[2], k),
        iv_mul_int(a[3], k),
        iv_mul_int(a[4], k),
        iv_mul_int(a[5], k),
        iv_mul_int(a[6], k),
    ]


def t_mul(a, b):
    a0, a1, a2, a3, a4, a5, a6 = a
    b0, b1, b2, b3, b4, b5, b6 = b
    c0 = iv_mul(a0, b0)
    c1 = iv_add(iv_mul(a0, b1), iv_mul(a1, b0))
    c2 = iv_add(iv_add(iv_mul(a0, b2), iv_mul(a1, b1)), iv_mul(a2, b0))
    c3 = iv_add(
        iv_add(iv_mul(a0, b3), iv_mul(a1, b2)),
        iv_add(iv_mul(a2, b1), iv_mul(a3, b0)),
    )
    c4 = iv_add(
        iv_add(iv_add(iv_mul(a0, b4), iv_mul(a1, b3)), iv_mul(a2, b2)),
        iv_add(iv_mul(a3, b1), iv_mul(a4, b0)),
    )
    c5 = iv_add(
        iv_add(iv_add(iv_mul(a0, b5), iv_mul(a1, b4)), iv_mul(a2, b3)),
        iv_add(iv_add(iv_mul(a3, b2), iv_mul(a4, b1)), iv_mul(a5, b0)),
    )
    c6 = iv_add(
        iv_add(
            iv_add(iv_mul(a0, b6), iv_mul(a1, b5)),
            iv_add(iv_mul(a2, b4), iv_mul(a3, b3)),
        ),
        iv_add(iv_add(iv_mul(a4, b2), iv_mul(a5, b1)), iv_mul(a6, b0)),
    )
    return [c0, c1, c2, c3, c4, c5, c6]


def t_sqr(a):
    a0, a1, a2, a3, a4, a5, a6 = a
    c0 = iv_sqr(a0)
    c1 = iv_mul_int(iv_mul(a0, a1), 2)
    c2 = iv_add(iv_mul_int(iv_mul(a0, a2), 2), iv_sqr(a1))
    c3 = iv_mul_int(iv_add(iv_mul(a0, a3), iv_mul(a1, a2)), 2)
    c4 = iv_add(
        iv_mul_int(iv_add(iv_mul(a0, a4), iv_mul(a1, a3)), 2),
        iv_sqr(a2),
    )
    c5 = iv_mul_int(
        iv_add(iv_add(iv_mul(a0, a5), iv_mul(a1, a4)), iv_mul(a2, a3)),
        2,
    )
    c6 = iv_add(
        iv_mul_int(
            iv_add(iv_add(iv_mul(a0, a6), iv_mul(a1, a5)), iv_mul(a2, a4)),
            2,
        ),
        iv_sqr(a3),
    )
    return [c0, c1, c2, c3, c4, c5, c6]


def t_inv(b):
    """Reciprocal 1 / b(t) to degree 6 using a single scalar iv_inv(b[0])."""
    b0, b1, b2, b3, b4, b5, b6 = b
    inv_b0 = iv_inv(b0)
    c0 = inv_b0
    c1 = iv_mul(iv_neg(iv_mul(c0, b1)), inv_b0)
    c2 = iv_mul(iv_neg(iv_add(iv_mul(c0, b2), iv_mul(c1, b1))), inv_b0)
    c3 = iv_mul(
        iv_neg(iv_add(iv_add(iv_mul(c0, b3), iv_mul(c1, b2)), iv_mul(c2, b1))),
        inv_b0,
    )
    c4 = iv_mul(
        iv_neg(
            iv_add(
                iv_add(iv_mul(c0, b4), iv_mul(c1, b3)),
                iv_add(iv_mul(c2, b2), iv_mul(c3, b1)),
            )
        ),
        inv_b0,
    )
    c5 = iv_mul(
        iv_neg(
            iv_add(
                iv_add(iv_add(iv_mul(c0, b5), iv_mul(c1, b4)), iv_mul(c2, b3)),
                iv_add(iv_mul(c3, b2), iv_mul(c4, b1)),
            )
        ),
        inv_b0,
    )
    c6 = iv_mul(
        iv_neg(
            iv_add(
                iv_add(iv_add(iv_mul(c0, b6), iv_mul(c1, b5)), iv_mul(c2, b4)),
                iv_add(iv_add(iv_mul(c3, b3), iv_mul(c4, b2)), iv_mul(c5, b1)),
            )
        ),
        inv_b0,
    )
    return [c0, c1, c2, c3, c4, c5, c6]


def t_sqrt(a):
    s0 = iv_sqrt(a[0])
    inv_2s0 = iv_inv(iv_mul_int(s0, 2))
    s1 = iv_mul(a[1], inv_2s0)
    s2 = iv_mul(iv_sub(a[2], iv_sqr(s1)), inv_2s0)
    s3 = iv_mul(iv_sub(a[3], iv_mul_int(iv_mul(s1, s2), 2)), inv_2s0)
    s4 = iv_mul(
        iv_sub(iv_sub(a[4], iv_mul_int(iv_mul(s1, s3), 2)), iv_sqr(s2)),
        inv_2s0,
    )
    s5 = iv_mul(
        iv_sub(a[5], iv_mul_int(iv_add(iv_mul(s1, s4), iv_mul(s2, s3)), 2)),
        inv_2s0,
    )
    s6 = iv_mul(
        iv_sub(
            iv_sub(a[6], iv_mul_int(iv_add(iv_mul(s1, s5), iv_mul(s2, s4)), 2)),
            iv_sqr(s3),
        ),
        inv_2s0,
    )
    return [s0, s1, s2, s3, s4, s5, s6]


def t_log(a, need_val=True):
    a0, a1, a2, a3, a4, a5, a6 = a
    inv_a0 = iv_inv(a0)
    u1 = iv_mul(a1, inv_a0)
    u2 = iv_mul(a2, inv_a0)
    u3 = iv_mul(a3, inv_a0)
    u4 = iv_mul(a4, inv_a0)
    u5 = iv_mul(a5, inv_a0)
    u6 = iv_mul(a6, inv_a0)
    d1 = u1
    d2 = iv_sub(iv_mul_int(u2, 2), iv_mul(d1, u1))
    d3 = iv_sub(iv_sub(iv_mul_int(u3, 3), iv_mul(d1, u2)), iv_mul(d2, u1))
    d4 = iv_sub(
        iv_sub(iv_sub(iv_mul_int(u4, 4), iv_mul(d1, u3)), iv_mul(d2, u2)),
        iv_mul(d3, u1),
    )
    d5 = iv_sub(
        iv_sub(
            iv_sub(iv_sub(iv_mul_int(u5, 5), iv_mul(d1, u4)), iv_mul(d2, u3)),
            iv_mul(d3, u2),
        ),
        iv_mul(d4, u1),
    )
    d6 = iv_sub(
        iv_sub(
            iv_sub(
                iv_sub(iv_sub(iv_mul_int(u6, 6), iv_mul(d1, u5)), iv_mul(d2, u4)),
                iv_mul(d3, u3),
            ),
            iv_mul(d4, u2),
        ),
        iv_mul(d5, u1),
    )
    l6 = iv_mul(d6, INV_INT[6])
    if not need_val:
        return [Z0, Z0, Z0, Z0, Z0, Z0, l6]
    return [
        iv_log(a0),
        d1,
        iv_mul(d2, INV_INT[2]),
        iv_mul(d3, INV_INT[3]),
        iv_mul(d4, INV_INT[4]),
        iv_mul(d5, INV_INT[5]),
        l6,
    ]


def _poly_shift_6(f, d):
    """
    Exact Taylor shift of degree-6 Taylor model f(d + z) via Horner synthetic division.
    Soundness precondition: f[6] MUST enclose f^(6)(x)/6! over the entire convex hull
    of the expansion center xb and xb + d (enforced by domain containment checks at call sites).
    Then g[k] = sum_{m=k}^6 C(m, k) f[m] d^(m-k) rigorously encloses f^(k)(xb + d)/k!.
    """
    g = [f[0], f[1], f[2], f[3], f[4], f[5], f[6]]
    for i in range(6):
        for k in range(5, i - 1, -1):
            g[k] = iv_add(g[k], iv_mul(g[k + 1], d))
    return g


def t_compose_zero(p, z):
    """Compose p(z1*t + ... + z6*t^6) truncated to degree 6 via trimmed Horner."""
    r = [p[6]]
    for k in (5, 4, 3, 2, 1, 0):
        d = 6 - k
        nr = [p[k]]
        for m in range(1, d + 1):
            acc = iv_mul(r[0], z[m])
            for i in range(1, m):
                acc = iv_add(acc, iv_mul(r[i], z[m - i]))
            nr.append(acc)
        r = nr
    return r


def t_compose_zero_6(p, z):
    """Return ONLY the degree-6 coefficient of p(z1*t + ... + z6*t^6)."""
    r = [p[6]]
    for k in (5, 4, 3, 2, 1):
        d = 6 - k
        nr = [p[k]]
        for m in range(1, d + 1):
            acc = iv_mul(r[0], z[m])
            for i in range(1, m):
                acc = iv_add(acc, iv_mul(r[i], z[m - i]))
            nr.append(acc)
        r = nr
    acc = iv_mul(r[0], z[6])
    for i in range(1, 6):
        acc = iv_add(acc, iv_mul(r[i], z[6 - i]))
    return acc


def t_compose_pair(f_jet, xb, x_pt, x_iv):
    """Compose x-Taylor model f_jet (centered at xb) with (x_pt, x_iv) returning [pt0..pt5, iv6]."""
    g_pt = _poly_shift_6(f_jet, iv_sub(x_pt[0], xb))
    c_pt = t_compose_zero(g_pt, x_pt)
    g_iv = _poly_shift_6(f_jet, iv_sub(x_iv[0], xb))
    c6_iv = t_compose_zero_6(g_iv, x_iv)
    return [c_pt[0], c_pt[1], c_pt[2], c_pt[3], c_pt[4], c_pt[5], c6_iv]


SHIFT6 = 6 * P
MASK6 = (1 << SHIFT6) - 1


def bound_t6_on_panel(jet, h_int):
    """Bound sum_{m=0}^6 c_m t^m for all t in [-h_int, h_int]."""
    c0, c1, c2, c3, c4, c5, c6 = jet
    t1 = (-h_int, h_int)
    h2 = (h_int * h_int + MASK) >> P
    t2 = (0, h2)
    h3 = (h2 * h_int + MASK) >> P
    t3 = (-h3, h3)
    h4 = (h2 * h2 + MASK) >> P
    t4 = (0, h4)
    h5 = (h4 * h_int + MASK) >> P
    t5 = (-h5, h5)
    # Exact unrounded h^6 scaling for the 6th remainder term (avoids 2^-84 floor when h is tiny)
    h2_e = h_int * h_int
    h6_e = h2_e * h2_e * h2_e
    c6_lo, c6_hi = c6
    p6_lo = 0 if c6_lo >= 0 else ((c6_lo * h6_e) >> SHIFT6)
    p6_hi = 0 if c6_hi <= 0 else ((c6_hi * h6_e + MASK6) >> SHIFT6)
    s01 = iv_add(c0, iv_mul(c1, t1))
    s23 = iv_add(iv_mul(c2, t2), iv_mul(c3, t3))
    s45 = iv_add(iv_mul(c4, t4), iv_mul(c5, t5))
    return iv_add(iv_add(s01, s23), iv_add(s45, (p6_lo, p6_hi)))


# ---------------------------------------------------------------------------
# Exact rational polynomial evaluation and root bracket refinement
# ---------------------------------------------------------------------------

def eval_poly_exact_rat(coeffs, num, den):
    """Evaluate den^d * P(num / den) exactly where coeffs is descending-degree [a_d, ..., a_0]."""
    res = coeffs[0]
    den_pow = 1
    for c_k in coeffs[1:]:
        den_pow *= den
        res = res * num + c_k * den_pow
    return res


def refine_root_iv(coeffs, lo_n, lo_d, hi_n, hi_d):
    """
    Certify a root of P in [lo_n/lo_d, hi_n/hi_d] and bisect strictly INSIDE [lo, hi]
    (never widening outside [lo, hi] before checking signs), returning an outward-rounded
    2^-P enclosure guaranteed to contain a root inside [lo, hi].
    """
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
    sign_lo = 1 if v_lo > 0 else -1

    # Round INWARD onto the 2^-PB grid so [a/2^PB, b/2^PB] subset [lo, hi] strictly
    PB = P + 4
    grid = 1 << PB
    a = -((-(lo_n << PB)) // lo_d)
    b = (hi_n << PB) // hi_d
    if a <= b:
        va = eval_poly_exact_rat(coeffs, a, grid)
        vb = eval_poly_exact_rat(coeffs, b, grid)
        if va == 0:
            return (a >> 4, (a + 15) >> 4)
        if vb == 0:
            return (b >> 4, (b + 15) >> 4)
        if ((va > 0) == (sign_lo > 0)) and ((vb > 0) != (sign_lo > 0)):
            while b - a > 1:
                mid = (a + b) >> 1
                vm = eval_poly_exact_rat(coeffs, mid, grid)
                if vm == 0:
                    a = mid
                    b = mid
                    break
                if (vm > 0) == (sign_lo > 0):
                    a = mid
                else:
                    b = mid
            return (a >> 4, (b + 15) >> 4)

    # Exact rational fallback strictly inside [lo_f, hi_f] if root lies near a grid edge
    lo_f = Fraction(lo_n, lo_d)
    hi_f = Fraction(hi_n, hi_d)
    eps_f = Fraction(1, grid)
    while hi_f - lo_f > eps_f:
        mid_f = (lo_f + hi_f) * Fraction(1, 2)
        vm = eval_poly_exact_rat(coeffs, mid_f.numerator, mid_f.denominator)
        if vm == 0:
            return iv_from_frac(mid_f)
        if (vm > 0) == (sign_lo > 0):
            lo_f = mid_f
        else:
            hi_f = mid_f
    return (iv_from_frac(lo_f)[0], iv_from_frac(hi_f)[1])


# ---------------------------------------------------------------------------
# Band potential and density evaluation (point + Degree-6 Taylor models)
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
    xi_abs = iv_inv(ap)
    xi = xi_abs if sgn > 0 else iv_neg(xi_abs)
    return xi, ap


def eval_U_band_outside_point(x_iv, band, c_ivs):
    xi, ap = compute_xi_iv(x_iv, band["m_iv"], band["r_iv"])
    res = iv_mul(band["s_iv"], iv_log(iv_mul(band["r_half_iv"], ap)))
    w_over_k = band["w_over_k_ivs"]
    tail_sums = band["tail_abs_sums"]
    K = len(w_over_k)
    acc = Z0
    p_xi = xi
    thresh = 1 << (P - 72)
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
        if om[0] <= 0:
            raise ValueError("1 - xr*xi <= 0 in eval_U_band_outside_point")
        res = iv_sub(res, iv_mul(c_ivs[p_idx], iv_log(om)))
    return res


def _eval_U_outside_jet_from_u(au_jet, sq_jet, sgn, band, c_ivs, thresh_shift, need_val=True):
    """Core D=6 outside-band U evaluator given au_jet (>= 1) and sq_jet = sqrt(au^2 - 1)."""
    ap_jet = t_add(au_jet, sq_jet)
    xi_abs_jet = t_inv(ap_jet)
    xi_jet = xi_abs_jet if sgn > 0 else t_neg(xi_abs_jet)

    if need_val:
        res = t_scale_iv(t_log(t_scale_iv(ap_jet, band["r_half_iv"]), need_val=True), band["s_iv"])
    else:
        res6 = iv_mul(t_log(ap_jet, need_val=False)[6], band["s_iv"])

    z0 = xi_jet[0]
    z0_hi = iv_abs(z0)[1]
    max_tail_w = band["tail_max_abs"]
    K = len(band["wk_mid"])

    k_cut = K
    tail_err = [0, 0, 0, 0, 0, 0, 0]
    if z0_hi < (ONE - (ONE >> 4)):
        one_m_z = ONE - z0_hi
        thresh = 1 << (P - thresh_shift)
        p_pow = z0_hi
        for k_try in range(1, K):
            p_pow = (p_pow * z0_hi + MASK) >> P
            if k_try >= 8:
                mw = max_tail_w[k_try]
                if ((p_pow * mw) >> P) < (thresh >> 14):
                    N_t = k_try + 1
                    k_cut = k_try
                    inv_omz = iv_inv((one_m_z, one_m_z))[1]
                    r_nm6 = ONE
                    base = z0_hi
                    exp = N_t - 6
                    while exp > 0:
                        if exp & 1:
                            r_nm6 = (r_nm6 * base + MASK) >> P
                        base = (base * base + MASK) >> P
                        exp >>= 1
                    r_pows = [0] * 7
                    r_pows[6] = r_nm6
                    for j_i in (5, 4, 3, 2, 1, 0):
                        r_pows[j_i] = (r_pows[j_i + 1] * z0_hi + MASK) >> P
                    omz_pows = [ONE] * 8
                    for s_i in range(1, 8):
                        omz_pows[s_i] = (omz_pows[s_i - 1] * inv_omz + MASK) >> P
                    binoms = [1] * 7
                    for j_i in range(1, 7):
                        binoms[j_i] = (binoms[j_i - 1] * (N_t - j_i + 1)) // j_i
                    for m_i in range(7):
                        s_acc = 0
                        for j_i in range(m_i + 1):
                            term = binoms[j_i] * r_pows[j_i]
                            term = (term * omz_pows[m_i - j_i + 1] + MASK) >> P
                            s_acc += term
                        tail_err[m_i] = ((mw * s_acc + MASK) >> P) + 2
                    break

    zm = (z0[0] + z0[1]) >> 1
    zr = ((z0[1] - z0[0] + 1) >> 1) + 1
    azm = (-zm if zm < 0 else zm) + zr
    wk_mid = band["wk_mid"]
    wk_rad = band["wk_rad"]

    m0 = 0
    r0 = 0
    m1 = 0
    r1 = 0
    m2 = 0
    r2 = 0
    m3 = 0
    r3 = 0
    m4 = 0
    r4 = 0
    m5 = 0
    r5 = 0
    m6 = 0
    r6 = 0
    for k_idx in range(k_cut - 1, -1, -1):
        am6 = -m6 if m6 < 0 else m6
        m6 = ((m6 * zm) >> P) + m5
        r6 = ((am6 * zr + r6 * azm + MASK) >> P) + 1 + r5

        am5 = -m5 if m5 < 0 else m5
        m5 = ((m5 * zm) >> P) + m4
        r5 = ((am5 * zr + r5 * azm + MASK) >> P) + 1 + r4

        am4 = -m4 if m4 < 0 else m4
        m4 = ((m4 * zm) >> P) + m3
        r4 = ((am4 * zr + r4 * azm + MASK) >> P) + 1 + r3

        am3 = -m3 if m3 < 0 else m3
        m3 = ((m3 * zm) >> P) + m2
        r3 = ((am3 * zr + r3 * azm + MASK) >> P) + 1 + r2

        am2 = -m2 if m2 < 0 else m2
        m2 = ((m2 * zm) >> P) + m1
        r2 = ((am2 * zr + r2 * azm + MASK) >> P) + 1 + r1

        am1 = -m1 if m1 < 0 else m1
        m1 = ((m1 * zm) >> P) + m0
        r1 = ((am1 * zr + r1 * azm + MASK) >> P) + 1 + r0

        am0 = -m0 if m0 < 0 else m0
        m0 = ((m0 * zm) >> P) + wk_mid[k_idx]
        r0 = ((am0 * zr + r0 * azm + MASK) >> P) + 1 + wk_rad[k_idx]

    am6 = -m6 if m6 < 0 else m6
    m6 = ((m6 * zm) >> P) + m5
    r6 = ((am6 * zr + r6 * azm + MASK) >> P) + 1 + r5
    am5 = -m5 if m5 < 0 else m5
    m5 = ((m5 * zm) >> P) + m4
    r5 = ((am5 * zr + r5 * azm + MASK) >> P) + 1 + r4
    am4 = -m4 if m4 < 0 else m4
    m4 = ((m4 * zm) >> P) + m3
    r4 = ((am4 * zr + r4 * azm + MASK) >> P) + 1 + r3
    am3 = -m3 if m3 < 0 else m3
    m3 = ((m3 * zm) >> P) + m2
    r3 = ((am3 * zr + r3 * azm + MASK) >> P) + 1 + r2
    am2 = -m2 if m2 < 0 else m2
    m2 = ((m2 * zm) >> P) + m1
    r2 = ((am2 * zr + r2 * azm + MASK) >> P) + 1 + r1
    am1 = -m1 if m1 < 0 else m1
    m1 = ((m1 * zm) >> P) + m0
    r1 = ((am1 * zr + r1 * azm + MASK) >> P) + 1 + r0
    am0 = -m0 if m0 < 0 else m0
    m0 = (m0 * zm) >> P
    r0 = ((am0 * zr + r0 * azm + MASK) >> P) + 1

    p_jet = [
        (m0 - r0 - tail_err[0], m0 + r0 + tail_err[0]),
        (m1 - r1 - tail_err[1], m1 + r1 + tail_err[1]),
        (m2 - r2 - tail_err[2], m2 + r2 + tail_err[2]),
        (m3 - r3 - tail_err[3], m3 + r3 + tail_err[3]),
        (m4 - r4 - tail_err[4], m4 + r4 + tail_err[4]),
        (m5 - r5 - tail_err[5], m5 + r5 + tail_err[5]),
        (m6 - r6 - tail_err[6], m6 + r6 + tail_err[6]),
    ]
    if need_val:
        cheb_jet = t_compose_zero(p_jet, xi_jet)
        res = t_sub(res, t_scale_int(cheb_jet, 2))
        for (_, p_idx, xr_iv) in band["poles"]:
            om_jet = t_sub(ONE_JET, t_scale_iv(xi_jet, xr_iv))
            if om_jet[0][0] <= 0:
                raise ValueError("1 - xr*xi <= 0 in balayage jet")
            res = t_sub(res, t_scale_iv(t_log(om_jet, need_val=True), c_ivs[p_idx]))
        return res
    cheb6 = t_compose_zero_6(p_jet, xi_jet)
    res6 = iv_sub(res6, iv_mul_int(cheb6, 2))
    for (_, p_idx, xr_iv) in band["poles"]:
        om_jet = t_sub(ONE_JET, t_scale_iv(xi_jet, xr_iv))
        if om_jet[0][0] <= 0:
            raise ValueError("1 - xr*xi <= 0 in balayage jet")
        res6 = iv_sub(res6, iv_mul(t_log(om_jet, need_val=False)[6], c_ivs[p_idx]))
    return [Z0, Z0, Z0, Z0, Z0, Z0, res6]


def _eval_U_outside_jet_linear(x0_iv, band, c_ivs, thresh_shift, need_val=True):
    """Specialized fast path for x(t) = x0 + t (linear x-block)."""
    u0 = iv_mul(iv_sub(x0_iv, band["m_iv"]), band["inv_r_iv"])
    inv_r = band["inv_r_iv"]
    if u0[0] > ONE:
        sgn = 1
        au0 = u0
        au1 = inv_r
    elif u0[1] < -ONE:
        sgn = -1
        au0 = iv_neg(u0)
        au1 = iv_neg(inv_r)
    else:
        raise ValueError("Linear jet touches band in _eval_U_outside_jet_linear")
    au_jet = [au0, au1, Z0, Z0, Z0, Z0, Z0]
    sq_arg = [
        iv_sub(iv_sqr(au0), (ONE, ONE)),
        iv_mul_int(iv_mul(au0, au1), 2),
        iv_sqr(inv_r),
        Z0,
        Z0,
        Z0,
        Z0,
    ]
    sq_jet = t_sqrt(sq_arg)
    return _eval_U_outside_jet_from_u(au_jet, sq_jet, sgn, band, c_ivs, thresh_shift, need_val=need_val)


def _eval_U_outside_jet(x_jet, band, c_ivs, thresh_shift, need_val=True):
    u_jet = t_scale_iv(
        [
            iv_sub(x_jet[0], band["m_iv"]),
            x_jet[1],
            x_jet[2],
            x_jet[3],
            x_jet[4],
            x_jet[5],
            x_jet[6],
        ],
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
    return _eval_U_outside_jet_from_u(au_jet, sq_jet, sgn, band, c_ivs, thresh_shift, need_val=need_val)


def eval_U_touching_band_s_pair(s_pt, s_iv, sgn, band, c_ivs):
    """
    Desingularized D=6 Taylor model of U_{g_j}(x(s)) where:
      sgn = +1: x(s) = b_j + r_j * s^2  (right edge of band j, u = 1 + s^2)
      sgn = -1: x(s) = a_j - r_j * s^2  (left edge of band j,  u = -(1 + s^2))
    In s >= 0: |u| = 1 + s^2 and sqrt(u^2 - 1) = s * sqrt(2 + s^2), analytic at s = 0.
    """
    if s_pt[0][0] < 0 or s_iv[0][0] < 0:
        raise ValueError("Negative s in desingularized gap evaluator")
    two_jet = [(2 << P, 2 << P), Z0, Z0, Z0, Z0, Z0, Z0]
    s2_pt = t_sqr(s_pt)
    au_pt = t_add(ONE_JET, s2_pt)
    sq_pt = t_mul(s_pt, t_sqrt(t_add(two_jet, s2_pt)))
    pt = _eval_U_outside_jet_from_u(au_pt, sq_pt, sgn, band, c_ivs, 58, need_val=True)

    s2_iv = t_sqr(s_iv)
    au_iv = t_add(ONE_JET, s2_iv)
    sq_iv = t_mul(s_iv, t_sqrt(t_add(two_jet, s2_iv)))
    iv = _eval_U_outside_jet_from_u(au_iv, sq_iv, sgn, band, c_ivs, 44, need_val=False)
    return [pt[0], pt[1], pt[2], pt[3], pt[4], pt[5], iv[6]]


def eval_U_band_outside_pair(x_pt_jet, x_iv_jet, band, c_ivs):
    pt = _eval_U_outside_jet(x_pt_jet, band, c_ivs, 58, need_val=True)
    iv = _eval_U_outside_jet(x_iv_jet, band, c_ivs, 44, need_val=False)
    return [pt[0], pt[1], pt[2], pt[3], pt[4], pt[5], iv[6]]


def eval_U_band_inside_theta(th_c_int, dth_int, band):
    """
    Evaluate D=6 Taylor model in theta around th_c_int on [th_c - dth, th_c + dth]
    for SAME-band potential:
      U_{g_j}^{cheb}(m + r*cos(th)) + bal_const
        = w_0 log(r/2) + bal_const - 2 sum_{k=1}^K (w_k/k) cos(k * th).
    Uses strictly non-expansive orthogonal rotation recurrence (|c1| <= |cos|, 0 <= s1 <= sin)
    so rotation matrix operator norm is <= 1 unconditionally on [0, pi].
    """
    c1_iv, s1_iv = _cos_sin_point_iv(th_c_int)
    if c1_iv[0] >= 0:
        c1 = c1_iv[0]
    elif c1_iv[1] <= 0:
        c1 = c1_iv[1]
    else:
        c1 = 0
    s1 = s1_iv[0] if s1_iv[0] >= 0 else 0
    w_base = (c1_iv[1] - c1_iv[0]) + (s1_iv[1] - s1_iv[0]) + 4

    w_mid = band["w_mid"]
    w_rad = band["w_rad"]
    wk_mid = band["wk_mid"]
    wk_rad = band["wk_rad"]
    K = len(wk_mid)

    ck = c1
    sk = s1
    s0 = 0
    s1_acc = 0
    s2_acc = 0
    s3_acc = 0
    s4_acc = 0
    s5_acc = 0
    s6_acc = 0
    err0 = 0
    err1 = 0
    err2 = 0
    err3 = 0
    err4 = 0
    err5 = 0
    err6 = 0

    for k in range(1, K + 1):
        ek = k * w_base
        wm0 = wk_mid[k - 1]
        wr0 = wk_rad[k - 1]
        awm0 = -wm0 if wm0 < 0 else wm0
        s0 += (wm0 * ck) >> P
        err0 += ((awm0 * ek) >> P) + wr0 + 2

        wm = w_mid[k]
        wr = w_rad[k]
        awm = -wm if wm < 0 else wm
        k2 = k * k
        k3 = k2 * k
        k4 = k2 * k2
        k5 = k4 * k

        s1_acc += (wm * sk) >> P
        err1 += ((awm * ek) >> P) + wr + 2

        s2_acc += ((wm * k) * ck) >> P
        err2 += (((awm * k) * ek) >> P) + wr * k + 2

        s3_acc += ((wm * k2) * sk) >> P
        err3 += (((awm * k2) * ek) >> P) + wr * k2 + 2

        s4_acc += ((wm * k3) * ck) >> P
        err4 += (((awm * k3) * ek) >> P) + wr * k3 + 2

        s5_acc += ((wm * k4) * sk) >> P
        err5 += (((awm * k4) * ek) >> P) + wr * k4 + 2

        s6_acc += ((wm * k5) * ck) >> P
        err6 += (((awm * k5) * ek) >> P) + wr * k5 + 2

        if k < K:
            ck_next = (c1 * ck - s1 * sk) >> P
            sk_next = (s1 * ck + c1 * sk) >> P
            ck, sk = ck_next, sk_next

    U0 = iv_add(
        iv_sub(band["w0_log_rhalf_iv"], ((s0 - err0) << 1, (s0 + err0) << 1)),
        band["bal_const_iv"],
    )
    U1 = ((s1_acc - err1) << 1, (s1_acc + err1) << 1)
    U2 = (s2_acc - err2, s2_acc + err2)
    U3 = iv_div((-(s3_acc + err3), -(s3_acc - err3)), (3 << P, 3 << P))
    U4 = iv_div((-(s4_acc + err4), -(s4_acc - err4)), (12 << P, 12 << P))
    U5 = iv_div((s5_acc - err5, s5_acc + err5), (60 << P, 60 << P))
    U6_c = iv_div((s6_acc - err6, s6_acc + err6), (360 << P, 360 << P))
    # Degree-7 Taylor remainder (U^(7)(xi)/7! * t) * t^6 folded into t^6 slot;
    # valid because U_self is combined strictly linearly into F_jet and never composed.
    var6 = iv_mul(band["u7_th_over_5040_iv"], (dth_int, dth_int))[1]
    U6_X = (U6_c[0] - var6, U6_c[1] + var6)
    return [U0, U1, U2, U3, U4, U5, U6_X]


def _theta_seg_x_bounds(thL, thR, band):
    """Rigorous x-enclosure of m + r*cos(th) for th in [max(0, thL-2), min(thR+2, pi)]."""
    tL = thL - 2 if thL >= 2 else 0
    th_lo = tL if tL <= PI_IV[0] else PI_IV[0]
    tR = thR + 2
    c_lo_iv, _ = _cos_sin_point_iv(th_lo)
    if tR >= PI_IV[0]:
        cos_X = (-ONE, c_lo_iv[1])
    else:
        c_hi_iv, _ = _cos_sin_point_iv(tR)
        cos_X = (c_hi_iv[0], c_lo_iv[1])
    return iv_add(band["m_iv"], iv_mul(band["r_iv"], cos_X))


def certify_band_density_lb(band, root_entries, c_ivs, eta_iv):
    """
    Rigorously certify N_j(theta) >= -eta_j for all theta in [0, pi], where
      g_j(t) dt = (1/pi) N_j(theta) dtheta,
      N_j(theta) = w_0 + 2 sum_{k=1}^K w_k cos(k theta)
                 - sum_{(r,i) in poles} (c_i/2) sqrt((r - a_j)(r - b_j)) / |m_j + r_j cos(theta) - r|.
    This implies int_{a_j}^{b_j} |g_j(t)| dt <= s_j + 2 * eta_j, and
      int_{a_j}^{b_j} F_0(t) g_j(t) dt <= mu_j * s_j + rad_j * (s_j + 2 * eta_j).
    Uses exact non-expansive rotation for Degree-2 Taylor of the Chebyshev sum
    and exact monotonic distance lower bound for the 1 or 2 adjacent poles.
    """
    neg_eta = -eta_iv[0]
    w_mid = band["w_mid"]
    w_rad = band["w_rad"]
    K = len(w_mid) - 1
    d3_bound = band["dens_d3_over_6_iv"][1]
    pole_dens = []
    for (r_idx, p_idx, _) in band["poles"]:
        if root_entries[r_idx][0] != r_idx or root_entries[r_idx][2] != c_ivs[p_idx]:
            raise ValueError("Root/pole index or weight mismatch in certify_band_density_lb")
        if c_ivs[p_idx][0] <= 0:
            raise ValueError("Non-positive pole weight in certify_band_density_lb")
        r_iv = root_entries[r_idx][1]
        # (r - a_j)(r - b_j) > 0 since r strictly outside [a_j, b_j]
        prod_iv = iv_mul(iv_sub(r_iv, band["a_iv"]), iv_sub(r_iv, band["b_iv"]))
        if prod_iv[0] <= 0:
            raise ValueError("Pole inside band in certify_band_density_lb")
        num_iv = iv_mul(iv_mul(c_ivs[p_idx], INV_INT[2]), iv_sqrt(prod_iv))
        pole_dens.append((r_iv, num_iv))

    cov_sum = 0
    stack = [(0, PI_IV[1], 0)]
    while stack:
        thL, thR, depth = stack.pop()
        if thL >= PI_IV[1]:
            continue
        mid = (thL + thR) >> 1
        th_c = mid if mid <= PI_IV[0] else PI_IV[0]
        dL = th_c - thL
        dR = thR - th_c
        dth = dL if dL > dR else dR

        # Degree-2 Taylor lower bound on Chebyshev part at th_c over [-dth, dth]
        c1_iv, s1_iv = _cos_sin_point_iv(th_c)
        if c1_iv[0] >= 0:
            c1 = c1_iv[0]
        elif c1_iv[1] <= 0:
            c1 = c1_iv[1]
        else:
            c1 = 0
        s1 = s1_iv[0] if s1_iv[0] >= 0 else 0
        w_base = (c1_iv[1] - c1_iv[0]) + (s1_iv[1] - s1_iv[0]) + 4
        ck = c1
        sk = s1
        s0 = 0
        s1_a = 0
        s2_a = 0
        e0 = 0
        e1 = 0
        e2 = 0
        for k in range(1, K + 1):
            ek = k * w_base
            wm = w_mid[k]
            wr = w_rad[k]
            awm = -wm if wm < 0 else wm
            k2 = k * k
            s0 += (wm * ck) >> P
            e0 += ((awm * ek) >> P) + wr + 2
            s1_a += ((wm * k) * sk) >> P
            e1 += (((awm * k) * ek) >> P) + wr * k + 2
            s2_a += ((wm * k2) * ck) >> P
            e2 += (((awm * k2) * ek) >> P) + wr * k2 + 2
            if k < K:
                ck_n = (c1 * ck - s1 * sk) >> P
                sk_n = (s1 * ck + c1 * sk) >> P
                ck, sk = ck_n, sk_n

        # C(th_c + t) = [w_0 + 2*s0] + [-2*s1_a]*t + [-s2_a]*t^2 + R_3
        c0_lo = band["w_ivs"][0][0] + ((s0 - e0) << 1)
        c1_iv_t = (-((s1_a + e1) << 1), -((s1_a - e1) << 1))
        c2_iv_t = (-(s2_a + e2), -(s2_a - e2))
        dth2 = (dth * dth + MASK) >> P
        dth3 = (dth2 * dth + MASK) >> P
        r3 = ((d3_bound * dth3 + MASK) >> P) + 2
        cheb_lo = (
            c0_lo
            + iv_mul(c1_iv_t, (-dth, dth))[0]
            + iv_mul(c2_iv_t, (0, dth2))[0]
            - r3
        )

        # Upper bound on pole balayage terms over x in _theta_seg_x_bounds(thL, thR)
        x_X = _theta_seg_x_bounds(thL, thR, band)
        bal_ub = 0
        for r_iv, num_iv in pole_dens:
            dist_iv = iv_abs(iv_sub(x_X, r_iv))
            if dist_iv[0] <= 0:
                raise ValueError("Pole distance hit zero in density check")
            bal_ub += iv_div(num_iv, dist_iv)[1]

        if (cheb_lo - bal_ub) >= neg_eta:
            cov_sum += thR - thL
            continue
        if depth >= 20 or thR - thL <= 4:
            raise ValueError(
                "Band " + str(band["j"]) + " density lower bound N_j(th) >= -eta failed: lb="
                + fmt_dec(cheb_lo - bal_ub, 9)
            )
        stack.append((mid, thR, depth + 1))
        stack.append((thL, mid, depth + 1))
    if cov_sum != PI_IV[1]:
        raise ValueError("Incomplete theta coverage in certify_band_density_lb")


def make_x_theta_jets(th_c_int, dth_int, band):
    """
    Build (x_pt_jet, x_iv_jet) for x(th) = m + r * cos(th) over [th_c - dth, th_c + dth] cap [0, pi].
    Requires th_c_int in [0, PI_IV[0]] subset [0, pi].
    """
    if th_c_int < 0 or th_c_int > PI_IV[0]:
        raise ValueError("th_c_int outside [0, pi_lo] in make_x_theta_jets")
    c_iv, s_iv = _cos_sin_point_iv(th_c_int)
    r_iv = band["r_iv"]
    rc = iv_mul(r_iv, c_iv)
    rs = iv_mul(r_iv, s_iv)
    x_pt = [
        iv_add(band["m_iv"], rc),
        iv_neg(rs),
        iv_mul(iv_neg(rc), INV_INT[2]),
        iv_mul(rs, INV_INT[6]),
        iv_div(rc, (24 << P, 24 << P)),
        iv_div(iv_neg(rs), (120 << P, 120 << P)),
        iv_div(iv_neg(rc), (720 << P, 720 << P)),
    ]

    th_lo = th_c_int - dth_int
    if th_lo < 0:
        th_lo = 0
    if th_lo > PI_IV[0]:
        th_lo = PI_IV[0]
    th_hi = th_c_int + dth_int
    c_lo_iv, s_lo_iv = _cos_sin_point_iv(th_lo)
    if th_hi >= PI_IV[0]:
        cos_X = (-ONE, c_lo_iv[1])
        s_min = 0
        if th_lo <= PI_HALF_IV[1]:
            s_max = ONE
        else:
            s_max = s_lo_iv[1]
    else:
        c_hi_iv, s_hi_iv = _cos_sin_point_iv(th_hi)
        cos_X = (c_hi_iv[0], c_lo_iv[1])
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
        iv_mul(iv_neg(rc_X), INV_INT[2]),
        iv_mul(rs_X, INV_INT[6]),
        iv_div(rc_X, (24 << P, 24 << P)),
        iv_div(iv_neg(rs_X), (120 << P, 120 << P)),
        iv_div(iv_neg(rc_X), (720 << P, 720 << P)),
    ]
    return x_pt, x_iv


def eval_log_roots_pair(x_pt_jet, x_iv_jet, root_entries, skip_root_indices):
    """Evaluate D=6 Taylor model of sum c_p * log|x(t) - r_p|."""
    acc = [Z0, Z0, Z0, Z0, Z0, Z0, Z0]
    for r_idx, r_iv, c_iv in root_entries:
        if r_idx in skip_root_indices:
            continue
        d0 = iv_sub(x_pt_jet[0], r_iv)
        if d0[0] > 0:
            d_pt = [d0, x_pt_jet[1], x_pt_jet[2], x_pt_jet[3], x_pt_jet[4], x_pt_jet[5], x_pt_jet[6]]
            d_iv = [iv_sub(x_iv_jet[0], r_iv), x_iv_jet[1], x_iv_jet[2], x_iv_jet[3], x_iv_jet[4], x_iv_jet[5], x_iv_jet[6]]
        elif d0[1] < 0:
            d_pt = [iv_neg(d0), iv_neg(x_pt_jet[1]), iv_neg(x_pt_jet[2]), iv_neg(x_pt_jet[3]), iv_neg(x_pt_jet[4]), iv_neg(x_pt_jet[5]), iv_neg(x_pt_jet[6])]
            d_iv = [iv_neg(iv_sub(x_iv_jet[0], r_iv)), iv_neg(x_iv_jet[1]), iv_neg(x_iv_jet[2]), iv_neg(x_iv_jet[3]), iv_neg(x_iv_jet[4]), iv_neg(x_iv_jet[5]), iv_neg(x_iv_jet[6])]
        else:
            raise ValueError("Root touched in eval_log_roots_pair")
        if d_iv[0][0] <= 0:
            raise ValueError("Interval touches root in eval_log_roots_pair")
        lp = t_log(d_pt, need_val=True)
        li = t_log(d_iv, need_val=False)
        acc[0] = iv_add(acc[0], iv_mul(c_iv, lp[0]))
        acc[1] = iv_add(acc[1], iv_mul(c_iv, lp[1]))
        acc[2] = iv_add(acc[2], iv_mul(c_iv, lp[2]))
        acc[3] = iv_add(acc[3], iv_mul(c_iv, lp[3]))
        acc[4] = iv_add(acc[4], iv_mul(c_iv, lp[4]))
        acc[5] = iv_add(acc[5], iv_mul(c_iv, lp[5]))
        acc[6] = iv_add(acc[6], iv_mul(c_iv, li[6]))
    return acc


def eval_log_roots_linear(xc_iv, X_iv, root_entries):
    """Fast exact D=6 Taylor model of sum c_p * log|x - r_p| for linear x(t) = xc + t on X_iv."""
    acc0 = Z0
    acc1 = Z0
    acc2 = Z0
    acc3 = Z0
    acc4 = Z0
    acc5 = Z0
    acc6 = Z0
    for _, r_iv, c_iv in root_entries:
        d_iv = iv_sub(X_iv, r_iv)
        if d_iv[0] <= 0 and d_iv[1] >= 0:
            raise ValueError("Root touched in eval_log_roots_linear")
        d_pt = iv_sub(xc_iv, r_iv)
        l0 = iv_log(iv_abs(d_pt))
        u = iv_inv(d_pt)
        u2 = iv_sqr(u)
        u3 = iv_mul(u2, u)
        u4 = iv_sqr(u2)
        u5 = iv_mul(u4, u)
        u_iv = iv_inv(d_iv)
        u2_iv = iv_sqr(u_iv)
        u4_iv = iv_sqr(u2_iv)
        u6_iv = iv_mul(u4_iv, u2_iv)
        acc0 = iv_add(acc0, iv_mul(c_iv, l0))
        acc1 = iv_add(acc1, iv_mul(c_iv, u))
        acc2 = iv_add(acc2, iv_mul(c_iv, iv_neg(iv_mul(u2, INV_INT[2]))))
        acc3 = iv_add(acc3, iv_mul(c_iv, iv_mul(u3, INV_INT[3])))
        acc4 = iv_add(acc4, iv_mul(c_iv, iv_neg(iv_mul(u4, INV_INT[4]))))
        acc5 = iv_add(acc5, iv_mul(c_iv, iv_mul(u5, INV_INT[5])))
        acc6 = iv_add(acc6, iv_mul(c_iv, iv_neg(iv_mul(u6_iv, INV_INT[6]))))
    return [acc0, acc1, acc2, acc3, acc4, acc5, acc6]


def precompute_far_block_x(L_int, R_int, far_bands, far_roots, c_ivs):
    """Precompute combined D=6 Taylor model of (P_far(x) + 2 * U_far(x)) on [L_int, R_int]."""
    xc = (L_int + R_int) >> 1
    xc_iv = (xc, xc)
    X_iv = (L_int, R_int)
    U_acc = [Z0, Z0, Z0, Z0, Z0, Z0, Z0]
    for b in far_bands:
        pt = _eval_U_outside_jet_linear(xc_iv, b, c_ivs, 58, need_val=True)
        iv = _eval_U_outside_jet_linear(X_iv, b, c_ivs, 44, need_val=False)
        U_acc[0] = iv_add(U_acc[0], pt[0])
        U_acc[1] = iv_add(U_acc[1], pt[1])
        U_acc[2] = iv_add(U_acc[2], pt[2])
        U_acc[3] = iv_add(U_acc[3], pt[3])
        U_acc[4] = iv_add(U_acc[4], pt[4])
        U_acc[5] = iv_add(U_acc[5], pt[5])
        U_acc[6] = iv_add(U_acc[6], iv[6])
    P_acc = eval_log_roots_linear(xc_iv, X_iv, far_roots)
    return L_int, R_int, xc_iv, t_add(P_acc, t_scale_int(U_acc, 2))


def _dx6_width(x_lo_i, x_hi_i, xb, fjet):
    dx_a = abs(x_lo_i - xb[0])
    dx_b = abs(x_hi_i - xb[1])
    mdx = dx_a if dx_a > dx_b else dx_b
    m2 = mdx * mdx
    m6 = m2 * m2 * m2
    return ((fjet[6][1] - fjet[6][0]) * m6 + MASK6) >> SHIFT6


def _split_interval_depth(lo, hi, depth):
    """Exact binary midpoint partition of [lo, hi] to given depth (gapless coverage)."""
    segs = [(lo, hi)]
    for _ in range(depth):
        nxt = []
        for a, b in segs:
            m = (a + b) >> 1
            nxt.append((a, m))
            nxt.append((m, b))
        segs = nxt
    return segs


# Module-level read-only state shared via fork for parallel band/gap/root checks
_SHARED = {}


def _shift_block_x(blk, cx_lo, cx_hi):
    """Shift a D=6 x-Taylor block (L, R, xb, fjet) onto sub-interval [cx_lo, cx_hi] subset [L, R]."""
    bL, bR, xb, fjet = blk
    if cx_lo < bL or cx_hi > bR:
        raise ValueError("Block shift sub-interval exceeds parent domain")
    cxc = (cx_lo + cx_hi) >> 1
    cxb = (cxc, cxc)
    s_pt = _poly_shift_6(fjet, iv_sub(cxb, xb))
    # Top Taylor remainder coefficient fjet[6] encloses f^(6)(x)/6! on [bL, bR] supset [cx_lo, cx_hi]
    return cx_lo, cx_hi, cxb, [s_pt[0], s_pt[1], s_pt[2], s_pt[3], s_pt[4], s_pt[5], fjet[6]]


def _build_tier_blocks(segs_in, bands_tier, roots_tier, c_ivs, b, tol):
    """Adaptively split theta segments until each x-block has _dx6_width <= tol."""
    out = []
    recomps = 0
    stk = list(reversed(segs_in))
    while stk:
        tL, tR = stk.pop()
        xL, xR = _theta_seg_x_bounds(tL, tR, b)
        blk = precompute_far_block_x(xL, xR, bands_tier, roots_tier, c_ivs)
        recomps += 1
        if _dx6_width(xL, xR, blk[2], blk[3]) <= tol or (tR - tL) <= 16:
            out.append((tL, tR, blk))
        else:
            tm = (tL + tR) >> 1
            stk.append((tm, tR))
            stk.append((tL, tm))
    return out, recomps


def _merge_tier(parent_blks, init_sub_d, bands_tier, roots_tier, c_ivs, b, tol):
    """Build next finer tier inside each parent block, shift parent onto child, and add."""
    out = []
    recomps = 0
    if not (bands_tier or roots_tier):
        return parent_blks, 0
    for pL, pR, pblk in parent_blks:
        init_segs = _split_interval_depth(pL, pR, init_sub_d) if init_sub_d > 0 else [(pL, pR)]
        child_blks, rc = _build_tier_blocks(init_segs, bands_tier, roots_tier, c_ivs, b, tol)
        recomps += rc
        for cL, cR, cblk in child_blks:
            p_shifted = _shift_block_x(pblk, cblk[0], cblk[1])
            out.append((cL, cR, (cblk[0], cblk[1], cblk[2], t_add(p_shifted[3], cblk[3]))))
    return out, recomps


def _verify_one_band(j):
    bands = _SHARED["bands"]
    root_entries = _SHARED["root_entries"]
    c_ivs = _SHARED["c_ivs"]
    band_tol = _SHARED["band_tols"][j]
    gap_floor = _SHARED["gap_floor"]
    eta_iv = _SHARED["eta_iv"]
    b = bands[j]

    # First rigorously certify N_j(theta) >= -eta so int |g_j| <= s_j + 2*eta
    certify_band_density_lb(b, root_entries, c_ivs, eta_iv)

    a_int = b["a_iv"][0]
    b_int = b["b_iv"][1]
    bw = b_int - a_int
    # 3-tier smooth far-block hierarchy (vfar > 12*bw, mid 3..12*bw, close 0.5..3*bw)
    # plus direct evaluation for near (<= 0.5*bw, typically 2-3 adjacent bands/roots).
    t_near = bw >> 1
    t_close = bw * 3
    t_mid = bw * 12

    near_bands = []
    close_bands = []
    mid_bands = []
    vfar_bands = []
    for l, bl in enumerate(bands):
        if l == j:
            continue
        d_bl = (a_int - bl["b_iv"][1]) if l < j else (bl["a_iv"][0] - b_int)
        if d_bl > t_mid:
            vfar_bands.append(bl)
        elif d_bl > t_close:
            mid_bands.append(bl)
        elif d_bl > t_near:
            close_bands.append(bl)
        else:
            near_bands.append(bl)

    near_roots = []
    close_roots = []
    mid_roots = []
    vfar_roots = []
    for entry in root_entries:
        g_idx, r_iv, _ = entry
        if g_idx in b["pole_set"]:
            continue
        d_r = (a_int - r_iv[1]) if r_iv[1] < a_int else (r_iv[0] - b_int)
        if d_r > t_mid:
            vfar_roots.append(entry)
        elif d_r > t_close:
            mid_roots.append(entry)
        elif d_r > t_near:
            close_roots.append(entry)
        else:
            near_roots.append(entry)

    u7_hi = b["u7_th_over_5040_iv"][1]
    d_start = 0
    while d_start < 9:
        dth_try = PI_IV[1] >> (d_start + 1)
        d2 = (dth_try * dth_try + MASK) >> P
        d4 = (d2 * d2 + MASK) >> P
        d7 = (((d4 * d2 + MASK) >> P) * dth_try + MASK) >> P
        if ((u7_hi * d7) >> P) <= (band_tol >> 2):
            break
        d_start += 1

    tier_tol = band_tol >> 4
    blk_tol = band_tol >> 2
    min_seg_len = PI_IV[1] >> d_start
    all_far_bands = close_bands + mid_bands + vfar_bands
    all_far_roots = close_roots + mid_roots + vfar_roots

    far_recomps = 0
    panels = 0
    theta_cov_sum = 0
    b_min = 1 << (P + 10)
    b_max = -(1 << (P + 10))

    # Process top-level vfar chunks lazily so negative controls fail on chunk 0 immediately
    top_segs = _split_interval_depth(0, PI_IV[1], 2)
    if top_segs[0][0] != 0 or top_segs[-1][1] != PI_IV[1]:
        raise ValueError("Top theta partition does not cover [0, pi_hi]")
    for t_i in range(len(top_segs) - 1):
        if top_segs[t_i][1] != top_segs[t_i + 1][0]:
            raise ValueError("Gap in top theta partition")
    for topL, topR in top_segs:
        if vfar_bands or vfar_roots:
            vf_blks, rc = _build_tier_blocks([(topL, topR)], vfar_bands, vfar_roots, c_ivs, b, tier_tol)
            far_recomps += rc
        else:
            xL, xR = _theta_seg_x_bounds(topL, topR, b)
            xc = (xL + xR) >> 1
            vf_blks = [(topL, topR, (xL, xR, (xc, xc), ZERO_JET))]

        mid_blks, rc = _merge_tier(vf_blks, 1, mid_bands, mid_roots, c_ivs, b, tier_tol)
        far_recomps += rc
        cls_blks, rc = _merge_tier(mid_blks, 1, close_bands, close_roots, c_ivs, b, tier_tol)
        far_recomps += rc

        if not cls_blks or cls_blks[0][0] != topL or cls_blks[-1][1] != topR:
            raise ValueError("Merged tier blocks do not cover top segment")
        for c_i in range(len(cls_blks) - 1):
            if cls_blks[c_i][1] != cls_blks[c_i + 1][0]:
                raise ValueError("Gap in merged tier blocks")

        stack = []
        for cL, cR, cblk in reversed(cls_blks):
            d_sub = 0
            seg_w = cR - cL
            while (seg_w >> d_sub) > min_seg_len:
                d_sub += 1
            for sL, sR in reversed(_split_interval_depth(cL, cR, d_sub)):
                stack.append((sL, sR, d_sub, cblk))

        while stack:
            thL, thR, depth, fblk = stack.pop()
            if thL >= PI_IV[1]:
                continue
            mid = (thL + thR) >> 1
            th_c = mid if mid <= PI_IV[0] else PI_IV[0]
            dL = th_c - thL
            dR = thR - th_c
            dth = dL if dL > dR else dR
            x_pt, x_iv = make_x_theta_jets(th_c, dth, b)
            x_lo_i = x_iv[0][0]
            x_hi_i = x_iv[0][1]

            fL, fR, fxb, fjet = fblk
            if (
                x_lo_i < fL
                or x_hi_i > fR
                or (fjet[0][1] - fjet[0][0]) + _dx6_width(x_lo_i, x_hi_i, fxb, fjet) > blk_tol
            ):
                fblk = precompute_far_block_x(x_lo_i, x_hi_i, all_far_bands, all_far_roots, c_ivs)
                far_recomps += 1
                fL, fR, fxb, fjet = fblk
            if x_lo_i < fL or x_hi_i > fR:
                raise ValueError("Combined far block domain containment violated")

            comb_far = t_compose_pair(fjet, fxb, x_pt, x_iv)
            U_near = eval_U_band_inside_theta(th_c, dth, b)
            for nb in near_bands:
                U_near = t_add(U_near, eval_U_band_outside_pair(x_pt, x_iv, nb, c_ivs))
            P_near = eval_log_roots_pair(x_pt, x_iv, near_roots, set())

            x_comb = [x_pt[0], x_pt[1], x_pt[2], x_pt[3], x_pt[4], x_pt[5], x_iv[6]]
            F_jet = t_sub(t_sub(t_sub(x_comb, comb_far), P_near), t_scale_int(U_near, 2))
            F_iv = bound_t6_on_panel(F_jet, dth)

            if (F_iv[1] - F_iv[0]) <= band_tol and F_iv[0] >= gap_floor:
                panels += 1
                theta_cov_sum += thR - thL
                if F_iv[0] < b_min:
                    b_min = F_iv[0]
                if F_iv[1] > b_max:
                    b_max = F_iv[1]
            else:
                if depth >= 26 or thR - thL <= 4:
                    raise ValueError(
                        "Band " + str(j) + " panel failed: F0=" + fmt_iv(F_iv)
                    )
                stack.append((mid, thR, depth + 1, fblk))
                stack.append((thL, mid, depth + 1, fblk))
    if theta_cov_sum != PI_IV[1]:
        raise ValueError("Band " + str(j) + " theta coverage incomplete")
    return j, b_min, b_max, panels, far_recomps


def _verify_one_gap(args):
    L_int, R_int, touch_left_j, touch_right_j, root_idx_opt = args
    bands = _SHARED["bands"]
    root_entries = _SHARED["root_entries"]
    c_ivs = _SHARED["c_ivs"]
    gap_blk_tol = _SHARED["gap_blk_tol"]
    gap_floor = _SHARED["gap_floor"]
    if R_int <= L_int:
        return (1 << (P + 10)), 0, 0

    g_min = 1 << (P + 10)
    panels = 0
    far_recomps = 0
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
        for _ in range(4):
            rl = r_iv[0] - eps
            rr = r_iv[1] + eps
            X_r = (rl, rr)
            max_dist = max(rr - r_iv[0], r_iv[1] - rl)
            U_r = Z0
            for b in bands:
                U_r = iv_add(U_r, eval_U_band_outside_point(X_r, b, c_ivs))
            P_other = Z0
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
        b_edge_w = bands[touch_left_j]["b_iv"][1] - bands[touch_left_j]["b_iv"][0]
        a_edge_w = bands[touch_right_j]["a_iv"][1] - bands[touch_right_j]["a_iv"][0]
        if eps <= 2 * (b_edge_w if b_edge_w > a_edge_w else a_edge_w):
            raise ValueError("Root neighborhood margin eps too small relative to band endpoint enclosure")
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
            raise ValueError("Gap segment has no touching band")

    for seg_L, seg_R, touch_j, touch_sgn in sub_segs:
        if seg_R <= seg_L:
            continue
        tb = bands[touch_j]
        if touch_sgn == 1:
            s_max_sq = iv_div((seg_R - tb["b_iv"][0], seg_R - tb["b_iv"][0]), tb["r_iv"])[1]
            s_max = iv_sqrt((s_max_sq, s_max_sq))[1]
            x_cov = iv_add(tb["b_iv"], iv_mul(tb["r_iv"], iv_sqr((0, s_max))))
        else:
            s_max_sq = iv_div((tb["a_iv"][1] - seg_L, tb["a_iv"][1] - seg_L), tb["r_iv"])[1]
            s_max = iv_sqrt((s_max_sq, s_max_sq))[1]
            x_cov = iv_sub(tb["a_iv"], iv_mul(tb["r_iv"], iv_sqr((0, s_max))))

        cov_L, cov_R = x_cov
        sw = cov_R - cov_L
        near_thresh = sw >> 1
        vfar_thresh = sw << 2
        near_bands = []
        mid_bands = []
        vfar_bands = []
        for bl in bands:
            if bl["j"] == touch_j:
                continue
            d_bl = (cov_L - bl["b_iv"][1]) if bl["b_iv"][1] <= cov_L else (bl["a_iv"][0] - cov_R)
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
            d_r = (cov_L - r_iv[1]) if r_iv[1] < cov_L else (r_iv[0] - cov_R)
            if d_r > vfar_thresh:
                vfar_roots.append(entry)
            elif d_r > near_thresh:
                mid_roots.append(entry)
            else:
                near_roots.append(entry)

        vfblk_root = precompute_far_block_x(cov_L, cov_R, vfar_bands, vfar_roots, c_ivs)
        mblk_root = precompute_far_block_x(cov_L, cov_R, mid_bands, mid_roots, c_ivs)
        far_recomps += 2

        s_cov_sum = 0
        stack = [(0, s_max, 0, mblk_root, vfblk_root)]
        while stack:
            sL, sR, depth, mblk, vfblk = stack.pop()
            sc = (sL + sR) >> 1
            ds = sR - sc
            s_pt = [(sc, sc), (ONE, ONE), Z0, Z0, Z0, Z0, Z0]
            s_iv = [(sL, sR), (ONE, ONE), Z0, Z0, Z0, Z0, Z0]

            r_s2_pt = t_scale_iv(t_sqr(s_pt), tb["r_iv"])
            r_s2_iv = t_scale_iv(t_sqr(s_iv), tb["r_iv"])
            if touch_sgn == 1:
                x_pt = [iv_add(tb["b_iv"], r_s2_pt[0]), r_s2_pt[1], r_s2_pt[2], r_s2_pt[3], r_s2_pt[4], r_s2_pt[5], r_s2_pt[6]]
                x_iv = [iv_add(tb["b_iv"], r_s2_iv[0]), r_s2_iv[1], r_s2_iv[2], r_s2_iv[3], r_s2_iv[4], r_s2_iv[5], r_s2_iv[6]]
            else:
                x_pt = [iv_sub(tb["a_iv"], r_s2_pt[0]), iv_neg(r_s2_pt[1]), iv_neg(r_s2_pt[2]), iv_neg(r_s2_pt[3]), iv_neg(r_s2_pt[4]), iv_neg(r_s2_pt[5]), iv_neg(r_s2_pt[6])]
                x_iv = [iv_sub(tb["a_iv"], r_s2_iv[0]), iv_neg(r_s2_iv[1]), iv_neg(r_s2_iv[2]), iv_neg(r_s2_iv[3]), iv_neg(r_s2_iv[4]), iv_neg(r_s2_iv[5]), iv_neg(r_s2_iv[6])]

            x_lo_i = x_iv[0][0]
            x_hi_i = x_iv[0][1]

            # Evaluate with existing blocks first (domain check only); only tighten blocks on failure!
            vL, vR, vxb, vfjet = vfblk
            if x_lo_i < vL or x_hi_i > vR:
                vfblk = precompute_far_block_x(x_lo_i, x_hi_i, vfar_bands, vfar_roots, c_ivs)
                far_recomps += 1
                vL, vR, vxb, vfjet = vfblk

            mL, mR, mxb, mfjet = mblk
            if x_lo_i < mL or x_hi_i > mR:
                mblk = precompute_far_block_x(x_lo_i, x_hi_i, mid_bands, mid_roots, c_ivs)
                far_recomps += 1
                mL, mR, mxb, mfjet = mblk

            comb_far = t_add(
                t_compose_pair(vfjet, vxb, x_pt, x_iv),
                t_compose_pair(mfjet, mxb, x_pt, x_iv),
            )

            U_near = eval_U_touching_band_s_pair(s_pt, s_iv, touch_sgn, tb, c_ivs)
            for nb in near_bands:
                U_near = t_add(U_near, eval_U_band_outside_pair(x_pt, x_iv, nb, c_ivs))
            P_near = eval_log_roots_pair(x_pt, x_iv, near_roots, set())
            x_comb = [x_pt[0], x_pt[1], x_pt[2], x_pt[3], x_pt[4], x_pt[5], x_iv[6]]
            F_jet = t_sub(t_sub(t_sub(x_comb, comb_far), P_near), t_scale_int(U_near, 2))
            F_iv = bound_t6_on_panel(F_jet, ds)
            if F_iv[0] >= gap_floor:
                panels += 1
                s_cov_sum += sR - sL
                if F_iv[0] < g_min:
                    g_min = F_iv[0]
            else:
                if depth >= 30 or sR - sL <= 4:
                    raise ValueError(
                        "Gap touching band " + str(touch_j) + " failed: F0=" + fmt_iv(F_iv)
                    )
                # Refresh blocks only when a block materially contributes to panel width
                fw = F_iv[1] - F_iv[0]
                vw = _dx6_width(x_lo_i, x_hi_i, vxb, vfjet)
                if vw > gap_blk_tol and (vw << 3) > fw:
                    vfblk = precompute_far_block_x(x_lo_i, x_hi_i, vfar_bands, vfar_roots, c_ivs)
                    far_recomps += 1
                mw = _dx6_width(x_lo_i, x_hi_i, mxb, mfjet)
                if mw > gap_blk_tol and (mw << 3) > fw:
                    mblk = precompute_far_block_x(x_lo_i, x_hi_i, mid_bands, mid_roots, c_ivs)
                    far_recomps += 1
                stack.append((sc, sR, depth + 1, mblk, vfblk))
                stack.append((sL, sc, depth + 1, mblk, vfblk))
        if s_cov_sum != s_max:
            raise ValueError("Gap s-coverage incomplete for band " + str(touch_j))
    return g_min, panels, far_recomps


def _verify_one_root(g_idx):
    bands = _SHARED["bands"]
    c_ivs = _SHARED["c_ivs"]
    _, r_iv, c_iv = _SHARED["root_entries"][g_idx]
    Ug_r = Z0
    for b in bands:
        Ug_r = iv_add(Ug_r, eval_U_band_outside_point(r_iv, b, c_ivs))
    return iv_mul(c_iv, Ug_r)


def _verify_task_dispatch(task):
    kind = task[0]
    if kind == 0:
        return (0, _verify_one_band(task[1]))
    if kind == 1:
        return (1, _verify_one_gap(task[1]))
    return (2, _verify_one_root(task[1]))


# ---------------------------------------------------------------------------
# Main certificate verification
# ---------------------------------------------------------------------------

def verify_certificate(cert, verbose=True, parallel=True):
    t0 = time.monotonic_ns()

    fmt = cert.get("format")
    if fmt not in ("C86A_LB_SPECTRAL_BALAYAGE_V1", "C86A_LB_SPECTRAL_BALAYAGE_V2"):
        raise ValueError("Unsupported certificate format")

    target_num = _require_int(cert["target_num"], "target_num")
    target_den = _require_int(cert["target_den"], "target_den")
    if target_den <= 0:
        raise ValueError("Invalid target rational")
    target_frac = Fraction(target_num, target_den)
    target_iv = iv_from_frac(target_frac)

    x_L_num = _require_int(cert["x_left_num"], "x_left_num")
    x_L_den = _require_int(cert["x_left_den"], "x_left_den")
    x_R_num = _require_int(cert["x_right_num"], "x_right_num")
    x_R_den = _require_int(cert["x_right_den"], "x_right_den")
    if x_L_den <= 0 or x_R_den <= 0:
        raise ValueError("Invalid tail cutoff denominators")
    x_L_frac = Fraction(x_L_num, x_L_den)
    x_R_frac = Fraction(x_R_num, x_R_den)
    if not (x_L_frac > 0 and x_R_frac > x_L_frac):
        raise ValueError("Invalid tail cutoffs")
    x_L_iv = iv_from_frac(x_L_frac)
    x_R_iv = iv_from_frac(x_R_frac)

    # Layer A: Exact rational and algebraic checks
    # Note on root multiplicity & total reality: each polynomial Q_i is monic of degree d
    # and we verify d strictly increasing disjoint brackets, each containing either an exact
    # rational root or a strict sign change (hence >= 1 real root by IVT). By the Fundamental
    # Theorem of Algebra (at most d roots in C), each bracket holds EXACTLY ONE simple real
    # root, Q_i is totally real and squarefree, and Q_i has no other roots anywhere in C.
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
            if type(ck) is not int:
                raise ValueError("Non-integer polynomial coefficient")
        if coeffs[0] != 1:
            raise ValueError("Auxiliary polynomial must be monic")
        g_all = 0
        for ck in coeffs:
            g_all = gcd_int(g_all, ck)
        if g_all != 1:
            raise ValueError("Auxiliary polynomial is not primitive")
        key = tuple(coeffs)
        if key in seen_polys:
            raise ValueError("Duplicate auxiliary polynomial")
        seen_polys.add(key)
        if coeffs == [1, 0]:
            has_x = True

        w_num = _require_int(p_rec["weight_num"], "weight_num")
        w_den = _require_int(p_rec["weight_den"], "weight_den")
        if not (w_den > 0 and w_num > 0):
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
            lo_n = _require_int(br[0], "root_lo_n")
            lo_d = _require_int(br[1], "root_lo_d")
            hi_n = _require_int(br[2], "root_hi_n")
            hi_d = _require_int(br[3], "root_hi_d")
            if not (lo_d > 0 and hi_d > 0):
                raise ValueError("Invalid root bracket integers")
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

    # Explicitly verify root 0 is the exact root 0 of Q(x) = x and lies strictly below x_L
    if polys_coeffs[root_poly_idx[0]] != [1, 0] or not (root_hi_fracs[0] < x_L_frac):
        raise ValueError("Smallest root must be 0 from Q(x) = x strictly below x_left")
    if root_lo_fracs[0] != Fraction(0) or root_hi_fracs[0] != Fraction(0):
        raise ValueError("Root 0 of Q(x) = x must be exact singleton [0, 0]")

    bands_raw = cert["bands"]
    if len(bands_raw) != total_roots:
        raise ValueError("Band count must equal total number of roots")

    HALF = Fraction(1, 2)
    eta_frac = Fraction(1, 10000)
    eta_iv = iv_from_frac(eta_frac)
    bands = []
    s_total_frac = Fraction(0)
    prev_b = None
    for j, b_rec in enumerate(bands_raw):
        a_num = _require_int(b_rec["a_num"], "a_num")
        a_den = _require_int(b_rec["a_den"], "a_den")
        b_num = _require_int(b_rec["b_num"], "b_num")
        b_den = _require_int(b_rec["b_den"], "b_den")
        if a_den <= 0 or b_den <= 0:
            raise ValueError("Non-positive band endpoint denominator")
        a_f = Fraction(a_num, a_den)
        b_f = Fraction(b_num, b_den)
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

        w_den = _require_int(b_rec["w_den"], "w_den")
        w_nums = b_rec["w_nums"]
        if not (w_den > 0 and isinstance(w_nums, list) and len(w_nums) >= 2):
            raise ValueError("Invalid band Chebyshev weights")
        for wn in w_nums:
            if type(wn) is not int:
                raise ValueError("Non-integer band Chebyshev weight numerator")
        w_fracs = [Fraction(wn, w_den) for wn in w_nums]
        w_ivs = [iv_from_frac(wf) for wf in w_fracs]
        K = len(w_fracs) - 1

        a_iv = iv_from_frac(a_f)
        b_iv = iv_from_frac(b_f)
        m_f = (a_f + b_f) * HALF
        r_f = (b_f - a_f) * HALF
        m_iv = iv_from_frac(m_f)
        r_iv = iv_from_frac(r_f)
        r_half_iv = iv_from_frac(r_f * HALF)
        inv_r_iv = iv_from_frac(Fraction(1) / r_f)

        pole_indices = b_rec["pole_root_indices"]
        expected_poles = [j] if j == total_roots - 1 else [j, j + 1]
        if pole_indices != expected_poles:
            raise ValueError("Unexpected pole_root_indices for band")

        poles = []
        s_j_frac = w_fracs[0]
        bal_const_iv = Z0
        for r_idx in pole_indices:
            p_idx = root_poly_idx[r_idx]
            r_iv_pole = root_entries[r_idx][1]
            xr_iv, _ = compute_xi_iv(r_iv_pole, m_iv, r_iv)
            poles.append((r_idx, p_idx, xr_iv))
            half_c_f = c_fracs[p_idx] * HALF
            s_j_frac -= half_c_f
            half_c_iv = iv_from_frac(half_c_f)
            bal_const_iv = iv_sub(bal_const_iv, iv_mul(half_c_iv, iv_log(iv_abs(xr_iv))))

        if s_j_frac <= 0:
            raise ValueError("Band mass s_j must be strictly positive")
        s_total_frac += s_j_frac

        # Tight total variation bound M_j = s_j + 2 * eta certified via N_j(theta) >= -eta
        M_j_frac = s_j_frac + 2 * eta_frac

        w_over_k_ivs = [iv_from_frac(w_fracs[k] * Fraction(1, k)) for k in range(1, K + 1)]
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

        u7_th_sum = sum((abs(w_fracs[k]) * (k ** 6) for k in range(1, K + 1)), Fraction(0))
        u7_th_over_5040_iv = iv_from_frac(u7_th_sum * Fraction(1, 2520))

        # 3rd-derivative bound on Chebyshev density sum: |C^(3)(th)| / 6 <= (1/3) sum |w_k| k^3
        dens_d3_sum = sum((abs(w_fracs[k]) * (k ** 3) for k in range(1, K + 1)), Fraction(0))
        dens_d3_over_6_iv = iv_from_frac(dens_d3_sum * Fraction(1, 3))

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
            "u7_th_over_5040_iv": u7_th_over_5040_iv,
            "dens_d3_over_6_iv": dens_d3_over_6_iv,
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

    sum_c_deg_frac = sum(
        (c_fracs[i] * (len(polys_coeffs[i]) - 1) for i in range(len(polys_coeffs))),
        Fraction(0),
    )
    beta_frac = 2 * s_total_frac + sum_c_deg_frac
    if not (beta_frac < x_R_frac):
        raise ValueError("Right-tail condition beta < x_right violated")

    # Layer B.1: Exact Fubini first moment (root potentials run in parallel pool below)
    int_xg_iv = Z0
    for b in bands:
        term_c = iv_from_frac(b["m_f"] * b["w_fracs"][0] + b["r_f"] * b["w_fracs"][1])
        int_xg_iv = iv_add(int_xg_iv, term_c)
        for (_, p_idx, xr_iv) in b["poles"]:
            mean_b = iv_add(b["m_iv"], iv_mul(b["r_iv"], xr_iv))
            int_xg_iv = iv_sub(int_xg_iv, iv_mul(iv_from_frac(c_fracs[p_idx] * HALF), mean_b))

    tol_num = _require_int(cert.get("band_tol_num", 90), "band_tol_num")
    tol_den = _require_int(cert.get("band_tol_den", 10 ** 15), "band_tol_den")
    floor_off_num = _require_int(cert.get("gap_floor_offset_num", 45), "gap_floor_offset_num")
    floor_off_den = _require_int(cert.get("gap_floor_offset_den", 10 ** 15), "gap_floor_offset_den")
    if tol_num <= 0 or tol_den <= 0 or floor_off_den <= 0:
        raise ValueError("Invalid tolerance or gap floor offset parameters")
    base_band_tol = iv_from_rat(tol_num, tol_den)[1]
    band_tols = [base_band_tol] * len(bands)
    gap_blk_tol = base_band_tol
    gap_floor = iv_add(target_iv, iv_from_rat(floor_off_num, floor_off_den))[0]

    # Layer B.2: Left tail (0, x_L]
    X_left_iv = (0, x_L_iv[1])
    U_left_iv = Z0
    for b in bands:
        U_left_iv = iv_add(U_left_iv, eval_U_band_outside_point(X_left_iv, b, c_ivs))
    poly_left_ub = Z0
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
    C_R_ub = Z0
    inv_x_R = Fraction(1) / x_R_frac
    for i, coeffs in enumerate(polys_coeffs):
        b_val = Fraction(0)
        p_inv = Fraction(1)
        for ck in coeffs:
            b_val += abs(ck) * p_inv
            p_inv *= inv_x_R
        C_R_ub = iv_add(C_R_ub, iv_mul(c_ivs[i], iv_log(iv_from_frac(b_val))))
    for b in bands:
        xi_R, _ = compute_xi_iv(x_R_iv, b["m_iv"], b["r_iv"])
        p_xi = xi_R
        cheb_ub = Z0
        for k_idx in range(len(b["w_over_k_ivs"])):
            cheb_ub = iv_add(cheb_ub, iv_mul(iv_abs(b["w_over_k_ivs"][k_idx]), p_xi))
            if k_idx + 1 < len(b["w_over_k_ivs"]):
                p_xi = iv_mul(p_xi, xi_R)
        bal_ub = Z0
        for (_, p_idx, xr_iv) in b["poles"]:
            om_lo = iv_sub((ONE, ONE), iv_mul(iv_abs(xr_iv), xi_R))
            if om_lo[0] <= 0:
                raise ValueError("Right-tail balayage denominator <= 0")
            bal_ub = iv_sub(bal_ub, iv_mul(c_ivs[p_idx], iv_log((om_lo[0], om_lo[0]))))
        C_R_ub = iv_add(C_R_ub, iv_mul_int(iv_add(iv_mul_int(cheb_ub, 2), bal_ub), 2))
    beta_iv = iv_from_frac(beta_frac)
    F0_right_lo = iv_sub(iv_sub(x_R_iv, iv_mul(beta_iv, iv_log(x_R_iv))), C_R_ub)[0]

    # Layer B.4: Interior [x_L, x_R] via decoupled far-blocks + parallel fork pool
    global_min_F0 = F0_left_lo if F0_left_lo < F0_right_lo else F0_right_lo
    band_min_F0 = [0] * len(bands)
    band_max_F0 = [0] * len(bands)
    total_panels = 0
    far_recomps = 0

    _SHARED["bands"] = bands
    _SHARED["root_entries"] = root_entries
    _SHARED["c_ivs"] = c_ivs
    _SHARED["band_tols"] = band_tols
    _SHARED["gap_blk_tol"] = gap_blk_tol
    _SHARED["gap_floor"] = gap_floor
    _SHARED["eta_iv"] = eta_iv

    band_order = sorted(range(len(bands)), key=lambda idx: -len(bands[idx]["w_fracs"]))
    all_tasks = [(0, j) for j in band_order]
    all_tasks.append((1, (x_L_iv[0], bands[0]["a_iv"][1], None, 0, None)))
    for j in range(len(bands) - 1):
        all_tasks.append((1, (bands[j]["b_iv"][0], bands[j + 1]["a_iv"][1], j, j + 1, j + 1)))
    all_tasks.append((1, (bands[-1]["b_iv"][0], x_R_iv[1], len(bands) - 1, None, None)))
    for g_idx in range(len(root_entries)):
        all_tasks.append((2, g_idx))

    use_fork = parallel and ("fork" in mp.get_all_start_methods())
    if use_fork:
        n_workers = os.cpu_count() or 1
        ctx = mp.get_context("fork")
        with ctx.Pool(processes=n_workers) as pool:
            all_results = pool.map(_verify_task_dispatch, all_tasks, chunksize=1)
    else:
        all_results = [_verify_task_dispatch(t) for t in all_tasks]

    sum_c_Ug_roots_iv = Z0
    for kind, res in all_results:
        if kind == 0:
            j, b_min, b_max, panels, frecomps = res
            total_panels += panels
            far_recomps += frecomps
            if b_min < global_min_F0:
                global_min_F0 = b_min
            band_min_F0[j] = b_min
            band_max_F0[j] = b_max
        elif kind == 1:
            g_min, panels, frecomps = res
            total_panels += panels
            far_recomps += frecomps
            if g_min < global_min_F0:
                global_min_F0 = g_min
        else:
            sum_c_Ug_roots_iv = iv_add(sum_c_Ug_roots_iv, res)

    # Layer B.5: Final midpoint-centered Fubini lower bound using certified M_j = s_j + 2*eta
    f0_int_ub = Z0
    err_M_ub = Z0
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

    num_fub = iv_sub(iv_sub(int_xg_iv, sum_c_Ug_roots_iv), f0_int_ub)
    two_s_iv = iv_mul_int(s_total_iv, 2)
    ig_over_s_lb = iv_div(num_fub, two_s_iv)
    certified_lb_iv = iv_add((global_min_F0, global_min_F0), ig_over_s_lb)
    margin_iv = iv_sub(certified_lb_iv, target_iv)

    # Exact cross-multiplied integer certificate check: certified_lb_lo / 2^84 > target_num / target_den
    exact_int_gap = certified_lb_iv[0] * target_den - target_num * ONE
    if margin_iv[0] <= 0 or exact_int_gap <= 0:
        raise ValueError(
            "Certified lower bound " + fmt_iv(certified_lb_iv, 16)
            + " does not strictly exceed target " + fmt_iv(target_iv, 16)
        )

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    if verbose:
        print("PASS: C_86a >= " + str(target_num) + "/" + str(target_den))
        print("  Bands / roots / polys       : " + str(len(bands)) + " / " + str(total_roots) + " / " + str(len(polys_coeffs)))
        print("  Total panels (far blocks)   : " + str(total_panels) + " (" + str(far_recomps) + ")")
        print("  Left tail (0, " + str(x_L_frac) + "] F0_lo : " + fmt_dec(F0_left_lo, 9))
        print("  Right tail [" + str(x_R_frac) + ", inf) F0_lo  : " + fmt_dec(F0_right_lo, 9))
        print("  Global min F0 (m_global)    : " + fmt_dec(global_min_F0, 16))
        print("  Max band ripple (delta_max) : " + fmt_dec(max(band_max_F0) - global_min_F0, 16))
        print("  Fubini err_M / (2*s)        : " + fmt_dec(iv_div(err_M_ub, two_s_iv)[1], 16))
        print("  Certified global LB         : " + fmt_iv(certified_lb_iv, 16))
        print("  Exact certified_lb_lo (2^84): " + str(certified_lb_iv[0]))
        print("  Exact int gap (>0)          : " + str(exact_int_gap))
        print("  Strict margin over target   : " + fmt_dec(margin_iv[0], 16))
        print("  Elapsed                     : " + str(elapsed_ms) + " ms")
    return {
        "panels": total_panels,
        "far_recomps": far_recomps,
        "certified_lb_lo": certified_lb_iv[0],
        "exact_int_gap": exact_int_gap,
        "margin_lo": margin_iv[0],
        "elapsed_ms": elapsed_ms,
    }


def run_negative_controls(cert):
    controls = []

    c1 = copy.deepcopy(cert)
    c1["target_num"] = cert["target_num"] + (cert["target_den"] // (10 ** 8))
    controls.append(("NC1_overclaimed_target", c1, "panel failed"))

    c2 = copy.deepcopy(cert)
    c2["polynomials"] = [p for p in c2["polynomials"] if p["coeffs"] != [1, 0]]
    controls.append(("NC2_missing_x_poly", c2, "must contain Q(x) = x"))

    c3 = copy.deepcopy(cert)
    c3["polynomials"][1]["coeffs"] = [2 * x for x in c3["polynomials"][1]["coeffs"]]
    controls.append(("NC3_non_monic_poly", c3, "must be monic"))

    c4 = copy.deepcopy(cert)
    br = c4["polynomials"][3]["root_brackets"][0]
    br[0] = br[2] + 1000
    br[2] = br[0] + 1000
    controls.append(("NC4_invalid_root_bracket", c4, "strict opposite signs"))

    c5 = copy.deepcopy(cert)
    c5["polynomials"][0]["weight_num"] += c5["polynomials"][0]["weight_den"] // 100000
    controls.append(("NC5_tampered_poly_weight", c5, "panel failed"))

    c6 = copy.deepcopy(cert)
    c6["bands"][0]["w_nums"][0] -= c6["bands"][0]["w_den"] // 100000
    controls.append(("NC6_tampered_band_weight", c6, "panel failed"))

    c7 = copy.deepcopy(cert)
    c7["polynomials"].append(copy.deepcopy(c7["polynomials"][0]))
    controls.append(("NC7_duplicate_poly", c7, "Duplicate auxiliary polynomial"))

    c8 = copy.deepcopy(cert)
    c8["bands"][0]["w_nums"][0] = 0
    controls.append(("NC8_non_positive_band_mass", c8, "must be strictly positive"))

    c9 = copy.deepcopy(cert)
    c9["polynomials"][0]["weight_num"] += 6 * c9["polynomials"][0]["weight_den"]
    c9["bands"][0]["w_nums"][0] += 4 * c9["bands"][0]["w_den"]
    controls.append(("NC9_right_tail_beta_violation", c9, "Right-tail condition beta < x_right violated"))

    c10 = copy.deepcopy(cert)
    # Place Band 1 left endpoint strictly between Band 0 right endpoint and root 1 lower bracket
    b0_r = Fraction(c10["bands"][0]["b_num"], c10["bands"][0]["b_den"])
    all_brs = sorted(
        (Fraction(br[0], br[1]), Fraction(br[2], br[3]))
        for p in c10["polynomials"]
        for br in p["root_brackets"]
    )
    r1_lo = all_brs[1][0]
    mid_f = (b0_r + r1_lo) * Fraction(1, 2)
    c10["bands"][1]["a_num"] = mid_f.numerator
    c10["bands"][1]["a_den"] = mid_f.denominator
    controls.append(("NC10_band_overlaps_root", c10, "Band left endpoint does not exceed left root bracket"))

    c11 = copy.deepcopy(cert)
    c11["bands"][13]["w_nums"][1] -= c11["bands"][13]["w_den"] // 10
    controls.append(("NC11_negative_density_eta_violation", c11, "density lower bound N_j(th) >= -eta failed"))

    passed = 0
    for name, bad_cert, expected_substr in controls:
        rejected = False
        reason = ""
        try:
            verify_certificate(bad_cert, verbose=False, parallel=False)
        except ValueError as exc:
            rejected = True
            reason = str(exc)
        if not rejected:
            raise ValueError("NEGATIVE CONTROL FAILED TO REJECT: " + name)
        if expected_substr not in reason:
            raise ValueError(
                "NEGATIVE CONTROL HIT WRONG CHECK (" + name + "): expected '"
                + expected_substr + "', got '" + reason + "'"
            )
        passed += 1
        print("  [NC PASS] " + name + " -> rejected (" + reason[:72] + ")")

    # NC12: Runtime JSON float literal rejection (closes json.load float bypass)
    nc12_rejected = False
    nc12_reason = ""
    try:
        _loads_cert_json('{"format": "C86A_LB_SPECTRAL_BALAYAGE_V2", "target_num": 0.5}')
    except ValueError as exc:
        nc12_rejected = True
        nc12_reason = str(exc)
    if not nc12_rejected or "Float literal forbidden" not in nc12_reason:
        raise ValueError("NEGATIVE CONTROL FAILED TO REJECT: NC12_json_float_literal")
    passed += 1
    print("  [NC PASS] NC12_json_float_literal -> rejected (" + nc12_reason[:72] + ")")

    total_nc = len(controls) + 1
    print("Negative controls: " + str(passed) + "/" + str(total_nc) + " strictly rejected.")


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "certificate.json")
    with open(cert_path, "r") as f:
        cert = _load_cert_json(f)
    verify_certificate(cert, verbose=True)
    run_negative_controls(cert)


if __name__ == "__main__":
    main()
