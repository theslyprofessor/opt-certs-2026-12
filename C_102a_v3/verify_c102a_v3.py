#!/usr/bin/env python3
"""
Pure-Python zero-float exact integer-interval verifier for C_102a (regular tetrahedron
packing density upper bound in R^3).

Proves unconditionally for all congruent packings (lattice, periodic, or aperiodic):
    phi_cong(T) <= 1 - 4.913... * 10^-9
via:
  - Theorem A: Continuous Fubini edge-charging (C_global >= 4.0949... * 10^-5)
  - Theorem B1: Two-cap spherical bound (delta_infty(inf, 1) >= 0.161194...)
  - Theorem B2: 2D interval B&B (delta_infty(inf, 2) >= 7/125 = 0.056)
  - Theorem B3: Adaptive partition + Mean-Value 2D Dual LP (delta_infty(2, 3) >= 1/50 = 0.020)
  - Theorem B4: Adaptive partition + Mean-Value 2D Dual LP (delta_infty(1, 4) >= 1/250 = 0.004)
  - Theorem B5: Adaptive partition + Mean-Value 2D Dual LP (delta_infty(0, 5) >= 3/25000 = 0.00012)

Zero float literals, zero float() calls, zero assert statements, pure Python stdlib only.
"""

import json
import ast


def run_ast_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError("float literal found in verifier AST")
        if isinstance(node, ast.Assert):
            raise ValueError("assert statement found in verifier AST")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise ValueError("float() call found in verifier AST")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("decimal", "numpy", "scipy"):
                    raise ValueError(f"forbidden import {alias.name}")

import math
import os
import sys
import time

# ============================================================================
# EXACT INTEGER INTERVAL ARITHMETIC (SCALE S = 2^50)
# Every interval (lo, hi) represents [lo / S, hi / S] with exact outward rounding.
# ============================================================================

BITS = 50
S = 1 << BITS
HALF = S >> 1
TWO_S = S << 1
THREE_S = S * 3
FOUR_S = S << 2


def mul_dn(a, b):
    return (a * b) >> BITS


def mul_up(a, b):
    return -(((-a) * b) >> BITS)


def div_dn(a, b):
    if b <= 0:
        raise ValueError("div_dn requires positive denominator")
    return (a << BITS) // b


def div_up(a, b):
    if b <= 0:
        raise ValueError("div_up requires positive denominator")
    return -(((-a) << BITS) // b)


def sqrt_dn(a):
    if a <= 0:
        return 0
    return math.isqrt(a << BITS)


def sqrt_up(a):
    if a <= 0:
        return 0
    v = a << BITS
    r = math.isqrt(v)
    return r if r * r == v else r + 1


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = min(p1, p2, p3, p4) >> BITS
    hi = -((-max(p1, p2, p3, p4)) >> BITS)
    return (lo, hi)


def iv_div(a, b):
    b0, b1 = b
    if b0 <= 0 and b1 >= 0:
        raise ValueError("iv_div across zero")
    a0, a1 = a
    if b0 > 0:
        lo = min((a0 << BITS) // b0, (a0 << BITS) // b1)
        hi = max(-(((-a1) << BITS) // b0), -(((-a1) << BITS) // b1))
        return (lo, hi)
    return iv_div((-a1, -a0), (-b1, -b0))


def iv_sqr(a):
    a0, a1 = a
    if a0 >= 0:
        return ((a0 * a0) >> BITS, -((-(a1 * a1)) >> BITS))
    if a1 <= 0:
        return ((a1 * a1) >> BITS, -((-(a0 * a0)) >> BITS))
    m = -a0 if -a0 > a1 else a1
    return (0, -((-(m * m)) >> BITS))


def iv_sqrt(a):
    return (sqrt_dn(a[0]), sqrt_up(a[1]))


def iv_rat(num, den):
    if den <= 0:
        raise ValueError("iv_rat requires positive denominator")
    return ((num << BITS) // den, -(((-num) << BITS) // den))


# ============================================================================
# EXACT STARTUP TRIGONOMETRIC CONSTANTS & TABLES (80-BIT MACHIN / HALF-ANGLE)
# ============================================================================

def _init_trig():
    b2 = 80
    s2 = 1 << b2

    def atan_recip(m):
        t = s2 // m
        lo = 0
        hi = 0
        k = 1
        sgn = 1
        while t > 0:
            term = t // k
            if sgn > 0:
                hi += term + 1
                lo += term
            else:
                lo -= term + 1
                hi -= term
            t //= (m * m)
            k += 2
            sgn = -sgn
        return lo, hi

    a5_lo, a5_hi = atan_recip(5)
    a239_lo, a239_hi = atan_recip(239)
    pi_lo = (4 * (4 * a5_lo - a239_hi)) >> (b2 - BITS)
    pi_hi = ((4 * (4 * a5_hi - a239_lo)) >> (b2 - BITS)) + 1

    # 33-entry table of atan(k / 32) for k = 0..32 via 2 half-angle reductions at 80 bits.
    # For x = k/32 <= 1, after 2 half-angle steps x2 <= tan(pi/16) < 0.20,
    # so 25 alternating Taylor terms give error < 0.20^51 / 51 < 2^-120 << 2^-80.
    tab_lo = [0] * 33
    tab_hi = [0] * 33
    for k in range(1, 33):
        x = (k << b2) // 32
        r = math.isqrt(s2 * s2 + x * x)
        x1 = (x << b2) // (s2 + r)
        r1 = math.isqrt(s2 * s2 + x1 * x1)
        x2 = (x1 << b2) // (s2 + r1)
        x2_sq = (x2 * x2) >> b2
        pwr = x2
        acc = 0
        sgn = 1
        for j in range(1, 51, 2):
            term = pwr // j
            if term == 0:
                break
            acc += sgn * term
            pwr = (pwr * x2_sq) >> b2
            sgn = -sgn
        val = 4 * acc
        # Conservative +/- 1024 at 80-bit precision (absorbs all rounding of 25 terms + 2 isqrts)
        tab_lo[k] = (val - 1024) >> (b2 - BITS)
        tab_hi[k] = ((val + 1024) >> (b2 - BITS)) + 1
    return (pi_lo, pi_hi), tab_lo, tab_hi


IV_PI, ATAN_LO, ATAN_HI = _init_trig()
IV_PI2 = (IV_PI[0] >> 1, (IV_PI[1] + 1) >> 1)
IV_2PI = (IV_PI[0] << 1, IV_PI[1] << 1)
IV_4PI = (IV_PI[0] << 2, IV_PI[1] << 2)
IV_COS = iv_rat(1, 3)
IV_SQRT2 = iv_sqrt((TWO_S, TWO_S))
IV_SQRT3 = iv_sqrt((THREE_S, THREE_S))
IV_SQRT8 = iv_sqrt((S * 8, S * 8))
IV_SIN = iv_div(IV_SQRT8, (THREE_S, THREE_S))
IV_SQRT2_3 = iv_sqrt(iv_rat(2, 3))
IV_SIN_PA = iv_div((S, S), IV_SQRT3)
IV_COS_PA = IV_SQRT2_3
IV_TAN_PA = iv_div((S, S), IV_SQRT2)
INV_SQRT2_THRESH = (S * 7071) // 10000


def atan_01_pt(x):
    """Exact bracket (lo, hi) for atan(x / S) * S, for integer x in [0, S]."""
    if x <= 0:
        return (0, 0)
    if x >= S:
        return (ATAN_LO[32], ATAN_HI[32])
    k = (x * 32 + HALF) >> BITS
    c = k << (BITS - 5)
    num = x - c
    den_lo = S + ((x * c) >> BITS)
    den_hi = den_lo + 1
    if num >= 0:
        u_lo = (num << BITS) // den_hi
        u_hi = -(((-num) << BITS) // den_lo)
    else:
        u_lo = (num << BITS) // den_lo
        u_hi = -(((-num) << BITS) // den_hi)

    # |u / S| <= 1/64, so |R_9| <= (1/64)^9 / 9 < 1/(144 * S) << 1 ULP.
    # Conservative +/- 6 ULPs absorbs all 4-term integer truncation errors.
    u2 = (u_lo * u_lo) >> BITS
    u3 = (u2 * u_lo) >> BITS
    u5 = (u3 * u2) >> BITS
    u7 = (u5 * u2) >> BITS
    lo = ATAN_LO[k] + u_lo - u3 // 3 + u5 // 5 - u7 // 7 - 6

    v2 = (u_hi * u_hi) >> BITS
    v3 = (v2 * u_hi) >> BITS
    v5 = (v3 * v2) >> BITS
    v7 = (v5 * v2) >> BITS
    hi = ATAN_HI[k] + u_hi - v3 // 3 + v5 // 5 - v7 // 7 + 6
    return (0 if lo < 0 else lo, hi)


def iv_atan_nonneg(a):
    """Exact bracket for atan(a) on non-negative interval a = (a0, a1)."""
    def pt(x):
        if x <= 0:
            return (0, 0)
        if x <= S:
            return atan_01_pt(x)
        # atan(x) = pi/2 - atan(1/x)
        inv_lo = (S << BITS) // x
        inv_hi = inv_lo + 1
        t_lo, _ = atan_01_pt(inv_lo)
        _, t_hi = atan_01_pt(inv_hi)
        return (IV_PI2[0] - t_hi, IV_PI2[1] - t_lo)

    lo, _ = pt(a[0])
    _, hi = pt(a[1])
    return (0 if lo < 0 else lo, hi)


def acos_pt(x):
    """Exact bracket (lo, hi) for acos(x / S) * S, for integer x in [-S, S]."""
    if x >= S:
        return (0, 0)
    if x <= -S:
        return IV_PI
    neg = x < 0
    ax = -x if neg else x
    rem = S * S - ax * ax
    s_lo = math.isqrt(rem)
    s_hi = s_lo if s_lo * s_lo == rem else s_lo + 1
    if ax >= INV_SQRT2_THRESH:
        r_lo = (s_lo << BITS) // ax
        r_hi = -(((-s_hi) << BITS) // ax)
        if r_hi <= S:
            a_lo, _ = atan_01_pt(r_lo)
            _, a_hi = atan_01_pt(r_hi)
        else:
            q_lo = (ax << BITS) // s_hi
            q_hi = -(((-ax) << BITS) // s_lo)
            t_lo, _ = atan_01_pt(q_lo)
            _, t_hi = atan_01_pt(q_hi)
            a_lo = IV_PI2[0] - t_hi
            a_hi = IV_PI2[1] - t_lo
    else:
        q_lo = (ax << BITS) // s_hi
        q_hi = -(((-ax) << BITS) // s_lo)
        t_lo, _ = atan_01_pt(q_lo)
        _, t_hi = atan_01_pt(q_hi)
        a_lo = IV_PI2[0] - t_hi
        a_hi = IV_PI2[1] - t_lo
    if neg:
        return (IV_PI[0] - a_hi, IV_PI[1] - a_lo)
    return (0 if a_lo < 0 else a_lo, a_hi)


def iv_acos(a):
    cl = -S if a[0] < -S else (S if a[0] > S else a[0])
    ch = -S if a[1] < -S else (S if a[1] > S else a[1])
    lo, _ = acos_pt(ch)
    _, hi = acos_pt(cl)
    return (lo, hi)


def cos_0_pi_pt(a):
    """Exact bracket for cos(a / S) * S on a in [0, PI_HI] via range reduction + Taylor."""
    if a <= 0:
        return (S, S)
    if a >= IV_PI[0]:
        return (-S, -S)
    # Reduce to [0, pi/2] using cos(pi - x) = -cos(x)
    if a > IV_PI2[1]:
        b_lo = IV_PI[0] - a
        b_hi = IV_PI[1] - a
        if b_lo < 0:
            b_lo = 0
        c_lo, _ = cos_0_pi_pt(b_hi)
        _, c_hi = cos_0_pi_pt(b_lo)
        return (-c_hi, -c_lo)
    # Now a in [0, pi/2]. Halve twice so t = a/4 <= pi/8 < 0.40.
    # cos(t) = 1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320 - t^10/3628800, |R_12| < 0.4^12/12! < 10^-13 < 100 ULPs.
    t_lo = a >> 2
    t_hi = (a + 3) >> 2

    def cos_small(t):
        t2 = (t * t) >> BITS
        t4 = (t2 * t2) >> BITS
        t6 = (t4 * t2) >> BITS
        t8 = (t4 * t4) >> BITS
        t10 = (t8 * t2) >> BITS
        return S - (t2 >> 1) + t4 // 24 - t6 // 720 + t8 // 40320 - t10 // 3628800

    # cos is decreasing on [0, pi/8]
    c_lo = cos_small(t_hi) - 128
    c_hi = cos_small(t_lo) + 128
    # Apply double-angle twice: cos(2x) = 2*cos(x)^2 - 1 (increasing on [0, 1])
    for _ in range(2):
        if c_lo < 0:
            c_lo = 0
        if c_hi > S:
            c_hi = S
        n_lo = ((c_lo * c_lo) >> (BITS - 1)) - S - 2
        n_hi = -((-(c_hi * c_hi)) >> (BITS - 1)) - S + 2
        c_lo, c_hi = n_lo, n_hi
    if c_lo < -S:
        c_lo = -S
    if c_hi > S:
        c_hi = S
    return (c_lo, c_hi)


IV_THETA = iv_acos(IV_COS)
IV_ALPHA = iv_div(IV_THETA, IV_2PI)
IV_PSI = iv_sub(IV_PI, IV_THETA)
IV_LIM2C = iv_sub(IV_PI, (IV_THETA[0] >> 1, (IV_THETA[1] + 1) >> 1))
IV_2PI_M_PSI = iv_sub(IV_2PI, IV_PSI)
IV_ONE_M_ALPHA = iv_sub((S, S), IV_ALPHA)
IV_OMEGA0 = iv_div(iv_sub(iv_mul((THREE_S, THREE_S), IV_THETA), IV_PI), IV_4PI)
IV_3_OVER_4PI = iv_div((THREE_S, THREE_S), IV_4PI)


# ============================================================================
# EXACT INTEGER INTERVAL CAP & WEDGE GEOMETRY (A, V, grad A, grad V)
# ============================================================================

def iv_Acap(d):
    d0, d1 = d
    if d0 >= S:
        return (0, 0)
    if d1 <= -S:
        return (S, S)
    c0 = -S if d0 < -S else d0
    c1 = S if d1 > S else d1
    return ((S - c1) >> 1, ((S - c0) + 1) >> 1)


def iv_Vcap(d):
    d0, d1 = d
    if d0 >= S:
        return (0, 0)
    if d1 <= -S:
        return (S, S)
    c0 = -S if d0 < -S else d0
    c1 = S if d1 > S else d1

    def eval_pt(x):
        # 1/2 - 3/4 x + 1/4 x^3
        x2_lo = (x * x) >> BITS
        x2_hi = x2_lo + 1
        if x >= 0:
            x3_lo = (x2_lo * x) >> BITS
            x3_hi = -(((-x2_hi) * x) >> BITS)
        else:
            x3_lo = (x2_hi * x) >> BITS
            x3_hi = -(((-x2_lo) * x) >> BITS)
        lo = HALF - ((3 * x + 3) >> 2) + (x3_lo >> 2)
        hi = HALF - ((3 * x) >> 2) + ((x3_hi + 3) >> 2)
        return (0 if lo < 0 else lo, S if hi > S else hi)

    lo, _ = eval_pt(c1)
    _, hi = eval_pt(c0)
    return (lo, hi)


_AV_CACHE = {}


def iv_AV_wedge_pt(d1, d2):
    """Exact interval brackets (A_iv, V_iv) for wedge at integer-scaled (d1, d2)."""
    if d1 >= S or d2 >= S:
        return (0, 0), (0, 0)
    if d1 <= -S and d2 <= -S:
        return (S, S), (S, S)
    if d1 <= -S:
        return iv_Acap((d2, d2)), iv_Vcap((d2, d2))
    if d2 <= -S:
        return iv_Acap((d1, d1)), iv_Vcap((d1, d1))
    key = (d1, d2)
    cached = _AV_CACHE.get(key)
    if cached is not None:
        return cached

    a1 = acos_pt(d1)
    a2 = acos_pt(d2)
    sum_a = (a1[0] + a2[0], a1[1] + a2[1])
    diff12 = (a1[0] - a2[1], a1[1] - a2[0])
    diff21 = (a2[0] - a1[1], a2[1] - a1[0])

    if sum_a[1] <= IV_PSI[0]:
        res = ((0, 0), (0, 0))
        _AV_CACHE[key] = res
        return res
    if diff12[0] >= IV_PSI[1]:
        res = (iv_Acap((d2, d2)), iv_Vcap((d2, d2)))
        _AV_CACHE[key] = res
        return res
    if diff21[0] >= IV_PSI[1]:
        res = (iv_Acap((d1, d1)), iv_Vcap((d1, d1)))
        _AV_CACHE[key] = res
        return res
    if sum_a[0] >= IV_2PI_M_PSI[1]:
        a_iv = iv_sub(iv_add(iv_Acap((d1, d1)), iv_Acap((d2, d2))), (S, S))
        v_iv = iv_sub(iv_add(iv_Vcap((d1, d1)), iv_Vcap((d2, d2))), (S, S))
        res = (
            (0 if a_iv[0] < 0 else a_iv[0], S if a_iv[1] > S else a_iv[1]),
            (0 if v_iv[0] < 0 else v_iv[0], S if v_iv[1] > S else v_iv[1]),
        )
        _AV_CACHE[key] = res
        return res

    id1 = (d1, d1)
    id2 = (d2, d2)
    xe1 = iv_div(iv_add(id2, iv_mul(id1, IV_COS)), IV_SIN)
    xe2 = iv_div(iv_add(id1, iv_mul(id2, IV_COS)), IV_SIN)
    om1 = iv_sub((S, S), iv_sqr(id1))
    om2 = iv_sub((S, S), iv_sqr(id2))
    r1 = iv_sqrt(om1)
    r2 = iv_sqrt(om2)
    re2 = iv_add(iv_sqr(id1), iv_sqr(xe1))
    ze = iv_sqrt(iv_sub((S, S), re2))

    # Guard against near-pole division
    if r1[0] <= (S >> 36) or r2[0] <= (S >> 36):
        ac1 = iv_Acap(id1)
        ac2 = iv_Acap(id2)
        vc1 = iv_Vcap(id1)
        vc2 = iv_Vcap(id2)
        alo = ac1[0] + ac2[0] - S
        vlo = vc1[0] + vc2[0] - S
        return (
            (0 if alo < 0 else alo, ac1[1] if ac1[1] < ac2[1] else ac2[1]),
            (0 if vlo < 0 else vlo, vc1[1] if vc1[1] < vc2[1] else vc2[1]),
        )

    ang1 = iv_acos(iv_div(xe1, r1))
    ang2 = iv_acos(iv_div(xe2, r2))
    phi_c = iv_acos(iv_div(iv_add(IV_COS, iv_mul(id1, id2)), iv_mul(r1, r2)))

    t1 = iv_mul(id1, ang1)
    t2 = iv_mul(id2, ang2)
    sigma = (
        (phi_c[0] - t1[1] - t2[1]) << 1,
        (phi_c[1] - t1[0] - t2[0]) << 1,
    )
    f1 = iv_sub(iv_mul(om1, ang1), iv_mul(xe1, ze))
    f2 = iv_sub(iv_mul(om2, ang2), iv_mul(xe2, ze))
    vol3 = iv_sub(iv_sub(sigma, iv_mul(id1, f1)), iv_mul(id2, f2))

    a_out = iv_div(sigma, IV_4PI)
    v_out = iv_div(vol3, IV_4PI)
    a0 = 0 if a_out[0] < 0 else a_out[0]
    a1_o = S if a_out[1] > S else a_out[1]
    v0 = 0 if v_out[0] < 0 else v_out[0]
    v1_o = S if v_out[1] > S else v_out[1]

    if re2[1] >= S:
        if sum_a[0] <= IV_PSI[1]:
            a0 = 0
            v0 = 0
        if diff12[1] >= IV_PSI[0]:
            ac = iv_Acap(id2)
            vc = iv_Vcap(id2)
            if ac[0] < a0:
                a0 = ac[0]
            if ac[1] > a1_o:
                a1_o = ac[1]
            if vc[0] < v0:
                v0 = vc[0]
            if vc[1] > v1_o:
                v1_o = vc[1]
        if diff21[1] >= IV_PSI[0]:
            ac = iv_Acap(id1)
            vc = iv_Vcap(id1)
            if ac[0] < a0:
                a0 = ac[0]
            if ac[1] > a1_o:
                a1_o = ac[1]
            if vc[0] < v0:
                v0 = vc[0]
            if vc[1] > v1_o:
                v1_o = vc[1]
        if sum_a[1] >= IV_2PI_M_PSI[0]:
            ac = iv_sub(iv_add(iv_Acap(id1), iv_Acap(id2)), (S, S))
            vc = iv_sub(iv_add(iv_Vcap(id1), iv_Vcap(id2)), (S, S))
            alo = 0 if ac[0] < 0 else ac[0]
            ahi = S if ac[1] > S else ac[1]
            vlo = 0 if vc[0] < 0 else vc[0]
            vhi = S if vc[1] > S else vc[1]
            if alo < a0:
                a0 = alo
            if ahi > a1_o:
                a1_o = ahi
            if vlo < v0:
                v0 = vlo
            if vhi > v1_o:
                v1_o = vhi

    res = ((a0, a1_o), (v0, v1_o))
    _AV_CACHE[key] = res
    return res


def iv_seg_area(r_iv, x_iv):
    """Exact interval for circular segment area g(R, x) = R^2 acos(x/R) - x sqrt(R^2 - x^2).
    Uses exact monotonicity: increasing in R >= 0, decreasing in x."""
    def pt_lo(r, x):
        if r <= 0 or x >= r:
            return 0
        if x <= -r:
            r2 = (r * r) >> BITS
            return (IV_PI[0] * r2) >> BITS
        ratio_hi = div_up(x, r)
        ang_lo, _ = acos_pt(ratio_hi)
        r2_lo = (r * r) >> BITS
        r2_hi = r2_lo + 1
        x2_lo = (x * x) >> BITS
        x2_hi = x2_lo + 1
        diff_hi = r2_hi - x2_lo
        diff_lo = r2_lo - x2_hi
        z_hi = sqrt_up(diff_hi) if diff_hi > 0 else 0
        z_lo = sqrt_dn(diff_lo) if diff_lo > 0 else 0
        xz_hi = mul_up(x, z_hi) if x >= 0 else mul_up(x, z_lo)
        res = mul_dn(r2_lo, ang_lo) - xz_hi
        return 0 if res < 0 else res

    def pt_hi(r, x):
        if r <= 0 or x >= r:
            return 0
        if x <= -r:
            r2 = -((-(r * r)) >> BITS)
            return -((-(IV_PI[1] * r2)) >> BITS)
        ratio_lo = div_dn(x, r)
        _, ang_hi = acos_pt(ratio_lo)
        r2_lo = (r * r) >> BITS
        r2_hi = r2_lo + 1
        x2_lo = (x * x) >> BITS
        x2_hi = x2_lo + 1
        diff_hi = r2_hi - x2_lo
        diff_lo = r2_lo - x2_hi
        z_hi = sqrt_up(diff_hi) if diff_hi > 0 else 0
        z_lo = sqrt_dn(diff_lo) if diff_lo > 0 else 0
        xz_lo = mul_dn(x, z_lo) if x >= 0 else mul_dn(x, z_hi)
        return mul_up(r2_hi, ang_hi) - xz_lo

    return (pt_lo(r_iv[0], x_iv[1]), pt_hi(r_iv[1], x_iv[0]))


def iv_grad_A_box(u0, u1, v0, v1):
    """Unconditionally sound interval enclosure of (dA/du, dA/dv) on [u0, u1] x [v0, v1]."""
    if u0 >= S or v0 >= S:
        return (0, 0), (0, 0)
    if u1 <= -S and v1 <= -S:
        return (0, 0), (0, 0)
    if u1 <= -S and v0 >= -S and v1 <= S:
        return (0, 0), (-HALF, -HALF)
    if v1 <= -S and u0 >= -S and u1 <= S:
        return (-HALF, -HALF), (0, 0)

    strad_u = (u0 < -S < u1) or (u0 < S < u1)
    strad_v = (v0 < -S < v1) or (v0 < S < v1)
    cu0 = -S if u0 < -S else (S if u0 > S else u0)
    cu1 = -S if u1 < -S else (S if u1 > S else u1)
    cv0 = -S if v0 < -S else (S if v0 > S else v0)
    cv1 = -S if v1 < -S else (S if v1 > S else v1)

    if not strad_u and not strad_v:
        a1_lo, _ = acos_pt(cu1)
        _, a1_hi = acos_pt(cu0)
        a2_lo, _ = acos_pt(cv1)
        _, a2_hi = acos_pt(cv0)
        if a1_hi + a2_hi <= IV_PSI[0]:
            return (0, 0), (0, 0)
        if a1_lo - a2_hi >= IV_PSI[1]:
            return (0, 0), (-HALF, -HALF)
        if a2_lo - a1_hi >= IV_PSI[1]:
            return (-HALF, -HALF), (0, 0)
        if a1_lo + a2_lo >= IV_2PI_M_PSI[1]:
            return (-HALF, -HALF), (-HALF, -HALF)

    def get_ang_iv(x_iv, c0, c1, strad):
        if strad or c0 <= -S + (S >> 34) or c1 >= S - (S >> 34):
            return (-HALF, 0)
        if c0 >= 0:
            r_lo = sqrt_dn(S - mul_up(c1, c1))
            r_hi = sqrt_up(S - mul_dn(c0, c0))
        elif c1 <= 0:
            r_lo = sqrt_dn(S - mul_up(c0, c0))
            r_hi = sqrt_up(S - mul_dn(c1, c1))
        else:
            m = -c0 if -c0 > c1 else c1
            r_lo = sqrt_dn(S - mul_up(m, m))
            r_hi = S
        if r_lo <= (S >> 34):
            return (-HALF, 0)
        ratio = iv_div(x_iv, (r_lo, r_hi))
        ang = iv_acos(ratio)
        g = iv_div(ang, IV_2PI)
        return (-g[1], -g[0])

    xe1 = iv_div(iv_add((cv0, cv1), iv_mul((cu0, cu1), IV_COS)), IV_SIN)
    xe2 = iv_div(iv_add((cu0, cu1), iv_mul((cv0, cv1), IV_COS)), IV_SIN)
    return get_ang_iv(xe1, cu0, cu1, strad_u), get_ang_iv(xe2, cv0, cv1, strad_v)


def iv_grad_V_box(d0, d1, v0, v1):
    """Unconditionally sound interval enclosure of (dV/dd1, dV/dd2) on [d0, d1] x [v0, v1], d0 >= 0."""
    r1_lo = sqrt_dn(S - mul_up(d1, d1))
    r1_hi = sqrt_up(S - mul_dn(d0, d0))
    if v0 >= 0:
        r2_lo = sqrt_dn(S - mul_up(v1, v1))
        r2_hi = sqrt_up(S - mul_dn(v0, v0))
    elif v1 <= 0:
        r2_lo = sqrt_dn(S - mul_up(v0, v0))
        r2_hi = sqrt_up(S - mul_dn(v1, v1))
    else:
        m = -v0 if -v0 > v1 else v1
        r2_lo = sqrt_dn(S - mul_up(m, m))
        r2_hi = S

    xe1 = iv_div(iv_add((v0, v1), iv_mul((d0, d1), IV_COS)), IV_SIN)
    xe2 = iv_div(iv_add((d0, d1), iv_mul((v0, v1), IV_COS)), IV_SIN)
    f1 = iv_seg_area((r1_lo, r1_hi), xe1)
    f2 = iv_seg_area((r2_lo, r2_hi), xe2)
    g1 = iv_mul(IV_3_OVER_4PI, f1)
    g2 = iv_mul(IV_3_OVER_4PI, f2)
    return (-g1[1], -g1[0]), (-g2[1], -g2[0])


# ============================================================================
# THEOREM A: CONTINUOUS FUBINI EDGE-CHARGING
# ============================================================================

def iv_a_min(r_iv):
    """Exact interval for a_min(r) on r_iv = (r0, r1) in [0, 1]. Decreasing in r."""
    def eval_pt(x):
        if x <= 0:
            return IV_ALPHA
        if x >= S:
            return (0, 0)
        ix = (x, x)
        s = iv_sqrt(iv_sub((S, S), iv_sqr(ix)))
        arg_b = iv_div(s, iv_mul(ix, IV_COS_PA))
        beta = iv_mul(iv_mul((TWO_S, TWO_S), ix), iv_mul(IV_SIN_PA, iv_atan_nonneg(arg_b)))
        th = iv_mul((TWO_S, TWO_S), iv_atan_nonneg(iv_mul(IV_TAN_PA, s)))
        num = iv_sub(iv_mul((TWO_S, TWO_S), th), iv_mul((TWO_S, TWO_S), beta))
        res = iv_div(num, IV_4PI)
        return (0 if res[0] < 0 else res[0], res[1])

    lo, _ = eval_pt(r_iv[1])
    _, hi = eval_pt(r_iv[0])
    return (lo, hi)


def certify_max_chord_per_area(r_in_iv, r_out_iv, n_bins):
    mx = 0
    r_in_hi = r_in_iv[1]
    r_out_lo = r_out_iv[0]
    if r_out_lo <= 0:
        raise ValueError("r_out_lo must be positive")
    r_in_sq_hi = mul_up(r_in_hi, r_in_hi)
    for i in range(n_bins):
        h0 = (r_in_hi * i) // n_bins
        h1 = r_in_hi if i + 1 == n_bins else -(((-r_in_hi) * (i + 1)) // n_bins)
        num_hi = sqrt_up(r_in_sq_hi - mul_dn(h0, h0)) << 1
        den_lo = iv_a_min((div_up(h1, r_out_lo), div_up(h1, r_out_lo)))[0]
        if den_lo <= 0:
            raise ValueError("a_min denominator vanished")
        hi = div_up(num_hi, den_lo)
        if hi > mx:
            mx = hi
    return mx


def certify_theorem_A(cfg):
    d = iv_rat(cfg["d_num"], cfg["d_den"])
    rv = iv_rat(cfg["Rv_num"], cfg["Rv_den"])
    g5 = iv_rat(cfg["g5_num"], cfg["g5_den"])
    n_chord = cfg["N_chord"]

    if (rv[1] << 1) >= d[0]:
        raise ValueError("Theorem A failed: 2*Rv >= d")
    r_big = iv_sub(iv_mul(IV_SQRT2_3, d), rv)
    if r_big[0] <= rv[1]:
        raise ValueError("Theorem A failed: R_big <= Rv")

    check_g5 = iv_add(IV_ALPHA, iv_mul((S * 5, S * 5), iv_a_min(g5)))
    if check_g5[0] <= S:
        raise ValueError("Theorem A failed: alpha + 5*a_min(g5) <= 1")

    m_v_hi = certify_max_chord_per_area(rv, r_big, n_chord)
    loss_per_v = iv_mul(iv_sub((S, S), IV_OMEGA0), (0, m_v_hi))
    edge_rem = iv_mul((S * 6, S * 6), iv_sub((S, S), (d[0] << 1, d[1] << 1)))
    l_good = iv_sub(edge_rem, iv_mul((FOUR_S, FOUR_S), loss_per_v))
    if l_good[0] <= 0:
        raise ValueError("Theorem A failed: L_good <= 0")

    r_prime = iv_mul(iv_div(IV_SQRT2, (THREE_S, THREE_S)), rv)
    rho = iv_mul(g5, r_prime)
    r_x = iv_mul(iv_div(IV_SQRT2, (THREE_S, THREE_S)), iv_sub(rv, rho))
    if r_x[0] <= rho[1]:
        raise ValueError("Theorem A failed: Rx <= rho")

    m_rho_hi = certify_max_chord_per_area(rho, r_x, n_chord)
    v_t = iv_div(IV_SQRT2, (S * 12, S * 12))
    v_ball = iv_mul(iv_div(IV_4PI, (THREE_S, THREE_S)), iv_mul(rho, iv_sqr(rho)))
    c_glob = iv_div(iv_mul(l_good, v_ball), iv_mul((m_rho_hi, m_rho_hi), v_t))
    if c_glob[0] <= 0:
        raise ValueError("Theorem A failed: C_global <= 0")
    return c_glob[0]


# ============================================================================
# THEOREMS B1 & B2: delta_infty(inf, 1) AND delta_infty(inf, 2)
# ============================================================================

def caps_upper_greedy(c_caps, s_rem_hi, a_max_hi):
    if c_caps == 0 or s_rem_hi <= 0 or a_max_hi <= 0:
        return 0
    if a_max_hi > HALF:
        a_max_hi = HALF
    slope_hi = 3 * a_max_hi - (mul_dn(a_max_hi, a_max_hi) << 1)
    lin_bound = mul_up(s_rem_hi, slope_hi)
    if c_caps == 1:
        a1 = s_rem_hi if s_rem_hi < a_max_hi else a_max_hi
        d1_lo = S - (a1 << 1)
        if d1_lo < 0:
            d1_lo = 0
        v1 = iv_Vcap((d1_lo, d1_lo))[1]
        return lin_bound if lin_bound < v1 else v1
    if a_max_hi > 0 and s_rem_hi < a_max_hi * 1000:
        q = s_rem_hi // a_max_hi
        if c_caps > 0 and q >= c_caps:
            d_lo = S - (a_max_hi << 1)
            if d_lo < 0:
                d_lo = 0
            vq = c_caps * iv_Vcap((d_lo, d_lo))[1]
            return lin_bound if lin_bound < vq else vq
        r_hi = s_rem_hi - q * a_max_hi
        if r_hi < 0:
            r_hi = 0
        if r_hi <= a_max_hi:
            d_lo = S - (a_max_hi << 1)
            if d_lo < 0:
                d_lo = 0
            va = iv_Vcap((d_lo, d_lo))[1]
            dr_lo = S - (r_hi << 1)
            if dr_lo < 0:
                dr_lo = 0
            vr = iv_Vcap((dr_lo, dr_lo))[1] if r_hi > 0 else 0
            tot = q * va + vr
            return lin_bound if lin_bound < tot else tot
    return lin_bound


def caps_upper_tight(c_caps, s_rem_hi, a_max_hi, n_bins=32):
    g = caps_upper_greedy(c_caps, s_rem_hi, a_max_hi)
    if c_caps == 0 or c_caps == 1 or s_rem_hi <= a_max_hi:
        return g
    top = a_max_hi if a_max_hi < s_rem_hi else s_rem_hi
    best = 0
    for b in range(n_bins):
        a1_lo = (top * b) // n_bins
        a1_hi = top if b + 1 == n_bins else -(((-top) * (b + 1)) // n_bins)
        d1_lo = S - (a1_hi << 1)
        if d1_lo < 0:
            d1_lo = 0
        v1_hi = iv_Vcap((d1_lo, d1_lo))[1]
        rem_hi = s_rem_hi - a1_lo
        if rem_hi < 0:
            rem_hi = 0
        d1_hi = S - (a1_lo << 1)
        if d1_hi > S:
            d1_hi = S
        a1_min_lo = acos_pt(d1_hi)[0]
        a2_hi = IV_LIM2C[1] - a1_min_lo
        if a2_hi < 0:
            a2_hi = 0
        if a2_hi > IV_PI2[1]:
            a2_hi = IV_PI2[1]
        cos_a2_lo = cos_0_pi_pt(a2_hi)[0]
        a2_cap_hi = ((S - cos_a2_lo) + 1) >> 1
        a2_max = a1_hi
        if a_max_hi < a2_max:
            a2_max = a_max_hi
        if a2_cap_hi < a2_max:
            a2_max = a2_cap_hi
        c_rem = -1 if c_caps < 0 else c_caps - 1
        tot = v1_hi + caps_upper_greedy(c_rem, rem_hi, a2_max)
        if tot > best:
            best = tot
    return g if g < best else best


def certify_theorem_B1():
    v_inf1 = IV_ALPHA[1] + caps_upper_tight(-1, IV_ONE_M_ALPHA[1], HALF, 128)
    d_inf1 = S - v_inf1
    if d_inf1 <= 0:
        raise ValueError("Theorem B1 failed")
    return d_inf1


def certify_theorem_B2(d_inf1, target_num, target_den):
    target_delta = div_up(target_num * S, target_den * S)
    target_v = S - target_delta
    fixed_rhos = [iv_rat(78, 100)[0], iv_rat(58, 100)[0], iv_rat(42, 100)[0],
                  iv_rat(28, 100)[0], iv_rat(17, 100)[0], iv_rat(9, 100)[0], iv_rat(4, 100)[0]]

    # 2D B&B on (d, s) in [0, 1] x [-1, 1]
    stk = [(0, S, -S, S)]
    nodes = 0
    max_nodes = 20000
    while stk:
        dlo, dhi, slo, shi = stk.pop()
        nodes += 1
        if nodes > max_nodes:
            raise ValueError("Theorem B2 exceeded max_nodes")
        if slo > 0:
            r3_lo = mul_dn(slo, mul_dn(slo, slo))
            if mul_dn(r3_lo, d_inf1) >= target_delta:
                continue
        a1_lo = iv_AV_wedge_pt(dhi, -slo)[0][0]
        s_rem_hi = IV_ONE_M_ALPHA[1] - a1_lo
        if s_rem_hi < 0:
            continue
        v_w_hi = iv_AV_wedge_pt(dlo, -shi)[1][1]
        sum_v_hi = IV_ALPHA[1] + v_w_hi
        if sum_v_hi + caps_upper_greedy(-1, s_rem_hi, HALF) <= target_v:
            continue

        # Tighten A_max_cap over multi-radius spheres
        a_max_cap = HALF if HALF < s_rem_hi else s_rem_hi
        rhos = list(fixed_rhos)
        if slo > (S >> 12) and slo < S:
            rhos.append(slo)
        if dhi > (S >> 12) and dhi < S:
            rhos.append(dhi)
        pruned = False
        for rho in rhos:
            a_r_lo = iv_AV_wedge_pt(div_up(dhi, rho), div_up(-slo, rho))[0][0]
            rem_hi = IV_ONE_M_ALPHA[1] - a_r_lo
            if rem_hi < 0:
                pruned = True
                break
            if rem_hi < HALF:
                t_lo = S - (rem_hi << 1)
                if t_lo < 0:
                    t_lo = 0
                dc_min = mul_dn(rho, t_lo)
                ac_hi = ((S - dc_min) + 1) >> 1
                if ac_hi < a_max_cap:
                    a_max_cap = ac_hi
        if pruned:
            continue
        if slo > (S >> 18) and dhi < slo:
            amin_lo = acos_pt(div_up(dhi, slo))[0]
            ac_lim_hi = IV_LIM2C[1] - amin_lo
            if ac_lim_hi < 0:
                ac_lim_hi = 0
            if ac_lim_hi > IV_PI2[1]:
                ac_lim_hi = IV_PI2[1]
            dc_min = mul_dn(slo, cos_0_pi_pt(ac_lim_hi)[0])
            ac_hi = ((S - dc_min) + 1) >> 1
            if ac_hi < a_max_cap:
                a_max_cap = ac_hi
        if sum_v_hi + caps_upper_greedy(-1, s_rem_hi, a_max_cap) <= target_v:
            continue
        if sum_v_hi + caps_upper_tight(-1, s_rem_hi, a_max_cap, 32) <= target_v:
            continue
        # Split
        if (dhi - dlo) >= (shi - slo):
            mid = (dlo + dhi) >> 1
            stk.append((dlo, mid, slo, shi))
            stk.append((mid, dhi, slo, shi))
        else:
            mid = (slo + shi) >> 1
            stk.append((dlo, dhi, slo, mid))
            stk.append((dlo, dhi, mid, shi))
    return target_delta, nodes


# ============================================================================
# UNIFIED TREE VERIFIER FOR THEOREMS B3 (2,3), B4 (1,4), B5 (0,5)
# ============================================================================

def verify_2d_box_mvt_exact(d0, d1, s0, s1, act_rhos, act_lams, act_w_hi, target_t_lo, max_nodes=400):
    """Certify max_{(d,s) in [d0,d1]x[s0,s1]} (V(d,-s) - sum lam_k A(d/rho_k,-s/rho_k)) <= target_t_lo."""
    stk = [(d0, d1, s0, s1)]
    nodes = 0
    k_len = len(act_rhos)
    while stk:
        x0, x1, y0, y1 = stk.pop()
        nodes += 1
        if nodes > max_nodes:
            raise ValueError("MVT 2D B&B exceeded max_nodes")
        # 1. Fast monotone check
        v_hi = iv_AV_wedge_pt(x0, -y1)[1][1]
        sum_la_lo = 0
        for idx in range(k_len):
            rho = act_rhos[idx]
            if x1 >= rho or -y0 >= rho:
                continue
            if y0 >= rho:
                # Cap in x1 only: A = (1 - x1/rho)/2
                u1 = -(((-x1) << BITS) // rho)
                if u1 < S:
                    sum_la_lo += (act_lams[idx] * ((S - u1) >> 1)) >> BITS
            else:
                a_lo = iv_AV_wedge_pt(-(((-x1) << BITS) // rho), -((y0 << BITS) // rho))[0][0]
                sum_la_lo += (act_lams[idx] * a_lo) >> BITS
        if v_hi - sum_la_lo <= target_t_lo:
            continue
        # 2. Mean-Value Theorem check
        dm = (x0 + x1) >> 1
        sm = (y0 + y1) >> 1
        hd = (x1 - dm) if (x1 - dm) >= (dm - x0) else (dm - x0)
        hs = (y1 - sm) if (y1 - sm) >= (sm - y0) else (sm - y0)

        fm_hi = iv_AV_wedge_pt(dm, -sm)[1][1]
        for idx in range(k_len):
            rho = act_rhos[idx]
            if dm >= rho or -sm >= rho:
                continue
            if sm >= rho:
                um = -(((-dm) << BITS) // rho)
                if um < S:
                    fm_hi -= (act_lams[idx] * ((S - um) >> 1)) >> BITS
            else:
                am_lo = iv_AV_wedge_pt(-(((-dm) << BITS) // rho), -((sm << BITS) // rho))[0][0]
                fm_hi -= (act_lams[idx] * am_lo) >> BITS

        gvd, gvv = iv_grad_V_box(x0, x1, -y1, -y0)
        dfd_lo, dfd_hi = gvd[0], gvd[1]
        dfs_lo, dfs_hi = -gvv[1], -gvv[0]
        for idx in range(k_len):
            rho = act_rhos[idx]
            if x0 >= rho or -y1 >= rho:
                continue
            w_hi = act_w_hi[idx]
            if y0 >= rho and x1 <= rho:
                # Pure cap in d on entire box: dA/du = -1/2, dA/dv = 0
                half_w = w_hi >> 1
                dfd_lo += half_w
                dfd_hi += half_w + 1
                continue
            u0 = (x0 << BITS) // rho
            u1 = -(((-x1) << BITS) // rho)
            v0 = ((-y1) << BITS) // rho
            v1 = -((y0 << BITS) // rho)
            ga1, ga2 = iv_grad_A_box(u0, u1, v0, v1)
            dfd_lo -= (w_hi * ga1[1]) >> BITS
            dfd_hi -= (w_hi * ga1[0]) >> BITS
            dfs_lo += (w_hi * ga2[0]) >> BITS
            dfs_hi += -(((-w_hi) * ga2[1]) >> BITS)
        md = -dfd_lo if -dfd_lo > dfd_hi else dfd_hi
        ms = -dfs_lo if -dfs_lo > dfs_hi else dfs_hi
        ed = -(((-md) * hd) >> BITS)
        es = -(((-ms) * hs) >> BITS)
        if fm_hi + ed + es <= target_t_lo:
            continue
        if ed >= es:
            stk.append((x0, dm, y0, y1))
            stk.append((dm, x1, y0, y1))
        else:
            stk.append((x0, x1, y0, sm))
            stk.append((x0, x1, sm, y1))
    return nodes


def verify_cap_exact(c0, c1, act_rhos, act_lams, target_tc_lo):
    """By convexity of V_cap - sum lam_k A_cap on intervals avoiding rhos, check endpoints + rhos."""
    pts = [c0, c1]
    for rho in act_rhos:
        if c0 < rho < c1:
            pts.append(rho)
    for d in pts:
        v_hi = iv_Vcap((d, d))[1]
        sum_la_lo = 0
        for rho, lam in zip(act_rhos, act_lams):
            if d < rho:
                a_lo = iv_Acap((div_up(d, rho), div_up(d, rho)))[0]
                sum_la_lo += mul_dn(lam, a_lo)
        if v_hi - sum_la_lo > target_tc_lo:
            raise ValueError("1D cap exact convexity check failed")


def verify_cap_wedge_theorem(cert, thm_cfg, child_delta_lo):
    box_den = cert["box_den"]
    lam_scale = cert["lam_scale"]
    rho_den = cert["rho_den"]
    rho_nums = cert["rho_nums"]
    # Exact scaled rhos (all power-of-2 denominators: rho_den = 32, box_den = 4096 -> EXACT in S = 2^50!)
    if (S % box_den) != 0 or (S % rho_den) != 0:
        raise ValueError("box_den and rho_den must divide S = 2^50")
    b_unit = S // box_den
    r_unit = S // rho_den
    rhos_s = [n * r_unit for n in rho_nums]

    n_caps = thm_cfg["n_caps"]
    n_wedges = thm_cfg["n_wedges"]
    r_cut_num = thm_cfg["r_cut_num"]
    target_num = thm_cfg["delta_num"]
    target_den = thm_cfg["delta_den"]
    target_delta = div_up(target_num * S, target_den * S)
    target_v = S - target_delta

    # Branch 1 (recursion): if any wedge has s_i > r_cut, deficit >= r_cut^3 * child_delta_lo
    r_cut_s = r_cut_num * b_unit
    r_cut_3_lo = mul_dn(r_cut_s, mul_dn(r_cut_s, r_cut_s))
    branch1_lo = mul_dn(r_cut_3_lo, child_delta_lo)
    if branch1_lo < target_delta:
        raise ValueError("Branch 1 recursion bound failed: r_cut^3 * child_delta < target_delta")

    # Branch 2: walk entire partition tree from root
    stats = {"leaves": 0, "lp": 0, "2cap": 0, "m": 0, "a": 0, "nodes_2d": 0}

    def check_node(node, caps, ws):
        t = node["t"]
        if t == "sc":
            b = tuple(node["b"])
            mid = node["mid"]
            if b not in caps or not (b[0] < mid < b[1]):
                raise ValueError("Invalid cap split node")
            b_l = (b[0], mid)
            b_r = (mid, b[1])
            others = [x for x in caps if x != b]
            k = n_caps - len(others)
            ch = node["ch"]
            if len(ch) != k + 1:
                raise ValueError("Incomplete cap split children")
            for j in range(k + 1):
                ncaps = tuple(sorted(others + [b_l] * j + [b_r] * (k - j)))
                check_node(ch[j], ncaps, ws)
            return

        if t == "sw":
            b = tuple(node["b"])
            dim = node["dim"]
            mid = node["mid"]
            if b not in ws:
                raise ValueError("Invalid wedge split box")
            if dim == 0:
                if not (b[0] < mid < b[1]):
                    raise ValueError("Invalid wedge d-split midpoint")
                b_l = (b[0], mid, b[2], b[3])
                b_r = (mid, b[1], b[2], b[3])
            elif dim == 1:
                if not (b[2] < mid < b[3]):
                    raise ValueError("Invalid wedge s-split midpoint")
                b_l = (b[0], b[1], b[2], mid)
                b_r = (b[0], b[1], mid, b[3])
            else:
                raise ValueError("Invalid wedge split dim")
            others = [x for x in ws if x != b]
            k = n_wedges - len(others)
            ch = node["ch"]
            if len(ch) != k + 1:
                raise ValueError("Incomplete wedge split children")
            for j in range(k + 1):
                nws = tuple(sorted(others + [b_l] * j + [b_r] * (k - j)))
                check_node(ch[j], caps, nws)
            return

        stats["leaves"] += 1
        if t == "2cc":
            i, j = node["p"]
            if not (0 <= i < j < n_caps):
                raise ValueError("Invalid 2cc pair")
            a1_lo = acos_pt(caps[i][1] * b_unit)[0]
            a2_lo = acos_pt(caps[j][1] * b_unit)[0]
            if a1_lo + a2_lo <= IV_LIM2C[1]:
                raise ValueError("2cc exclusion check failed")
            stats["2cap"] += 1
            return

        if t == "2cw":
            ci, wi = node["p"]
            if not (0 <= ci < n_caps and 0 <= wi < n_wedges):
                raise ValueError("Invalid 2cw pair")
            chi = caps[ci][1] * b_unit
            dhi = ws[wi][1] * b_unit
            slo = ws[wi][2] * b_unit
            if slo <= 0 or chi >= slo or dhi >= slo:
                raise ValueError("2cw geometric precondition failed")
            a1_lo = acos_pt(div_up(chi, slo))[0]
            a2_lo = acos_pt(div_up(dhi, slo))[0]
            if a1_lo + a2_lo <= IV_LIM2C[1]:
                raise ValueError("2cw exclusion check failed")
            stats["2cap"] += 1
            return

        if t == "2ww":
            i, j = node["p"]
            if not (0 <= i < j < n_wedges):
                raise ValueError("Invalid 2ww pair")
            rho_lo = (ws[i][2] if ws[i][2] < ws[j][2] else ws[j][2]) * b_unit
            dhi1 = ws[i][1] * b_unit
            dhi2 = ws[j][1] * b_unit
            if rho_lo <= 0 or dhi1 >= rho_lo or dhi2 >= rho_lo:
                raise ValueError("2ww geometric precondition failed")
            a1_lo = acos_pt(div_up(dhi1, rho_lo))[0]
            a2_lo = acos_pt(div_up(dhi2, rho_lo))[0]
            if a1_lo + a2_lo <= IV_LIM2C[1]:
                raise ValueError("2ww exclusion check failed")
            stats["2cap"] += 1
            return

        if t == "m":
            v_hi = IV_ALPHA[1]
            for c in caps:
                v_hi += iv_Vcap((c[0] * b_unit, c[0] * b_unit))[1]
            for w in ws:
                v_hi += iv_AV_wedge_pt(w[0] * b_unit, -w[3] * b_unit)[1][1]
            if v_hi > target_v:
                raise ValueError("Monotone volume bound check failed")
            stats["m"] += 1
            return

        if t == "a":
            m_idx = node["r"]
            if not (0 <= m_idx < len(rhos_s)):
                raise ValueError("Invalid area_infeas radius index")
            rho = rhos_s[m_idx]
            a_lo_sum = 0
            for c in caps:
                d_hi = c[1] * b_unit
                if d_hi < rho:
                    a_lo_sum += iv_Acap((div_up(d_hi, rho), div_up(d_hi, rho)))[0]
            for w in ws:
                a_lo_sum += iv_AV_wedge_pt(div_up(w[1] * b_unit, rho), div_up(-w[2] * b_unit, rho))[0][0]
            if a_lo_sum <= IV_ONE_M_ALPHA[1]:
                raise ValueError("Area infeasibility check failed")
            stats["a"] += 1
            return

        if t == "lp":
            ucaps = []
            c_cnts = []
            for c in caps:
                if c in ucaps:
                    c_cnts[ucaps.index(c)] += 1
                else:
                    ucaps.append(c)
                    c_cnts.append(1)
            uws = []
            w_cnts = []
            for w in ws:
                if w in uws:
                    w_cnts[uws.index(w)] += 1
                else:
                    uws.append(w)
                    w_cnts.append(1)
            tc_list = node["tc"]
            tw_list = node["tw"]
            if len(tc_list) != len(ucaps) or len(tw_list) != len(uws):
                raise ValueError("LP ts count mismatch")

            act_rhos = []
            act_lams_lo = []
            act_w_hi = []
            sum_lam_hi = 0
            for m_idx, li in node["l"]:
                if li < 0 or not (0 <= m_idx < len(rhos_s)):
                    raise ValueError("Invalid LP multiplier")
                if li == 0:
                    continue
                rho = rhos_s[m_idx]
                lam_lo = (li << BITS) // lam_scale
                lam_hi = -(((-li) << BITS) // lam_scale)
                act_rhos.append(rho)
                act_lams_lo.append(lam_lo)
                act_w_hi.append(div_up(lam_hi, rho))
                sum_lam_hi += lam_hi

            # Check global LP budget: alpha_hi + (1-alpha)_hi * sum_lam_hi + sum c_i * tc_hi + sum w_i * tw_hi <= target_v
            tot_hi = IV_ALPHA[1] + mul_up(IV_ONE_M_ALPHA[1], sum_lam_hi)
            tc_s_lo = []
            for idx, tc_int in enumerate(tc_list):
                tc_lo = (tc_int << BITS) // lam_scale
                tc_hi = -(((-tc_int) << BITS) // lam_scale)
                tc_s_lo.append(tc_lo)
                tot_hi += c_cnts[idx] * tc_hi
            tw_s_lo = []
            for idx, tw_int in enumerate(tw_list):
                tw_lo = (tw_int << BITS) // lam_scale
                tw_hi = -(((-tw_int) << BITS) // lam_scale)
                tw_s_lo.append(tw_lo)
                tot_hi += w_cnts[idx] * tw_hi
            if tot_hi > target_v:
                raise ValueError("LP dual budget check failed")

            # Verify each unique cap (exact convexity) and each unique wedge (MVT 2D B&B)
            for idx, c in enumerate(ucaps):
                verify_cap_exact(c[0] * b_unit, c[1] * b_unit, act_rhos, act_lams_lo, tc_s_lo[idx])
            for idx, w in enumerate(uws):
                nd = verify_2d_box_mvt_exact(
                    w[0] * b_unit, w[1] * b_unit, w[2] * b_unit, w[3] * b_unit,
                    act_rhos, act_lams_lo, act_w_hi, tw_s_lo[idx], max_nodes=400
                )
                stats["nodes_2d"] += nd
            stats["lp"] += 1
            return

        raise ValueError("Unknown tree node type: " + str(t))

    root_caps = ((0, box_den),) * n_caps
    root_ws = ((0, box_den, -box_den, r_cut_num),) * n_wedges
    _AV_CACHE.clear()
    check_node(thm_cfg["tree"], root_caps, root_ws)
    return target_delta, stats


# ============================================================================
# PLANTED-ERROR NEGATIVE CONTROLS (8/8 MUST FAIL)
# ============================================================================

def _find_first_leaf(node, kind):
    if node["t"] == kind:
        return node
    if "ch" in node:
        for ch in node["ch"]:
            found = _find_first_leaf(ch, kind)
            if found is not None:
                return found
    return None


def run_negative_controls(cert, d_inf1, d_23, d_14):
    controls = []

    # NC1: Inflate Theorem A g5 so alpha + 5*a_min(g5) <= 1
    def nc1():
        bad_a = dict(cert["theorem_A"])
        bad_a["g5_num"] = bad_a["g5_num"] + 100
        certify_theorem_A(bad_a)
    controls.append(("NC1_theoremA_g5_too_large", nc1))

    # NC2: Inflate Theorem B2 target to impossible 3/20 = 0.15
    def nc2():
        certify_theorem_B2(d_inf1, 3, 20)
    controls.append(("NC2_theoremB2_impossible_target", nc2))

    # NC3: Shrink B3 r_cut_num so r23^3 * d_inf2 < delta_23
    def nc3():
        bad_b3 = dict(cert["theorem_B3"])
        bad_b3["r_cut_num"] = 2000
        verify_cap_wedge_theorem(cert, bad_b3, iv_rat(7, 125)[0])
    controls.append(("NC3_B3_recursion_rcut_too_small", nc3))

    # NC4: Drop one child from root split of B5 (incomplete cover!)
    def nc4():
        bad_b5 = dict(cert["theorem_B5"])
        bad_tree = dict(bad_b5["tree"])
        bad_tree["ch"] = list(bad_tree["ch"][:-1])
        bad_b5["tree"] = bad_tree
        verify_cap_wedge_theorem(cert, bad_b5, d_14)
    controls.append(("NC4_B5_dropped_split_child", nc4))

    # NC5: Bogus 2cc exclusion on root of B3 (acos(1)+acos(1)=0 <= lim2c!)
    def nc5():
        bad_b3 = dict(cert["theorem_B3"])
        bad_b3["tree"] = {"t": "2cc", "p": [0, 1]}
        verify_cap_wedge_theorem(cert, bad_b3, iv_rat(7, 125)[0])
    controls.append(("NC5_B3_bogus_2cap_exclusion", nc5))

    # NC6: Lower first LP leaf's tw in B5 so MVT 2D B&B fails (in-place mutate + restore)
    def nc6():
        leaf = _find_first_leaf(cert["theorem_B5"]["tree"], "lp")
        if leaf is None:
            raise RuntimeError("No LP leaf found")
        orig = leaf["tw"][0]
        leaf["tw"][0] = orig - 50000000
        try:
            verify_cap_wedge_theorem(cert, cert["theorem_B5"], d_14)
        finally:
            leaf["tw"][0] = orig
    controls.append(("NC6_B5_lp_tw_too_tight", nc6))

    # NC7: Negative LP multiplier on first LP leaf in B5 (in-place mutate + restore)
    def nc7():
        leaf = _find_first_leaf(cert["theorem_B5"]["tree"], "lp")
        if leaf is None:
            raise RuntimeError("No LP leaf found")
        leaf["l"].append([0, -1])
        try:
            verify_cap_wedge_theorem(cert, cert["theorem_B5"], d_14)
        finally:
            leaf["l"].pop()
    controls.append(("NC7_B5_negative_lp_multiplier", nc7))

    # NC8: Inflate B5 target delta_num so budget fails
    def nc8():
        bad_b5 = dict(cert["theorem_B5"])
        bad_b5["delta_num"] = bad_b5["delta_num"] + 50
        verify_cap_wedge_theorem(cert, bad_b5, d_14)
    controls.append(("NC8_B5_inflated_delta_target", nc8))

    passed = 0
    for name, fn in controls:
        failed_as_expected = False
        try:
            fn()
        except ValueError:
            failed_as_expected = True
        if not failed_as_expected:
            raise RuntimeError("NEGATIVE CONTROL DID NOT FAIL: " + name)
        passed += 1
    return passed, len(controls)


# ============================================================================
# EXACT DECIMAL FORMATTING (ZERO FLOATS!)
# ============================================================================

def fmt_scaled_dn(val, digits=12):
    """Format integer val/S rounded DOWN to `digits` decimal places, zero floats."""
    scale10 = 10 ** digits
    n = (val * scale10) // S
    whole = n // scale10
    frac = n % scale10
    return str(whole) + "." + str(frac).zfill(digits)


def fmt_scaled_up(val, digits=12):
    """Format integer val/S rounded UP to `digits` decimal places, zero floats."""
    scale10 = 10 ** digits
    n = -(((-val) * scale10) // S)
    whole = n // scale10
    frac = n % scale10
    return str(whole) + "." + str(frac).zfill(digits)


def fmt_sci_dn(val, sig=8):
    """Format positive integer val/S rounded DOWN in scientific notation, zero floats."""
    if val <= 0:
        return "0"
    exp = 0
    num = val
    den = S
    while num < den:
        num *= 10
        exp -= 1
    while num >= den * 10:
        den *= 10
        exp += 1
    scale = 10 ** sig
    d = (num * scale) // den
    lead = d // scale
    rest = d % scale
    return str(lead) + "." + str(rest).zfill(sig) + "e" + str(exp)


def main():
    run_ast_audit()
    print("[PASS] AST audit:  0 floats, 0 asserts")
    t0 = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "cert_c102a_v3.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    # Self-audit: exact integer monotonicity sanity check on iv_AV_wedge_pt
    for i in range(0, 10, 3):
        d1 = (i * S) // 10
        for j in range(-8, 9, 4):
            d2 = (j * S) // 10
            a0, v0 = iv_AV_wedge_pt(d1, d2)
            a1, v1 = iv_AV_wedge_pt(d1 + (S // 100), d2)
            a2, v2 = iv_AV_wedge_pt(d1, d2 + (S // 100))
            if a0[0] > a0[1] or v0[0] > v0[1]:
                raise ValueError("Invalid interval in self-audit")
            if a1[0] > a0[1] or v1[0] > v0[1] or a2[0] > a0[1] or v2[0] > v0[1]:
                raise ValueError("Monotonicity violation in self-audit")

    print("========================================================================")
    print("  ZERO-FLOAT PURE-PYTHON CERTIFICATION: C_102a (REGULAR TETRAHEDRA)")
    print("========================================================================")

    c_glob_lo = certify_theorem_A(cert["theorem_A"])
    print("[PASS] Theorem A:  C_global >= " + fmt_sci_dn(c_glob_lo))

    d_inf1 = certify_theorem_B1()
    print("[PASS] Theorem B1: delta_infty(inf, 1) >= " + fmt_scaled_dn(d_inf1, 8))

    b2 = cert["theorem_B2"]
    d_inf2, nd_b2 = certify_theorem_B2(d_inf1, b2["delta_num"], b2["delta_den"])
    print("[PASS] Theorem B2: delta_infty(inf, 2) >= " + str(b2["delta_num"]) + "/" + str(b2["delta_den"])
          + "  (2D nodes=" + str(nd_b2) + ")")

    d_23, st_23 = verify_cap_wedge_theorem(cert, cert["theorem_B3"], d_inf2)
    print("[PASS] Theorem B3: delta_infty(2, 3)   >= " + str(cert["theorem_B3"]["delta_num"]) + "/"
          + str(cert["theorem_B3"]["delta_den"]) + "  (" + str(st_23) + ")")

    d_14, st_14 = verify_cap_wedge_theorem(cert, cert["theorem_B4"], d_23)
    print("[PASS] Theorem B4: delta_infty(1, 4)   >= " + str(cert["theorem_B4"]["delta_num"]) + "/"
          + str(cert["theorem_B4"]["delta_den"]) + "  (" + str(st_14) + ")")

    d_05, st_05 = verify_cap_wedge_theorem(cert, cert["theorem_B5"], d_14)
    print("[PASS] Theorem B5: delta_infty(0, 5)   >= " + str(cert["theorem_B5"]["delta_num"]) + "/"
          + str(cert["theorem_B5"]["delta_den"]) + "  (" + str(st_05) + ")")

    # Final bound: b = C_global * delta_05, void = b / (1 + b)
    b_lo = mul_dn(c_glob_lo, d_05)
    void_lo = div_dn(b_lo, S + b_lo)
    ub_hi = S - void_lo

    t1 = time.monotonic_ns()
    nc_ok, nc_tot = run_negative_controls(cert, d_inf1, d_23, d_14)
    t2 = time.monotonic_ns()

    print("------------------------------------------------------------------------")
    print("  CERTIFIED VOID FRACTION: 1 - phi_cong(T) >= " + fmt_sci_dn(void_lo, 8))
    print("  CERTIFIED UPPER BOUND:   phi_cong(T)     <= " + fmt_scaled_up(ub_hi, 15))
    print("  NEGATIVE CONTROLS:       " + str(nc_ok) + "/" + str(nc_tot) + " REJECTED")
    print("  PROOF TIME:              " + str((t1 - t0) // 1000000) + " ms")
    print("  TOTAL TIME (incl. NCs):  " + str((t2 - t0) // 1000000) + " ms")
    print("========================================================================")


if __name__ == "__main__":
    main()
