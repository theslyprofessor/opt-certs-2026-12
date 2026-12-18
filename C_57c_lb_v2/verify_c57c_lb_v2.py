#!/usr/bin/env python3
"""
Standalone zero-float, zero-assert, pure-Python stdlib verifier for:
    C_57c = B_u >= 613 / 1000 = 0.6130

Mathematical basis:
  - Landau normalization (Lemma 2.1 of Wikstrom 2026, arXiv:2610.34580v2):
      B_u = inf_{f in B} R_f,  B = {f in S : (1 - |z|^2)|f'(z)| <= 1 on D}.
  - Rotational/conjugation/odd-reflection symmetry puts
      f(z) = z - s z^3 + a z^4 + a_5 z^5 + a_6 z^6 + ...,
      s in [0, 1/3], Re(a) >= 0, Im(a) >= 0, |a| <= b(s) = 2/3 - s^2/2.
  - Exact rational stereographic parameterization of (s, a):
      s in [0, 1/3], x1 in [0, 1], t in [0, 1],
      a = (2/3 - s^2/2) * x1 * (1 - t^2 + 2 i t) / (1 + t^2).
  - Simple connectivity of f(D) (Cauchy's theorem):
      partial D(c, R) subset f(D)  ==>  D(c, R) subset f(D)  ==>  R_f >= R.
  - Every omitted value w satisfies |w| > 1/2 (from 2x2 Grunsky first row).
  - 5D dyadic binary split tree over (s, x1, t, Re beta_3, Im beta_3) with
    (beta_3, beta_4) in Pi_0 = [-9/16, 9/16]^2 x [-5/8, 5/8]^2 (Lemma 7.1),
    with leaves certified by:
      Type 1: Rationalized 2x2 Grunsky on 1D boundary circle partial D(c, R).
      Type 2: Dual exclusion certificate from (G_0), (E), and Lemma 7.2 (P).
      Type 3: Dual 3x3 Grunsky certificate from (G_{1/w}), (G_0), (E), (P)
              on 1D boundary circle partial D(c, R).
  - All arithmetic uses exact arbitrary-precision Python integers with outward
    fixed-point rounding at scale S = 2^60 (zero floats, zero asserts).
"""

import copy
import gzip
import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction

# Fixed-point scale S = 2^60 (~1.15e18)
B = 60
S = 1 << B
MASK = S - 1

# Exact rational target R = 613 / 1000
R_NUM = 613
R_DEN = 1000

# Witness quantization scales (must match certificate header/convention)
C_SCALE = 1024
W_SCALE = 4096
L_SCALE = 4096
Z_SCALE = 1024

# Exact rational upper bound for e: 2718281829 / 10^9
E_UP_NUM = 2718281829
E_UP_DEN = 1000000000


def fail(msg):
    raise ValueError("VERIFICATION FAILED: " + msg)


# ---------- Exact outward-rounded fixed-point int arithmetic (scale S = 2^60) ----------

def to_lo(num, den):
    if den <= 0:
        fail("non-positive denominator in to_lo")
    return (num * S) // den


def to_hi(num, den):
    if den <= 0:
        fail("non-positive denominator in to_hi")
    return -((-num * S) // den)


def mul_lo(a, b):
    return (a * b) >> B


def mul_hi(a, b):
    return -((-a * b) >> B)


def div_lo_pos(a, b):
    if b <= 0:
        fail("non-positive divisor in div_lo_pos")
    return (a << B) // b


def div_hi_pos(a, b):
    if b <= 0:
        fail("non-positive divisor in div_hi_pos")
    return -(((-a) << B) // b)


def sqrt_lo(x):
    if x < 0:
        fail("negative input to sqrt_lo")
    return math.isqrt(x << B)


def sqrt_hi(x):
    if x < 0:
        fail("negative input to sqrt_hi")
    v = x << B
    r = math.isqrt(v)
    return r if r * r == v else r + 1


def iv_mul(a0, a1, b0, b1):
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = min(p1, p2, p3, p4) >> B
    hi = -((-max(p1, p2, p3, p4)) >> B)
    return lo, hi


def iv_sq(a0, a1):
    if a0 >= 0:
        return (a0 * a0) >> B, -((-(a1 * a1)) >> B)
    if a1 <= 0:
        return (a1 * a1) >> B, -((-(a0 * a0)) >> B)
    m = -a0 if -a0 > a1 else a1
    return 0, -((-(m * m)) >> B)


def iv_div_pos(a0, a1, b0, b1):
    if b0 <= 0:
        fail("non-positive interval divisor")
    # Multiply [a0, a1] by [1/b1, 1/b0]
    inv_lo = (S << B) // b1
    inv_hi = -((-(S << B)) // b0)
    return iv_mul(a0, a1, inv_lo, inv_hi)


def civ_mul(ar0, ar1, ai0, ai1, br0, br1, bi0, bi1):
    p10, p11 = iv_mul(ar0, ar1, br0, br1)
    p20, p21 = iv_mul(ai0, ai1, bi0, bi1)
    p30, p31 = iv_mul(ar0, ar1, bi0, bi1)
    p40, p41 = iv_mul(ai0, ai1, br0, br1)
    return p10 - p21, p11 - p20, p30 + p40, p31 + p41


def civ_abs_hi(ar0, ar1, ai0, ai1):
    s0, s1 = iv_sq(ar0, ar1)
    t0, t1 = iv_sq(ai0, ai1)
    return sqrt_hi(s1 + t1)


# ---------- Exact mathematical prerequisites (proved in pure Fraction arithmetic) ----------

def verify_prerequisites():
    # 1. Prove e < 2718281829 / 10^9
    fact = 1
    e_sum = Fraction(1, 1)
    for k in range(1, 14):
        fact *= k
        e_sum += Fraction(1, fact)
    # Tail: sum_{k>=14} 1/k! < (1/14!) * (1 / (1 - 1/15)) = 15 / (14 * 14!)
    fact14 = fact * 14
    e_bound = e_sum + Fraction(15, 14 * fact14)
    if not (e_bound < Fraction(E_UP_NUM, E_UP_DEN)):
        fail("e upper bound check failed")

    # 2. Prove Lemma 7.1 box bounds:
    #    |beta_3| <= 2/sqrt(15) + 1/36 < 9/16
    #    |beta_4| <= 2/5 + 2/9 < 5/8
    rhs3 = Fraction(9, 16) - Fraction(1, 36)
    if not (rhs3 > 0 and Fraction(4, 15) < rhs3 * rhs3):
        fail("beta_3 box bound failed")
    if not (Fraction(2, 5) + Fraction(2, 9) < Fraction(5, 8)):
        fail("beta_4 box bound failed")

    # 3. Verify |w| <= 1/2 exclusion (first row of M_{s,a}(w)):
    #    For s <= 1/3 and |w| <= 1/2: 1/(4|w|^2) >= 1 and |s/2 - 1/(8w^2)| >= 1/2 - 1/6 = 1/3
    #    => row norm^2 >= 1 + 3*(1/9) = 4/3 > 1.
    if not (Fraction(1, 1) + 3 * (Fraction(1, 2) - Fraction(1, 6)) ** 2 > 1):
        fail("|w| <= 1/2 exclusion lemma failed")


# ---------- Exact rational upper bound C_up(|zeta|) for Lemma 7.2 ----------

_C_UP_CACHE = {}


def c_up_hi(zr, zi):
    key = (zr, zi)
    if key in _C_UP_CACHE:
        return _C_UP_CACHE[key]
    r2_num = zr * zr + zi * zi
    r2_den = Z_SCALE * Z_SCALE
    if r2_num >= r2_den:
        fail("zeta not strictly inside unit disk")
    # Exact upper bound r_hi >= |zeta| (scaled by S)
    r2_hi = to_hi(r2_num, r2_den)
    r_hi = sqrt_hi(r2_hi)
    if r_hi >= S:
        fail("r_hi >= 1 in c_up_hi")

    # 1 / (1 - r^2) <= 1 / (1 - r2_num / r2_den) = r2_den / (r2_den - r2_num)
    term1 = to_hi(r2_den, r2_den - r2_num)

    # (256 / 27) * r^6 <= (256 / 27) * (r2_num / r2_den)^3
    r6_num = r2_num * r2_num * r2_num
    r6_den = r2_den * r2_den * r2_den
    term2 = to_hi(256 * r6_num, 27 * r6_den)

    # (e_up / 2) * r_hi^7 * (9 - 8*r_hi) / (1 - r_hi)^2
    # Since r_hi >= r_true and sum_{k>=7} ((k+2)/2)*r^k is strictly increasing on [0,1),
    # we evaluate at r_hi with outward rounding:
    # Numerator: e_up * r_hi^7 * (9 - 8*r_hi_lo) -> wait: 9 - 8*r is decreasing,
    # so use r_lo = sqrt_lo(to_lo(r2_num, r2_den)) for (9 - 8*r) OR note that
    # r^7 * (9 - 8*r) / (1 - r)^2 is strictly increasing in r on [0,1), so
    # evaluating the EXACT Fraction at R_fr = Fraction(r_hi, S) is 100% monotone!
    r_fr = Fraction(r_hi, S)
    one_m_r = 1 - r_fr
    tail_fr = Fraction(E_UP_NUM, 2 * E_UP_DEN) * (r_fr ** 7) * (9 - 8 * r_fr) / (one_m_r * one_m_r)
    term3 = to_hi(tail_fr.numerator, tail_fr.denominator)

    res = term1 + term2 + term3
    _C_UP_CACHE[key] = res
    return res


# ---------- Quarter-circle stereographic geometry ----------

def stereo_e(q, k, den):
    """Exact rational unit circle point e_q(k/den) = i^q * (1 - t^2 + 2 i t)/(1 + t^2)
    returned as (er_num, ei_num, common_den)."""
    num_x = den * den - k * k
    num_y = 2 * k * den
    cd = den * den + k * k
    if q == 0:
        return num_x, num_y, cd
    elif q == 1:
        return -num_y, num_x, cd
    elif q == 2:
        return -num_x, -num_y, cd
    elif q == 3:
        return num_y, -num_x, cd
    fail("invalid quarter-circle index")


def check_quarter_cover(arcs_by_q):
    for q in range(4):
        lst = arcs_by_q[q]
        if not lst:
            fail("missing quarter-circle " + str(q))
        # Sort by exact rational k0/den
        lst.sort(key=lambda item: Fraction(item[0], item[2]))
        if lst[0][0] != 0:
            fail("quarter-circle does not start at 0")
        for idx in range(len(lst) - 1):
            k1_a, d_a = lst[idx][1], lst[idx][2]
            k0_b, d_b = lst[idx + 1][0], lst[idx + 1][2]
            if k1_a * d_b != k0_b * d_a:
                fail("gap or overlap in quarter-circle cover")
        if lst[-1][1] != lst[-1][2]:
            fail("quarter-circle does not end at 1")


def arc_geometry(cr, ci, R_num, R_den, q, k0, k1, den):
    """Return outward-rounded fixed-point geometry of arc [k0/den, k1/den] on quarter q:
    (wm_r0, wm_r1, wm_i0, wm_i1, tang_r0, tang_r1, tang_i0, tang_i1, delta_hi, r_wm_lo, r_wm_hi)."""
    if not (0 <= k0 < k1 <= den):
        fail("invalid arc endpoints")
    e0x, e0y, d0 = stereo_e(q, k0, den)
    e1x, e1y, d1 = stereo_e(q, k1, den)
    # Midpoint tm = (k0 + k1) / (2 * den)
    emx, emy, dm = stereo_e(q, k0 + k1, 2 * den)

    # Exact squared distances |e0 - em|^2 and |e1 - em|^2
    dx0 = e0x * dm - emx * d0
    dy0 = e0y * dm - emy * d0
    dd0 = d0 * dm
    dist0_sq_hi = to_hi(dx0 * dx0 + dy0 * dy0, dd0 * dd0)

    dx1 = e1x * dm - emx * d1
    dy1 = e1y * dm - emy * d1
    dd1 = d1 * dm
    dist1_sq_hi = to_hi(dx1 * dx1 + dy1 * dy1, dd1 * dd1)

    d_chord_hi = sqrt_hi(dist0_sq_hi if dist0_sq_hi >= dist1_sq_hi else dist1_sq_hi)
    R_hi = to_hi(R_num, R_den)
    delta_hi = mul_hi(R_hi, d_chord_hi)

    # wm = c + R * em (exact rational!)
    # cr/C_SCALE + (R_num/R_den)*(emx/dm)
    wmr_num = cr * R_den * dm + C_SCALE * R_num * emx
    wmi_num = ci * R_den * dm + C_SCALE * R_num * emy
    wm_den = C_SCALE * R_den * dm
    wm_r0, wm_r1 = to_lo(wmr_num, wm_den), to_hi(wmr_num, wm_den)
    wm_i0, wm_i1 = to_lo(wmi_num, wm_den), to_hi(wmi_num, wm_den)

    # |wm|^2 exact
    w2_num = wmr_num * wmr_num + wmi_num * wmi_num
    w2_den = wm_den * wm_den
    r_wm_lo = sqrt_lo(to_lo(w2_num, w2_den))
    r_wm_hi = sqrt_hi(to_hi(w2_num, w2_den))

    # Unit tangent T = i * em = (-emy/dm, emx/dm)
    tang_r0, tang_r1 = to_lo(-emy, dm), to_hi(-emy, dm)
    tang_i0, tang_i1 = to_lo(emx, dm), to_hi(emx, dm)

    return wm_r0, wm_r1, wm_i0, wm_i1, tang_r0, tang_r1, tang_i0, tang_i1, delta_hi, r_wm_lo, r_wm_hi


# ---------- Box (s, a_r, a_i) exact enclosure ----------

def box_sa_bounds(s0, s1, x0, x1, t0, t1):
    """Given exact Fraction bounds for s in [s0, s1], x1 in [x0, x1], t in [t0, t1],
    return fixed-point outward intervals (s_lo, s_hi, s2_lo, s2_hi, ar_lo, ar_hi, ai_lo, ai_hi)."""
    b_lo = Fraction(2, 3) - (s1 * s1) / 2
    b_hi = Fraction(2, 3) - (s0 * s0) / 2
    cx_lo = (1 - t1 * t1) / (1 + t1 * t1)
    cx_hi = (1 - t0 * t0) / (1 + t0 * t0)
    sy_lo = (2 * t0) / (1 + t0 * t0)
    sy_hi = (2 * t1) / (1 + t1 * t1)

    ar_lo_f = b_lo * x0 * cx_lo
    ar_hi_f = b_hi * x1 * cx_hi
    ai_lo_f = b_lo * x0 * sy_lo
    ai_hi_f = b_hi * x1 * sy_hi

    return (
        to_lo(s0.numerator, s0.denominator),
        to_hi(s1.numerator, s1.denominator),
        to_lo((s0 * s0).numerator, (s0 * s0).denominator),
        to_hi((s1 * s1).numerator, (s1 * s1).denominator),
        to_lo(ar_lo_f.numerator, ar_lo_f.denominator),
        to_hi(ar_hi_f.numerator, ar_hi_f.denominator),
        to_lo(ai_lo_f.numerator, ai_lo_f.denominator),
        to_hi(ai_hi_f.numerator, ai_hi_f.denominator),
    )


# ---------- Type 1 (2x2 Grunsky) leaf verifier ----------

def verify_type1_leaf(node, s0, s1, x0, x1, t0, t1, R_num, R_den, stats):
    if len(node) != 4:
        fail("malformed Type 1 leaf")
    cr, ci, arcs = node[1], node[2], node[3]
    if not (isinstance(cr, int) and isinstance(ci, int) and isinstance(arcs, list)):
        fail("invalid Type 1 leaf fields")

    s_lo, s_hi, _, _, ar_lo, ar_hi, ai_lo, ai_hi = box_sa_bounds(s0, s1, x0, x1, t0, t1)
    R_lo = to_lo(R_num, R_den)
    half_S = S >> 1
    WS2 = W_SCALE * W_SCALE

    arcs_by_q = [[], [], [], []]
    for arc in arcs:
        if len(arc) != 8:
            fail("malformed Type 1 arc")
        q, k0, k1, den, z1r, z1i, z2r, z2i = arc
        if not all(isinstance(v, int) for v in arc):
            fail("non-integer Type 1 arc field")
        arcs_by_q[q].append((k0, k1, den))

        wm_r0, wm_r1, wm_i0, wm_i1, tang_r0, tang_r1, tang_i0, tang_i1, delta_hi, r_wm_lo, r_wm_hi = (
            arc_geometry(cr, ci, R_num, R_den, q, k0, k1, den)
        )

        # If |wm| + delta <= 1/2, entire arc is inside |w| <= 1/2 -> automatically in f(D)!
        if r_wm_hi + delta_hi <= half_S:
            stats["arcs1"] += 1
            continue

        r_min_lo = r_wm_lo - delta_hi
        if r_min_lo <= 0:
            fail("Type 1 arc approaches origin")

        # Exact integer witness polynomials (scaled by WS2 = W_SCALE^2):
        # z1sq = 3*(z1r + i z1i)^2
        z1sq_r = 3 * (z1r * z1r - z1i * z1i)
        z1sq_i = 6 * z1r * z1i
        # z1z2 = 6*(z1r + i z1i)*(z2r + i z2i)
        z1z2_r = 6 * (z1r * z2r - z1i * z2i)
        z1z2_i = 6 * (z1r * z2i + z1i * z2r)
        # z2sq = (z2r + i z2i)^2
        z2sq_r = z2r * z2r - z2i * z2i
        z2sq_i = 2 * z2r * z2i

        nrm2_num = 3 * (z1r * z1r + z1i * z1i) + (z2r * z2r + z2i * z2i)
        nrm2_hi = to_hi(nrm2_num, WS2)

        # Linear (s, ar, ai) terms:
        # cs = (1/2) Re(z1z2), car = -(3/2) Re(z2sq), cai = +(3/2) Im(z2sq)
        cs_num = z1z2_r
        car_num = -3 * z2sq_r
        cai_num = 3 * z2sq_i
        # Upper bound on linear part
        lin_hi = (
            (mul_hi(to_hi(cs_num, 2 * WS2), s_hi) if cs_num >= 0 else mul_hi(to_hi(cs_num, 2 * WS2), s_lo))
            + (mul_hi(to_hi(car_num, 2 * WS2), ar_hi) if car_num >= 0 else mul_hi(to_hi(car_num, 2 * WS2), ar_lo))
            + (mul_hi(to_hi(cai_num, 2 * WS2), ai_hi) if cai_num >= 0 else mul_hi(to_hi(cai_num, 2 * WS2), ai_lo))
        )

        # Laurent coeffs: c1 = -z1sq/2, c2 = -z1z2/8, c3 = -z2sq/8
        c1r0, c1r1 = to_lo(-z1sq_r, 2 * WS2), to_hi(-z1sq_r, 2 * WS2)
        c1i0, c1i1 = to_lo(-z1sq_i, 2 * WS2), to_hi(-z1sq_i, 2 * WS2)
        c2r0, c2r1 = to_lo(-z1z2_r, 8 * WS2), to_hi(-z1z2_r, 8 * WS2)
        c2i0, c2i1 = to_lo(-z1z2_i, 8 * WS2), to_hi(-z1z2_i, 8 * WS2)
        c3r0, c3r1 = to_lo(-z2sq_r, 8 * WS2), to_hi(-z2sq_r, 8 * WS2)
        c3i0, c3i1 = to_lo(-z2sq_i, 8 * WS2), to_hi(-z2sq_i, 8 * WS2)

        # um = 1 / wm
        w2_0, w2_1 = iv_sq(wm_r0, wm_r1)
        w2i_0, w2i_1 = iv_sq(wm_i0, wm_i1)
        den_0, den_1 = w2_0 + w2i_0, w2_1 + w2i_1
        um_r0, um_r1 = iv_div_pos(wm_r0, wm_r1, den_0, den_1)
        um_i0, um_i1 = iv_div_pos(-wm_i1, -wm_i0, den_0, den_1)

        u2_r0, u2_r1, u2_i0, u2_i1 = civ_mul(um_r0, um_r1, um_i0, um_i1, um_r0, um_r1, um_i0, um_i1)
        u3_r0, u3_r1, u3_i0, u3_i1 = civ_mul(u2_r0, u2_r1, u2_i0, u2_i1, um_r0, um_r1, um_i0, um_i1)
        u4_r0, u4_r1, u4_i0, u4_i1 = civ_mul(u3_r0, u3_r1, u3_i0, u3_i1, um_r0, um_r1, um_i0, um_i1)

        # fm = c1*um + c2*u2 + c3*u3 (only need Re(fm)_hi)
        t1_r0, t1_r1, _, _ = civ_mul(c1r0, c1r1, c1i0, c1i1, um_r0, um_r1, um_i0, um_i1)
        t2_r0, t2_r1, _, _ = civ_mul(c2r0, c2r1, c2i0, c2i1, u2_r0, u2_r1, u2_i0, u2_i1)
        t3_r0, t3_r1, _, _ = civ_mul(c3r0, c3r1, c3i0, c3i1, u3_r0, u3_r1, u3_i0, u3_i1)
        fm_re_hi = t1_r1 + t2_r1 + t3_r1

        # dfm = -(c1*u2 + 2*c2*u3 + 3*c3*u4)
        d1_r0, d1_r1, d1_i0, d1_i1 = civ_mul(c1r0, c1r1, c1i0, c1i1, u2_r0, u2_r1, u2_i0, u2_i1)
        d2_r0, d2_r1, d2_i0, d2_i1 = civ_mul(c2r0, c2r1, c2i0, c2i1, u3_r0, u3_r1, u3_i0, u3_i1)
        d3_r0, d3_r1, d3_i0, d3_i1 = civ_mul(c3r0, c3r1, c3i0, c3i1, u4_r0, u4_r1, u4_i0, u4_i1)
        dfm_r0 = -(d1_r1 + 2 * d2_r1 + 3 * d3_r1)
        dfm_r1 = -(d1_r0 + 2 * d2_r0 + 3 * d3_r0)
        dfm_i0 = -(d1_i1 + 2 * d2_i1 + 3 * d3_i1)
        dfm_i1 = -(d1_i0 + 2 * d2_i0 + 3 * d3_i0)

        # |Re(dfm * tang)|_hi
        dt_r0, dt_r1, _, _ = civ_mul(dfm_r0, dfm_r1, dfm_i0, dfm_i1, tang_r0, tang_r1, tang_i0, tang_i1)
        abs_dt_hi = max(-dt_r0, dt_r1)
        abs_dfm_hi = civ_abs_hi(dfm_r0, dfm_r1, dfm_i0, dfm_i1)

        # M2 = 2|c1| rm^3 + 6|c2| rm^4 + 12|c3| rm^5
        rm_hi = div_hi_pos(S, r_min_lo)
        rm2_hi = mul_hi(rm_hi, rm_hi)
        rm3_hi = mul_hi(rm2_hi, rm_hi)
        rm4_hi = mul_hi(rm3_hi, rm_hi)
        rm5_hi = mul_hi(rm4_hi, rm_hi)
        c1_abs = civ_abs_hi(c1r0, c1r1, c1i0, c1i1)
        c2_abs = civ_abs_hi(c2r0, c2r1, c2i0, c2i1)
        c3_abs = civ_abs_hi(c3r0, c3r1, c3i0, c3i1)
        M2_hi = 2 * mul_hi(c1_abs, rm3_hi) + 6 * mul_hi(c2_abs, rm4_hi) + 12 * mul_hi(c3_abs, rm5_hi)

        delta2_hi = mul_hi(delta_hi, delta_hi)
        sag_hi = div_hi_pos(delta2_hi, 2 * R_lo)
        err_hi = mul_hi(abs_dt_hi, delta_hi) + mul_hi(abs_dfm_hi, sag_hi) + ((mul_hi(delta2_hi, M2_hi) + 1) >> 1)

        total_hi = nrm2_hi + lin_hi + fm_re_hi + err_hi
        if total_hi >= 0:
            fail("Type 1 arc inequality not strictly negative")
        stats["arcs1"] += 1

    check_quarter_cover(arcs_by_q)
    stats["t1"] += 1


# ---------- Type 2 & 3 (3x3 Grunsky + G0 + E + P) cut verifier ----------

def verify_qcut_sum(cuts, s_mid_0, s_mid_1, ds_half_hi, ds2_max_hi,
                    s_lo, s_hi, s2_lo, s2_hi, ar_lo, ar_hi, ai_lo, ai_hi,
                    mid_b0, mid_b1, h_b0, h_b1,
                    allow_K, cr, ci, R_num, R_den, q_arc, k0, k1, den):
    if not isinstance(cuts, list) or len(cuts) == 0:
        fail("empty cut list")

    # Pure-int outward-rounded intervals at scale S = 2^60 (zero Fraction in hot loop!)
    # Shift for dividing by L_SCALE * W_SCALE^2 = 2^12 * 2^24 = 2^36:
    # Value * 2^60 / 2^36 = Value << 24 (EXACT integer, ZERO rounding loss!!)
    # Wait: check! L_SCALE = 4096 = 2^12, W_SCALE = 4096 = 2^12, WS2 = 2^24,
    # so L_SCALE * WS2 = 2^36! Multiplying an integer by S / 2^36 = 2^24 is EXACT!
    # And for Type P: L_SCALE * W_SCALE = 2^24, Z_SCALE = 2^10!
    P0_hi = 0
    Ps_0 = Ps_1 = 0
    Ps2_0 = Ps2_1 = 0
    Par_0 = Par_1 = 0
    Pai_0 = Pai_1 = 0
    Psar_0 = Psar_1 = 0
    Psai_0 = Psai_1 = 0
    Lb0 = [0, 0, 0, 0]
    Lb1 = [0, 0, 0, 0]

    U0r0 = [0] * 6; U0r1 = [0] * 6
    U0i0 = [0] * 6; U0i1 = [0] * 6
    U1r0 = [0] * 4; U1r1 = [0] * 4
    U1i0 = [0] * 4; U1i1 = [0] * 4
    U2_1r0 = U2_1r1 = 0
    U2_1i0 = U2_1i1 = 0
    has_K = False

    sm2_0, sm2_1 = iv_sq(s_mid_0, s_mid_1)
    # Exact shift: S // (L_SCALE * W_SCALE * W_SCALE) = 2^60 // 2^36 = 2^24
    SH_G = 24
    SH_P = 36  # S // (L_SCALE * W_SCALE) = 2^60 // 2^24 = 2^36

    for ct in cuts:
        if not isinstance(ct, list) or len(ct) < 2:
            fail("malformed cut")
        ctype, lam_i = ct[0], ct[1]
        if not (isinstance(ctype, int) and isinstance(lam_i, int) and lam_i > 0):
            fail("invalid cut type or non-positive weight")

        if ctype == 0 or ctype == 1:
            if ctype == 0 and not allow_K:
                fail("K cut not allowed in Type 2 exclusion")
            if ctype == 0:
                has_K = True
            if len(ct) != 4 or len(ct[2]) != 6 or len(ct[3]) != 6:
                fail("malformed G cut")
            p_arr, q_arr = ct[2], ct[3]
            pr0, pi0, pr1, pi1, pr2, pi2 = p_arr
            qr0, qi0, qr1, qi1, qr2, qi2 = q_arr

            A0_num = (
                (pr0*pr0 + pi0*pi0 + qr0*qr0 + qi0*qi0)
                + 3 * (pr1*pr1 + pi1*pi1 + qr1*qr1 + qi1*qi1)
                + 5 * (pr2*pr2 + pi2*pi2 + qr2*qr2 + qi2*qi2)
            )
            P0_hi += (lam_i * A0_num) << SH_G

            r00 = pr0*qr0 + pi0*qi0; i00 = pr0*qi0 - pi0*qr0
            r01 = pr0*qr1 + pi0*qi1 + pr1*qr0 + pi1*qi0
            i01 = pr0*qi1 - pi0*qr1 + pr1*qi0 - pi1*qr0
            r02 = pr0*qr2 + pi0*qi2 + pr2*qr0 + pi2*qi0
            i02 = pr0*qi2 - pi0*qr2 + pr2*qi0 - pi2*qr0
            r11 = pr1*qr1 + pi1*qi1; i11 = pr1*qi1 - pi1*qr1
            r12 = pr1*qr2 + pi1*qi2 + pr2*qr1 + pi2*qi1
            i12 = pr1*qi2 - pi1*qr2 + pr2*qi1 - pi2*qr1
            r22 = pr2*qr2 + pi2*qi2; i22 = pr2*qi2 - pi2*qr2

            # Exact scaled values (multiplied by S = 2^60, ZERO rounding error!)
            W11r = (2 * lam_i * r00) << SH_G; W11i = (2 * lam_i * i00) << SH_G
            W13r = (6 * lam_i * r01) << SH_G; W13i = (6 * lam_i * i01) << SH_G
            W15r = (10 * lam_i * r02) << SH_G; W15i = (10 * lam_i * i02) << SH_G
            W33r = (18 * lam_i * r11) << SH_G; W33i = (18 * lam_i * i11) << SH_G
            W35r = (30 * lam_i * r12) << SH_G; W35i = (30 * lam_i * i12) << SH_G
            W55r = (50 * lam_i * r22) << SH_G; W55i = (50 * lam_i * i22) << SH_G

            # All divisions by 2, 8, 16, 128 are exact bit shifts since SH_G = 24 >= 7!
            Lb0[0] += W35r >> 1; Lb1[0] += W35r >> 1
            Lb0[1] += -(W35i >> 1); Lb1[1] += -(W35i >> 1)
            Lb0[2] += W55r >> 1; Lb1[2] += W55r >> 1
            Lb0[3] += -(W55i >> 1); Lb1[3] += -(W55i >> 1)

            Ps_v = W13r >> 1; Ps_0 += Ps_v; Ps_1 += Ps_v
            Ps2_v = W35r >> 3; Ps2_0 += Ps2_v; Ps2_1 += Ps2_v
            War_v = -((W15r + W33r) >> 1); Par_0 += War_v; Par_1 += War_v
            Wai_v = (W15i + W33i) >> 1; Pai_0 += Wai_v; Pai_1 += Wai_v
            Psar_v = -(W55r >> 1); Psar_0 += Psar_v; Psar_1 += Psar_v
            Psai_v = W55i >> 1; Psai_0 += Psai_v; Psai_1 += Psai_v

            if ctype == 0:
                # U0[1] = -W11/2 + s_mid*W15/4 - sm2*W55/8
                a0, a1 = iv_mul(s_mid_0, s_mid_1, W15r >> 2, W15r >> 2)
                b0, b1 = iv_mul(sm2_0, sm2_1, W55r >> 3, W55r >> 3)
                U0r0[1] += -(W11r >> 1) + a0 - b1; U0r1[1] += -(W11r >> 1) + a1 - b0
                a0, a1 = iv_mul(s_mid_0, s_mid_1, W15i >> 2, W15i >> 2)
                b0, b1 = iv_mul(sm2_0, sm2_1, W55i >> 3, W55i >> 3)
                U0i0[1] += -(W11i >> 1) + a0 - b1; U0i1[1] += -(W11i >> 1) + a1 - b0

                # U0[2] = -W13/8 + s_mid*W35/16
                a0, a1 = iv_mul(s_mid_0, s_mid_1, W35r >> 4, W35r >> 4)
                U0r0[2] += -(W13r >> 3) + a0; U0r1[2] += -(W13r >> 3) + a1
                a0, a1 = iv_mul(s_mid_0, s_mid_1, W35i >> 4, W35i >> 4)
                U0i0[2] += -(W13i >> 3) + a0; U0i1[2] += -(W13i >> 3) + a1

                # U0[3] = -W15/16 - W33/24 + s_mid*W55/16
                # -W33/24: use floor/ceil integer division
                w33r_0 = (-W33r) // 24; w33r_1 = -((W33r) // 24)
                w33i_0 = (-W33i) // 24; w33i_1 = -((W33i) // 24)
                a0, a1 = iv_mul(s_mid_0, s_mid_1, W55r >> 4, W55r >> 4)
                U0r0[3] += -(W15r >> 4) + w33r_0 + a0; U0r1[3] += -(W15r >> 4) + w33r_1 + a1
                a0, a1 = iv_mul(s_mid_0, s_mid_1, W55i >> 4, W55i >> 4)
                U0i0[3] += -(W15i >> 4) + w33i_0 + a0; U0i1[3] += -(W15i >> 4) + w33i_1 + a1

                # U0[4] = -3*W35/128 (exact!)
                v4r = (-3 * W35r) >> 7; v4i = (-3 * W35i) >> 7
                U0r0[4] += v4r; U0r1[4] += v4r
                U0i0[4] += v4i; U0i1[4] += v4i

                # U0[5] = -9*W55/640 (outward rounded)
                v5r0 = (-9 * W55r) // 640; v5r1 = -((9 * W55r) // 640)
                v5i0 = (-9 * W55i) // 640; v5i1 = -((9 * W55i) // 640)
                U0r0[5] += v5r0; U0r1[5] += v5r1
                U0i0[5] += v5i0; U0i1[5] += v5i1

                U1r0[1] += W15r >> 2; U1r1[1] += W15r >> 2
                U1i0[1] += W15i >> 2; U1i1[1] += W15i >> 2
                U1r0[2] += W35r >> 4; U1r1[2] += W35r >> 4
                U1i0[2] += W35i >> 4; U1i1[2] += W35i >> 4
                U1r0[3] += W55r >> 4; U1r1[3] += W55r >> 4
                U1i0[3] += W55i >> 4; U1i1[3] += W55i >> 4
                U2_1r0 += -(W55r >> 3); U2_1r1 += -(W55r >> 3)
                U2_1i0 += -(W55i >> 3); U2_1i1 += -(W55i >> 3)

        elif ctype == 2:
            if len(ct) != 4 or len(ct[2]) != 4 or len(ct[3]) != 4:
                fail("malformed E cut")
            pr0, pi0, pr1, pi1 = ct[2]
            qr0, qi0, qr1, qi1 = ct[3]

            A0_num = (
                (pr0*pr0 + pi0*pi0 + qr0*qr0 + qi0*qi0)
                + 2 * (pr1*pr1 + pi1*pi1 + qr1*qr1 + qi1*qi1)
            )
            P0_hi += (lam_i * A0_num) << SH_G

            r00 = pr0*qr0 + pi0*qi0
            r01 = pr0*qr1 + pi0*qi1 + pr1*qr0 + pi1*qi0
            i01 = pr0*qi1 - pi0*qr1 + pr1*qi0 - pi1*qr0
            r11 = pr1*qr1 + pi1*qi1; i11 = pr1*qi1 - pi1*qr1

            E00r = (2 * lam_i * r00) << SH_G
            E01r = (-4 * lam_i * r01) << SH_G; E01i = (-4 * lam_i * i01) << SH_G
            E11r = (4 * lam_i * r11) << SH_G; E11i = (4 * lam_i * i11) << SH_G

            Ps_0 += E00r; Ps_1 += E00r
            Par_0 += E01r; Par_1 += E01r
            Pai_0 += -E01i; Pai_1 += -E01i
            Ps2_0 += E11r; Ps2_1 += E11r
            Lb0[0] += E11r << 1; Lb1[0] += E11r << 1
            Lb0[1] += -(E11i << 1); Lb1[1] += -(E11i << 1)

        elif ctype == 3:
            if len(ct) != 7:
                fail("malformed P cut")
            zr, zi, nr, ni, mu = ct[2], ct[3], ct[4], ct[5], ct[6]
            if mu < 0 or nr * nr + ni * ni > mu * mu:
                fail("P cut violates |nu| <= mu")
            Cr_hi = c_up_hi(zr, zi)
            lam_mu = (lam_i * mu) << SH_P
            P0_hi += mul_hi(lam_mu, Cr_hi) + ((-lam_i * nr) << SH_P)

            # Powers of z = (zr + i zi) / 2^10: exact integers divided by 2^(10*k)!
            z2r = zr*zr - zi*zi; z2i = 2*zr*zi
            z3r = z2r*zr - z2i*zi; z3i = z2r*zi + z2i*zr
            z4r = z3r*zr - z3i*zi; z4i = z3r*zi + z3i*zr
            z5r = z4r*zr - z4i*zi; z5i = z4r*zi + z4i*zr

            # nb = lam_i * (nr - i ni) / 2^24
            nbr = lam_i * nr; nbi = -lam_i * ni
            # nb * z^k has denom 2^(24 + 10*k); multiply by S = 2^60 -> shift by 36 - 10*k!
            # k=2: << 16 (exact); k=3: << 6 (exact); k=4: >> 4 (outward); k=5: >> 14 (outward)
            t2r = (nbr*z2r - nbi*z2i) << 16
            t3r = (nbr*z3r - nbi*z3i) << 6; t3i = (nbr*z3i + nbi*z3r) << 6
            raw4r = nbr*z4r - nbi*z4i; raw4i = nbr*z4i + nbi*z4r
            t4r0 = raw4r >> 4; t4r1 = -((-raw4r) >> 4)
            t4i0 = raw4i >> 4; t4i1 = -((-raw4i) >> 4)
            raw5r = nbr*z5r - nbi*z5i; raw5i = nbr*z5i + nbi*z5r
            t5r0 = raw5r >> 14; t5r1 = -((-raw5r) >> 14)
            t5i0 = raw5i >> 14; t5i1 = -((-raw5i) >> 14)

            Ps_0 += 3 * t2r; Ps_1 += 3 * t2r
            Par_0 += -4 * t3r; Par_1 += -4 * t3r
            Pai_0 += 4 * t3i; Pai_1 += 4 * t3i
            Ps2_0 += -5 * t4r1; Ps2_1 += -5 * t4r0
            Psar_0 += 12 * t5r0; Psar_1 += 12 * t5r1
            Psai_0 += -12 * t5i1; Psai_1 += -12 * t5i0

            Lb0[0] += 5 * t4r0; Lb1[0] += 5 * t4r1
            Lb0[1] += -5 * t4i1; Lb1[1] += -5 * t4i0
            Lb0[2] += 6 * t5r0; Lb1[2] += 6 * t5r1
            Lb0[3] += -6 * t5i1; Lb1[3] += -6 * t5i0
        else:
            fail("unknown cut type")

    # Upper bound on sum_i (Lb[i]*mid[i] + h[i]*|Lb[i]|)
    # Note: mid_b2 = mid_b3 = 0, h_b2 = h_b3 = 5/8 * S
    h45 = (5 * S) >> 3
    total_hi = P0_hi
    for idx, (m_val, h_val) in enumerate(((mid_b0, h_b0), (mid_b1, h_b1), (0, h45), (0, h45))):
        l0, l1 = Lb0[idx], Lb1[idx]
        abs_l = max(-l0, l1)
        if m_val == 0:
            total_hi += mul_hi(h_val, abs_l)
        else:
            # max over l in [l0, l1] of l * m_val + h_val * |l|
            p1 = mul_hi(l0, m_val) + mul_hi(h_val, -l0 if l0 < 0 else l0)
            p2 = mul_hi(l1, m_val) + mul_hi(h_val, -l1 if l1 < 0 else l1)
            total_hi += p1 if p1 >= p2 else p2

    # Monotone upper bound over (s, ar, ai) >= 0:
    def add_iv_pos(c0, c1, v0, v1):
        return iv_mul(c0, c1, v0, v1)[1]

    total_hi += add_iv_pos(Ps_0, Ps_1, s_lo, s_hi)
    total_hi += add_iv_pos(Ps2_0, Ps2_1, s2_lo, s2_hi)
    total_hi += add_iv_pos(Par_0, Par_1, ar_lo, ar_hi)
    total_hi += add_iv_pos(Pai_0, Pai_1, ai_lo, ai_hi)
    total_hi += add_iv_pos(Psar_0, Psar_1, mul_lo(s_lo, ar_lo), mul_hi(s_hi, ar_hi))
    total_hi += add_iv_pos(Psai_0, Psai_1, mul_lo(s_lo, ai_lo), mul_hi(s_hi, ai_hi))

    if has_K:
        wm_r0, wm_r1, wm_i0, wm_i1, tang_r0, tang_r1, tang_i0, tang_i1, delta_hi, r_wm_lo, r_wm_hi = (
            arc_geometry(cr, ci, R_num, R_den, q_arc, k0, k1, den)
        )
        if r_wm_hi + delta_hi <= (S >> 1):
            return
        r_min_lo = r_wm_lo - delta_hi
        if r_min_lo <= 0:
            fail("Type 3 arc approaches origin")

        w2_0, w2_1 = iv_sq(wm_r0, wm_r1)
        w2i_0, w2i_1 = iv_sq(wm_i0, wm_i1)
        den_0, den_1 = w2_0 + w2i_0, w2_1 + w2i_1
        um_r0, um_r1 = iv_div_pos(wm_r0, wm_r1, den_0, den_1)
        um_i0, um_i1 = iv_div_pos(-wm_i1, -wm_i0, den_0, den_1)

        up_r0 = [0] * 7; up_r1 = [0] * 7; up_i0 = [0] * 7; up_i1 = [0] * 7
        up_r0[1], up_r1[1], up_i0[1], up_i1[1] = um_r0, um_r1, um_i0, um_i1
        for k in range(2, 7):
            up_r0[k], up_r1[k], up_i0[k], up_i1[k] = civ_mul(
                up_r0[k-1], up_r1[k-1], up_i0[k-1], up_i1[k-1], um_r0, um_r1, um_i0, um_i1
            )

        fm_re_hi = 0
        dfm_r0 = 0; dfm_r1 = 0; dfm_i0 = 0; dfm_i1 = 0
        rm_hi = div_hi_pos(S, r_min_lo)
        rmp = [S] * 8
        for k in range(1, 8):
            rmp[k] = mul_hi(rmp[k-1], rm_hi)
        M2_hi = 0

        for k in range(1, 6):
            cr0, cr1, ci0, ci1 = U0r0[k], U0r1[k], U0i0[k], U0i1[k]
            tr0, tr1, _, _ = civ_mul(cr0, cr1, ci0, ci1, up_r0[k], up_r1[k], up_i0[k], up_i1[k])
            fm_re_hi += tr1
            dr0, dr1, di0, di1 = civ_mul(cr0, cr1, ci0, ci1, up_r0[k+1], up_r1[k+1], up_i0[k+1], up_i1[k+1])
            dfm_r0 -= k * dr1
            dfm_r1 -= k * dr0
            dfm_i0 -= k * di1
            dfm_i1 -= k * di0
            uk_abs = civ_abs_hi(cr0, cr1, ci0, ci1)
            M2_hi += k * (k + 1) * mul_hi(uk_abs, rmp[k + 2])

        dt_r0, dt_r1, _, _ = civ_mul(dfm_r0, dfm_r1, dfm_i0, dfm_i1, tang_r0, tang_r1, tang_i0, tang_i1)
        abs_dt_hi = max(-dt_r0, dt_r1)
        abs_dfm_hi = civ_abs_hi(dfm_r0, dfm_r1, dfm_i0, dfm_i1)
        R_lo = to_lo(R_num, R_den)
        delta2_hi = mul_hi(delta_hi, delta_hi)
        sag_hi = div_hi_pos(delta2_hi, 2 * R_lo)
        err_w = mul_hi(abs_dt_hi, delta_hi) + mul_hi(abs_dfm_hi, sag_hi) + ((mul_hi(delta2_hi, M2_hi) + 1) >> 1)

        s_sum = 0
        for k in range(1, 4):
            s_sum += mul_hi(civ_abs_hi(U1r0[k], U1r1[k], U1i0[k], U1i1[k]), rmp[k])
        err_s = mul_hi(ds_half_hi, s_sum) + mul_hi(ds2_max_hi, mul_hi(civ_abs_hi(U2_1r0, U2_1r1, U2_1i0, U2_1i1), rmp[1]))

        total_hi += fm_re_hi + err_w + err_s

    if total_hi >= 0:
        fail("Type 2/3 dual certificate inequality not strictly negative")


def _box_precomp(s0, s1, br0, br1, bi0, bi1):
    s_mid_f = (s0 + s1) / 2
    ds_half_f = (s1 - s0) / 2
    ds2_a = abs(s1 * s1 - s_mid_f * s_mid_f)
    ds2_b = abs(s0 * s0 - s_mid_f * s_mid_f)
    ds2_max_f = ds2_a if ds2_a >= ds2_b else ds2_b
    mb0_f = (br0 + br1) / 2
    mb1_f = (bi0 + bi1) / 2
    hb0_f = (br1 - br0) / 2
    hb1_f = (bi1 - bi0) / 2
    return (
        to_lo(s_mid_f.numerator, s_mid_f.denominator),
        to_hi(s_mid_f.numerator, s_mid_f.denominator),
        to_hi(ds_half_f.numerator, ds_half_f.denominator),
        to_hi(ds2_max_f.numerator, ds2_max_f.denominator),
        to_lo(mb0_f.numerator, mb0_f.denominator),
        to_lo(mb1_f.numerator, mb1_f.denominator),
        to_hi(hb0_f.numerator, hb0_f.denominator),
        to_hi(hb1_f.numerator, hb1_f.denominator),
    )


def verify_type2_leaf(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats):
    if len(node) != 2:
        fail("malformed Type 2 leaf")
    s_lo, s_hi, s2_lo, s2_hi, ar_lo, ar_hi, ai_lo, ai_hi = box_sa_bounds(s0, s1, x0, x1, t0, t1)
    s_mid_0, s_mid_1, ds_half_hi, ds2_max_hi, mid_b0, mid_b1, h_b0, h_b1 = _box_precomp(s0, s1, br0, br1, bi0, bi1)
    verify_qcut_sum(
        node[1], s_mid_0, s_mid_1, ds_half_hi, ds2_max_hi,
        s_lo, s_hi, s2_lo, s2_hi, ar_lo, ar_hi, ai_lo, ai_hi,
        mid_b0, mid_b1, h_b0, h_b1, False, 0, 0, R_num, R_den, 0, 0, 1, 1
    )
    stats["t2"] += 1


def verify_type3_leaf(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats):
    if len(node) != 4:
        fail("malformed Type 3 leaf")
    cr, ci, arcs = node[1], node[2], node[3]
    if not (isinstance(cr, int) and isinstance(ci, int) and isinstance(arcs, list)):
        fail("invalid Type 3 leaf fields")
    s_lo, s_hi, s2_lo, s2_hi, ar_lo, ar_hi, ai_lo, ai_hi = box_sa_bounds(s0, s1, x0, x1, t0, t1)
    s_mid_0, s_mid_1, ds_half_hi, ds2_max_hi, mid_b0, mid_b1, h_b0, h_b1 = _box_precomp(s0, s1, br0, br1, bi0, bi1)
    half_S = S >> 1

    arcs_by_q = [[], [], [], []]
    for arc in arcs:
        if len(arc) != 5:
            fail("malformed Type 3 arc")
        q, k0, k1, den, cuts = arc
        if not (isinstance(q, int) and isinstance(k0, int) and isinstance(k1, int) and isinstance(den, int)):
            fail("non-integer Type 3 arc fields")
        arcs_by_q[q].append((k0, k1, den))
        if len(cuts) == 0:
            _, _, _, _, _, _, _, _, delta_hi, _, r_wm_hi = arc_geometry(cr, ci, R_num, R_den, q, k0, k1, den)
            if r_wm_hi + delta_hi > half_S:
                fail("empty cut list on arc not contained in |w| <= 1/2")
        else:
            verify_qcut_sum(
                cuts, s_mid_0, s_mid_1, ds_half_hi, ds2_max_hi,
                s_lo, s_hi, s2_lo, s2_hi, ar_lo, ar_hi, ai_lo, ai_hi,
                mid_b0, mid_b1, h_b0, h_b1, True, cr, ci, R_num, R_den, q, k0, k1, den
            )
        stats["arcs3"] += 1

    check_quarter_cover(arcs_by_q)
    stats["t3"] += 1


# ---------- 5D Dyadic Tree Verification ----------

def verify_tree(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats):
    if not isinstance(node, list) or len(node) == 0:
        fail("empty or non-list tree node")
    tag = node[0]
    if tag == 0:
        if len(node) != 4:
            fail("invalid split node (possibly uncertified [0] placeholder)")
        axis, left, right = node[1], node[2], node[3]
        if axis == 0:
            m = (s0 + s1) / 2
            verify_tree(left, s0, m, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
            verify_tree(right, m, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
        elif axis == 1:
            m = (x0 + x1) / 2
            verify_tree(left, s0, s1, x0, m, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
            verify_tree(right, s0, s1, m, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
        elif axis == 2:
            m = (t0 + t1) / 2
            verify_tree(left, s0, s1, x0, x1, t0, m, br0, br1, bi0, bi1, R_num, R_den, stats)
            verify_tree(right, s0, s1, x0, x1, m, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
        elif axis == 3:
            m = (br0 + br1) / 2
            verify_tree(left, s0, s1, x0, x1, t0, t1, br0, m, bi0, bi1, R_num, R_den, stats)
            verify_tree(right, s0, s1, x0, x1, t0, t1, m, br1, bi0, bi1, R_num, R_den, stats)
        elif axis == 4:
            m = (bi0 + bi1) / 2
            verify_tree(left, s0, s1, x0, x1, t0, t1, br0, br1, bi0, m, R_num, R_den, stats)
            verify_tree(right, s0, s1, x0, x1, t0, t1, br0, br1, m, bi1, R_num, R_den, stats)
        else:
            fail("invalid split axis")
    elif tag == 1:
        verify_type1_leaf(node, s0, s1, x0, x1, t0, t1, R_num, R_den, stats)
    elif tag == 2:
        verify_type2_leaf(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
    elif tag == 3:
        verify_type3_leaf(node, s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1, R_num, R_den, stats)
    else:
        fail("unknown tree node tag")


def verify_full_tree(tree, R_num, R_den):
    stats = {"t1": 0, "t2": 0, "t3": 0, "arcs1": 0, "arcs3": 0}
    verify_tree(
        tree,
        Fraction(0), Fraction(1, 3),
        Fraction(0), Fraction(1),
        Fraction(0), Fraction(1),
        Fraction(-9, 16), Fraction(9, 16),
        Fraction(-9, 16), Fraction(9, 16),
        R_num, R_den, stats,
    )
    return stats


# ---------- Planted-Error Negative Controls (>= 6/6 must fail) ----------

def find_first_leaf(node, target_tag, box=None):
    if box is None:
        box = (
            Fraction(0), Fraction(1, 3),
            Fraction(0), Fraction(1),
            Fraction(0), Fraction(1),
            Fraction(-9, 16), Fraction(9, 16),
            Fraction(-9, 16), Fraction(9, 16),
        )
    if node[0] == target_tag:
        return node, box
    if node[0] == 0:
        axis, left, right = node[1], node[2], node[3]
        s0, s1, x0, x1, t0, t1, br0, br1, bi0, bi1 = box
        if axis == 0:
            m = (s0 + s1) / 2
            bL = (s0, m, x0, x1, t0, t1, br0, br1, bi0, bi1)
            bR = (m, s1, x0, x1, t0, t1, br0, br1, bi0, bi1)
        elif axis == 1:
            m = (x0 + x1) / 2
            bL = (s0, s1, x0, m, t0, t1, br0, br1, bi0, bi1)
            bR = (s0, s1, m, x1, t0, t1, br0, br1, bi0, bi1)
        elif axis == 2:
            m = (t0 + t1) / 2
            bL = (s0, s1, x0, x1, t0, m, br0, br1, bi0, bi1)
            bR = (s0, s1, x0, x1, m, t1, br0, br1, bi0, bi1)
        elif axis == 3:
            m = (br0 + br1) / 2
            bL = (s0, s1, x0, x1, t0, t1, br0, m, bi0, bi1)
            bR = (s0, s1, x0, x1, t0, t1, m, br1, bi0, bi1)
        else:
            m = (bi0 + bi1) / 2
            bL = (s0, s1, x0, x1, t0, t1, br0, br1, bi0, m)
            bR = (s0, s1, x0, x1, t0, t1, br0, br1, m, bi1)
        res = find_first_leaf(left, target_tag, bL)
        if res is not None:
            return res
        return find_first_leaf(right, target_tag, bR)
    return None


def run_negative_controls(tree):
    nc_passed = 0
    nc_total = 7

    leaf1, box1 = find_first_leaf(tree, 1)
    leaf2, box2 = find_first_leaf(tree, 2)
    leaf3, box3 = find_first_leaf(tree, 3)
    if leaf1 is None or leaf3 is None:
        fail("expected both Type 1 and Type 3 leaves for negative controls")

    def expect_fail(name, fn):
        nonlocal nc_passed
        try:
            fn()
        except ValueError:
            nc_passed += 1
            print("  [NC PASS] " + name + " -> rejected as expected")
            return
        fail("NEGATIVE CONTROL DID NOT FAIL: " + name)

    # NC1: Inflate target radius R to 65/100 = 0.65 on a Type 1 leaf
    expect_fail(
        "NC1: inflated radius R=65/100 on Type 1 leaf",
        lambda: verify_type1_leaf(leaf1, *box1[:6], 65, 100, {"t1": 0, "arcs1": 0}),
    )

    # NC2: Uncertified placeholder [0] in split tree
    bad_tree = [0, 0, [0], [0]]
    expect_fail(
        "NC2: uncertified [0] placeholder in tree",
        lambda: verify_full_tree(bad_tree, R_NUM, R_DEN),
    )

    # NC3: Drop one arc from a Type 1 circle cover
    bad_leaf1_arc = copy.deepcopy(leaf1)
    bad_leaf1_arc[3].pop()
    expect_fail(
        "NC3: missing arc in Type 1 circle cover",
        lambda: verify_type1_leaf(bad_leaf1_arc, *box1[:6], R_NUM, R_DEN, {"t1": 0, "arcs1": 0}),
    )

    # NC4: Zero out witness vector on all arcs of Type 1 leaf
    bad_leaf1_wit = copy.deepcopy(leaf1)
    for arc in bad_leaf1_wit[3]:
        arc[4] = 0
        arc[5] = 0
        arc[6] = 0
        arc[7] = 0
    expect_fail(
        "NC4: zeroed Type 1 witness vector",
        lambda: verify_type1_leaf(bad_leaf1_wit, *box1[:6], R_NUM, R_DEN, {"t1": 0, "arcs1": 0}),
    )

    # NC5: Non-positive cut weight lam=0 in Type 3 leaf
    bad_leaf3_lam = copy.deepcopy(leaf3)
    for arc in bad_leaf3_lam[3]:
        if len(arc[4]) > 0:
            arc[4][0][1] = 0
            break
    expect_fail(
        "NC5: non-positive cut weight lam=0 in Type 3 leaf",
        lambda: verify_type3_leaf(bad_leaf3_lam, *box3, R_NUM, R_DEN, {"t3": 0, "arcs3": 0}),
    )

    # NC6: Shift Type 3 disk center by +1/2 (breaks circle exclusion)
    bad_leaf3_c = copy.deepcopy(leaf3)
    bad_leaf3_c[1] += C_SCALE // 2
    expect_fail(
        "NC6: shifted Type 3 disk center",
        lambda: verify_type3_leaf(bad_leaf3_c, *box3, R_NUM, R_DEN, {"t3": 0, "arcs3": 0}),
    )

    # NC7: Type P cut violating |nu| <= mu (mu = 0 with nu != 0)
    bad_leaf2_p = [2, [[3, L_SCALE, 100, 0, W_SCALE, 0, 0]]]
    expect_fail(
        "NC7: Type P cut violating |nu| <= mu",
        lambda: verify_type2_leaf(bad_leaf2_p, *(box2 if box2 is not None else box3), R_NUM, R_DEN, {"t2": 0}),
    )

    return nc_passed, nc_total


def main():
    t_start = time.monotonic_ns()
    verify_prerequisites()

    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c57c_lb_v2_cert.json.gz")
    if not os.path.exists(cert_path):
        fail("certificate file not found: " + cert_path)

    with open(cert_path, "rb") as fb:
        raw_bytes = fb.read()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()

    if cert_path.endswith(".gz"):
        tree = json.loads(gzip.decompress(raw_bytes).decode("ascii"))
    else:
        tree = json.loads(raw_bytes.decode("ascii"))

    stats = verify_full_tree(tree, R_NUM, R_DEN)
    nc_passed, nc_total = run_negative_controls(tree)
    elapsed_ms = (time.monotonic_ns() - t_start) // 1000000

    print("VERIFIED: C_57c = B_u >= " + str(R_NUM) + "/" + str(R_DEN) + " (= 0.6130)")
    print("  cert_file : " + os.path.basename(cert_path) + " (" + str(len(raw_bytes)) + " bytes)")
    print("  sha256    : " + sha256)
    print("  leaves    : T1=" + str(stats["t1"]) + " T2=" + str(stats["t2"]) + " T3=" + str(stats["t3"]))
    print("  arcs      : A1=" + str(stats["arcs1"]) + " A3=" + str(stats["arcs3"]))
    print("  controls  : " + str(nc_passed) + "/" + str(nc_total) + " negative controls rejected")
    print("  elapsed   : " + str(elapsed_ms) + " ms")


if __name__ == "__main__":
    main()
