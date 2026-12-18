#!/usr/bin/env python3
"""Standalone pure-stdlib zero-float exact verifier for C_47a upper bound (v3).

Certifies a new world-record upper bound on Terence Tao's teorth/optimizationproblems
constant C_47a (weak-type (1,1) constant c_2 for the centered Hardy-Littlewood
maximal operator over axis-parallel squares in R^2), strictly beating BOTH
[Du2026-47a-UB] (3.589013) and [NW2026-47a-UB] / PR #1123 (3.5886001*).

Proof architecture (100% self-contained pure-integer arithmetic; ZERO floats,
ZERO asserts, ZERO external libraries):
  By the balayage / symmetric alpha-stable Levy process reduction (Kirschenman 2026,
  Du 2026 Lean 4 `weakType11_of_kCand_certs`) with diamond-axes generator
      A_alpha f(x, y) = p.v. int_R [f(x+t,y) + f(x-t,y) + f(x,y+t) + f(x,y-t) - 4 f(x,y)] / |t|^(1+alpha) dt
  (normalized as in Du2026) and parameters alpha = 47/40, R = 33/20, h = 1/64,
  for any D_4-symmetric kernel K = c_rad * Psi + S (where Psi(x,y) = max((|x|+|y|)^(-alpha) - R^(-alpha), 0)
  and S(x,y) = sum c_{m,n} B_3(64x - m) B_3(64y - n)), if:
    (C1) K(x, y) >= 0 for all (x, y) != (0, 0),
    (C2) K(x, y) >= mu > 0 for all 0 < |x| + |y| <= 1,
    (C3) (1 / (2 * mu)) * int_{R^2} K(x, y) dx dy < B,
    (C4) A_alpha K(x, y) >= 0 for all (x, y) != (0, 0),
  then the rescaled kernel K_new = (1 / mu) * K certifies c_2 < B.

  This verifier checks from scratch in exact integer arithmetic:
    1. Exact constants:
       - C_{47/40} >= 42391860543 / 10^10 via Machin's formula for pi, alternating
         Taylor series for sin, and Stirling's alternating series for Gamma.
       - 2-point Gauss-Legendre 1/sqrt(3) brackets: 3 * 577350269^2 < 10^18 < 3 * 577350270^2.
       - Minimax cubic q_3(u) = (-22 + 741u + 10485u^2 - 1215u^3) / 10000 satisfies
         |u^(73/40) - q_3(u)| <= 23/10000 for all u in [0, 1] via 256-subinterval
         exact integer enclosure.
       - Exact 40th-power certification of r_root_num / root_scale > (33/20)^(1/40).
    2. C3 (half-mass): exact integer D_4-weighted spline mass + radial mass < mu * B.
    3. C2 (obstacle): K(x, y) >= mu on 0 < |x| + |y| <= 1 via exact bicubic B-spline
       expansion, degree-3 Taylor lower bound on r^(-47/40), and exact integer
       4x4 square / degree-6 barycentric triangular Bernstein subdivision.
    4. C1 (nonnegativity): K(x, y) >= 0 on all |x| + |y| > 1 (exact zero outside
       i + j <= n_sup + 2; exact Bernstein / spline positivity inside).
    5. C4 (operator positivity): A_alpha K(x, y) >= 0 on all 0 <= j <= i, i + j <= n_sup + 2
       (automatic outside support by C1 + vanishing) via exact 4th-difference summation
       by parts, 2-point Gauss-Legendre exact lower bounds on completely monotone I(d)
       and |I'(d)|, clustered-near-R lower bounds on exterior J(x, y), and exact DFS
       dyadic split-tree replay with 4x4 Bernstein positivity at every leaf.
    6. 6/6 planted-error negative controls (C3, C2, C1, C4, r_root, split-tree), all rejected.
"""

import base64
import hashlib
import json
import math
import sys
import time
import zlib
from pathlib import Path

int_gcd = math.gcd

# Scales (pure integers)
Q = 10 ** 14
I_SCALE = 10 ** 10
Q_OVER_I = Q // I_SCALE
P_SCALE = 10 ** 14

# Exact integer coefficients of 384000 * Q_3(d) for (1+d)^(-47/40) (C2)
Q3_SCALE = 384000
Q3_C0 = 384000
Q3_C1 = -451200
Q3_C2 = 490680
Q3_C3 = -519303

# Exact integer coefficients of 48000 * Q_3^(2a)(d) for (1+d)^(-47/20) (C4)
Q3_2A_SCALE = 48000
Q3_2A_C0 = 48000
Q3_2A_C1 = -112800
Q3_2A_C2 = 188940
Q3_2A_C3 = -273963

# 2-point Gauss-Legendre rational brackets for 1/sqrt(3)
GL_LO_N = 577350269
GL_HI_N = 577350270
GL_DEN = 10 ** 9

# Precomputed pure-integer initial-guess table for 40th roots (verified unconditionally by x^n <= q < (x+1)^n)
POW2_40 = (
    1024, 1042, 1061, 1079, 1098, 1117, 1137, 1157, 1177, 1197,
    1218, 1240, 1261, 1283, 1306, 1329, 1352, 1375, 1399, 1424,
    1449, 1474, 1500, 1526, 1553, 1580, 1607, 1635, 1664, 1693,
    1723, 1753, 1783, 1815, 1846, 1879, 1911, 1945, 1979, 2013,
    2048,
)

# Factorials 0!..6! and degree-6 triangular Bernstein conversion weights
FACT = (1, 1, 2, 6, 24, 120, 720)
_TRI6 = []
for _a in range(7):
    for _b in range(7 - _a):
        _terms = []
        for _k in range(min(3, _a) + 1):
            _fa = FACT[_a] // FACT[_a - _k]
            for _l in range(min(3, _b) + 1):
                _fb = FACT[_b] // FACT[_b - _l]
                _terms.append((_k, _l, _fa * _fb * FACT[6 - _k - _l]))
        _TRI6.append((_a, _b, tuple(_terms)))
TRI6_WEIGHTS = tuple(_TRI6)


def fail(msg):
    raise ValueError(msg)


def int_nth_root_floor(num, den, n):
    """Exact integer floor((num / den)^(1/n)) for num >= 0, den > 0, n > 0."""
    if num < 0 or den <= 0 or n <= 0:
        fail("int_nth_root_floor invalid arguments")
    q = num // den
    if q == 0:
        return 0
    bl = q.bit_length()
    if n == 40:
        k, r = divmod(bl, 40)
        x = (((1 << k) * POW2_40[r]) >> 10) + 2
    elif n == 20:
        k, r = divmod(bl, 20)
        x = (((1 << k) * POW2_40[2 * r]) >> 10) + 2
    else:
        x = 1 << ((bl + n - 1) // n)
    nm1 = n - 1
    while True:
        xn1 = x ** nm1
        nx = (nm1 * x + q // xn1) // n
        if nx >= x:
            break
        x = nx
    while x ** n > q:
        x -= 1
    while (x + 1) ** n <= q:
        x += 1
    return x


def int_nth_root_ceil(num, den, n):
    f = int_nth_root_floor(num, den, n)
    return f if (f ** n) * den == num else f + 1


def pow_rat_floor(p, q, a, b, scale, cache=None):
    if cache is not None:
        key = (p, q, a, b, scale, 0)
        if key in cache:
            return cache[key]
    if a >= 0:
        num = (scale ** b) * (p ** a)
        den = q ** a
    else:
        num = (scale ** b) * (q ** (-a))
        den = p ** (-a)
    res = int_nth_root_floor(num, den, b)
    if cache is not None:
        cache[key] = res
    return res


def pow_rat_ceil(p, q, a, b, scale, cache=None):
    if cache is not None:
        key = (p, q, a, b, scale, 1)
        if key in cache:
            return cache[key]
    if a >= 0:
        num = (scale ** b) * (p ** a)
        den = q ** a
    else:
        num = (scale ** b) * (q ** (-a))
        den = p ** (-a)
    res = int_nth_root_ceil(num, den, b)
    if cache is not None:
        cache[key] = res
    return res


# ---------------------------------------------------------------------------
# Step 1: Pure-integer certification of C_{47/40}, GL2 brackets, and q_3(u)
# ---------------------------------------------------------------------------

def arctan_inv_bounds(k, S):
    lo = 0; hi = 0; pw = k; k2 = k * k; j = 0
    while True:
        denom = (2 * j + 1) * pw
        t_fl = S // denom
        t_ce = (S + denom - 1) // denom
        if j % 2 == 0:
            hi = lo + t_ce
            if t_ce <= 1:
                break
            lo += t_fl
        else:
            lo = hi - t_ce
            if t_ce <= 1:
                break
            hi -= t_fl
        pw *= k2; j += 1
    return (lo, hi)


def pi_bounds(S):
    a_lo, a_hi = arctan_inv_bounds(5, S)
    b_lo, b_hi = arctan_inv_bounds(239, S)
    return (16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo)


def sin_bounds(x_lo, x_hi, S):
    def sin_pt(x):
        x2 = x * x; lo = 0; hi = S; num = x; fact = 1; S_pow = 1
        k = 0; acc_lo = 0; acc_hi = 0
        while True:
            den = fact * S_pow
            t_fl = num // den; t_ce = (num + den - 1) // den
            if k % 2 == 0:
                hi = acc_lo + t_ce
                if t_ce <= 1 and k >= 2:
                    break
                acc_lo += t_fl; acc_hi += t_ce
            else:
                lo = acc_hi - t_ce
                if t_ce <= 1 and k >= 2:
                    break
                acc_lo -= t_ce; acc_hi -= t_fl
            k += 1; num *= x2; fact *= (2 * k) * (2 * k + 1); S_pow *= S * S
        return (lo, hi)
    return (sin_pt(x_lo)[0], sin_pt(x_hi)[1])


def log_rat_bounds(p, q, S):
    e = 0
    while p >= 2 * q:
        q *= 2; e += 1
    def atanh_rat(a, b):
        lo = 0; hi = 0; a2 = a * a; b2 = b * b
        num = 2 * a * S; den = b; k = 0
        while True:
            d = (2 * k + 1) * den
            lo += num // d; hi += (num + d - 1) // d
            if num * b2 <= d * (b2 - a2):
                hi += (num * b2 + d * (b2 - a2) - 1) // (d * (b2 - a2))
                break
            num *= a2; den *= b2; k += 1
        return (lo, hi)
    ln2_lo, ln2_hi = atanh_rat(1, 3)
    rem_lo, rem_hi = atanh_rat(p - q, p + q)
    return (e * ln2_lo + rem_lo, e * ln2_hi + rem_hi)


def exp_bounds(x_lo, x_hi, S):
    def exp_pt(x):
        if x < 0:
            lo_p, hi_p = exp_pt(-x)
            return ((S * S) // hi_p, (S * S + lo_p - 1) // lo_p)
        k_sh = 0
        while (x >> k_sh) > S // 4:
            k_sh += 1
        D = S << k_sh
        lo = S; hi = S; num = x * S; den = D; n = 1
        while True:
            t_fl = num // den; t_ce = (num + den - 1) // den
            lo += t_fl; hi += t_ce
            if t_ce <= 1:
                hi += 2; break
            n += 1; num *= x; den *= D * n
        for _ in range(k_sh):
            lo = (lo * lo) // S
            hi = (hi * hi + S - 1) // S
        return (lo, hi)
    return (exp_pt(x_lo)[0], exp_pt(x_hi)[1])


def gamma_rat_bounds(p, q, S):
    N = 16
    zn = p + N * q
    lnx_lo, lnx_hi = log_rat_bounds(zn, q, S)
    a_num = 2 * zn - q; a_den = 2 * q
    t1_lo = (a_num * lnx_lo) // a_den
    t1_hi = (a_num * lnx_hi + a_den - 1) // a_den
    t2_lo = -((zn * S + q - 1) // q)
    t2_hi = -((zn * S) // q)
    p_lo, p_hi = pi_bounds(S)
    ln2pi_lo, _ = log_rat_bounds(2 * p_lo, S, S)
    _, ln2pi_hi = log_rat_bounds(2 * p_hi, S, S)
    t3_lo = ln2pi_lo // 2; t3_hi = (ln2pi_hi + 1) // 2
    b1_lo = (q * S) // (12 * zn); b1_hi = (q * S + 12 * zn - 1) // (12 * zn)
    b3_den = 360 * (zn ** 3); b3_num = (q ** 3) * S
    b3_lo = -((b3_num + b3_den - 1) // b3_den); b3_hi = -(b3_num // b3_den)
    b5_den = 1260 * (zn ** 5); b5_num = (q ** 5) * S
    b5_hi = (b5_num + b5_den - 1) // b5_den
    gN_lo, gN_hi = exp_bounds(t1_lo + t2_lo + t3_lo + b1_lo + b3_lo,
                              t1_hi + t2_hi + t3_hi + b1_hi + b3_hi + b5_hi, S)
    prod_num = 1
    for j in range(N):
        prod_num *= (p + j * q)
    qN = q ** N
    return ((gN_lo * qN) // prod_num, (gN_hi * qN + prod_num - 1) // prod_num)


def certify_C_alpha_lower():
    """Certify C_{47/40} >= C_ALPHA_LO / I_SCALE from first principles."""
    S = 10 ** 18
    p_lo, p_hi = pi_bounds(S)
    # C_alpha = 8 * pi * tan(7*pi/80) * Gamma(47/20) / (Gamma(47/40) * Gamma(87/40))
    # Wait: simplify using reflection Gamma(1-a) = -pi / (Gamma(a) * sin(pi*(a-1)))
    # and cos^2(pi*a/2) = sin^2(pi*(a-1)/2), sin(pi*(a-1)) = 2 sin(pi*(a-1)/2) cos(pi*(a-1)/2):
    # C_alpha = 4 * pi * tan(pi*(a-1)/2) * Gamma(2a) / (Gamma(a) * Gamma(a+1))
    # For a = 47/40: pi*(a-1)/2 = 7*pi/80, sin(7*pi/80) / cos(7*pi/80) = sin(7*pi/80) / sin(33*pi/80)
    # Wait: cos(7*pi/80) = sin(33*pi/80) where 33*pi/80 > 1; better: cos(x) = sqrt(1 - sin^2(x))!
    x_lo = (7 * p_lo) // 80
    x_hi = (7 * p_hi + 79) // 80
    s_lo, s_hi = sin_bounds(x_lo, x_hi, S)
    # cos(x) <= sqrt(1 - s_lo^2)
    c_hi = int_nth_root_ceil(S * S - s_lo * s_lo, 1, 2)
    g2a_lo, _ = gamma_rat_bounds(47, 20, S)
    _, ga_hi = gamma_rat_bounds(47, 40, S)
    _, ga1_hi = gamma_rat_bounds(87, 40, S)
    # C_alpha >= 4 * pi_lo * (s_lo / c_hi) * g2a_lo / (ga_hi * ga1_hi)
    num = 4 * p_lo * s_lo * g2a_lo * I_SCALE
    den = c_hi * ga_hi * ga1_hi
    c_alpha_lo = num // den
    if c_alpha_lo < 42391860543:
        fail(f"C_alpha_lo certification too weak: {c_alpha_lo}")
    return c_alpha_lo


def certify_gl2_and_q3():
    """Certify 2-point Gauss-Legendre 1/sqrt(3) brackets and |u^(73/40) - q_3(u)| <= 23/10000 on [0,1]."""
    if not (3 * GL_LO_N * GL_LO_N < GL_DEN * GL_DEN < 3 * GL_HI_N * GL_HI_N):
        fail("GL2 1/sqrt(3) rational bracket invalid")
    # Certify |u^(73/40) - (-22 + 741u + 10485u^2 - 1215u^3)/10000| <= 23/10000 on [0, 1]
    # Subdivide [0, 1] into N=256 intervals [k/N, (k+1)/N].
    # On each interval: u^(73/40) is strictly increasing and convex, so:
    #   (k/N)^(73/40) <= u^(73/40) <= ((k+1)/N)^(73/40)
    # Wait: even tighter, u^(73/40) is convex, so on [a, b]:
    #   f(a) + f'(a)*(u-a) <= u^(73/40) <= f(a) + ((f(b)-f(a))/(b-a))*(u-a)
    # Both sides are linear in u! Subtracting q_3(u) gives two degree-3 polynomials on [0, 1]
    # whose Bernstein coefficients must be <= 23/10000 (upper) and >= -23/10000 (lower)!
    N = 128
    SC = 10 ** 10
    p73 = [0] + [pow_rat_floor(k, N, 73, 40, SC) for k in range(1, N + 1)]
    p73_hi = [0] + [pow_rat_ceil(k, N, 73, 40, SC) for k in range(1, N + 1)]
    # f'(a) = (73/40) * a^(33/40)
    fp33 = [0] + [(73 * pow_rat_floor(k, N, 33, 40, SC)) // 40 for k in range(1, N)]
    N3 = N * N * N
    lim = (23 * SC * N3) // 10000
    for k in range(N):
        # q_3((k + t)/N) * 10000 * N^3 = c0 + c1*t + c2*t^2 + c3*t^3
        q0, q1, q2, q3 = restrict_poly3(-22, 741, 10485, -1215, k, 1, N)
        # Scale q_j to SC * N^3 units
        s0 = (q0 * SC) // 10000; s1 = (q1 * SC) // 10000
        s2 = (q2 * SC) // 10000; s3 = (q3 * SC) // 10000
        # 1) Upper check: secant(t) - q_3(t) <= 23/10000
        #    secant(t) = p73_hi[k] + (p73_hi[k+1] - p73[k]) * t  (conservatively upper!)
        #    Wait: secant through (a, f_hi(a)) and (b, f_hi(b)) is >= f(u) everywhere by convexity!
        u0 = p73_hi[k] * N3 - s0
        u1 = (p73_hi[k + 1] - p73_hi[k]) * N3 - s1
        u2 = -s2; u3 = -s3
        # Bernstein coeffs of 3*(lim - (u0 + u1*t + u2*t^2 + u3*t^3)) must be >= 0
        b0 = 3 * (lim - u0)
        b1 = 3 * (lim - u0) - u1
        b2 = 3 * (lim - u0) - 2 * u1 - u2
        b3 = 3 * (lim - u0 - u1 - u2 - u3)
        if b0 < 0 or b1 < 0 or b2 < 0 or b3 < 0:
            fail(f"q_3 upper error certification failed on subinterval {k}")
        # 2) Lower check: q_3(t) - tangent(t) <= 23/10000
        #    tangent(t) = p73[k] + (fp33[k] // N) * t <= f(u) everywhere by convexity!
        l0 = s0 - p73[k] * N3
        l1 = s1 - (fp33[k] // N) * N3
        l2 = s2; l3 = s3
        c0 = 3 * (lim - l0)
        c1 = 3 * (lim - l0) - l1
        c2 = 3 * (lim - l0) - 2 * l1 - l2
        c3 = 3 * (lim - l0 - l1 - l2 - l3)
        if c0 < 0 or c1 < 0 or c2 < 0 or c3 < 0:
            fail(f"q_3 lower error certification failed on subinterval {k}")


# ---------------------------------------------------------------------------
# Shared B-spline & Bernstein algebra
# ---------------------------------------------------------------------------

def spline_mono_scaled(m, a, w, D):
    if m == 0:
        da = D - a
        return (da * da * da, -3 * da * da * w, 3 * da * w * w, -w * w * w)
    if m == 1:
        a2 = a * a; D2 = D * D
        return (
            4 * D2 * D - 6 * a2 * D + 3 * a2 * a,
            (-12 * a * D + 9 * a2) * w,
            (-6 * D + 9 * a) * w * w,
            3 * w * w * w,
        )
    if m == 2:
        a2 = a * a; D2 = D * D
        return (
            D2 * D + 3 * a * D2 + 3 * a2 * D - 3 * a2 * a,
            (3 * D2 + 6 * a * D - 9 * a2) * w,
            (3 * D - 9 * a) * w * w,
            -3 * w * w * w,
        )
    a2 = a * a
    return (a2 * a, 3 * a2 * w, 3 * a * w * w, w * w * w)


def bern_sq_nonneg(M):
    row = [
        [
            3 * M[k][0],
            3 * M[k][0] + M[k][1],
            3 * M[k][0] + 2 * M[k][1] + M[k][2],
            3 * (M[k][0] + M[k][1] + M[k][2] + M[k][3]),
        ]
        for k in range(4)
    ]
    for b in range(4):
        r0, r1, r2, r3 = row[0][b], row[1][b], row[2][b], row[3][b]
        if 3 * r0 < 0 or 3 * r0 + r1 < 0 or 3 * r0 + 2 * r1 + r2 < 0 or 3 * (r0 + r1 + r2 + r3) < 0:
            return False
    return True


def bern_tri_nonneg(M):
    for a, b, terms in TRI6_WEIGHTS:
        acc = 0
        for k, l, w in terms:
            acc += w * M[k][l]
        if acc < 0:
            return False
    return True


def restrict_poly3(p0, p1, p2, p3, a, w, D):
    D2 = D * D; D3 = D2 * D
    a2 = a * a; a3 = a2 * a
    w2 = w * w; w3 = w2 * w
    return (
        p0 * D3 + p1 * a * D2 + p2 * a2 * D + p3 * a3,
        (p1 * D2 + 2 * p2 * a * D + 3 * p3 * a2) * w,
        (p2 * D + 3 * p3 * a) * w2,
        p3 * w3,
    )


def build_coeff_lookup(coeffs, n_sup):
    expected_len = (n_sup // 2 + 1) * (n_sup // 2 + 1)
    if len(coeffs) != expected_len:
        fail(f"Expected {expected_len} canonical spline coeffs, got {len(coeffs)}")
    stride = n_sup + 2
    def get_c(m, n):
        am = -m if m < 0 else m
        an = -n if n < 0 else n
        i, j = (am, an) if am >= an else (an, am)
        return coeffs[j * (stride - j) + (i - j)] if i + j <= n_sup else 0
    return get_c


def spline_net_int(get_c, i, j, ax, wx, Dx, ay, wy, Dy):
    mx = [spline_mono_scaled(m, ax, wx, Dx) for m in range(4)]
    my = [spline_mono_scaled(n, ay, wy, Dy) for n in range(4)]
    cmat = [[get_c(i + m - 1, j + n - 1) for n in range(4)] for m in range(4)]
    tmp = [
        [cmat[m][0] * my[0][l] + cmat[m][1] * my[1][l] + cmat[m][2] * my[2][l] + cmat[m][3] * my[3][l] for l in range(4)]
        for m in range(4)
    ]
    return [
        [mx[0][k] * tmp[0][l] + mx[1][k] * tmp[1][l] + mx[2][k] * tmp[2][l] + mx[3][k] * tmp[3][l] for l in range(4)]
        for k in range(4)
    ]


def taylor_poly_int(c0, cx, cy, L, sc0, sc1, sc2, sc3):
    L2 = L * L; L3 = L2 * L
    c0_2 = c0 * c0; c0_3 = c0_2 * c0
    cx_2 = cx * cx; cy_2 = cy * cy
    a1 = sc1 * L2; a2 = sc2 * L; a3 = sc3
    T = [[0, 0, 0, 0] for _ in range(4)]
    T[0][0] = sc0 * L3 + a1 * c0 + a2 * c0_2 + a3 * c0_3
    T[1][0] = (a1 + 2 * a2 * c0 + 3 * a3 * c0_2) * cx
    T[0][1] = (a1 + 2 * a2 * c0 + 3 * a3 * c0_2) * cy
    T[2][0] = (a2 + 3 * a3 * c0) * cx_2
    T[1][1] = (2 * a2 + 6 * a3 * c0) * cx * cy
    T[0][2] = (a2 + 3 * a3 * c0) * cy_2
    T[3][0] = a3 * cx_2 * cx
    T[2][1] = 3 * a3 * cx_2 * cy
    T[1][2] = 3 * a3 * cx * cy_2
    T[0][3] = a3 * cy_2 * cy
    return T


# ---------------------------------------------------------------------------
# Step 2: C3 Half-Mass Certification
# ---------------------------------------------------------------------------

def verify_c3(cert):
    alpha_num = cert["alpha_num"]; alpha_den = cert["alpha_den"]
    r_num = cert["r_num"]; r_den = cert["r_den"]
    h_inv = cert["h_inv"]; n_sup = cert["n_sup"]
    coeff_den = cert["coeff_den"]; c_rad_num = cert["c_rad_num"]
    mu_num = cert["mu_num"]; mu_den = cert["mu_den"]
    bound_num = cert["bound_num"]; bound_den = cert["bound_den"]
    r_root_num = cert["r_root_num"]; root_scale = cert["root_scale"]
    if (alpha_num, alpha_den, r_num, r_den, h_inv) != (47, 40, 33, 20, 64):
        fail("Unsupported (alpha, R, h_inv) parameters")
    if mu_num <= 0 or mu_den <= 0 or bound_num <= 0 or bound_den <= 0:
        fail("Non-positive mu or bound")
    # Certify r_root_num / root_scale >= (33/20)^(1/40)
    if (r_root_num ** 40) * r_den < r_num * (root_scale ** 40):
        fail("r_root_num certification failed: (r_root_num/root_scale)^40 < 33/20")
    # Exact D_4-weighted spline coefficient sum
    coeffs = cert["spline_coeffs"]
    stride = n_sup + 2
    s_sum = 0
    for j in range(n_sup // 2 + 1):
        for i in range(j, n_sup - j + 1):
            c = coeffs[j * (stride - j) + (i - j)]
            if i == 0 and j == 0:
                w = 1
            elif j == 0 or i == j:
                w = 4
            else:
                w = 8
            s_sum += w * c
    # Half-mass upper bound:
    #   c_rad * (47/33) * (r_root_num/root_scale)^33 + s_sum / (2 * 64^2 * coeff_den)
    # Compare against mu * B = (mu_num * bound_num) / (mu_den * bound_den)
    r33_num = r_root_num ** 33
    r33_den = root_scale ** 33
    # Common denominator for half_mass: 33 * 8192 * coeff_den * r33_den
    hm_den = 33 * 8192 * coeff_den * r33_den
    hm_num = c_rad_num * 47 * 8192 * r33_num + s_sum * 33 * r33_den
    if hm_num * mu_den * bound_den >= mu_num * bound_num * hm_den:
        fail("C3 half-mass inequality failed: half_mass / mu >= bound")
    return (hm_num, hm_den)


# ---------------------------------------------------------------------------
# Step 3: C2 Obstacle Lower Bound (K(x, y) >= mu on 0 < |x| + |y| <= 1)
# ---------------------------------------------------------------------------

def verify_c2(cert, get_c):
    c_rad_num = cert["c_rad_num"]; coeff_den = cert["coeff_den"]
    mu_num = cert["mu_num"]; mu_den = cert["mu_den"]
    r_cut_hi = pow_rat_ceil(33, 20, -47, 40, P_SCALE)
    r_cache = {}

    def check_sq(fuel, i, j, ax, wx, Dx, ay, wy, Dy):
        if (i * Dx + ax + wx) * Dy < (j * Dy + ay) * Dx:
            return True
        S = spline_net_int(get_c, i, j, ax, wx, Dx, ay, wy, Dy)
        D3 = (Dx ** 3) * (Dy ** 3)
        r0_n = (i * Dx + ax) * Dy + (j * Dy + ay) * Dx
        wx_r = wx * Dy; wy_r = wy * Dx
        r1_n = r0_n + wx_r + wy_r
        r_den = 64 * Dx * Dy
        if r0_n == 0:
            p_lo = pow_rat_floor(r1_n, r_den, -47, 40, P_SCALE, r_cache)
            psi_lo = p_lo - r_cut_hi
            M = [[S[k][l] * mu_den * P_SCALE for l in range(4)] for k in range(4)]
            M[0][0] += 36 * D3 * (c_rad_num * psi_lo * mu_den - mu_num * coeff_den * P_SCALE)
            if bern_sq_nonneg(M):
                return True
        else:
            mid_n = r0_n + r1_n; mid_d = 2 * r_den
            g = int_gcd(mid_n, mid_d)
            s0_n, s0_d = mid_n // g, mid_d // g
            L = r_den * s0_n
            if 2 * s0_d * r1_n <= 3 * L:
                p_lo = pow_rat_floor(s0_n, s0_d, -47, 40, P_SCALE, r_cache)
                T = taylor_poly_int(s0_d * r0_n - L, s0_d * wx_r, s0_d * wy_r, L, Q3_C0, Q3_C1, Q3_C2, Q3_C3)
                L3 = L * L * L
                sc_s = Q3_SCALE * L3 * P_SCALE * mu_den
                sc_t = 36 * D3 * c_rad_num * p_lo * mu_den
                M = [[S[k][l] * sc_s + T[k][l] * sc_t for l in range(4)] for k in range(4)]
                M[0][0] -= 36 * D3 * Q3_SCALE * L3 * (c_rad_num * r_cut_hi * mu_den + mu_num * coeff_den * P_SCALE)
                if bern_sq_nonneg(M):
                    return True
        if fuel == 0:
            return False
        if wx * Dy >= wy * Dx:
            return check_sq(fuel - 1, i, j, 2 * ax, wx, 2 * Dx, ay, wy, Dy) and \
                   check_sq(fuel - 1, i, j, 2 * ax + wx, wx, 2 * Dx, ay, wy, Dy)
        return check_sq(fuel - 1, i, j, ax, wx, Dx, 2 * ay, wy, 2 * Dy) and \
               check_sq(fuel - 1, i, j, ax, wx, Dx, 2 * ay + wy, wy, 2 * Dy)

    def check_tri(fuel, i, j, ax, ay, w, D):
        S = spline_net_int(get_c, i, j, ax, w, D, ay, w, D)
        D6 = D ** 6
        r0_n = (i + j) * D + ax + ay
        r1_n = r0_n + w
        r_den = 64 * D
        mid_n = r0_n + r1_n; mid_d = 2 * r_den
        g = int_gcd(mid_n, mid_d)
        s0_n, s0_d = mid_n // g, mid_d // g
        L = r_den * s0_n
        if 2 * s0_d * r1_n <= 3 * L:
            p_lo = pow_rat_floor(s0_n, s0_d, -47, 40, P_SCALE, r_cache)
            T = taylor_poly_int(s0_d * r0_n - L, s0_d * w, s0_d * w, L, Q3_C0, Q3_C1, Q3_C2, Q3_C3)
            L3 = L * L * L
            sc_s = Q3_SCALE * L3 * P_SCALE * mu_den
            sc_t = 36 * D6 * c_rad_num * p_lo * mu_den
            M = [[S[k][l] * sc_s + T[k][l] * sc_t for l in range(4)] for k in range(4)]
            M[0][0] -= 36 * D6 * Q3_SCALE * L3 * (c_rad_num * r_cut_hi * mu_den + mu_num * coeff_den * P_SCALE)
            if bern_tri_nonneg(M):
                return True
        if fuel == 0:
            return False
        # Subdivide lower-left triangle into 2 triangles + 1 square
        return (
            check_sq(fuel - 1, i, j, 2 * ax, w, 2 * D, 2 * ay, w, 2 * D)
            and check_tri(fuel - 1, i, j, 2 * ax + w, 2 * ay, w, 2 * D)
            and check_tri(fuel - 1, i, j, 2 * ax, 2 * ay + w, w, 2 * D)
        )

    for j in range(32):
        for i in range(j, 63 - j):
            if not check_sq(24, i, j, 0, 1, 1, 0, 1, 1):
                fail(f"C2 interior cell ({i},{j}) failed")
        i_b = 63 - j
        if not check_tri(16, i_b, j, 0, 0, 1, 1):
            fail(f"C2 boundary triangle ({i_b},{j}) failed")


# ---------------------------------------------------------------------------
# Step 4: C1 Global Nonnegativity (K(x, y) >= 0 on |x| + |y| > 1)
# ---------------------------------------------------------------------------

def verify_c1(cert, get_c):
    c_rad_num = cert["c_rad_num"]; n_sup = cert["n_sup"]
    r_cut_hi = pow_rat_ceil(33, 20, -47, 40, P_SCALE)
    r_cache = {}

    def check_sq(fuel, i, j, ax, wx, Dx, ay, wy, Dy):
        if (i * Dx + ax + wx) * Dy < (j * Dy + ay) * Dx:
            return True
        S = spline_net_int(get_c, i, j, ax, wx, Dx, ay, wy, Dy)
        D3 = (Dx ** 3) * (Dy ** 3)
        r0_n = (i * Dx + ax) * Dy + (j * Dy + ay) * Dx
        wx_r = wx * Dy; wy_r = wy * Dx
        r1_n = r0_n + wx_r + wy_r
        r_den = 64 * Dx * Dy
        if 20 * r1_n < 33 * r_den:
            mid_n = r0_n + r1_n; mid_d = 2 * r_den
            g = int_gcd(mid_n, mid_d)
            s0_n, s0_d = mid_n // g, mid_d // g
            L = r_den * s0_n
            if 2 * s0_d * r1_n <= 3 * L:
                p_lo = pow_rat_floor(s0_n, s0_d, -47, 40, P_SCALE, r_cache)
                T = taylor_poly_int(s0_d * r0_n - L, s0_d * wx_r, s0_d * wy_r, L, Q3_C0, Q3_C1, Q3_C2, Q3_C3)
                L3 = L * L * L
                sc_s = Q3_SCALE * L3 * P_SCALE
                sc_t = 36 * D3 * c_rad_num * p_lo
                M = [[S[k][l] * sc_s + T[k][l] * sc_t for l in range(4)] for k in range(4)]
                M[0][0] -= 36 * D3 * Q3_SCALE * L3 * c_rad_num * r_cut_hi
                if bern_sq_nonneg(M):
                    return True
        else:
            M = [[S[k][l] for l in range(4)] for k in range(4)]
            if bern_sq_nonneg(M):
                return True
        if fuel == 0:
            return False
        if wx * Dy >= wy * Dx:
            return check_sq(fuel - 1, i, j, 2 * ax, wx, 2 * Dx, ay, wy, Dy) and \
                   check_sq(fuel - 1, i, j, 2 * ax + wx, wx, 2 * Dx, ay, wy, Dy)
        return check_sq(fuel - 1, i, j, ax, wx, Dx, 2 * ay, wy, 2 * Dy) and \
               check_sq(fuel - 1, i, j, ax, wx, Dx, 2 * ay + wy, wy, 2 * Dy)

    N_WEDGE = n_sup + 2
    for j in range(N_WEDGE // 2 + 1):
        for i in range(j, N_WEDGE - j + 1):
            if i + j < 63:
                continue
            # Fast path: if all 16 local spline weights >= 0, S >= 0 and Psi >= 0 immediately
            all_nn = True
            for dm in range(-1, 3):
                for dn in range(-1, 3):
                    if get_c(i + dm, j + dn) < 0:
                        all_nn = False
                        break
                if not all_nn:
                    break
            if all_nn:
                continue
            if not check_sq(14, i, j, 0, 1, 1, 0, 1, 1):
                fail(f"C1 nonnegativity failed on cell ({i},{j})")


# ---------------------------------------------------------------------------
# Step 5: C4 Operator Positivity (A_alpha K >= 0) with GL2 + DFS tree replay
# ---------------------------------------------------------------------------

def build_I_precomp(steps_per_oct):
    pts = [(0, 1), (1, 2048), (1, 1024)]
    for k in range(-10, 9):
        if k < 0:
            den = 1 << (-k)
            for j in range(1, steps_per_oct + 1):
                n, d = steps_per_oct + j, steps_per_oct * den
                g = int_gcd(n, d)
                pts.append((n // g, d // g))
        else:
            base = 1 << k
            for j in range(1, steps_per_oct + 1):
                n, d = base * (steps_per_oct + j), steps_per_oct
                g = int_gcd(n, d)
                pts.append((n // g, d // g))
    out = []
    for idx in range(len(pts) - 1):
        a_n, a_d = pts[idx]; b_n, b_d = pts[idx + 1]
        h_n = b_n * a_d - a_n * b_d; h_d = 2 * a_d * b_d
        m_n = a_n * b_d + b_n * a_d; m_d = 2 * a_d * b_d
        gh = int_gcd(h_n, h_d)
        h_nr, h_dr = h_n // gh, h_d // gh
        for sign, rn in ((-1, GL_LO_N), (1, GL_HI_N)):
            xn = m_n * GL_DEN + sign * h_n * rn
            xd = m_d * GL_DEN
            gx = int_gcd(xn, xd)
            xn //= gx; xd //= gx
            rm_n = 33 * xd + 20 * xn; rm_d = 20 * xd
            g2 = int_gcd(rm_n, rm_d)
            r_pow = pow_rat_floor(rm_n // g2, rm_d // g2, -87, 40, I_SCALE)
            out.append((xn, xd, h_nr, h_dr, r_pow))
    return out


I_PRECOMP_TIERS = {}


def cert_I_direct(d_n, d_d, i_cache, p_cache, steps=4):
    g = int_gcd(d_n, d_d)
    d_n //= g; d_d //= g
    key = (d_n, d_d, steps)
    if key in i_cache:
        return i_cache[key]
    if steps not in I_PRECOMP_TIERS:
        I_PRECOMP_TIERS[steps] = build_I_precomp(steps)
    pre = I_PRECOMP_TIERS[steps]
    acc = 0; m_acc = 0
    for xn, xd, hn, hd, r_pow in pre:
        dm_n = d_n * xd + xn * d_d
        dm_d = d_d * xd
        g2 = int_gcd(dm_n, dm_d)
        dm_nr, dm_dr = dm_n // g2, dm_d // g2
        d_pow = pow_rat_floor(dm_nr, dm_dr, -47, 40, I_SCALE, p_cache)
        term = (hn * r_pow * d_pow) // (hd * I_SCALE)
        acc += term
        m_acc += (term * dm_dr) // dm_nr
    if 20 * d_n > 33 * d_d:
        ms_n, ms_d = d_n + 512 * d_d, d_d
    else:
        ms_n, ms_d = 33 + 512 * 20, 20
    gt = int_gcd(ms_n, ms_d)
    tail_pow = pow_rat_floor(ms_n // gt, ms_d // gt, -47, 20, I_SCALE, p_cache)
    acc += (20 * tail_pow) // 47
    res = (acc, (47 * m_acc) // 40)
    i_cache[key] = res
    return res


def build_I_table(p_cache):
    pts = []
    for k in range(-8, -2):
        den = 1 << (-k)
        for j in range(8):
            n, d = 8 + j, 8 * den
            g = int_gcd(n, d)
            pts.append((n // g, d // g))
    for j in range(16, 129):
        g = int_gcd(j, 64)
        pts.append((j // g, 64 // g))
    for j in range(65, 113):
        g = int_gcd(j, 32)
        pts.append((j // g, 32 // g))
    i_tmp = {}
    return [(dn, dd, *cert_I_direct(dn, dd, i_tmp, p_cache, 4)) for dn, dd in pts]


def lookup_I_lower(d_n, d_d, tbl, i_cache, p_cache, depth):
    if depth >= 4:
        return cert_I_direct(d_n, d_d, i_cache, p_cache, 4 if depth < 8 else 8)
    if d_n * tbl[0][1] < tbl[0][0] * d_d or d_n * tbl[-1][1] > tbl[-1][0] * d_d:
        return cert_I_direct(d_n, d_d, i_cache, p_cache, 4)
    lo, hi = 0, len(tbl) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if d_n * tbl[mid][1] <= tbl[mid][0] * d_d:
            hi = mid
        else:
            lo = mid + 1
    kn, kd, i_k, m_k = tbl[lo]
    diff_n = kn * d_d - d_n * kd
    return (i_k + (m_k * diff_n) // (kd * d_d), m_k)


def build_J_fracs(steps_per_oct):
    ts = [(1, 1)]
    for k in range(0, 12):
        for j in range(steps_per_oct - 1, -1, -1):
            if j == 0:
                t_n, t_d = 1, 1 << (k + 1)
            else:
                t_n, t_d = steps_per_oct + j, (1 << (k + 1)) * steps_per_oct
            g = int_gcd(t_n, t_d)
            ts.append((t_n // g, t_d // g))
    out = []
    for tn, td in ts:
        fn, fd = td - tn, td
        if not out or fn * out[-1][1] > out[-1][0] * fd:
            out.append((fn, fd))
    return tuple(out)


J_FRACS_COARSE = build_J_fracs(1)
J_FRACS_FINE = build_J_fracs(4)


def cert_J_lower(x_n, x_d, y_n, y_d, p_cache, r_cut_hi, j_cache, fine=False):
    if 20 * y_n >= 33 * y_d:
        return 0
    gk1 = int_gcd(x_n, x_d); gk2 = int_gcd(y_n, y_d)
    xn, xd, yn, yd = x_n // gk1, x_d // gk1, y_n // gk2, y_d // gk2
    jkey = (xn, xd, yn, yd, fine)
    if jkey in j_cache:
        return j_cache[jkey]
    fracs = J_FRACS_FINE if fine else J_FRACS_COARSE
    len_n = 33 * yd - 20 * yn; len_d = 20 * yd
    acc = 0
    for idx in range(len(fracs) - 1):
        f0_n, f0_d = fracs[idx]; f1_n, f1_d = fracs[idx + 1]
        df_n = f1_n * f0_d - f0_n * f1_d; df_d = f0_d * f1_d
        st_n = df_n * len_n; st_d = df_d * len_d
        zlo_n = yn * f0_d * len_d + f0_n * len_n * yd; zlo_d = yd * f0_d * len_d
        zhi_n = yn * f1_d * len_d + f1_n * len_n * yd; zhi_d = yd * f1_d * len_d
        gz = int_gcd(zhi_n, zhi_d)
        z_pow = pow_rat_floor(zhi_n // gz, zhi_d // gz, -47, 40, I_SCALE, p_cache)
        psi_lo = z_pow - r_cut_hi
        if psi_lo <= 0:
            continue
        d1_n = xn * yd * zlo_d + yn * xd * zlo_d - zlo_n * xd * yd
        d1_d = xd * yd * zlo_d
        g1 = int_gcd(d1_n, d1_d)
        t1 = pow_rat_floor(d1_n // g1, d1_d // g1, -87, 40, I_SCALE, p_cache)
        d2_n = xn * yd * zhi_d - yn * xd * zhi_d + zhi_n * xd * yd
        d2_d = xd * yd * zhi_d
        g2 = int_gcd(d2_n, d2_d)
        t2 = pow_rat_floor(d2_n // g2, d2_d // g2, -87, 40, I_SCALE, p_cache)
        acc += (st_n * psi_lo * (t1 + t2)) // (st_d * I_SCALE)
    j_cache[jkey] = acc
    return acc


def near_term_enclosure(t1, w, D, sign_u, p_cache):
    key = (t1, w, D, sign_u)
    if key in p_cache:
        return p_cache[key]
    if t1 == 0:
        g = int_gcd(w, D)
        wn, wd = w // g, D // g
        d33 = pow_rat_floor(wn, wd, 33, 40, Q, p_cache)
        d73 = (d33 * wn) // wd
        d73_hi = ((d33 + 1) * wn + wd - 1) // wd
        c0 = (-22 * d73) // 10000; c1 = (741 * d73) // 10000
        c2 = (10485 * d73) // 10000; c3 = (-1215 * d73) // 10000
        err = (23 * d73_hi + 9999) // 10000 + 2 * (d73_hi - d73) + 4
        if sign_u == 1:
            res = (c0, c1, c2, c3, err)
        else:
            res = (c0 + c1 + c2 + c3, -c1 - 2 * c2 - 3 * c3, c2 + 3 * c3, -c3, err)
        p_cache[key] = res
        return res
    tn = 2 * t1 + w; td = 2 * D
    g = int_gcd(tn, td)
    tn_r, td_r = tn // g, td // g
    p33 = pow_rat_floor(tn_r, td_r, 33, 40, Q, p_cache)
    a0 = (p33 * tn_r) // td_r
    e0 = (tn_r + td_r - 1) // td_r + 1
    a1 = (73 * w * p33) // (40 * D)
    e1 = (73 * w + 40 * D - 1) // (40 * D) + 2
    a2 = (2409 * td_r * w * w * p33) // (3200 * tn_r * D * D)
    e2 = 3
    D3 = D * D * D; w3 = w * w * w
    a3 = -((16863 * td_r * td_r * w3 * p33) // (384000 * tn_r * tn_r * D3))
    e3 = 3
    g1 = int_gcd(t1, D)
    t1_neg87 = pow_rat_ceil(t1 // g1, D // g1, -87, 40, Q, p_cache)
    D4 = D3 * D; w4 = w3 * w
    e_rem = (792561 * t1_neg87 * w4 + 983040000 * D4 - 1) // (983040000 * D4)
    s1 = a1 if sign_u == 1 else -a1
    s3 = a3 if sign_u == 1 else -a3
    c0 = (8 * a0 - 4 * s1 + 2 * a2 - s3) // 8
    c1 = (4 * s1 - 4 * a2 + 3 * s3) // 4
    c2 = (2 * a2 - 3 * s3) // 2
    c3 = s3
    err = e0 + e1 + e2 + e3 + e_rem + 8
    res = (c0, c1, c2, c3, err)
    p_cache[key] = res
    return res


def build_far_basis_q(max_m, q_div):
    fwd = [None] * (max_m + 1)
    rev = [None] * (max_m + 1)
    q4 = q_div ** 4
    def flip(poly):
        c0, c1, c2, c3, err = poly
        return (c0 + c1 + c2 + c3, -c1 - 2 * c2 - 3 * c3, c2 + 3 * c3, -c3, err)
    for m in range(4, max_m + 1):
        hs = []
        for h_idx in range(q_div):
            zn = 2 * q_div * m + 2 * h_idx + 1; zd = 2 * q_div
            g = int_gcd(zn, zd)
            zn_r, zd_r = zn // g, zd // g
            p33 = pow_rat_floor(zn_r, zd_r, 33, 40, Q)
            t0 = (p33 * zn_r) // zd_r
            e0 = (zn_r + zd_r - 1) // zd_r + 1
            t1 = (73 * p33) // (40 * q_div)
            e1 = 3
            t2 = (2409 * zd_r * p33) // (3200 * zn_r * q_div * q_div)
            e2 = 3
            t3 = -((16863 * zd_r * zd_r * p33) // (384000 * zn_r * zn_r * (q_div ** 3)))
            e3 = 3
            g1 = int_gcd(q_div * m + h_idx, q_div)
            m_neg87 = pow_rat_ceil((q_div * m + h_idx) // g1, q_div // g1, -87, 40, Q)
            e_rem = (792561 * m_neg87 + q4 * 983040000 - 1) // (q4 * 983040000)
            c0 = (8 * t0 - 4 * t1 + 2 * t2 - t3) // 8
            c1 = (4 * t1 - 4 * t2 + 3 * t3) // 4
            c2 = (2 * t2 - 3 * t3) // 2
            c3 = t3
            err = e0 + e1 + e2 + e3 + e_rem + 8
            hs.append((c0, c1, c2, c3, err))
        fwd[m] = tuple(hs)
        rev[m] = tuple(flip(hs[q_div - 1 - h_idx]) for h_idx in range(q_div))
    return fwd, rev


def decode_tree_bits(b64_str, n_bits):
    raw = zlib.decompress(base64.b64decode(b64_str.encode("ascii")))
    out = []
    for byte in raw:
        for shift in range(7, -1, -1):
            out.append((byte >> shift) & 1)
            if len(out) == n_bits:
                return out
    if len(out) != n_bits:
        fail(f"Tree bit length mismatch: {len(out)} != {n_bits}")
    return out


def verify_c4(cert, get_c, c_alpha_lo, shared_ctx=None):
    n_sup = cert["n_sup"]
    c_rad_num = cert["c_rad_num"]
    N_WEDGE = n_sup + 2
    K_MAX = n_sup + 4

    d_rows = []
    nz_rows = []
    for n in range(K_MAX + 1):
        row = [
            get_c(k - 2, n) - 4 * get_c(k - 1, n) + 6 * get_c(k, n) - 4 * get_c(k + 1, n) + get_c(k + 2, n)
            for k in range(-K_MAX, K_MAX + 1)
        ]
        d_rows.append(row)
        nz_rows.append([(k, row[k + K_MAX]) for k in range(-K_MAX, K_MAX + 1) if row[k + K_MAX] != 0 and not (-3 <= k <= 3)])

    H_POW_SCALE = 10 ** 12
    if shared_ctx is None:
        p_cache = {}
        i_cache = {}
        j_cache = {}
        shared_ctx = {
            "h_pow_lo": pow_rat_floor(2, 1, 1, 20, 128 * H_POW_SCALE),
            "h_pow_hi": pow_rat_ceil(2, 1, 1, 20, 128 * H_POW_SCALE),
            "fwd1_rev1": build_far_basis_q(2 * K_MAX + 4, 1),
            "fwd4_rev4": build_far_basis_q(2 * K_MAX + 4, 4),
            "fwd16_holder": [None],
            "p_cache": p_cache,
            "i_cache": i_cache,
            "j_cache": j_cache,
            "I_TBL": build_I_table(p_cache),
            "r_cut_hi": pow_rat_ceil(33, 20, -47, 40, I_SCALE, p_cache),
            "r_neg2a_lo": pow_rat_floor(33, 20, -47, 20, I_SCALE, p_cache),
            "near_ks_tbl": [tuple(sorted(set(range(i - 3, i + 5)) | {-3, -2, -1, 0, 1, 2, 3})) for i in range(N_WEDGE + 4)],
        }

    h_pow_lo = shared_ctx["h_pow_lo"]
    h_pow_hi = shared_ctx["h_pow_hi"]
    fwd1, rev1 = shared_ctx["fwd1_rev1"]
    fwd4, rev4 = shared_ctx["fwd4_rev4"]
    fwd16_holder = shared_ctx["fwd16_holder"]
    p_cache = shared_ctx["p_cache"]
    i_cache = shared_ctx["i_cache"]
    j_cache = shared_ctx["j_cache"]
    I_TBL = shared_ctx["I_TBL"]
    r_cut_hi = shared_ctx["r_cut_hi"]
    r_neg2a_lo = shared_ctx["r_neg2a_lo"]
    near_ks_tbl = shared_ctx["near_ks_tbl"]

    far_cache = {}
    def get_far(an, i, q_div, h_idx):
        key = (an, i, q_div, h_idx)
        if key in far_cache:
            return far_cache[key]
        if q_div == 1:
            fwd, rev = fwd1, rev1
        elif q_div == 4:
            fwd, rev = fwd4, rev4
        else:
            if fwd16_holder[0] is None:
                fwd16_holder[0] = build_far_basis_q(2 * K_MAX + 4, 16)
            fwd, rev = fwd16_holder[0]
        p0 = p1 = p2 = p3 = err = 0
        for k, d in nz_rows[an]:
            if k <= i - 4:
                h = fwd[i - k][h_idx]
            elif k >= i + 5:
                h = rev[k - i - 1][h_idx]
            else:
                continue
            p0 += d * h[0]; p1 += d * h[1]; p2 += d * h[2]; p3 += d * h[3]
            err += (d if d > 0 else -d) * h[4]
        res = (p0, p1, p2, p3, err)
        far_cache[key] = res
        return res

    phi_cache = {}
    def phi_enc(n, i, a, w, D):
        an = -n if n < 0 else n
        pkey = (an, i, a, w, D)
        if pkey in phi_cache:
            return phi_cache[pkey]
        if D >= 16 and (16 * a) // D == (16 * (a + w) - 1) // D:
            q_div = 16; h_idx = (16 * a) // D
            a_loc, w_loc, D_loc = 16 * a - h_idx * D, 16 * w, D
        elif D >= 4 and (4 * a) // D == (4 * (a + w) - 1) // D:
            q_div = 4; h_idx = (4 * a) // D
            a_loc, w_loc, D_loc = 4 * a - h_idx * D, 4 * w, D
        else:
            q_div = 1; h_idx = 0
            a_loc, w_loc, D_loc = a, w, D
        g_l = int_gcd(int_gcd(a_loc, w_loc), D_loc)
        a_loc //= g_l; w_loc //= g_l; D_loc //= g_l
        fp0, fp1, fp2, fp3, ferr = get_far(an, i, q_div, h_idx)
        c0, c1, c2, c3 = restrict_poly3(fp0, fp1, fp2, fp3, a_loc, w_loc, D_loc)
        g3 = g_l * g_l * g_l
        c0 *= g3; c1 *= g3; c2 *= g3; c3 *= g3
        D3 = D * D * D
        err = ferr * D3
        drow = d_rows[an]
        for k in near_ks_tbl[i]:
            if -K_MAX <= k <= K_MAX:
                d = drow[k + K_MAX]
                if d == 0:
                    continue
                if k <= i:
                    t1 = (i - k) * D + a
                    n0, n1, n2, n3, ne = near_term_enclosure(t1, w, D, 1, p_cache)
                else:
                    t1 = (k - i) * D - a - w
                    n0, n1, n2, n3, ne = near_term_enclosure(t1, w, D, -1, p_cache)
                c0 += d * n0 * D3; c1 += d * n1 * D3; c2 += d * n2 * D3; c3 += d * n3 * D3
                err += (d if d > 0 else -d) * ne * D3
        res = (c0, c1, c2, c3, err)
        phi_cache[pkey] = res
        return res

    tree_bits = decode_tree_bits(cert["c4_tree_b64"], cert["c4_tree_nbits"])
    t_pos = [0]
    t_len = len(tree_bits)
    leaf_count = [0]

    def check_leaf(depth, i, j, ax, wx, Dx, ay, wy, Dy):
        if (i * Dx + ax + wx) * Dy < (j * Dy + ay) * Dx:
            return True
        leaf_count[0] += 1
        by_list = [spline_mono_scaled(idx, ay, wy, Dy) for idx in range(4)]
        bx_list = [spline_mono_scaled(idx, ax, wx, Dx) for idx in range(4)]
        S = [[0, 0, 0, 0] for _ in range(4)]
        max_ex = 0
        for idx in range(4):
            p0, p1, p2, p3, ex = phi_enc(j + idx - 1, i, ax, wx, Dx)
            if ex > max_ex: max_ex = ex
            by = by_list[idx]
            for l in range(4):
                byl = by[l]
                S[0][l] += p0 * byl; S[1][l] += p1 * byl; S[2][l] += p2 * byl; S[3][l] += p3 * byl
        max_ey = 0
        for idx in range(4):
            q0, q1, q2, q3, ey = phi_enc(i + idx - 1, j, ay, wy, Dy)
            if ey > max_ey: max_ey = ey
            bx = bx_list[idx]
            for k in range(4):
                bxk = bx[k]
                S[k][0] += bxk * q0; S[k][1] += bxk * q1; S[k][2] += bxk * q2; S[k][3] += bxk * q3

        D3x = Dx * Dx * Dx; D3y = Dy * Dy * Dy; D3 = D3x * D3y
        err_S = 6 * (max_ex * D3y + max_ey * D3x)
        sum_abs_S = 0
        for k in range(4):
            for v in S[k]:
                sum_abs_S += -v if v < 0 else v

        x0_n, x1_n, x_d = i * Dx + ax, i * Dx + ax + wx, 64 * Dx
        y0_n, y1_n, y_d = j * Dy + ay, j * Dy + ay + wy, 64 * Dy
        r_den = 64 * Dx * Dy
        r0_n = x0_n * Dy + y0_n * Dx
        r1_n = x1_n * Dy + y1_n * Dx

        if 20 * r1_n < 33 * r_den:
            i1, m1 = lookup_I_lower(33 * r_den - 20 * r0_n, 20 * r_den, I_TBL, i_cache, p_cache, depth)
            i2, m2 = lookup_I_lower(33 * r_den + 20 * (x1_n * Dy - y0_n * Dx), 20 * r_den, I_TBL, i_cache, p_cache, depth)
            i3, m3 = lookup_I_lower(33 * r_den + 20 * (y1_n * Dx - x0_n * Dy), 20 * r_den, I_TBL, i_cache, p_cache, depth)
            wx_r = wx * Dy; wy_r = wy * Dx
            i_c0 = (4 * i1 + 2 * i2 + 2 * i3) * r_den + 2 * m2 * wx_r + 2 * m3 * wy_r
            i_cu = (4 * m1 - 2 * m2 + 2 * m3) * wx_r
            i_cv = (4 * m1 + 2 * m2 - 2 * m3) * wy_r
            if r0_n == 0:
                r1_neg2a = pow_rat_floor(r1_n, r_den, -47, 20, I_SCALE, p_cache)
                rad_const = (c_alpha_lo * r1_neg2a) // I_SCALE + (4 * i1 + 2 * i2 + 2 * i3)
                spl_mult = h_pow_lo * 5120000
                rad_add = c_rad_num * rad_const * H_POW_SCALE * 792561 * 6 * D3 * Q_OVER_I
                err_sub = 5120000 * (h_pow_hi * err_S + sum_abs_S)
                M = [[S[k][l] * spl_mult for l in range(4)] for k in range(4)]
                M[0][0] += rad_add - err_sub
                return bern_sq_nonneg(M)
            mid_n = r0_n + r1_n; mid_d = 2 * r_den
            gm = int_gcd(mid_n, mid_d)
            s0_n, s0_d = mid_n // gm, mid_d // gm
            L = r_den * s0_n
            if 2 * s0_d * r1_n > 3 * L:
                return False
            p_lo = pow_rat_floor(s0_n, s0_d, -47, 20, I_SCALE, p_cache)
            T = taylor_poly_int(s0_d * r0_n - L, s0_d * wx_r, s0_d * wy_r, L, Q3_2A_C0, Q3_2A_C1, Q3_2A_C2, Q3_2A_C3)
            L3 = L * L * L
            c_p = (c_alpha_lo * p_lo) // I_SCALE
            spl_mult = h_pow_lo * 5120000 * Q3_2A_SCALE * L3 * r_den
            t_mult = c_rad_num * c_p * H_POW_SCALE * 792561 * 6 * D3 * r_den * Q_OVER_I
            i_mult = c_rad_num * H_POW_SCALE * 792561 * 6 * D3 * Q3_2A_SCALE * L3 * Q_OVER_I
            err_sub = 5120000 * (h_pow_hi * err_S + sum_abs_S) * Q3_2A_SCALE * L3 * r_den
            M = [[S[k][l] * spl_mult + T[k][l] * t_mult for l in range(4)] for k in range(4)]
            M[0][0] += i_c0 * i_mult - err_sub
            M[1][0] += i_cu * i_mult
            M[0][1] += i_cv * i_mult
            return bern_sq_nonneg(M)

        fine_j = (depth >= 1)
        j_val = 2 * (
            cert_J_lower(x1_n, x_d, y1_n, y_d, p_cache, r_cut_hi, j_cache, fine_j)
            + cert_J_lower(y1_n, y_d, x1_n, x_d, p_cache, r_cut_hi, j_cache, fine_j)
        )
        if 20 * r0_n > 33 * r_den:
            rad_const = j_val
        else:
            if 33 * r_den > 20 * r0_n:
                i1, _ = lookup_I_lower(33 * r_den - 20 * r0_n, 20 * r_den, I_TBL, i_cache, p_cache, depth)
                int_lo = (c_alpha_lo * r_neg2a_lo) // I_SCALE + 4 * i1
            else:
                int_lo = (c_alpha_lo * r_neg2a_lo) // I_SCALE
            rad_const = j_val if j_val < int_lo else int_lo
        spl_mult = h_pow_lo * 5120000
        rad_add = c_rad_num * rad_const * H_POW_SCALE * 792561 * 6 * D3 * Q_OVER_I
        err_sub = 5120000 * (h_pow_hi * err_S + sum_abs_S)
        M = [[S[k][l] * spl_mult for l in range(4)] for k in range(4)]
        M[0][0] += rad_add - err_sub
        return bern_sq_nonneg(M)

    def replay(fuel, depth, i, j, ax, wx, Dx, ay, wy, Dy):
        if t_pos[0] >= t_len:
            fail(f"C4 split-tree truncated at cell ({i},{j})")
        bit = tree_bits[t_pos[0]]
        t_pos[0] += 1
        if bit == 1:
            if fuel == 0:
                fail(f"C4 split-tree exceeded max depth at cell ({i},{j})")
            if wx * Dy >= wy * Dx:
                return (
                    replay(fuel - 1, depth + 1, i, j, 2 * ax, wx, 2 * Dx, ay, wy, Dy)
                    and replay(fuel - 1, depth + 1, i, j, 2 * ax + wx, wx, 2 * Dx, ay, wy, Dy)
                )
            return (
                replay(fuel - 1, depth + 1, i, j, ax, wx, Dx, 2 * ay, wy, 2 * Dy)
                and replay(fuel - 1, depth + 1, i, j, ax, wx, Dx, 2 * ay + wy, wy, 2 * Dy)
            )
        return check_leaf(depth, i, j, ax, wx, Dx, ay, wy, Dy)

    for j in range(N_WEDGE // 2 + 1):
        for i in range(j, N_WEDGE - j + 1):
            if not replay(16, 0, i, j, 0, 1, 1, 0, 1, 1):
                fail(f"C4 operator positivity failed at cell ({i},{j})")
    if t_pos[0] != t_len:
        fail(f"C4 split-tree trailing bits: consumed {t_pos[0]} of {t_len}")
    return leaf_count[0], shared_ctx


def verify_all(cert, c_alpha_lo, shared_ctx=None):
    get_c = build_coeff_lookup(cert["spline_coeffs"], cert["n_sup"])
    hm_num, hm_den = verify_c3(cert)
    verify_c2(cert, get_c)
    verify_c1(cert, get_c)
    leaves, shared_ctx = verify_c4(cert, get_c, c_alpha_lo, shared_ctx)
    return hm_num, hm_den, leaves, shared_ctx


# ---------------------------------------------------------------------------
# Step 6: 6/6 Planted-Error Negative Controls
# ---------------------------------------------------------------------------

def run_negative_controls(cert, c_alpha_lo, shared_ctx):
    def expect_reject(name, mutated, check_fn):
        try:
            check_fn(mutated)
        except ValueError:
            return
        fail(f"NEGATIVE CONTROL FAILED: {name} was NOT rejected!")

    # NC1: Tightened C3 bound below exact half_mass / mu
    nc1 = dict(cert)
    nc1["bound_num"] = cert["bound_num"] - 100
    expect_reject("NC1 (C3 bound too tight)", nc1, verify_c3)

    # NC2: Inflated mu_num violating C2 obstacle K >= mu
    nc2 = dict(cert)
    nc2["mu_num"] = cert["mu_num"] + 5000
    expect_reject("NC2 (C2 obstacle violation)", nc2, lambda c: verify_c2(c, build_coeff_lookup(c["spline_coeffs"], c["n_sup"])))

    # NC3: Negative spline knot in tail violating C1 nonnegativity
    nc3 = dict(cert)
    nc3_c = list(cert["spline_coeffs"])
    stride = cert["n_sup"] + 2
    nc3_c[0 * (stride - 0) + (106 - 0)] = -500000
    nc3["spline_coeffs"] = nc3_c
    expect_reject("NC3 (C1 tail nonnegativity violation)", nc3, lambda c: verify_c1(c, build_coeff_lookup(c["spline_coeffs"], c["n_sup"])))

    # NC4: Perturbed interior spline knot violating C4 operator positivity
    nc4 = dict(cert)
    nc4_c = list(cert["spline_coeffs"])
    nc4_c[0 * (stride - 0) + (3 - 0)] += 5000000
    nc4["spline_coeffs"] = nc4_c
    expect_reject("NC4 (C4 operator positivity violation)", nc4, lambda c: verify_c4(c, build_coeff_lookup(c["spline_coeffs"], c["n_sup"]), c_alpha_lo, shared_ctx))

    # NC5: Invalid r_root_num below (33/20)^(1/40)
    nc5 = dict(cert)
    nc5["r_root_num"] = cert["r_root_num"] - 1000000000
    expect_reject("NC5 (invalid r_root_num)", nc5, verify_c3)

    # NC6: Truncated C4 split-tree violating full dyadic coverage
    nc6 = dict(cert)
    nc6["c4_tree_nbits"] = 100
    expect_reject("NC6 (truncated C4 split-tree)", nc6, lambda c: verify_c4(c, build_coeff_lookup(c["spline_coeffs"], c["n_sup"]), c_alpha_lo, shared_ctx))

    return 6


def main():
    t0 = time.monotonic_ns()
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("c47a_ub_v3_cert.json")
    raw_bytes = cert_path.read_bytes()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))

    # 1. Certify fundamental constants & enclosures
    c_alpha_lo = certify_C_alpha_lower()
    certify_gl2_and_q3()
    t1 = time.monotonic_ns()

    # 2-5. Verify C3, C2, C1, C4
    hm_num, hm_den, leaves, shared_ctx = verify_all(cert, c_alpha_lo)
    t2 = time.monotonic_ns()

    # 6. Verify 6/6 planted-error negative controls
    nc_passed = run_negative_controls(cert, c_alpha_lo, shared_ctx)
    t3 = time.monotonic_ns()

    # Format exact decimal bound without floats
    bn, bd = cert["bound_num"], cert["bound_den"]
    int_part = bn // bd
    frac_digits = str((bn % bd) * (10 ** 10) // bd).zfill(10).rstrip("0") or "0"
    print(f"CERTIFIED: C_47a = c_2 < {bn} / {bd} = {int_part}.{frac_digits}")
    print(f"  Certificate SHA-256 : {sha256}")
    print(f"  C_(47/40) certified : >= {c_alpha_lo} / {I_SCALE}")
    print(f"  C1 + C2 + C3 + C4   : ALL PASSED (C4 leaves verified: {leaves})")
    print(f"  Negative controls   : {nc_passed}/{nc_passed} REJECTED")
    print(f"  Timing (ms)         : constants={(t1 - t0) // 1000000}, verify={(t2 - t1) // 1000000}, nc={(t3 - t2) // 1000000}, total={(t3 - t0) // 1000000}")


if __name__ == "__main__":
    main()
