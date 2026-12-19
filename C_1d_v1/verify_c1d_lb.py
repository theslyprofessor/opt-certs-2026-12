#!/usr/bin/env python3
"""
Zero-float, zero-assert, pure Python standard-library verifier for the improved
C_1d lower bound transfer certificate:

    C_1d >= M = 100000000009 / 75000000000 = 4/3 + 1.2e-10
              = 1.3333333334533333...

Strictly improves [Kir2026b] (1000000000081 / 750000000000 = 4/3 + 1.08e-10)
by +11.11% of the margin above 4/3 (+1.2e-11), using:
  1. Nonnegative-quartic sublevel measure lemma: r(t) >= 0 on each cell implies
     all contact zeros have even multiplicity, so P(t) = Q(t)^2 >= 0 and
     meas{P(t) <= u} <= (64 u)^{1/4} (2x sharper than 128 u), giving
     int_cell P d(omega) >= m^5 / 5120.
  2. Interior-window mass removal on [-a, a] (a in (7/16, 1/2]): density <= 2
     implies omega([-a, a]) >= beta - 2(1 - 2a) >= 4a - 7/4, reducing the
     older-frequency exponential factor from exp(pi |Im p'|) to exp(2 pi a |Im p'|).

All arithmetic uses exact Python int and Fraction only (0 float, 0 assert).
"""

import copy
import gzip
import hashlib
import json
import sys
import time
from fractions import Fraction
from math import isqrt

# Fixed-point scale: 10^24 (every fixed-point value v represents v / SCALE)
SCALE = 10 ** 24
HALF_SCALE = SCALE // 2


# ---------------------------------------------------------------------------
# Exact zero-float outward-rounded integer arithmetic helpers
# ---------------------------------------------------------------------------

def div_floor(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("div_floor requires positive denominator")
    return a // b


def div_ceil(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("div_ceil requires positive denominator")
    return -((-a) // b)


def frac_to_iv(fr: Fraction) -> tuple[int, int]:
    num = fr.numerator * SCALE
    den = fr.denominator
    return div_floor(num, den), div_ceil(num, den)


def mul_pos_lo(a_lo: int, b_lo: int) -> int:
    if a_lo < 0 or b_lo < 0:
        raise ValueError("mul_pos_lo requires nonnegative inputs")
    return (a_lo * b_lo) // SCALE


def mul_pos_hi(a_hi: int, b_hi: int) -> int:
    if a_hi < 0 or b_hi < 0:
        raise ValueError("mul_pos_hi requires nonnegative inputs")
    return -((-(a_hi * b_hi)) // SCALE)


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return a[0] + b[0], a[1] + b[1]


def iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return a[0] - b[1], a[1] - b[0]


def iv_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return div_floor(lo, SCALE), div_ceil(hi, SCALE)


def iv_div_pos_den(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    if b[0] <= 0:
        raise ValueError("iv_div_pos_den requires strictly positive denominator")
    p1 = div_floor(a[0] * SCALE, b[0])
    p2 = div_floor(a[0] * SCALE, b[1])
    p3 = div_floor(a[1] * SCALE, b[0])
    p4 = div_floor(a[1] * SCALE, b[1])
    q1 = div_ceil(a[0] * SCALE, b[0])
    q2 = div_ceil(a[0] * SCALE, b[1])
    q3 = div_ceil(a[1] * SCALE, b[0])
    q4 = div_ceil(a[1] * SCALE, b[1])
    return min(p1, p2, p3, p4), max(q1, q2, q3, q4)


def isqrt_lo(n: int) -> int:
    if n < 0:
        raise ValueError("isqrt_lo negative input")
    return isqrt(n)


def isqrt_hi(n: int) -> int:
    if n < 0:
        raise ValueError("isqrt_hi negative input")
    r = isqrt(n)
    return r if r * r == n else r + 1


def iv_sqrt_scaled(x_lo: int, x_hi: int) -> tuple[int, int]:
    """Return outward-rounded fixed-point interval for sqrt(x / SCALE)."""
    return isqrt_lo(x_lo * SCALE), isqrt_hi(x_hi * SCALE)


# ---------------------------------------------------------------------------
# Rigorous zero-float elementary functions: pi, exp, sin, cos
# ---------------------------------------------------------------------------

def _arctan_inv_iv(m: int, terms: int) -> tuple[int, int]:
    """
    Outward-rounded fixed-point interval for arctan(1/m) using alternating
    Taylor series with extra guard precision (10^36).
    """
    guard = 10 ** 12
    G = SCALE * guard
    lo = 0
    hi = 0
    p = m
    for k in range(terms):
        d = (2 * k + 1) * p
        t_lo = G // d
        t_hi = -((-G) // d)
        if k % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        p *= m * m
    # Next omitted term bounds remainder in alternating series
    rem_hi = -((-G) // ((2 * terms + 1) * p))
    if terms % 2 == 0:
        hi += rem_hi
    else:
        lo -= rem_hi
    return div_floor(lo, guard), div_ceil(hi, guard)


def _compute_pi_iv() -> tuple[int, int]:
    # Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)
    a5 = _arctan_inv_iv(5, 32)
    a239 = _arctan_inv_iv(239, 12)
    lo = 16 * a5[0] - 4 * a239[1]
    hi = 16 * a5[1] - 4 * a239[0]
    return lo, hi


PI_LO, PI_HI = _compute_pi_iv()
TWO_PI_LO, TWO_PI_HI = 2 * PI_LO, 2 * PI_HI
HALF_PI_LO, HALF_PI_HI = div_floor(PI_LO, 2), div_ceil(PI_HI, 2)


def exp_point_iv(x_fp: int) -> tuple[int, int]:
    """
    Rigorous outward-rounded interval for exp(x_fp / SCALE) using halving
    reduction y = x / 2^k with |y| <= 1/4 and 24-term Taylor series + exact
    geometric tail bound.
    """
    k = 0
    abs_x = -x_fp if x_fp < 0 else x_fp
    while (abs_x >> k) > SCALE // 4:
        k += 1
    guard = 10 ** 12
    G = SCALE * guard
    # Exact scaled y in guard precision: y_num / G = x_fp / (2^k * SCALE)
    # Use interval [y_lo, y_hi] for x_fp * guard / 2^k
    num = x_fp * guard
    den = 1 << k
    y_lo = div_floor(num, den)
    y_hi = div_ceil(num, den)
    abs_y_hi = max(-y_lo, y_hi)

    # Taylor sum sum_{n=0}^{N-1} y^n / n!
    N = 24
    s_lo = G
    s_hi = G
    # Maintain power interval [p_lo, p_hi] for y^n (scaled by G)
    p_lo = G
    p_hi = G
    fact = 1
    for n in range(1, N):
        fact *= n
        # multiply [p_lo, p_hi] by [y_lo, y_hi] / G
        c1 = p_lo * y_lo
        c2 = p_lo * y_hi
        c3 = p_hi * y_lo
        c4 = p_hi * y_hi
        p_lo = div_floor(min(c1, c2, c3, c4), G)
        p_hi = div_ceil(max(c1, c2, c3, c4), G)
        s_lo += div_floor(p_lo, fact)
        s_hi += div_ceil(p_hi, fact)

    # Remainder |R_N| <= (|y|^N / N!) * 1 / (1 - |y|/(N+1))
    # Since |y| <= 1/4 and N = 24, 1 / (1 - 1/100) < 2, so |R_N| <= 2 * |y|^N / N!
    fact *= N
    p_abs = G
    for _ in range(N):
        p_abs = div_ceil(p_abs * abs_y_hi, G)
    rem = div_ceil(2 * p_abs, fact)
    s_lo -= rem
    s_hi += rem
    if s_lo < 0:
        s_lo = 0

    # Square k times in guard precision
    for _ in range(k):
        s_lo = (s_lo * s_lo) // G
        s_hi = -((-(s_hi * s_hi)) // G)

    return div_floor(s_lo, guard), div_ceil(s_hi, guard)


def exp_iv(x_lo: int, x_hi: int) -> tuple[int, int]:
    """exp is strictly increasing: [exp_lo(x_lo), exp_hi(x_hi)]."""
    lo, _ = exp_point_iv(x_lo)
    _, hi = exp_point_iv(x_hi)
    return lo, hi


def _sincos_small_iv(x_lo: int, x_hi: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """
    Rigorous sin and cos intervals for [x_lo, x_hi] with |x| <= pi/2 + 1/4.
    Uses 18-term alternating Taylor series with exact tail bound.
    """
    guard = 10 ** 12
    G = SCALE * guard
    yl = x_lo * guard
    yh = x_hi * guard
    abs_y = max(-yl, yh)

    # Compute sin(x) and cos(x) for interval [yl, yh]
    # Note: for narrow intervals, Taylor on interval is tight.
    # Evaluate x^n intervals up to n = 34
    N = 17  # up to x^33 / 33! and x^34 / 34!
    sin_lo = 0
    sin_hi = 0
    cos_lo = G
    cos_hi = G

    p_lo = G
    p_hi = G
    fact = 1
    for n in range(1, 2 * N + 1):
        fact *= n
        c1 = p_lo * yl
        c2 = p_lo * yh
        c3 = p_hi * yl
        c4 = p_hi * yh
        p_lo = div_floor(min(c1, c2, c3, c4), G)
        p_hi = div_ceil(max(c1, c2, c3, c4), G)
        if n % 2 == 1:
            t_lo = div_floor(p_lo, fact)
            t_hi = div_ceil(p_hi, fact)
            if (n // 2) % 2 == 0:
                sin_lo += t_lo
                sin_hi += t_hi
            else:
                sin_lo -= t_hi
                sin_hi -= t_lo
        else:
            t_lo = div_floor(p_lo, fact)
            t_hi = div_ceil(p_hi, fact)
            if (n // 2) % 2 == 0:
                cos_lo += t_lo
                cos_hi += t_hi
            else:
                cos_lo -= t_hi
                cos_hi -= t_lo

    # Remainder bound: |x|^(2N+1)/(2N+1)! * 2 (since |x| < 2, 2N+1 = 35 -> |x|^2/(36*37) < 1/300)
    p_abs = G
    for _ in range(2 * N + 1):
        p_abs = div_ceil(p_abs * abs_y, G)
    rem_sin = div_ceil(2 * p_abs, fact * (2 * N + 1))
    p_abs2 = div_ceil(p_abs * abs_y, G)
    rem_cos = div_ceil(2 * p_abs2, fact * (2 * N + 1) * (2 * N + 2))

    s_lo = max(-SCALE, div_floor(sin_lo - rem_sin, guard))
    s_hi = min(SCALE, div_ceil(sin_hi + rem_sin, guard))
    c_lo = max(-SCALE, div_floor(cos_lo - rem_cos, guard))
    c_hi = min(SCALE, div_ceil(cos_hi + rem_cos, guard))
    return (s_lo, s_hi), (c_lo, c_hi)


def sincos_iv(x_lo: int, x_hi: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """
    Rigorous sin and cos intervals for arbitrary [x_lo, x_hi] by reducing
    modulo pi/2 into [-pi/4, pi/4] (approx) and applying exact quadrant rotations.
    """
    x_mid = (x_lo + x_hi) // 2
    # Nearest integer multiple q of pi/2
    if x_mid >= 0:
        q = (x_mid + HALF_PI_LO // 2) // HALF_PI_LO
    else:
        q = -((-x_mid + HALF_PI_LO // 2) // HALF_PI_LO)

    # Subtract q * [HALF_PI_LO, HALF_PI_HI]
    if q >= 0:
        r_lo = x_lo - q * HALF_PI_HI
        r_hi = x_hi - q * HALF_PI_LO
    else:
        r_lo = x_lo - q * HALF_PI_LO
        r_hi = x_hi - q * HALF_PI_HI

    if max(-r_lo, r_hi) > HALF_PI_HI + SCALE // 4:
        return (-SCALE, SCALE), (-SCALE, SCALE)

    s_iv, c_iv = _sincos_small_iv(r_lo, r_hi)
    rot = q % 4
    if rot == 0:
        return s_iv, c_iv
    elif rot == 1:
        return c_iv, (-s_iv[1], -s_iv[0])
    elif rot == 2:
        return (-s_iv[1], -s_iv[0]), (-c_iv[1], -c_iv[0])
    else:
        return (-c_iv[1], -c_iv[0]), s_iv


def cos_pos_lower_iv(x_hi: int) -> int:
    """
    Lower bound on cos(x) for 0 <= x <= x_hi < pi/2.
    Since cos is decreasing on [0, pi/2], cos(x) >= cos_lo(x_hi).
    """
    if x_hi >= HALF_PI_LO:
        return 0
    _, (c_lo, _) = sincos_iv(x_hi, x_hi)
    return c_lo if c_lo > 0 else 0


# ---------------------------------------------------------------------------
# Step 3: Exact zero-float ellipse coverage verification
# ---------------------------------------------------------------------------

def verify_ellipse_coverage(
    cx_f: Fraction, cy_f: Fraction, rx_f: Fraction, ry_f: Fraction,
    boxes: list[list[int]], scale: int, label: str
) -> None:
    """
    Verify that the N boxes cover the entire ellipse
      (cx + rx*cos(t), cy + ry*sin(t)), t in [0, 2*pi].
    Requires N divisible by 4 so every sector [2*pi*j/N, 2*pi*(j+1)/N] lies
    inside a single quadrant, where cos and sin are strictly monotone and hence
    attain their exact extrema on the sector at the two endpoints.
    """
    N = len(boxes)
    if N <= 0 or N % 4 != 0:
        raise ValueError(f"{label}: box count {N} must be positive and divisible by 4")

    cx_iv = frac_to_iv(cx_f)
    cy_iv = frac_to_iv(cy_f)
    rx_iv = frac_to_iv(rx_f)
    ry_iv = frac_to_iv(ry_f)

    # Precompute endpoint (cos, sin) intervals for j = 0..N
    c_ivs = []
    s_ivs = []
    for j in range(N + 1):
        th_lo = div_floor(j * TWO_PI_LO, N)
        th_hi = div_ceil(j * TWO_PI_HI, N)
        s_iv, c_iv = sincos_iv(th_lo, th_hi)
        s_ivs.append(s_iv)
        c_ivs.append(c_iv)

    for j in range(N):
        # Monotonicity on single quadrant => extrema at endpoints j and j+1
        c_lo = min(c_ivs[j][0], c_ivs[j + 1][0])
        c_hi = max(c_ivs[j][1], c_ivs[j + 1][1])
        s_lo = min(s_ivs[j][0], s_ivs[j + 1][0])
        s_hi = max(s_ivs[j][1], s_ivs[j + 1][1])

        x_iv = iv_add(cx_iv, iv_mul(rx_iv, (c_lo, c_hi)))
        y_iv = iv_add(cy_iv, iv_mul(ry_iv, (s_lo, s_hi)))

        bx0, bx1, by0, by1 = boxes[j]
        # Box bounds in fixed-point: [bx0/scale, bx1/scale] x [by0/scale, by1/scale]
        # Must satisfy bx0/scale <= x_iv[0]/SCALE and x_iv[1]/SCALE <= bx1/scale
        if bx0 * SCALE > x_iv[0] * scale:
            raise ValueError(f"{label}[{j}]: box x0 fails to cover ellipse left bound")
        if bx1 * SCALE < x_iv[1] * scale:
            raise ValueError(f"{label}[{j}]: box x1 fails to cover ellipse right bound")
        if by0 * SCALE > y_iv[0] * scale:
            raise ValueError(f"{label}[{j}]: box y0 fails to cover ellipse lower bound")
        if by1 * SCALE < y_iv[1] * scale:
            raise ValueError(f"{label}[{j}]: box y1 fails to cover ellipse upper bound")


# ---------------------------------------------------------------------------
# Step 4: Exact zero-float excluded primary arcs verification (bathtub cap 2)
# ---------------------------------------------------------------------------

def _eval_vS_iv(
    vx_iv: tuple[int, int],
    vy_iv: tuple[int, int],
    x_iv: tuple[int, int],
    y_iv: tuple[int, int],
) -> tuple[int, int]:
    """Rigorous interval for Re(v * S(z)) where S(z) = sin(pi*z)/(pi*z)."""
    px_iv = iv_mul((PI_LO, PI_HI), x_iv)
    py_iv = iv_mul((PI_LO, PI_HI), y_iv)
    sin_px, cos_px = sincos_iv(px_iv[0], px_iv[1])
    ep_iv = exp_iv(py_iv[0], py_iv[1])
    em_iv = exp_iv(-py_iv[1], -py_iv[0])
    cosh_py = (div_floor(ep_iv[0] + em_iv[0], 2), div_ceil(ep_iv[1] + em_iv[1], 2))
    sinh_py = (div_floor(ep_iv[0] - em_iv[1], 2), div_ceil(ep_iv[1] - em_iv[0], 2))

    num_re = iv_mul(sin_px, cosh_py)
    num_im = iv_mul(cos_px, sinh_py)

    den_iv = iv_add(iv_mul(px_iv, px_iv), iv_mul(py_iv, py_iv))
    if den_iv[0] <= 0:
        raise ValueError("z too close to 0 in _eval_vS_iv")

    S_re = iv_div_pos_den(iv_add(iv_mul(num_re, px_iv), iv_mul(num_im, py_iv)), den_iv)
    S_im = iv_div_pos_den(iv_sub(iv_mul(num_im, px_iv), iv_mul(num_re, py_iv)), den_iv)
    return iv_sub(iv_mul(vx_iv, S_re), iv_mul(vy_iv, S_im))


def verify_excluded_primary_arc(
    pi_idx: int,
    directions: list[list[int]],
    beta_frac: Fraction,
    cx_f: Fraction,
    r_f: Fraction,
    n_primary: int,
) -> None:
    """
    Verify that no positive measure omega of density <= 2 and mass beta_frac
    can satisfy omega_hat(z) = sigma * S(z) (sigma >= 1) on primary arc pi_idx.

    Each of the M_sub = len(directions) sub-arcs is bisected into 2 micro-arcs
    (total 2*M_sub micro-arcs of angular width d_th = 2*pi/(2*n_primary*M_sub)).
    On each micro-arc [th_a, th_b] with endpoints z_a, z_b and midpoint z_c:
      1. Lower bound Re(v * S(z)) via chord linear interpolation between z_a, z_b:
           Re(v*S(z)) >= min(Re(v*S(z_a)), Re(v*S(z_b)))
                         - |v| * (chord^2 / 8) * (pi^2 / 3) * exp(pi*Y)
                         - |v| * sag * (pi / 2) * exp(pi*Y)
         where chord <= r*d_th and sag = r*(1 - cos(d_th/2)) <= r*d_th^2/8.
      2. Upper bound sup_omega int_{-1/2}^{1/2} Re(v * K_z(t)) d(omega) using
         piecewise-linear interpolation of w(t) = Re(v * K_{z_c}(t)) on M_t = 128
         equal cells plus exact bathtub duality:
           sup_omega int w d(omega)
             <= beta*ell + 2 * int_{-1/2}^{1/2} max(0, w_lin(t) - ell) dt
                + beta * |v| * ((h_t^2 / 8) * (2*pi*|z_c|)^2 * exp(pi*|y_c|)
                                + rho * pi * exp(pi*Y))
         where h_t = 1/M_t and rho = r * (d_th / 2).
      3. Require Re(v * S)_lo > 0 and bathtub_hi < Re(v * S)_lo strictly.
    """
    M_sub = len(directions)
    if M_sub <= 0:
        raise ValueError(f"primary[{pi_idx}]: empty directions list")

    cx_iv = frac_to_iv(cx_f)
    r_iv = frac_to_iv(r_f)
    beta_lo, beta_hi = frac_to_iv(beta_frac)

    # Micro-arc parameters (2 micro-arcs per sub-arc)
    n_micro_total = 2 * n_primary * M_sub
    d_th_hi = div_ceil(TWO_PI_HI, n_micro_total)
    rho_hi = mul_pos_hi(r_iv[1], div_ceil(d_th_hi, 2))
    chord_hi = mul_pos_hi(r_iv[1], d_th_hi)
    chord2_8_hi = div_ceil(mul_pos_hi(chord_hi, chord_hi), 8)
    sag_hi = div_ceil(mul_pos_hi(r_iv[1], mul_pos_hi(d_th_hi, d_th_hi)), 8)
    pi2_3_hi = div_ceil(mul_pos_hi(PI_HI, PI_HI), 3)

    M_t = 64
    # Cell width h_t = 1 / M_t
    h_t2_8_hi = div_ceil(SCALE, 8 * M_t * M_t)

    for s_idx, dvec in enumerate(directions):
        if not isinstance(dvec, list) or len(dvec) != 2:
            raise ValueError(f"primary[{pi_idx}] sub {s_idx}: invalid direction")
        vx, vy = dvec[0], dvec[1]
        if not isinstance(vx, int) or not isinstance(vy, int) or (vx == 0 and vy == 0):
            raise ValueError(f"primary[{pi_idx}] sub {s_idx}: zero/non-int direction")
        v_norm_hi = isqrt_hi(vx * vx + vy * vy) * SCALE
        vx_iv = (vx * SCALE, vx * SCALE)
        vy_iv = (vy * SCALE, vy * SCALE)

        for half in range(2):
            micro_idx = 2 * (pi_idx * M_sub + s_idx) + half
            # Endpoints th_a, th_b and midpoint th_c
            th_a_lo = div_floor(micro_idx * TWO_PI_LO, n_micro_total)
            th_a_hi = div_ceil(micro_idx * TWO_PI_HI, n_micro_total)
            th_b_lo = div_floor((micro_idx + 1) * TWO_PI_LO, n_micro_total)
            th_b_hi = div_ceil((micro_idx + 1) * TWO_PI_HI, n_micro_total)
            th_c_lo = div_floor((2 * micro_idx + 1) * TWO_PI_LO, 2 * n_micro_total)
            th_c_hi = div_ceil((2 * micro_idx + 1) * TWO_PI_HI, 2 * n_micro_total)

            sa, ca = sincos_iv(th_a_lo, th_a_hi)
            sb, cb = sincos_iv(th_b_lo, th_b_hi)
            sc, cc = sincos_iv(th_c_lo, th_c_hi)

            xa_iv = iv_add(cx_iv, iv_mul(r_iv, ca))
            ya_iv = iv_mul(r_iv, sa)
            xb_iv = iv_add(cx_iv, iv_mul(r_iv, cb))
            yb_iv = iv_mul(r_iv, sb)
            xc_iv = iv_add(cx_iv, iv_mul(r_iv, cc))
            yc_iv = iv_mul(r_iv, sc)

            yc_abs_hi = max(-yc_iv[0], yc_iv[1])
            Y_hi = yc_abs_hi + rho_hi
            xc_abs_hi = max(-xc_iv[0], xc_iv[1])
            zc_abs_hi = isqrt_hi(xc_abs_hi * xc_abs_hi + yc_abs_hi * yc_abs_hi)

            # 1. Lower bound Re(v * S(z)) via chord interpolation
            vSa = _eval_vS_iv(vx_iv, vy_iv, xa_iv, ya_iv)
            vSb = _eval_vS_iv(vx_iv, vy_iv, xb_iv, yb_iv)
            _, exp_piY_hi = exp_point_iv(mul_pos_hi(PI_HI, Y_hi))
            S_chord_err = mul_pos_hi(v_norm_hi, mul_pos_hi(chord2_8_hi, mul_pos_hi(pi2_3_hi, exp_piY_hi)))
            S_sag_err = mul_pos_hi(v_norm_hi, mul_pos_hi(sag_hi, mul_pos_hi(HALF_PI_HI, exp_piY_hi)))
            vS_lo = min(vSa[0], vSb[0]) - S_chord_err - S_sag_err
            if vS_lo <= 0:
                raise ValueError(f"primary[{pi_idx}] sub {s_idx}.{half}: Re(v*S)_lo <= 0 ({vS_lo})")

            # 2. Evaluate w(t_j) = Re(v * K_{z_c}(t_j)) for j = 0..M_t via step recurrence
            # t_j = -1/2 + j / M_t
            two_pi_xc = iv_mul((TWO_PI_LO, TWO_PI_HI), xc_iv)
            two_pi_yc = iv_mul((TWO_PI_LO, TWO_PI_HI), yc_iv)

            # Start at t_0 = -1/2
            ang0_lo = div_floor(-two_pi_xc[1], 2)
            ang0_hi = div_ceil(-two_pi_xc[0], 2)
            exp0_lo = div_floor(-two_pi_yc[1], 2)
            exp0_hi = div_ceil(-two_pi_yc[0], 2)
            s_cur, c_cur = sincos_iv(ang0_lo, ang0_hi)
            e_cur = exp_iv(exp0_lo, exp0_hi)

            # Step dt = 1 / M_t
            dang_lo = div_floor(two_pi_xc[0], M_t)
            dang_hi = div_ceil(two_pi_xc[1], M_t)
            dexp_lo = div_floor(two_pi_yc[0], M_t)
            dexp_hi = div_ceil(two_pi_yc[1], M_t)
            s_step, c_step = sincos_iv(dang_lo, dang_hi)
            e_step = exp_iv(dexp_lo, dexp_hi)

            w_hi = []
            for j in range(M_t + 1):
                trig = iv_add(iv_mul(vx_iv, c_cur), iv_mul(vy_iv, s_cur))
                val = iv_mul(e_cur, trig)
                w_hi.append(val[1])
                if j < M_t:
                    # Advance cos, sin, exp
                    c_next = iv_sub(iv_mul(c_cur, c_step), iv_mul(s_cur, s_step))
                    s_next = iv_add(iv_mul(s_cur, c_step), iv_mul(c_cur, s_step))
                    # Clamp trig to [-SCALE, SCALE]
                    c_cur = (max(-SCALE, c_next[0]), min(SCALE, c_next[1]))
                    s_cur = (max(-SCALE, s_next[0]), min(SCALE, s_next[1]))
                    e_cur = iv_mul(e_cur, e_step)

            # Pick bathtub threshold ell near the top beta/2 quantile of cell midpoints
            mids = sorted(((w_hi[j] + w_hi[j + 1]) // 2 for j in range(M_t)), reverse=True)
            q_idx = int(beta_frac * M_t / 2)
            ell = mids[q_idx] if q_idx < M_t else mids[-1]

            # Exact upper bound on 2 * int_{-1/2}^{1/2} max(0, w_lin(t) - ell) dt
            # where w_lin(t) <= linear interpolant of w_hi on each cell of width 1/M_t
            pos_int_sum = 0  # sum of (2 * cell_integral * M_t), i.e., divide by M_t at end
            for j in range(M_t):
                a = w_hi[j] - ell
                b = w_hi[j + 1] - ell
                if a <= 0 and b <= 0:
                    continue
                elif a >= 0 and b >= 0:
                    # 2 * ((a + b) / 2) * (1/M_t) = (a + b) / M_t
                    pos_int_sum += a + b
                else:
                    hi_v = a if a > b else b
                    lo_v = b if a > b else a
                    # 2 * (hi_v^2 / (2*(hi_v - lo_v))) * (1/M_t) = hi_v^2 / ((hi_v - lo_v) * M_t)
                    pos_int_sum += div_ceil(hi_v * hi_v, hi_v - lo_v)

            int_pos_hi = div_ceil(pos_int_sum, M_t)
            beta_ell_hi = div_ceil(ell * (beta_hi if ell >= 0 else beta_lo), SCALE)

            # Interpolation error + angular variation error, multiplied by beta_hi
            _, exp_pi_yc_hi = exp_point_iv(mul_pos_hi(PI_HI, yc_abs_hi))
            two_pi_zc = mul_pos_hi(TWO_PI_HI, zc_abs_hi)
            w_pp_hi = mul_pos_hi(v_norm_hi, mul_pos_hi(mul_pos_hi(two_pi_zc, two_pi_zc), exp_pi_yc_hi))
            t_interp_err = mul_pos_hi(h_t2_8_hi, w_pp_hi)
            z_var_err = mul_pos_hi(v_norm_hi, mul_pos_hi(rho_hi, mul_pos_hi(PI_HI, exp_piY_hi)))
            total_err_hi = mul_pos_hi(beta_hi, t_interp_err + z_var_err)

            bathtub_hi = beta_ell_hi + int_pos_hi + total_err_hi
            if bathtub_hi >= vS_lo:
                raise ValueError(
                    f"primary[{pi_idx}] sub {s_idx}.{half}: bathtub_hi ({bathtub_hi}) >= vS_lo ({vS_lo})"
                )


# ---------------------------------------------------------------------------
# Step 5: Exact zero-float box distance & 107,200-pair verification
# ---------------------------------------------------------------------------

def box_min_z2_int(b: list[int]) -> int:
    """Exact integer lower bound on (scale * |z|)^2 over box [x0,x1] x [y0,y1]."""
    x0, x1, y0, y1 = b
    if x0 > x1 or y0 > y1:
        raise ValueError(f"malformed box {b}")
    rx = min(abs(x0), abs(x1)) if (x0 > 0 or x1 < 0) else 0
    ry = min(abs(y0), abs(y1)) if (y0 > 0 or y1 < 0) else 0
    return rx * rx + ry * ry


def box_max_dist2_int(b1: list[int], b2: list[int], conj2: bool) -> int:
    """Exact integer upper bound on (scale * |z1 - z2|)^2 or (scale * |z1 + conj(z2)|)^2."""
    x1a, x1b, y1a, y1b = b1
    x2a, x2b, y2a, y2b = b2
    if conj2:
        dx = max(abs(x1a + x2a), abs(x1a + x2b), abs(x1b + x2a), abs(x1b + x2b))
        dy = max(abs(y1a - y2a), abs(y1a - y2b), abs(y1b - y2a), abs(y1b - y2b))
    else:
        dx = max(abs(x1a - x2a), abs(x1a - x2b), abs(x1b - x2a), abs(x1b - x2b))
        dy = max(abs(y1a - y2a), abs(y1a - y2b), abs(y1b - y2a), abs(y1b - y2b))
    return dx * dx + dy * dy


def box_factor_hi_fp(ob: list[int], sb: list[int], s_min_z2: int) -> int:
    """
    Rigorous fixed-point upper bound on |p' - s| * |p' + conj(s)| / |s|^2.
    All scale^2 factors cancel between numerator and denominator!
    """
    d1_sq = box_max_dist2_int(ob, sb, False)
    d2_sq = box_max_dist2_int(ob, sb, True)
    # sqrt(d1_sq * d2_sq) * SCALE / s_min_z2, rounded UP
    prod_sq = d1_sq * d2_sq
    # Need ceil(sqrt(prod_sq) * SCALE / s_min_z2)
    # = ceil(isqrt_hi(prod_sq * SCALE * SCALE) / s_min_z2)
    num_hi = isqrt_hi(prod_sq * SCALE * SCALE)
    return div_ceil(num_hi, s_min_z2)


def verify_certificate_data(tr: dict, hdr: dict, verbose: bool = True) -> dict:
    """
    Full end-to-end zero-float verification of transfer certificate `tr`
    against Tomar v13 header `hdr`. Returns summary stats dict or raises ValueError.
    """
    t0 = time.monotonic()

    # --- Step 1: Header & Schema Authentication ---
    if hdr.get("variant") != "Cp":
        raise ValueError("Header variant must be Cp")
    tau = Fraction(hdr["tau"])
    if tau != Fraction(1, 4):
        raise ValueError(f"Header tau must be 1/4, got {tau}")
    eps = Fraction(hdr["iv_eps"])
    if eps != Fraction(1, 10 ** 6):
        raise ValueError(f"Header iv_eps must be 1e-6, got {eps}")
    T1 = [Fraction(v) for v in hdr["T1"]]
    if T1 != [Fraction(21, 20), Fraction(3, 5), Fraction(3, 5)]:
        raise ValueError(f"Unexpected primary contour T1: {T1}")

    hdr_tiles_set = set(tuple(Fraction(x) for x in v) for v in hdr["tiles"].values())
    tr_tiles_list = [tuple(Fraction(x) for x in v) for v in tr["tiles"]]
    if set(tr_tiles_list) != hdr_tiles_set:
        raise ValueError("Transfer tiles do not match Tomar header tile set")

    M = Fraction(tr["M"])
    if M <= Fraction(4, 3):
        raise ValueError(f"M must exceed 4/3, got {M}")
    beta = Fraction(1, 1) - Fraction(1, M)
    delta = beta - tau
    if delta <= 0:
        raise ValueError(f"delta must be positive, got {delta}")

    scale = tr["scale"]
    if not isinstance(scale, int) or scale <= 0:
        raise ValueError(f"Invalid integer scale: {scale}")

    primary = tr["primary"]
    current_tiles = tr["current"]
    older_tiles_raw = tr["older"]
    tests = tr["tests"]

    if len(tests) != len(primary):
        raise ValueError("tests length must match primary length")
    if len(current_tiles) != len(tr_tiles_list) or len(older_tiles_raw) != len(tr_tiles_list):
        raise ValueError("current/older tile count mismatch")

    # --- Step 3: Exact Ellipse Coverage ---
    verify_ellipse_coverage(T1[0], Fraction(0, 1), T1[1], T1[2], primary, scale, "primary")
    for ti, (cx_f, cy_f, rx_f, ry_f) in enumerate(tr_tiles_list):
        verify_ellipse_coverage(cx_f, cy_f, rx_f, ry_f, current_tiles[ti], scale, f"current[{ti}]")
        verify_ellipse_coverage(cx_f, cy_f, rx_f, ry_f, older_tiles_raw[ti], scale, f"older[{ti}]")

    t_cov = time.monotonic() - t0

    # Flatten current & older boxes and compute coarse bounding box per older tile
    curr_boxes = [b for tile in current_tiles for b in tile]
    older_boxes = [b for tile in older_tiles_raw for b in tile]
    n_curr = len(curr_boxes)
    n_older = len(older_boxes)
    n_tiles = len(older_tiles_raw)

    older_tile_bboxes = []
    tile_slices = []
    off = 0
    for tile in older_tiles_raw:
        xs0 = min(b[0] for b in tile)
        xs1 = max(b[1] for b in tile)
        ys0 = min(b[2] for b in tile)
        ys1 = max(b[3] for b in tile)
        older_tile_bboxes.append([xs0, xs1, ys0, ys1])
        tile_slices.append((off, off + len(tile)))
        off += len(tile)

    # --- Step 4: Verify all excluded primary arcs ---
    n_excluded = 0
    n_surviving = 0
    surv_pis = []
    for pi, t in enumerate(tests):
        if "directions" in t:
            verify_excluded_primary_arc(pi, t["directions"], beta, T1[0], T1[1], len(primary))
            n_excluded += 1
        elif "K" in t:
            n_surviving += 1
            surv_pis.append(pi)
        else:
            raise ValueError(f"primary[{pi}]: test entry has neither directions nor K")

    t_excl = time.monotonic() - t0 - t_cov

    # --- Step 5: Verify all surviving (pi, ci) pairs ---
    # Precompute current-box geometry and tile-level f1 upper bounds
    curr_meta = []
    f1_tile = []
    for ci, cb in enumerate(curr_boxes):
        z1_min2 = box_min_z2_int(cb)
        if z1_min2 <= 0:
            raise ValueError(f"current[{ci}]: box contains origin")
        if cb[0] <= 0:
            raise ValueError(f"current[{ci}]: Re(z1) must be strictly positive")
        x1_max = max(abs(cb[0]), abs(cb[1]))
        y1_max = max(abs(cb[2]), abs(cb[3]))
        curr_meta.append((z1_min2, x1_max, y1_max))
        f1_tile.append([box_factor_hi_fp(tb, cb, z1_min2) for tb in older_tile_bboxes])

    # Collect all distinct a = Fraction(a_num, a_den) values used
    a_cache_tile_exp: dict[Fraction, list[int]] = {}
    a_cache_older_exp: dict[Fraction, list[int]] = {}

    def get_tile_exps(a_frac: Fraction) -> list[int]:
        if a_frac not in a_cache_tile_exp:
            res = []
            for tb in older_tile_bboxes:
                y_max_int = max(abs(tb[2]), abs(tb[3]))
                # 2 * pi_hi * a * (y_max_int / scale)
                arg_hi = div_ceil(TWO_PI_HI * a_frac.numerator * y_max_int, a_frac.denominator * scale)
                _, e_hi = exp_point_iv(arg_hi)
                res.append(e_hi)
            a_cache_tile_exp[a_frac] = res
        return a_cache_tile_exp[a_frac]

    def get_older_exps(a_frac: Fraction) -> list[int]:
        if a_frac not in a_cache_older_exp:
            res = []
            for ob in older_boxes:
                y_max_int = max(abs(ob[2]), abs(ob[3]))
                arg_hi = div_ceil(TWO_PI_HI * a_frac.numerator * y_max_int, a_frac.denominator * scale)
                _, e_hi = exp_point_iv(arg_hi)
                res.append(e_hi)
            a_cache_older_exp[a_frac] = res
        return a_cache_older_exp[a_frac]

    # Exact fixed-point upper bound on delta and lower bound on eps
    _, delta_hi_fp = frac_to_iv(delta)
    # For exact comparisons:
    # 1) Mass removal: A_lo * beta_in^5 / (5120 * K^4) > delta
    # 2) Older-frequency error: delta * L(p') < eps  <=>  delta * max_prod < eps * c5_lo
    #    where max_prod = max_{oi} exp(2*pi*a*y_oi) * f0 * f1 (each scaled by SCALE).
    eps_over_delta = eps / delta
    eps_over_delta_lo_fp, _ = frac_to_iv(eps_over_delta)

    # Precompute (2*pi_lo)^4 in fixed-point (scaled by SCALE)
    two_pi_lo2 = mul_pos_lo(TWO_PI_LO, TWO_PI_LO)
    two_pi_lo4 = mul_pos_lo(two_pi_lo2, two_pi_lo2)
    pi_hi2 = mul_pos_hi(PI_HI, PI_HI)
    scale2 = scale * scale
    scale4 = scale2 * scale2

    min_c4_lo = SCALE
    min_c5_lo = SCALE
    n_pairs = 0
    n_drills = 0

    for pi in surv_pis:
        pb = primary[pi]
        t = tests[pi]
        Ks = t["K"]
        a_nums = t.get("a_num")
        a_den = t.get("a_den", 100)
        if not isinstance(Ks, list) or len(Ks) != n_curr:
            raise ValueError(f"primary[{pi}]: K list length mismatch")
        if a_nums is None:
            a_nums = [a_den // 2] * n_curr
        if not isinstance(a_nums, list) or len(a_nums) != n_curr:
            raise ValueError(f"primary[{pi}]: a_num list length mismatch")
        if not isinstance(a_den, int) or a_den <= 0:
            raise ValueError(f"primary[{pi}]: invalid a_den")

        z0_min2 = box_min_z2_int(pb)
        if z0_min2 <= 0 or pb[0] <= 0:
            raise ValueError(f"primary[{pi}]: Re(z0) must be strictly positive")
        x0_max = max(abs(pb[0]), abs(pb[1]))
        y0_max = max(abs(pb[2]), abs(pb[3]))
        # Check disjointness of Re(z0) and Re(z1) (all primary x1 < all current x0)
        f0_tile = [box_factor_hi_fp(tb, pb, z0_min2) for tb in older_tile_bboxes]
        f0_older_cache: dict[int, list[int]] = {}

        for ci in range(n_curr):
            K = Ks[ci]
            an = a_nums[ci]
            if not isinstance(K, int) or K <= 0:
                raise ValueError(f"pair ({pi},{ci}): K must be positive int")
            if not isinstance(an, int):
                raise ValueError(f"pair ({pi},{ci}): a_num must be int")
            a_frac = Fraction(an, a_den)
            if a_frac <= Fraction(7, 16) or a_frac > Fraction(1, 2):
                raise ValueError(f"pair ({pi},{ci}): a={a_frac} outside (7/16, 1/2]")

            cb = curr_boxes[ci]
            if pb[1] >= cb[0]:
                raise ValueError(f"pair ({pi},{ci}): Re(z0) and Re(z1) ranges overlap")

            z1_min2, x1_max, y1_max = curr_meta[ci]

            # Cell width h = 2*a / K
            h_frac = (2 * a_frac) / K
            # Check h * 2*pi * x0_max < pi  <=>  2 * h * x0_max < 1
            if 2 * h_frac * Fraction(x0_max, scale) >= Fraction(1, 1):
                raise ValueError(f"pair ({pi},{ci}): fails h*Im(-2pi i z0) < pi")

            # R_hi = 4*pi_hi * (y0_max + y1_max) / scale
            R_hi = div_ceil(4 * PI_HI * (y0_max + y1_max), scale)
            # B_hi = 4*pi_hi * (x0_max + x1_max) / scale
            B_hi = div_ceil(4 * PI_HI * (x0_max + x1_max), scale)
            # Q_hi = 8 * pi_hi^2 * (x0_max^2 + x1_max^2) / scale^2
            Q_hi = div_ceil(8 * pi_hi2 * (x0_max * x0_max + y0_max * 0 + x1_max * x1_max), scale2)

            # hR_hi, hB_half_hi, h2Q_hi
            h_num = h_frac.numerator
            h_den = h_frac.denominator
            hR_hi = div_ceil(h_num * R_hi, h_den)
            hB_half_hi = div_ceil(h_num * B_hi, 2 * h_den)
            h2Q_hi = div_ceil(h_num * h_num * Q_hi, h_den * h_den)

            _, exp_hR_hi = exp_point_iv(hR_hi)
            exp_neg_hR_lo, _ = exp_point_iv(-hR_hi)

            # c4_lo and c5_lo
            cos_lo = cos_pos_lower_iv(hB_half_hi)
            e_h2Q_hi = mul_pos_hi(exp_hR_hi, h2Q_hi)
            c4_b = SCALE - div_ceil(4 * e_h2Q_hi, 8 * 15)
            c5_b = SCALE - div_ceil(5 * e_h2Q_hi, 8 * 24)
            c4_lo = cos_lo if cos_lo > c4_b else c4_b
            c5_lo = cos_lo if cos_lo > c5_b else c5_b

            if c4_lo <= 0 or c5_lo <= 0:
                raise ValueError(f"pair ({pi},{ci}): nonpositive determinant factor c4={c4_lo}, c5={c5_lo}")
            if c4_lo < min_c4_lo:
                min_c4_lo = c4_lo
            if c5_lo < min_c5_lo:
                min_c5_lo = c5_lo

            # A_lo = (2*pi_lo)^4 * (z0_min2 * z1_min2 / scale^4) / 24 * c5_lo * exp(-hR_hi)
            # Keep exact integer numerator/denominator until final comparison against delta!
            # prod_lam_lo_fp = floor(two_pi_lo4 * z0_min2 * z1_min2 / scale4)
            prod_lam_lo = (two_pi_lo4 * z0_min2 * z1_min2) // scale4
            A_lo = (mul_pos_lo(mul_pos_lo(prod_lam_lo, c5_lo), exp_neg_hR_lo)) // 24

            # Interior mass lower bound: beta_in = 4*a - 7/4
            beta_in = 4 * a_frac - Fraction(7, 4)
            # Mass removal lower bound: A_lo / SCALE * beta_in^5 / (5120 * K^4) > delta
            # Exact integer cross-multiplication:
            # A_lo * (beta_in.num)^5 * delta.den > delta.num * SCALE * 5120 * K^4 * (beta_in.den)^5
            lhs_mass = A_lo * (beta_in.numerator ** 5) * delta.denominator
            rhs_mass = delta.numerator * SCALE * 5120 * (K ** 4) * (beta_in.denominator ** 5)
            if lhs_mass <= rhs_mass:
                raise ValueError(f"pair ({pi},{ci}): mass removal failed ({lhs_mass} <= {rhs_mass})")

            # Older-frequency error bound:
            # For EVERY older box oi, need exp(2*pi*a*y_oi) * f0(pi, oi) * f1(ci, oi) < (eps / delta) * c5_lo
            # RHS threshold (scaled by SCALE):
            rhs_err_lo = mul_pos_lo(eps_over_delta_lo_fp, c5_lo)

            tile_exps = get_tile_exps(a_frac)
            f1t = f1_tile[ci]

            for ti in range(n_tiles):
                # Coarse tile upper bound: exp_tile * f0_tile * f1_tile (all scaled by SCALE)
                p_tile_hi = mul_pos_hi(tile_exps[ti], mul_pos_hi(f0_tile[ti], f1t[ti]))
                if p_tile_hi < rhs_err_lo:
                    continue
                # Drill down to exact older boxes in tile ti
                n_drills += 1
                older_exps = get_older_exps(a_frac)
                s0, s1 = tile_slices[ti]
                if ti not in f0_older_cache:
                    f0_older_cache[ti] = [
                        box_factor_hi_fp(older_boxes[oi], pb, z0_min2) for oi in range(s0, s1)
                    ]
                f0_sub = f0_older_cache[ti]
                for idx_in_tile, oi in enumerate(range(s0, s1)):
                    f1_oi = box_factor_hi_fp(older_boxes[oi], cb, z1_min2)
                    p_oi_hi = mul_pos_hi(older_exps[oi], mul_pos_hi(f0_sub[idx_in_tile], f1_oi))
                    if p_oi_hi >= rhs_err_lo:
                        raise ValueError(
                            f"pair ({pi},{ci}) older[{oi}]: error bound failed ({p_oi_hi} >= {rhs_err_lo})"
                        )

            n_pairs += 1

    t_total = time.monotonic() - t0
    stats = {
        "M": str(M),
        "M_minus_4_3": str(M - Fraction(4, 3)),
        "delta": str(delta),
        "n_primary": len(primary),
        "n_excluded": n_excluded,
        "n_surviving": n_surviving,
        "n_current": n_curr,
        "n_older": n_older,
        "n_pairs_verified": n_pairs,
        "n_tile_drills": n_drills,
        "min_c4_lo": f"{min_c4_lo}/{SCALE}",
        "min_c5_lo": f"{min_c5_lo}/{SCALE}",
        "time_cov_s": f"{t_cov:.2f}",
        "time_excl_s": f"{t_excl:.2f}",
        "time_total_s": f"{t_total:.2f}",
    }
    if verbose:
        print(f"PASS: C_1d >= {M} (4/3 + {M - Fraction(4, 3)})")
        print(f"  delta = {delta}")
        print(f"  primary={len(primary)} (excluded={n_excluded}, surviving={n_surviving}), current={n_curr}, older={n_older}")
        print(f"  pairs verified = {n_pairs} (tile drills = {n_drills})")
        print(f"  timing: cov={t_cov:.2f}s, excl={t_excl:.2f}s, total={t_total:.2f}s")
    return stats


# ---------------------------------------------------------------------------
# Step 6: 8 Planted-Error Negative Controls
# ---------------------------------------------------------------------------

def run_negative_controls(tr: dict, hdr: dict) -> int:
    """Run 8 independent planted-error negative controls; all 8 MUST raise ValueError."""
    controls = []

    # NC1: Claim M strictly above what the certificate supports
    c1 = copy.deepcopy(tr)
    c1["M"] = "1000000000095/750000000000"
    controls.append(("NC1_overclaim_M", c1, hdr))

    # NC2: Decrease K on bottleneck pair (66, 142) -> violates error bound via lower c5
    c2 = copy.deepcopy(tr)
    c2["tests"][66]["K"][142] = max(1, c2["tests"][66]["K"][142] - 2)
    controls.append(("NC2_tamper_K_down", c2, hdr))

    # NC3: Increase K on bottleneck pair (66, 142) -> violates mass removal bound
    c3 = copy.deepcopy(tr)
    c3["tests"][66]["K"][142] = c3["tests"][66]["K"][142] + 2
    controls.append(("NC3_tamper_K_up", c3, hdr))

    # NC4: Invalid interior window a <= 7/16
    c4 = copy.deepcopy(tr)
    c4["tests"][0]["a_num"][0] = 43
    controls.append(("NC4_invalid_a_window", c4, hdr))

    # NC5: Flip direction on excluded primary arc pi=67 -> breaks bathtub inequality
    c5 = copy.deepcopy(tr)
    vx, vy = c5["tests"][67]["directions"][0]
    c5["tests"][67]["directions"][0] = [-vx, -vy]
    controls.append(("NC5_flip_excluded_dir", c5, hdr))

    # NC6: Shrink primary[0] box -> breaks primary circle coverage
    c6 = copy.deepcopy(tr)
    c6["primary"][0][1] -= 500
    controls.append(("NC6_break_primary_cov", c6, hdr))

    # NC7: Shrink older[0][0] box -> breaks older ellipse coverage
    c7 = copy.deepcopy(tr)
    c7["older"][0][0][1] -= 500
    controls.append(("NC7_break_older_cov", c7, hdr))

    # NC8: Tamper tile ellipse parameter -> breaks header authentication
    c8 = copy.deepcopy(tr)
    c8["tiles"][0][0] = "999/100"
    controls.append(("NC8_header_tile_mismatch", c8, hdr))

    passed = 0
    for name, tr_mut, hdr_mut in controls:
        rejected = False
        reason = ""
        try:
            verify_certificate_data(tr_mut, hdr_mut, verbose=False)
        except ValueError as e:
            rejected = True
            reason = str(e)
        if not rejected:
            raise RuntimeError(f"NEGATIVE CONTROL FAILED (accepted bad cert): {name}")
        passed += 1
        print(f"  [NC PASS] {name}: rejected ({reason[:90]})")
    return passed


def main() -> None:
    cert_path = sys.argv[1] if len(sys.argv) > 1 else "/Users/ntiruviluamala/math-wave/C_1d_v1/transfer_v1.json.gz"
    hdr_path = sys.argv[2] if len(sys.argv) > 2 else "/Users/ntiruviluamala/math-wave/C_1d_v1/kir_tomar_header.json"

    with open(cert_path, "rb") as f:
        cert_sha = hashlib.sha256(f.read()).hexdigest()
    with open(hdr_path, "rb") as f:
        hdr_sha = hashlib.sha256(f.read()).hexdigest()

    print(f"Certificate: {cert_path} (SHA-256: {cert_sha})")
    print(f"Header:      {hdr_path} (SHA-256: {hdr_sha})")

    with open(hdr_path, "r") as f:
        hdr = json.load(f)
    with gzip.open(cert_path, "rt") as f:
        tr = json.load(f)

    # Full verification
    verify_certificate_data(tr, hdr, verbose=True)

    # Run negative controls unless --no-controls passed
    if "--no-controls" not in sys.argv:
        print("Running 8 planted-error negative controls...")
        t_nc = time.monotonic()
        n_nc = run_negative_controls(tr, hdr)
        print(f"ALL {n_nc}/8 NEGATIVE CONTROLS PASSED in {time.monotonic() - t_nc:.2f}s")


if __name__ == "__main__":
    main()
