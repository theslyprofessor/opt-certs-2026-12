#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Stdlib Verifier for Landau's Constant C_57b (v2):
Exact integer-interval certification via tightened radial energy bounds
(r = 93/100, M_K = 35, exact n >= 7 tail cancellation), decoupled two-sector
sector-aligned 2/3/4-point witness trees, and gap-free 3D binary-tree cover.

Zero third-party libraries, zero math import, zero floating-point literals,
zero float() calls, zero assert statements, zero raw int '/' divisions.
Pure integer arithmetic + fractions.Fraction + built-in AST self-audit.
"""

import ast
import hashlib
import json
import os
import sys
import time
from fractions import Fraction

# ---------------------------------------------------------------------------
# Fixed-point integer scales: S = 2^60 (~1.15e18), guard G = 2^84 (~1.93e25)
# ---------------------------------------------------------------------------
SHIFT = 60
S = 1 << SHIFT
GSHIFT = 84
G = 1 << GSHIFT
G2S = GSHIFT - SHIFT  # 24


def isqrt_lo(n: int) -> int:
    """Exact floor(sqrt(n)) via integer Newton iteration (zero math import)."""
    if n < 0:
        raise ValueError("isqrt_lo: negative argument")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_hi(n: int) -> int:
    r = isqrt_lo(n)
    return r if r * r == n else r + 1


def ceil_div(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("ceil_div: nonpositive denominator")
    return -((-a) // b)


def ceil_rshift(a: int, k: int) -> int:
    return -((-a) >> k)


def g_to_s_lo(x: int) -> int:
    return x >> G2S


def g_to_s_hi(x: int) -> int:
    return -((-x) >> G2S)


def _is_ascii_uint(s: str) -> bool:
    if not s:
        return False
    for ch in s:
        if not ("0" <= ch <= "9"):
            return False
    return True


def _is_ascii_int(s: str) -> bool:
    if not s:
        return False
    if s[0] == "-":
        return _is_ascii_uint(s[1:])
    return _is_ascii_uint(s)


def parse_strict_pos_int(val, name: str) -> int:
    """Require a genuine positive Python int (rejects bool, float, str, <=0)."""
    if not isinstance(val, int) or isinstance(val, bool) or val < 1:
        raise ValueError(f"Expected positive int for {name}, got {val!r}")
    return val


def parse_strict_rat(val) -> Fraction:
    """Parse exact ASCII rational string 'p' or 'p/q' (rejects decimals, floats, spaces, underscores, non-ASCII)."""
    if not isinstance(val, str):
        raise ValueError(f"Expected rational string, got {type(val).__name__}")
    if "/" in val:
        parts = val.split("/")
        if len(parts) != 2 or not _is_ascii_int(parts[0]) or not _is_ascii_uint(parts[1]):
            raise ValueError(f"Malformed rational string: {val!r}")
        p = int(parts[0])
        q = int(parts[1])
        if q <= 0:
            raise ValueError(f"Nonpositive denominator: {val!r}")
        return Fraction(p, q)
    if not _is_ascii_int(val):
        raise ValueError(f"Non-exact rational string rejected: {val!r}")
    return Fraction(int(val), 1)


def frac_to_iv_s(f: Fraction) -> tuple[int, int]:
    num = f.numerator << SHIFT
    den = f.denominator
    return (num // den, ceil_div(num, den))


def frac_to_iv_g(f: Fraction) -> tuple[int, int]:
    num = f.numerator << GSHIFT
    den = f.denominator
    return (num // den, ceil_div(num, den))


# ---------------------------------------------------------------------------
# Pure-Integer Rigorous Elementary Functions at Guard Scale G = 2^84
# ---------------------------------------------------------------------------
def iv_atan_inv_int_g(m: int) -> tuple[int, int]:
    """Rigorous [lo, hi] at scale G for atan(1/m), integer m >= 2."""
    lo = 0
    hi = 0
    m2 = m * m
    pm = m
    k = 0
    while True:
        d = (2 * k + 1) * pm
        t_lo = G // d
        t_hi = ceil_div(G, d)
        if (k & 1) == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        if t_hi <= 1:
            if (k & 1) == 0:
                lo -= t_hi
            else:
                hi += t_hi
            break
        pm *= m2
        k += 1
    return (lo, hi)


def _compute_pi_g() -> tuple[int, int]:
    a5_lo, a5_hi = iv_atan_inv_int_g(5)
    a239_lo, a239_hi = iv_atan_inv_int_g(239)
    return (16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo)


PI_G = _compute_pi_g()
TWO_PI_G = (PI_G[0] << 1, PI_G[1] << 1)
HALF_PI_G = (PI_G[0] >> 1, ceil_rshift(PI_G[1], 1))
QUARTER_PI_G = (PI_G[0] >> 2, ceil_rshift(PI_G[1], 2))

PI_S = (g_to_s_lo(PI_G[0]), g_to_s_hi(PI_G[1]))
TWO_PI_S = (g_to_s_lo(TWO_PI_G[0]), g_to_s_hi(TWO_PI_G[1]))
HALF_PI_S = (g_to_s_lo(HALF_PI_G[0]), g_to_s_hi(HALF_PI_G[1]))


def _atanh_rat_exact_g(num: int, den: int) -> tuple[int, int]:
    """Rigorous [lo, hi] at scale G for 2*atanh(num/den), |num/den| <= 1/3."""
    if num == 0:
        return (0, 0)
    sgn = 1 if num > 0 else -1
    an = -num if num < 0 else num
    if 3 * an > den:
        raise ValueError("_atanh_rat_exact_g: |num/den| > 1/3")
    lo = 0
    hi = 0
    p_num = an
    p_den = den
    an2 = an * an
    den2 = den * den
    k = 0
    while True:
        d = (2 * k + 1) * p_den
        t_lo = (2 * G * p_num) // d
        t_hi = ceil_div(2 * G * p_num, d)
        lo += t_lo
        hi += t_hi
        if t_hi <= 1:
            hi += 4
            break
        p_num *= an2
        p_den *= den2
        k += 1
    return (lo, hi) if sgn > 0 else (-hi, -lo)


LN2_G = _atanh_rat_exact_g(1, 3)
_LOG_TAB_BITS = 7
_LOG_TAB_N = 1 << _LOG_TAB_BITS
_LOG_TAB_G = [(0, 0)] + [_atanh_rat_exact_g(k, 2 * _LOG_TAB_N + k) for k in range(1, _LOG_TAB_N + 1)]


def iv_log_ratio_g(p: int, q: int) -> tuple[int, int]:
    """Rigorous [lo, hi] at scale G for log(p/q), integers p > 0, q > 0."""
    if p <= 0 or q <= 0:
        raise ValueError("iv_log_ratio_g: nonpositive argument")
    if p == q:
        return (0, 0)
    neg = False
    if p < q:
        p, q = q, p
        neg = True
    e = 0
    while (p << 1) >= 3 * q:
        q <<= 1
        e += 1
    while (p << 2) < 3 * q:
        p <<= 1
        e -= 1
    rem_lo, rem_hi = _atanh_rat_exact_g(p - q, p + q)
    if e >= 0:
        res_lo = e * LN2_G[0] + rem_lo
        res_hi = e * LN2_G[1] + rem_hi
    else:
        res_lo = e * LN2_G[1] + rem_lo
        res_hi = e * LN2_G[0] + rem_hi
    return (-res_hi, -res_lo) if neg else (res_lo, res_hi)


def iv_log_pt_g(x_g: int) -> tuple[int, int]:
    """Fast rigorous [lo, hi] at scale G for log(x_g / G), x_g > 0."""
    if x_g <= 0:
        raise ValueError("iv_log_pt_g: nonpositive argument")
    if x_g == G:
        return (0, 0)
    e = x_g.bit_length() - (GSHIFT + 1)
    if e > 0:
        m_lo = x_g >> e
        m_hi = ceil_rshift(x_g, e)
    elif e < 0:
        m_lo = x_g << (-e)
        m_hi = m_lo
    else:
        m_lo = x_g
        m_hi = x_g
    idx = (m_lo - G) >> (GSHIFT - _LOG_TAB_BITS)
    if idx < 0:
        idx = 0
    elif idx >= _LOG_TAB_N:
        idx = _LOG_TAB_N - 1
    c_g = G + (idx << (GSHIFT - _LOG_TAB_BITS))
    tl, th = _LOG_TAB_G[idx]

    def _delta_lo_hi(m_val: int) -> tuple[int, int]:
        if m_val == c_g:
            return (0, 0)
        if m_val > c_g:
            num = (m_val - c_g) << GSHIFT
            den = m_val + c_g
            u_lo = num // den
            u_hi = ceil_div(num, den)
            u2_lo = (u_lo * u_lo) >> GSHIFT
            u2_hi = ceil_rshift(u_hi * u_hi, GSHIFT)
            p_lo = u_lo
            p_hi = u_hi
            slo = u_lo
            shi = u_hi
            for d_odd in (3, 5, 7, 9, 11, 13):
                p_lo = (p_lo * u2_lo) >> GSHIFT
                p_hi = ceil_rshift(p_hi * u2_hi, GSHIFT)
                slo += p_lo // d_odd
                shi += ceil_div(p_hi, d_odd)
            shi += 4
            return (slo << 1, shi << 1)
        num = (c_g - m_val) << GSHIFT
        den = c_g + m_val
        u_lo = num // den
        u_hi = ceil_div(num, den)
        u2_lo = (u_lo * u_lo) >> GSHIFT
        u2_hi = ceil_rshift(u_hi * u_hi, GSHIFT)
        p_lo = u_lo
        p_hi = u_hi
        slo = u_lo
        shi = u_hi
        for d_odd in (3, 5, 7, 9, 11, 13):
            p_lo = (p_lo * u2_lo) >> GSHIFT
            p_hi = ceil_rshift(p_hi * u2_hi, GSHIFT)
            slo += p_lo // d_odd
            shi += ceil_div(p_hi, d_odd)
        shi += 4
        return (-(shi << 1), -(slo << 1))

    d_lo, _ = _delta_lo_hi(m_lo)
    _, d_hi = _delta_lo_hi(m_hi)
    if e >= 0:
        return (e * LN2_G[0] + tl + d_lo, e * LN2_G[1] + th + d_hi)
    return (e * LN2_G[1] + tl + d_lo, e * LN2_G[0] + th + d_hi)


def iv_atan_unit_g(p: int, q: int) -> tuple[int, int]:
    """Rigorous [lo, hi] at scale G for atan(p/q) with 0 <= p <= q, q > 0."""
    if p < 0 or q <= 0 or p > q:
        raise ValueError("iv_atan_unit_g: out of range")
    if p == 0:
        return (0, 0)
    if p == q:
        return QUARTER_PI_G
    if 2 * p > q:
        sub_lo, sub_hi = iv_atan_unit_g(q - p, q + p)
        return (QUARTER_PI_G[0] - sub_hi, QUARTER_PI_G[1] - sub_lo)
    if 4 * p > q:
        a4_lo, a4_hi = iv_atan_inv_int_g(4)
        rem_lo, rem_hi = iv_atan_unit_g(4 * p - q, 4 * q + p)
        return (a4_lo + rem_lo, a4_hi + rem_hi)
    lo = 0
    hi = 0
    p_num = p
    p_den = q
    p2 = p * p
    q2 = q * q
    k = 0
    while True:
        d = (2 * k + 1) * p_den
        t_lo = (G * p_num) // d
        t_hi = ceil_div(G * p_num, d)
        if (k & 1) == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        if t_hi <= 1:
            if (k & 1) == 0:
                lo -= t_hi
            else:
                hi += t_hi
            break
        p_num *= p2
        p_den *= q2
        k += 1
    return (lo, hi)


def iv_atan2_g(y: int, x: int) -> tuple[int, int]:
    """Rigorous [lo, hi] at scale G for atan2(y, x) in [-pi, pi]."""
    if x == 0 and y == 0:
        return (0, 0)
    if y == 0:
        return (0, 0) if x > 0 else PI_G
    if x == 0:
        return HALF_PI_G if y > 0 else (-HALF_PI_G[1], -HALF_PI_G[0])
    ax = -x if x < 0 else x
    ay = -y if y < 0 else y
    if ay <= ax:
        a_lo, a_hi = iv_atan_unit_g(ay, ax)
    else:
        b_lo, b_hi = iv_atan_unit_g(ax, ay)
        a_lo, a_hi = HALF_PI_G[0] - b_hi, HALF_PI_G[1] - b_lo
    if x > 0 and y > 0:
        return (a_lo, a_hi)
    if x < 0 and y > 0:
        return (PI_G[0] - a_hi, PI_G[1] - a_lo)
    if x < 0 and y < 0:
        return (a_lo - PI_G[1], a_hi - PI_G[0])
    return (-a_hi, -a_lo)


def _sin_cos_small_pt_g(x_g: int) -> tuple[int, int, int, int]:
    """Rigorous (sin_lo, sin_hi, cos_lo, cos_hi) at scale G for |x_g| <= pi/4 * G."""
    sgn = 1
    ax = x_g
    if ax < 0:
        sgn = -1
        ax = -ax
    c_lo = G
    c_hi = G
    s_lo = ax
    s_hi = ax
    t_lo = ax
    t_hi = ax
    m = 1
    while True:
        m += 1
        t_lo = (t_lo * ax) // (m * G)
        t_hi = ceil_div(t_hi * ax, m * G)
        if ((m >> 1) & 1) == 1:
            c_lo -= t_hi
            c_hi -= t_lo
        else:
            c_lo += t_lo
            c_hi += t_hi
        m += 1
        t_lo = (t_lo * ax) // (m * G)
        t_hi = ceil_div(t_hi * ax, m * G)
        if (((m - 1) >> 1) & 1) == 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
        if t_hi <= 1:
            c_lo -= 2
            c_hi += 2
            s_lo -= 2
            s_hi += 2
            break
    c_lo = max(-G, c_lo)
    c_hi = min(G, c_hi)
    s_lo = max(-G, s_lo)
    s_hi = min(G, s_hi)
    if sgn < 0:
        s_lo, s_hi = -s_hi, -s_lo
    return (s_lo, s_hi, c_lo, c_hi)


def _sin_cos_pt_g(x_g: int) -> tuple[int, int, int, int]:
    """Rigorous (sin_lo, sin_hi, cos_lo, cos_hi) at scale G for any point x_g."""
    hpi_mid = (HALF_PI_G[0] + HALF_PI_G[1]) >> 1
    if x_g >= 0:
        q = (x_g + (hpi_mid >> 1)) // hpi_mid
    else:
        q = -((-x_g + (hpi_mid >> 1)) // hpi_mid)
    if q >= 0:
        r_lo = x_g - q * HALF_PI_G[1]
        r_hi = x_g - q * HALF_PI_G[0]
    else:
        r_lo = x_g - q * HALF_PI_G[0]
        r_hi = x_g - q * HALF_PI_G[1]
    sl, sh, cl, ch = _sin_cos_small_pt_g(r_lo)
    pad = r_hi - r_lo
    sl = max(-G, sl - pad)
    sh = min(G, sh + pad)
    cl = max(-G, cl - pad)
    ch = min(G, ch + pad)
    quad = q & 3
    if quad == 0:
        return (sl, sh, cl, ch)
    if quad == 1:
        return (cl, ch, -sh, -sl)
    if quad == 2:
        return (-sh, -sl, -ch, -cl)
    return (-ch, -cl, sl, sh)


def iv_sin_cos_g(a_g: int, b_g: int) -> tuple[int, int, int, int]:
    """Rigorous (sin_lo, sin_hi, cos_lo, cos_hi) at scale G over [a_g/G, b_g/G]."""
    if a_g > b_g:
        raise ValueError("iv_sin_cos_g: inverted interval")
    if a_g == b_g:
        return _sin_cos_pt_g(a_g)
    sl_a, sh_a, cl_a, ch_a = _sin_cos_pt_g(a_g)
    sl_b, sh_b, cl_b, ch_b = _sin_cos_pt_g(b_g)
    s_lo = sl_a if sl_a < sl_b else sl_b
    s_hi = sh_a if sh_a > sh_b else sh_b
    c_lo = cl_a if cl_a < cl_b else cl_b
    c_hi = ch_a if ch_a > ch_b else ch_b
    k_min = (a_g // HALF_PI_G[1]) - 1 if a_g >= 0 else -((-a_g) // HALF_PI_G[0]) - 2
    k_max = (b_g // HALF_PI_G[0]) + 1 if b_g >= 0 else -((-b_g) // HALF_PI_G[1]) + 2
    if k_max - k_min > 8:
        return (-G, G, -G, G)
    for k in range(k_min, k_max + 1):
        kp_lo = k * HALF_PI_G[0] if k >= 0 else k * HALF_PI_G[1]
        kp_hi = k * HALF_PI_G[1] if k >= 0 else k * HALF_PI_G[0]
        if kp_hi >= a_g and kp_lo <= b_g:
            r = k & 3
            if r == 0:
                c_hi = G
            elif r == 1:
                s_hi = G
            elif r == 2:
                c_lo = -G
            else:
                s_lo = -G
    return (s_lo, s_hi, c_lo, c_hi)


# ---------------------------------------------------------------------------
# Fast 1-Step Taylor Rigorous Trig Table at Scale S = 2^60 (O(1), 2e-6 accuracy)
# ---------------------------------------------------------------------------
# Grid on [0, pi/2] with _TRIG_N = 1024 steps; symmetry sin(pi/2-x)=cos(x) halves init!
_TRIG_HALF = 512
_TRIG_N = 1024
_TRIG_H_G = (HALF_PI_G[0] // _TRIG_N, ceil_div(HALF_PI_G[1], _TRIG_N))
_TRIG_H_S_HI = g_to_s_hi(_TRIG_H_G[1])
_TRIG_SIN_LO = [0] * (_TRIG_N + 1)
_TRIG_SIN_HI = [0] * (_TRIG_N + 1)
_TRIG_COS_LO = [0] * (_TRIG_N + 1)
_TRIG_COS_HI = [0] * (_TRIG_N + 1)
_TRIG_X_LO = [0] * (_TRIG_N + 1)
_TRIG_X_HI = [0] * (_TRIG_N + 1)


def _init_fast_trig_table():
    h_lo, h_hi = _TRIG_H_G
    for m in range(_TRIG_N + 1):
        _TRIG_X_LO[m] = g_to_s_lo(m * h_lo)
        _TRIG_X_HI[m] = g_to_s_hi(m * h_hi)
    for m in range(_TRIG_HALF + 1):
        xg_lo = m * h_lo
        xg_hi = m * h_hi
        sl, sh, cl, ch = iv_sin_cos_g(xg_lo, xg_hi)
        slo = g_to_s_lo(sl)
        shi = g_to_s_hi(sh)
        clo = g_to_s_lo(cl)
        chi = g_to_s_hi(ch)
        if slo < 0:
            slo = 0
        if clo < 0:
            clo = 0
        _TRIG_SIN_LO[m] = slo
        _TRIG_SIN_HI[m] = shi
        _TRIG_COS_LO[m] = clo
        _TRIG_COS_HI[m] = chi
        rm = _TRIG_N - m
        _TRIG_SIN_LO[rm] = clo
        _TRIG_SIN_HI[rm] = chi
        _TRIG_COS_LO[rm] = slo
        _TRIG_COS_HI[rm] = shi


_init_fast_trig_table()


def _fast_sc_pt_with_q(x_s: int) -> tuple[int, int, int, int, int]:
    """O(1) rigorous (sin_lo, sin_hi, cos_lo, cos_hi, q) at scale S for exact point x_s / S."""
    hpi_lo = HALF_PI_S[0]
    hpi_hi = HALF_PI_S[1]
    if x_s >= 0:
        q = x_s // hpi_lo
        r_lo = x_s - q * hpi_hi
        r_hi = x_s - q * hpi_lo
    else:
        q = -((-x_s) // hpi_lo) - 1
        r_lo = x_s - q * hpi_lo
        r_hi = x_s - q * hpi_hi
    while r_lo < 0:
        q -= 1
        r_lo = x_s - q * (hpi_hi if q >= 0 else hpi_lo)
        r_hi = x_s - q * (hpi_lo if q >= 0 else hpi_hi)
    while r_hi > hpi_hi:
        q += 1
        r_lo = x_s - q * (hpi_hi if q >= 0 else hpi_lo)
        r_hi = x_s - q * (hpi_lo if q >= 0 else hpi_hi)
    m = r_lo // _TRIG_H_S_HI
    if m < 0:
        m = 0
    elif m > _TRIG_N:
        m = _TRIG_N
    d_lo = r_lo - _TRIG_X_HI[m]
    d_hi = r_hi - _TRIG_X_LO[m]
    d_abs = d_hi if d_hi >= -d_lo else -d_lo
    sh_val = SHIFT
    rem = -((-(d_abs * d_abs)) >> (sh_val + 1)) + 2
    sl0 = _TRIG_SIN_LO[m]
    sh0 = _TRIG_SIN_HI[m]
    cl0 = _TRIG_COS_LO[m]
    ch0 = _TRIG_COS_HI[m]
    dc_lo = (d_lo * (ch0 if d_lo < 0 else cl0)) >> sh_val
    dc_hi = -((-(d_hi * (ch0 if d_hi >= 0 else cl0))) >> sh_val)
    ds_lo = (d_lo * (sh0 if d_lo < 0 else sl0)) >> sh_val
    ds_hi = -((-(d_hi * (sh0 if d_hi >= 0 else sl0))) >> sh_val)
    sl = sl0 + dc_lo - rem
    sh = sh0 + dc_hi + rem
    cl = cl0 - ds_hi - rem
    ch = ch0 - ds_lo + rem
    if sl < -S:
        sl = -S
    if sh > S:
        sh = S
    if cl < -S:
        cl = -S
    if ch > S:
        ch = S
    quad = q & 3
    if quad == 0:
        return (sl, sh, cl, ch, q)
    if quad == 1:
        return (cl, ch, -sh, -sl, q)
    if quad == 2:
        return (-sh, -sl, -ch, -cl, q)
    return (-ch, -cl, sl, sh, q)


def fast_sin_cos_pt_s(x_s: int) -> tuple[int, int, int, int]:
    """O(1) rigorous (sin_lo, sin_hi, cos_lo, cos_hi) at scale S for exact point x_s / S."""
    sl, sh, cl, ch, _ = _fast_sc_pt_with_q(x_s)
    return (sl, sh, cl, ch)


def cos_sin_interval_s(a_s: int, b_s: int) -> tuple[int, int, int, int]:
    """O(1) rigorous (cos_lo, cos_hi, sin_lo, sin_hi) at scale S over [a_s/S, b_s/S]."""
    if a_s > b_s:
        raise ValueError("cos_sin_interval_s: inverted interval")
    sl_a, sh_a, cl_a, ch_a, qa = _fast_sc_pt_with_q(a_s)
    if a_s == b_s:
        return (cl_a, ch_a, sl_a, sh_a)
    sl_b, sh_b, cl_b, ch_b, qb = _fast_sc_pt_with_q(b_s)
    s_lo = sl_a if sl_a < sl_b else sl_b
    s_hi = sh_a if sh_a > sh_b else sh_b
    c_lo = cl_a if cl_a < cl_b else cl_b
    c_hi = ch_a if ch_a > ch_b else ch_b
    # Fast path: if a_s and b_s lie in the same quadrant (qa == qb) and neither is within 16 ULPs of a boundary,
    # sin and cos are strictly monotone on [a_s, b_s] — ZERO extremum loop needed!
    if qa == qb:
        # Check exact boundary exclusion: qa*hpi_hi < a_s and b_s < (qa+1)*hpi_lo (always true except ~1e-17 near pi/2)
        hpi_lo = HALF_PI_S[0]
        hpi_hi = HALF_PI_S[1]
        lo_bnd = qa * hpi_hi if qa >= 0 else qa * hpi_lo
        hi_bnd = (qa + 1) * hpi_lo if (qa + 1) >= 0 else (qa + 1) * hpi_hi
        if a_s > lo_bnd and b_s < hi_bnd:
            return (c_lo, c_hi, s_lo, s_hi)
    if qb - qa > 6:
        return (-S, S, -S, S)
    hpi_lo = HALF_PI_S[0]
    hpi_hi = HALF_PI_S[1]
    for k in range(qa, qb + 2):
        kp_lo = k * hpi_lo if k >= 0 else k * hpi_hi
        kp_hi = k * hpi_hi if k >= 0 else k * hpi_lo
        if kp_hi >= a_s and kp_lo <= b_s:
            r = k & 3
            if r == 0:
                c_hi = S
            elif r == 1:
                s_hi = S
            elif r == 2:
                c_lo = -S
            else:
                s_lo = -S
    return (c_lo, c_hi, s_lo, s_hi)


# ---------------------------------------------------------------------------
# Layer 1A: Rigorous Q(d) Lower Bound and Exact Lemma 1 Verification
# ---------------------------------------------------------------------------
def iv_q_exact_g(d_lo_g: int, d_hi_g: int, K_num: int, K_den: int) -> tuple[int, int]:
    """Rigorous [lo, hi] at scale G for Q(d) = -log(H(d)) - K*(H(d)^-2 - 1)."""
    if d_lo_g <= 0 or d_hi_g >= G:
        raise ValueError("iv_q_exact_g: d out of (0, 1)")
    ld_lo = iv_log_ratio_g(d_lo_g, G)[0]
    ld_hi = iv_log_ratio_g(d_hi_g, G)[1]
    h_lo = (d_lo_g * (G - ld_hi)) >> GSHIFT
    h_hi = ceil_rshift(d_hi_g * (G - ld_lo), GSHIFT)
    if h_lo <= 0 or h_hi >= G:
        raise ValueError("iv_q_exact_g: H(d) out of (0, 1)")
    lh_lo = iv_log_pt_g(h_lo)[0]
    lh_hi = iv_log_pt_g(h_hi)[1]
    inv_h2_lo = (G * G * G) // (h_hi * h_hi)
    inv_h2_hi = ceil_div(G * G * G, h_lo * h_lo)
    pen_lo = (K_num * (inv_h2_lo - G)) // K_den
    pen_hi = ceil_div(K_num * (inv_h2_hi - G), K_den)
    return (-lh_hi - pen_hi, -lh_lo - pen_lo)


def iv_q_lo_pt_g(d_g: int, K_num: int, K_den: int) -> int:
    if d_g >= G or d_g <= 0:
        return 0
    ld_lo, ld_hi = iv_log_pt_g(d_g)
    h_lo = (d_g * (G - ld_hi)) >> GSHIFT
    h_hi = ceil_rshift(d_g * (G - ld_lo), GSHIFT)
    if h_lo <= 0 or h_hi >= G:
        return 0
    lh_hi = iv_log_pt_g(h_hi)[1]
    inv_h2_hi = ceil_div(G * G * G, h_lo * h_lo)
    pen_hi = ceil_div(K_num * (inv_h2_hi - G), K_den)
    val = -lh_hi - pen_hi
    return val if val > 0 else 0


def verify_lemma1(
    r: Fraction,
    M_K: int,
    K: Fraction,
    l_specs: list[tuple[int, Fraction, Fraction]],
    T0: Fraction,
    T1: Fraction,
    T2: Fraction,
) -> dict:
    if not (0 < r < 1):
        raise ValueError("Lemma 1: r out of (0, 1)")
    if not isinstance(M_K, int) or isinstance(M_K, bool) or M_K < 1 or M_K > 35:
        raise ValueError(f"Lemma 1: M_K={M_K} outside [1, 35] for n>=7 tail cancellation")
    if K != r * r * Fraction(1, 4 * M_K):
        raise ValueError("Lemma 1: K != r^2 / (4 * M_K)")
    if 7 * 5 < M_K:
        raise ValueError("Lemma 1: 7*5 < M_K")

    x = r * r * Fraction(1, 4)
    U = Fraction(1, 1) - x
    d_min = Fraction(1, 1) - r
    d_lo_g, d_hi_g = frac_to_iv_g(d_min)

    # 1) Monotonicity of Q on [1-r, 1]: chi = 2K / H(1-r)^2 < 1
    ld_lo, ld_hi = iv_log_ratio_g(d_min.numerator, d_min.denominator)
    Hmin_lo = (d_lo_g * (G - ld_hi)) >> GSHIFT
    if not (2 * K.numerator * G * G < K.denominator * Hmin_lo * Hmin_lo):
        raise ValueError("Lemma 1: chi = 2K / H(1-r)^2 < 1 FAILED")

    # 2) Schwarz-Pick unimodal ceiling: log(x*) - K*(x*^2 - 1) > Q(1-r) at x* = 2/(1 - r^2)
    one_m_r2 = Fraction(1, 1) - r * r
    xstar = Fraction(2 * one_m_r2.denominator, one_m_r2.numerator)
    lx_lo, _ = iv_log_ratio_g(xstar.numerator, xstar.denominator)
    pen_x = K * (xstar * xstar - Fraction(1, 1))
    pen_x_hi = ceil_div(pen_x.numerator * G, pen_x.denominator)
    Fx_lo = lx_lo - pen_x_hi
    _, Qmin_hi = iv_q_exact_g(d_lo_g, d_hi_g, K.numerator, K.denominator)
    if not (Fx_lo > Qmin_hi):
        raise ValueError("Lemma 1: F(2/(1-r^2)) > Q(1-r) FAILED")

    # 3) Exact |l_n| bounds: -2*log(1 - s^2) < b_n * s^n for n in {3, 4, 5}
    l_map = {2: Fraction(1, 1)}
    for n, sf, bf in l_specs:
        if not isinstance(n, int) or isinstance(n, bool) or n not in (3, 4, 5):
            raise ValueError(f"Lemma 1: invalid l_spec order n={n}")
        if not (0 < sf < 1):
            raise ValueError(f"Lemma 1: s_{n} out of (0, 1)")
        oms2 = Fraction(1, 1) - sf * sf
        ll_lo, _ = iv_log_ratio_g(oms2.numerator, oms2.denominator)
        lhs_hi = -2 * ll_lo
        rhs_f = bf * (sf ** n)
        rhs_lo = (rhs_f.numerator * G) // rhs_f.denominator
        if not (lhs_hi < rhs_lo):
            raise ValueError(f"Lemma 1: |l_{n}| bound failed")
        l_map[n] = bf
    if set(l_map.keys()) != {2, 3, 4, 5}:
        raise ValueError("Lemma 1: must supply l_3, l_4, l_5 bounds")

    # 4) Exact Lagrange inversion majorant p(w) = w/2 + c3 w^3 + c4 w^4 + c5 w^5 + c6 w^6
    l2, l3, l4, l5 = l_map[2], l_map[3], l_map[4], l_map[5]
    c3 = l2 * Fraction(1, 24)
    c4 = l3 * Fraction(1, 64)
    c5 = Fraction(7, 960) * l2 * l2 + l4 * Fraction(1, 160)
    c6 = Fraction(5, 768) * l2 * l3 + l5 * Fraction(1, 384)
    p = [Fraction(0), Fraction(1, 2), Fraction(0), c3, c4, c5, c6]

    def poly_mul6(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        res = [Fraction(0)] * 7
        for i in range(7):
            for j in range(7 - i):
                res[i + j] += a[i] * b[j]
        return res

    pows = [None, p]
    for _ in range(3):
        pows.append(poly_mul6(pows[-1], p))

    # 5) Leading cross-sum S > 0 and remainders E0, E1, E2
    invU = Fraction(U.denominator, U.numerator)
    S_val = x * invU - Fraction(1, M_K) * (
        x * (Fraction(1) + x) * (invU ** 3) + Fraction(2) * x * (invU ** 2)
    )
    if S_val <= 0:
        raise ValueError("Lemma 1: S <= 0")

    E0 = Fraction(0)
    for k in range(1, 5):
        for n in range(k + 2, 7):
            D = Fraction(1) - Fraction(n * n, M_K)
            if D > 0:
                E0 += D * Fraction(1, k) * (r ** (2 * n)) * (pows[k][n] ** 2)

    Ej = {}
    for j in (1, 2):
        E = Fraction(0)
        for k in range(1, 5):
            for n in range(k + 2, 7):
                D = Fraction(1) - Fraction(n * n, M_K)
                if n + j >= 7:
                    D += Fraction(abs(M_K - n * (n + j)), 2 * M_K)
                if D > 0:
                    E += D * Fraction(1, k) * (r ** (2 * n)) * (pows[k][n] ** 2)
            for n in range(k + 2, 7 - j):
                c_cr = Fraction(abs(M_K - n * (n + j)), M_K)
                E += c_cr * Fraction(1, k) * (r ** (2 * n + j)) * pows[k][n] * pows[k][n + j]
        Ej[j] = E

    # 6) Leading diagonal sum B = -log(U) - K*(U^-2 - 1)
    lU_lo, _ = iv_log_ratio_g(U.numerator, U.denominator)
    B_pen = K * (invU * invU - Fraction(1))
    B_hi = -lU_lo - (B_pen.numerator * G) // B_pen.denominator

    # 7) Strict inequalities 2*pi*(B + ...) < T_j
    checks = [
        ("T0", E0, T0),
        ("T1", Ej[1], T1),
        ("T2", r * r * Fraction(1, 8) + r * r * S_val * Fraction(1, 12) + Ej[2], T2),
    ]
    for label, add_f, Tf in checks:
        add_hi = ceil_div(add_f.numerator * G, add_f.denominator)
        sum_hi = B_hi + add_hi
        if not (2 * PI_G[1] * sum_hi * Tf.denominator < Tf.numerator * G * G):
            raise ValueError(f"Lemma 1: 2*pi*(B + ...) < {label} FAILED")

    return {"chi_lt_1": True, "F_xstar_gt_Qmin": True, "T0_ok": True, "T1_ok": True, "T2_ok": True}


# ---------------------------------------------------------------------------
# Lazy Exact-Monotone Cumulative Arc-Integral Table (Scale S = 2^60)
# ---------------------------------------------------------------------------
class ExactArcTable:
    def __init__(self, r: Fraction, K: Fraction, NC: int, NT: int, NT_NZ: int, C_MIN: Fraction, DC: Fraction, q_tab_n: int = 4096):
        NC = parse_strict_pos_int(NC, "table.NC")
        NT = parse_strict_pos_int(NT, "table.NT")
        NT_NZ = parse_strict_pos_int(NT_NZ, "table.NT_NZ")
        q_tab_n = parse_strict_pos_int(q_tab_n, "table.Q_TAB_N")
        if NT_NZ > NT:
            raise ValueError(f"ExactArcTable: NT_NZ={NT_NZ} > NT={NT}")
        if C_MIN < 1:
            raise ValueError(f"ExactArcTable: C_MIN={C_MIN} < 1")
        if DC <= 0:
            raise ValueError(f"ExactArcTable: DC={DC} <= 0")
        self.r = r
        self.r_s = frac_to_iv_s(r)[0]
        self.K = K
        self.NC = NC
        self.NT = NT
        self.NT_NZ = NT_NZ
        self.C_MIN = C_MIN
        self.DC = DC
        self.cmin_num = C_MIN.numerator
        self.cmin_den = C_MIN.denominator
        self.dc_num = DC.numerator
        self.dc_den = DC.denominator
        self.DT_G = (PI_G[0] // NT, ceil_div(PI_G[1], NT))
        self.DT_S = (g_to_s_lo(self.DT_G[0]), g_to_s_hi(self.DT_G[1]))

        self.cos_tb_lo_g = [0] * NT_NZ
        self.ic1_lo = [0] * NT_NZ
        self.ic1_hi = [0] * NT_NZ
        self.is1_lo = [0] * NT_NZ
        self.is1_hi = [0] * NT_NZ
        self.ic2_lo = [0] * NT_NZ
        self.ic2_hi = [0] * NT_NZ
        self.is2_lo = [0] * NT_NZ
        self.is2_hi = [0] * NT_NZ
        self.cos_lut_s = [0] * (NT + 1)

        s1_lo = [0] * (NT_NZ + 1)
        s1_hi = [0] * (NT_NZ + 1)
        c1_lo = [0] * (NT_NZ + 1)
        c1_hi = [0] * (NT_NZ + 1)
        s2_lo = [0] * (NT_NZ + 1)
        s2_hi = [0] * (NT_NZ + 1)
        c2_lo = [0] * (NT_NZ + 1)
        c2_hi = [0] * (NT_NZ + 1)
        dt_lo, dt_hi = self.DT_G
        for m in range(NT_NZ + 1):
            t_lo = m * dt_lo
            t_hi = m * dt_hi
            sl, sh, cl, ch = iv_sin_cos_g(t_lo, t_hi)
            s1_lo[m] = sl
            s1_hi[m] = sh
            c1_lo[m] = cl
            c1_hi[m] = ch
            self.cos_lut_s[m] = g_to_s_lo(cl)
            sl2, sh2, cl2, ch2 = iv_sin_cos_g(t_lo << 1, t_hi << 1)
            s2_lo[m] = sl2
            s2_hi[m] = sh2
            c2_lo[m] = cl2
            c2_hi[m] = ch2
        for m in range(NT_NZ + 1, NT + 1):
            _, _, cl_s, _ = fast_sin_cos_pt_s(m * self.DT_S[0])
            self.cos_lut_s[m] = cl_s

        for m in range(NT_NZ):
            self.cos_tb_lo_g[m] = c1_lo[m + 1]
            self.ic1_lo[m] = g_to_s_lo(s1_lo[m + 1] - s1_hi[m])
            self.ic1_hi[m] = g_to_s_hi(s1_hi[m + 1] - s1_lo[m])
            self.is1_lo[m] = g_to_s_lo(c1_lo[m] - c1_hi[m + 1])
            self.is1_hi[m] = g_to_s_hi(c1_hi[m] - c1_lo[m + 1])
            self.ic2_lo[m] = g_to_s_lo((s2_lo[m + 1] - s2_hi[m]) >> 1)
            self.ic2_hi[m] = g_to_s_hi(ceil_rshift(s2_hi[m + 1] - s2_lo[m], 1))
            self.is2_lo[m] = g_to_s_lo((c2_lo[m] - c2_hi[m + 1]) >> 1)
            self.is2_hi[m] = g_to_s_hi(ceil_rshift(c2_hi[m] - c2_lo[m + 1], 1))

        nd = q_tab_n
        self.q_tab_n = nd
        d2_min_f = (Fraction(1) - r) * (Fraction(1) - r)
        d2_min_g = ceil_div(d2_min_f.numerator * G, d2_min_f.denominator)
        self.d2_min_g = d2_min_g
        span2_g = G - d2_min_g
        self.q_tab_span2_g = span2_g
        K_num = K.numerator
        K_den = K.denominator
        q_tab = [0] * (nd + 1)
        for j in range(nd):
            d2_pt_g = d2_min_g + ceil_div(j * span2_g, nd)
            if d2_pt_g < G:
                d_pt_g = isqrt_hi(d2_pt_g * G)
                if d_pt_g < G:
                    ql = iv_q_lo_pt_g(d_pt_g, K_num, K_den) >> G2S
                    q_tab[j] = ql if ql > 0 else 0
        self.q_tab = q_tab
        self.a0_arr: list = [None] * NC
        self.rows_arr: list = [None] * NC
        self.a0_rows: dict[int, tuple] = {}
        self.rows: dict[int, tuple] = {}

    def grid_index(self, c_hi_s: int) -> int:
        cmin_num = self.cmin_num
        cmin_den = self.cmin_den
        diff_num = c_hi_s * cmin_den - cmin_num * S
        if diff_num <= 0:
            return 0
        ic = -((-(diff_num * self.dc_den)) // (cmin_den * S * self.dc_num))
        if ic < 0:
            raise ValueError(f"Negative grid index ic={ic}")
        if (cmin_num * self.dc_den + ic * cmin_den * self.dc_num) * S < c_hi_s * cmin_den * self.dc_den:
            raise ValueError("Grid index dominance violated")
        return ic

    def get_a0(self, ic: int) -> tuple:
        """Fast lazy A0-only row (computes up to m_stop where d2 >= 1; ~7x faster than full row)."""
        if ic < 0 or ic >= self.NC:
            raise ValueError(f"ExactArcTable.get_a0: ic={ic} out of [0, {self.NC})")
        cached = self.a0_arr[ic]
        if cached is not None:
            return cached
        c_f = self.C_MIN + ic * self.DC
        r_f = self.r
        c2r2 = c_f * c_f + r_f * r_f
        twocr = 2 * c_f * r_f
        c2r2_hi_g = ceil_div(c2r2.numerator * G, c2r2.denominator)
        twocr_lo_g = (twocr.numerator * G) // twocr.denominator
        twocr_hi_g = ceil_div(twocr.numerator * G, twocr.denominator)
        dt_s_lo = self.DT_S[0]
        N = self.NT_NZ
        cos_tb_lo = self.cos_tb_lo_g
        d2_min_g = self.d2_min_g
        q_tab = self.q_tab
        q_tab_n = self.q_tab_n
        span2_g = self.q_tab_span2_g
        sh = SHIFT
        A0 = [0]
        q_list = []
        acc = 0
        for m in range(N):
            ctb = cos_tb_lo[m]
            sub_lo = ((twocr_lo_g if ctb >= 0 else twocr_hi_g) * ctb) >> GSHIFT
            d2_hi_g = c2r2_hi_g - sub_lo
            if d2_hi_g >= G:
                break
            if d2_hi_g <= d2_min_g:
                q_s = q_tab[0]
            else:
                j = -((-((d2_hi_g - d2_min_g) * q_tab_n)) // span2_g)
                q_s = 0 if j >= q_tab_n else q_tab[j]
            q_list.append(q_s)
            if q_s > 0:
                acc += (q_s * dt_s_lo) >> sh
            A0.append(acc)
        res = (A0, q_list, len(q_list))
        self.a0_arr[ic] = res
        self.a0_rows[ic] = res
        return res

    def get_row(self, ic: int) -> tuple:
        if ic < 0 or ic >= self.NC:
            raise ValueError(f"ExactArcTable.get_row: ic={ic} out of [0, {self.NC})")
        row = self.rows_arr[ic]
        if row is not None:
            return row
        A0, q_list, m_stop = self.get_a0(ic)
        Ac1_lo = [0] * (m_stop + 1)
        Ac1_hi = [0] * (m_stop + 1)
        As1_lo = [0] * (m_stop + 1)
        As1_hi = [0] * (m_stop + 1)
        Ac2_lo = [0] * (m_stop + 1)
        Ac2_hi = [0] * (m_stop + 1)
        As2_lo = [0] * (m_stop + 1)
        As2_hi = [0] * (m_stop + 1)
        ic1_lo = self.ic1_lo
        ic1_hi = self.ic1_hi
        is1_lo = self.is1_lo
        is1_hi = self.is1_hi
        ic2_lo = self.ic2_lo
        ic2_hi = self.ic2_hi
        is2_lo = self.is2_lo
        is2_hi = self.is2_hi
        sh = SHIFT
        for m in range(m_stop):
            q_s = q_list[m]
            if q_s <= 0:
                Ac1_lo[m + 1] = Ac1_lo[m]
                Ac1_hi[m + 1] = Ac1_hi[m]
                As1_lo[m + 1] = As1_lo[m]
                As1_hi[m + 1] = As1_hi[m]
                Ac2_lo[m + 1] = Ac2_lo[m]
                Ac2_hi[m + 1] = Ac2_hi[m]
                As2_lo[m + 1] = As2_lo[m]
                As2_hi[m + 1] = As2_hi[m]
            else:
                Ac1_lo[m + 1] = Ac1_lo[m] + ((q_s * ic1_lo[m]) >> sh)
                Ac1_hi[m + 1] = Ac1_hi[m] - ((-(q_s * ic1_hi[m])) >> sh)
                As1_lo[m + 1] = As1_lo[m] + ((q_s * is1_lo[m]) >> sh)
                As1_hi[m + 1] = As1_hi[m] - ((-(q_s * is1_hi[m])) >> sh)
                Ac2_lo[m + 1] = Ac2_lo[m] + ((q_s * ic2_lo[m]) >> sh)
                Ac2_hi[m + 1] = Ac2_hi[m] - ((-(q_s * ic2_hi[m])) >> sh)
                As2_lo[m + 1] = As2_lo[m] + ((q_s * is2_lo[m]) >> sh)
                As2_hi[m + 1] = As2_hi[m] - ((-(q_s * is2_hi[m])) >> sh)
        row = (A0, Ac1_lo, Ac1_hi, As1_lo, As1_hi, Ac2_lo, Ac2_hi, As2_lo, As2_hi, m_stop)
        self.rows_arr[ic] = row
        self.rows[ic] = row
        return row


# ---------------------------------------------------------------------------
# Exact Geometry & Sector-Aligned Witness Evaluator (Layer 1C)
# ---------------------------------------------------------------------------
ZERO_VEC = (0, 0, 0, 0, 0, 0, 0, 0, 0)


def _arc_with_trig_s(row: tuple, dt_hi: int, nt_nz: int, trig: tuple, ell_lo: int, ee_lo: int) -> tuple:
    A0, Ac1_l, Ac1_h, As1_l, As1_h, Ac2_l, Ac2_h, As2_l, As2_h, m_stop = row
    kl = (m_stop if (ell_lo // dt_hi) > m_stop else (ell_lo // dt_hi)) if ell_lo > 0 else 0
    ke = (m_stop if (ee_lo // dt_hi) > m_stop else (ee_lo // dt_hi)) if ee_lo > 0 else 0
    if kl == 0 and ke == 0:
        return ZERO_VEC
    s0 = A0[kl] + A0[ke]
    C1_lo = Ac1_l[kl] + Ac1_l[ke]
    C1_hi = Ac1_h[kl] + Ac1_h[ke]
    S1_lo = As1_l[ke] - As1_h[kl]
    S1_hi = As1_h[ke] - As1_l[kl]
    C2_lo = Ac2_l[kl] + Ac2_l[ke]
    C2_hi = Ac2_h[kl] + Ac2_h[ke]
    S2_lo = As2_l[ke] - As2_h[kl]
    S2_hi = As2_h[ke] - As2_l[kl]

    c1l, c1h, s1l, s1h, c2l, c2h, s2l, s2h = trig
    sh = SHIFT

    a = C1_lo * c1l; b = C1_lo * c1h; c = C1_hi * c1l; d = C1_hi * c1h
    p1l = a if a < b else b; p1l = p1l if p1l < c else c; p1l = (p1l if p1l < d else d) >> sh
    p1h = a if a > b else b; p1h = p1h if p1h > c else c; p1h = -((-(p1h if p1h > d else d)) >> sh)

    a = -S1_hi * s1l; b = -S1_hi * s1h; c = -S1_lo * s1l; d = -S1_lo * s1h
    p2l = a if a < b else b; p2l = p2l if p2l < c else c; p2l = (p2l if p2l < d else d) >> sh
    p2h = a if a > b else b; p2h = p2h if p2h > c else c; p2h = -((-(p2h if p2h > d else d)) >> sh)

    a = C1_lo * s1l; b = C1_lo * s1h; c = C1_hi * s1l; d = C1_hi * s1h
    q1l = a if a < b else b; q1l = q1l if q1l < c else c; q1l = (q1l if q1l < d else d) >> sh
    q1h = a if a > b else b; q1h = q1h if q1h > c else c; q1h = -((-(q1h if q1h > d else d)) >> sh)

    a = S1_lo * c1l; b = S1_lo * c1h; c = S1_hi * c1l; d = S1_hi * c1h
    q2l = a if a < b else b; q2l = q2l if q2l < c else c; q2l = (q2l if q2l < d else d) >> sh
    q2h = a if a > b else b; q2h = q2h if q2h > c else c; q2h = -((-(q2h if q2h > d else d)) >> sh)

    a = C2_lo * c2l; b = C2_lo * c2h; c = C2_hi * c2l; d = C2_hi * c2h
    r1l = a if a < b else b; r1l = r1l if r1l < c else c; r1l = (r1l if r1l < d else d) >> sh
    r1h = a if a > b else b; r1h = r1h if r1h > c else c; r1h = -((-(r1h if r1h > d else d)) >> sh)

    a = -S2_hi * s2l; b = -S2_hi * s2h; c = -S2_lo * s2l; d = -S2_lo * s2h
    r2l = a if a < b else b; r2l = r2l if r2l < c else c; r2l = (r2l if r2l < d else d) >> sh
    r2h = a if a > b else b; r2h = r2h if r2h > c else c; r2h = -((-(r2h if r2h > d else d)) >> sh)

    a = C2_lo * s2l; b = C2_lo * s2h; c = C2_hi * s2l; d = C2_hi * s2h
    w1l = a if a < b else b; w1l = w1l if w1l < c else c; w1l = (w1l if w1l < d else d) >> sh
    w1h = a if a > b else b; w1h = w1h if w1h > c else c; w1h = -((-(w1h if w1h > d else d)) >> sh)

    a = S2_lo * c2l; b = S2_lo * c2h; c = S2_hi * c2l; d = S2_hi * c2h
    w2l = a if a < b else b; w2l = w2l if w2l < c else c; w2l = (w2l if w2l < d else d) >> sh
    w2h = a if a > b else b; w2h = w2h if w2h > c else c; w2h = -((-(w2h if w2h > d else d)) >> sh)

    return (
        s0,
        p1l + p2l, p1h + p2h,
        q1l + q2l, q1h + q2h,
        r1l + r2l, r1h + r2h,
        w1l + w2l, w1h + w2h,
    )


def min_ang_dist_lo_s(u0_lo: int, u1_hi: int, v0_lo: int, v1_hi: int) -> int:
    d_lo = u0_lo - v1_hi
    d_hi = u1_hi - v0_lo
    tp_lo = TWO_PI_S[0]
    tp_hi = TWO_PI_S[1]
    # Only need k near -d_lo / (2*pi): check k0 - 1, k0, k0 + 1
    k0 = -(d_lo // tp_lo)
    best = PI_S[1]
    for k in (k0 - 1, k0, k0 + 1):
        s_lo = d_lo + (k * tp_lo if k >= 0 else k * tp_hi)
        s_hi = d_hi + (k * tp_hi if k >= 0 else k * tp_lo)
        if s_lo <= 0 <= s_hi:
            return 0
        dist = s_lo if s_lo > 0 else -s_hi
        if dist < best:
            best = dist
    return 0 if best < 0 else best


def cmax_interval_hi_s(ym_lo: int, ym_hi: int, ph_lo: int, ph_hi: int, R_hi: int, t0_lo: int, t1_hi: int) -> int:
    if ym_hi == 0:
        return R_hi
    amin_lo = min_ang_dist_lo_s(t0_lo, t1_hi, ph_lo, ph_hi)
    if amin_lo > PI_S[0]:
        amin_lo = PI_S[0]
    sl_s, _, _, ch_s = fast_sin_cos_pt_s(amin_lo)
    sin_lo = sl_s if sl_s > 0 else 0
    cos_hi = ch_s if ch_s < S else S
    term1 = -((-((ym_hi if cos_hi >= 0 else ym_lo) * cos_hi)) >> SHIFT)
    ymsin_lo = (ym_lo * sin_lo) >> SHIFT
    disc_hi = R_hi * R_hi - ymsin_lo * ymsin_lo
    if disc_hi < 0:
        return -S
    # 30-bit outward-rounded sqrt: (isqrt_hi(ceil(disc_hi / 2^60)) << 30)^2 >= disc_hi (error < 1e-9, ~3x faster!)
    d30 = -((-disc_hi) >> 60)
    return term1 + (isqrt_hi(d30) << 30)


def bmax_hi_s(R: Fraction, a0: Fraction, delta0: Fraction) -> int:
    d0_lo, d0_hi = frac_to_iv_g(delta0)
    sl_g, _, cl_g, _ = iv_sin_cos_g(d0_lo, d0_hi)
    sin_lo = max(0, g_to_s_lo(sl_g))
    cos_lo = max(0, g_to_s_lo(cl_g))
    R_hi = frac_to_iv_s(R)[1]
    a0_lo = frac_to_iv_s(a0)[0]
    asin_lo = (a0_lo * sin_lo) >> SHIFT
    disc_hi = R_hi * R_hi - asin_lo * asin_lo
    if disc_hi < 0:
        raise ValueError("bmax_hi_s: negative discriminant")
    root_hi = isqrt_hi(disc_hi)
    acos_lo = (a0_lo * cos_lo) >> SHIFT
    return R_hi + root_hi - acos_lo


def prepare_center_s(yx: Fraction, yy: Fraction, R: Fraction) -> tuple[int, int, int, int]:
    if yx * yx + yy * yy >= R * R:
        raise ValueError(f"Test center ({yx}, {yy}) violates |y| < R = {R}")
    if yx == 0 and yy == 0:
        return (0, 0, 0, 0)
    r2 = yx * yx + yy * yy
    num_s2 = r2.numerator << (2 * SHIFT)
    den = r2.denominator
    ym_lo = isqrt_lo(num_s2 // den)
    ym_hi = isqrt_hi(ceil_div(num_s2, den))
    y_int = yy.numerator * yx.denominator
    x_int = yx.numerator * yy.denominator
    ph_lo_g, ph_hi_g = iv_atan2_g(y_int, x_int)
    return (ym_lo, ym_hi, g_to_s_lo(ph_lo_g), g_to_s_hi(ph_hi_g))


def choose_cut_fast_s(tbl: ExactArcTable, c1_sq: int, twor_c1: int, th1_s: int, c2_sq: int, twor_c2: int, th2_s: int, lo_s: int, hi_s: int) -> int:
    """Pure-integer 5-step heuristic Voronoi cut in [lo_s, hi_s] (sound for ANY return value in [lo_s, hi_s])."""
    if lo_s >= hi_s:
        return lo_s
    cos_lut = tbl.cos_lut_s
    nt = tbl.NT
    pi_s = PI_S[0]
    tp_s = TWO_PI_S[0]
    sh = SHIFT

    a = lo_s
    b = hi_s
    a1 = a - th1_s
    if a1 < 0: a1 = -a1
    if a1 >= tp_s: a1 %= tp_s
    if a1 > pi_s: a1 = tp_s - a1
    i1 = (a1 * nt) // pi_s
    a2 = a - th2_s
    if a2 < 0: a2 = -a2
    if a2 >= tp_s: a2 %= tp_s
    if a2 > pi_s: a2 = tp_s - a2
    i2 = (a2 * nt) // pi_s
    if (c1_sq - ((twor_c1 * cos_lut[nt if i1 > nt else i1]) >> sh)) >= (c2_sq - ((twor_c2 * cos_lut[nt if i2 > nt else i2]) >> sh)):
        return lo_s

    a1 = b - th1_s
    if a1 < 0: a1 = -a1
    if a1 >= tp_s: a1 %= tp_s
    if a1 > pi_s: a1 = tp_s - a1
    i1 = (a1 * nt) // pi_s
    a2 = b - th2_s
    if a2 < 0: a2 = -a2
    if a2 >= tp_s: a2 %= tp_s
    if a2 > pi_s: a2 = tp_s - a2
    i2 = (a2 * nt) // pi_s
    if (c1_sq - ((twor_c1 * cos_lut[nt if i1 > nt else i1]) >> sh)) <= (c2_sq - ((twor_c2 * cos_lut[nt if i2 > nt else i2]) >> sh)):
        return hi_s

    for _ in range(5):
        mid = (a + b) >> 1
        a1 = mid - th1_s
        if a1 < 0: a1 = -a1
        if a1 > pi_s:
            a1 = tp_s - a1
            if a1 < 0: a1 = -a1
        i1 = (a1 * nt) // pi_s
        a2 = mid - th2_s
        if a2 < 0: a2 = -a2
        if a2 > pi_s:
            a2 = tp_s - a2
            if a2 < 0: a2 = -a2
        i2 = (a2 * nt) // pi_s
        if (c1_sq - ((twor_c1 * cos_lut[nt if i1 > nt else i1]) >> sh)) < (c2_sq - ((twor_c2 * cos_lut[nt if i2 > nt else i2]) >> sh)):
            a = mid
        else:
            b = mid
    return (a + b) >> 1


def _eval_full_vec_from_spec(
    tbl: ExactArcTable,
    dt_hi: int,
    nt_nz: int,
    row_L,
    trig_L: tuple,
    row_R,
    trig_R: tuple,
    sec_L: int,
    sec_R: int,
    base_vec: tuple,
    vL_cache: dict,
    vR_cache: dict,
    spec: tuple,
) -> tuple:
    """Materialize full 9-tuple IntVec lazily ONLY when a bin is not cleared by j=0."""
    if spec is None:
        return base_vec
    ic_m, t_lo, t_hi, u0, u1 = spec
    if row_L is not None:
        ee_L = u0 - sec_L
        ke_L = (nt_nz if (ee_L // dt_hi) > nt_nz else (ee_L // dt_hi)) if ee_L > 0 else 0
        vL = vL_cache.get(ke_L)
        if vL is None:
            vL = _arc_with_trig_s(row_L, dt_hi, nt_nz, trig_L, 0, ee_L)
            vL_cache[ke_L] = vL
    else:
        vL = ZERO_VEC
    row_m = tbl.rows_arr[ic_m]
    if row_m is None:
        row_m = tbl.get_row(ic_m)
    c1l, c1h, s1l, s1h = cos_sin_interval_s(t_lo, t_hi)
    c2l, c2h, s2l, s2h = cos_sin_interval_s(t_lo << 1, t_hi << 1)
    vM = _arc_with_trig_s(row_m, dt_hi, nt_nz, (c1l, c1h, s1l, s1h, c2l, c2h, s2l, s2h), t_lo - u0, u1 - t_hi)
    if row_R is not None:
        ell_R = sec_R - u1
        kl_R = (nt_nz if (ell_R // dt_hi) > nt_nz else (ell_R // dt_hi)) if ell_R > 0 else 0
        vR = vR_cache.get(kl_R)
        if vR is None:
            vR = _arc_with_trig_s(row_R, dt_hi, nt_nz, trig_R, ell_R, 0)
            vR_cache[kl_R] = vR
    else:
        vR = ZERO_VEC
    return (
        vL[0] + vM[0] + vR[0],
        vL[1] + vM[1] + vR[1], vL[2] + vM[2] + vR[2],
        vL[3] + vM[3] + vR[3], vL[4] + vM[4] + vR[4],
        vL[5] + vM[5] + vR[5], vL[6] + vM[6] + vR[6],
        vL[7] + vM[7] + vR[7], vL[8] + vM[8] + vR[8],
    )


def eval_sector_lazy_s(
    tbl: ExactArcTable,
    side: int,
    R: Fraction,
    h0: Fraction,
    h1: Fraction,
    a0: Fraction,
    a1: Fraction,
    b0: Fraction,
    b1: Fraction,
    delta0: Fraction,
    nd: dict,
) -> tuple:
    """Compute exact s0 for every feasible bin of the sector, deferring harmonic
    (C1, S1, C2, S2) evaluation until a bin is NOT already cleared by j=0 (s0 > T0_hi).
    Returns (items, ctx) where items = [(s0, spec), ...]."""
    h0_lo, _ = frac_to_iv_s(h0)
    _, h1_hi = frac_to_iv_s(h1)
    a1_hi = frac_to_iv_s(a1)[1]
    b1_hi = frac_to_iv_s(b1)[1]

    if side == 1:
        sec_L = -h0_lo
        sec_R = PI_S[0] + h0_lo
        L_th0, L_th1, L_c = -h1_hi, -h0_lo, a1_hi
        R_th0, R_th1, R_c = PI_S[0] + h0_lo, PI_S[1] + h1_hi, b1_hi
    else:
        sec_L = PI_S[1] + h1_hi
        sec_R = TWO_PI_S[0] - h1_hi
        L_th0, L_th1, L_c = PI_S[0] + h0_lo, PI_S[1] + h1_hi, b1_hi
        R_th0, R_th1, R_c = TWO_PI_S[0] - h1_hi, TWO_PI_S[1] - h0_lo, a1_hi

    if sec_L >= sec_R:
        return ([(0, None)], (None, None, None, None, sec_L, sec_R, ZERO_VEC, {}, {}))

    dt_hi = tbl.DT_S[1]
    nt_nz = tbl.NT_NZ
    r_s = tbl.r_s
    ic_L = tbl.grid_index(L_c)
    ic_R = tbl.grid_index(R_c)
    row_L = tbl.get_row(ic_L) if ic_L < tbl.NC else None
    row_R = tbl.get_row(ic_R) if ic_R < tbl.NC else None
    A0_L = row_L[0] if row_L is not None else None
    m_L = row_L[9] if row_L is not None else 0
    A0_R = row_R[0] if row_R is not None else None
    m_R = row_R[9] if row_R is not None else 0

    L_mid = (L_th0 + L_th1) >> 1
    R_mid = (R_th0 + R_th1) >> 1
    L_c_sq = (L_c * L_c) >> SHIFT
    R_c_sq = (R_c * R_c) >> SHIFT
    twor_L = (r_s * L_c) >> (SHIFT - 1)
    twor_R = (r_s * R_c) >> (SHIFT - 1)

    u_base = choose_cut_fast_s(tbl, L_c_sq, twor_L, L_mid, R_c_sq, twor_R, R_mid, sec_L, sec_R)
    c1l, c1h, s1l, s1h = cos_sin_interval_s(L_th0, L_th1)
    c2l, c2h, s2l, s2h = cos_sin_interval_s(L_th0 << 1, L_th1 << 1)
    trig_L = (c1l, c1h, s1l, s1h, c2l, c2h, s2l, s2h)
    c1l, c1h, s1l, s1h = cos_sin_interval_s(R_th0, R_th1)
    c2l, c2h, s2l, s2h = cos_sin_interval_s(R_th0 << 1, R_th1 << 1)
    trig_R = (c1l, c1h, s1l, s1h, c2l, c2h, s2l, s2h)
    vL_b = _arc_with_trig_s(row_L, dt_hi, nt_nz, trig_L, 0, u_base - sec_L) if row_L is not None else ZERO_VEC
    vR_b = _arc_with_trig_s(row_R, dt_hi, nt_nz, trig_R, sec_R - u_base, 0) if row_R is not None else ZERO_VEC
    base_vec = (
        vL_b[0] + vR_b[0],
        vL_b[1] + vR_b[1], vL_b[2] + vR_b[2],
        vL_b[3] + vR_b[3], vL_b[4] + vR_b[4],
        vL_b[5] + vR_b[5], vL_b[6] + vR_b[6],
        vL_b[7] + vR_b[7], vL_b[8] + vR_b[8],
    )
    base_s0 = base_vec[0]
    ctx = (row_L, trig_L, row_R, trig_R, sec_L, sec_R, base_vec, {}, {})

    nt_type = nd["t"]
    if nt_type == "L":
        return ([(base_s0, None)], ctx)
    if nt_type != "B":
        raise ValueError(f"Unknown sector node type: {nt_type!r}")

    yx = parse_strict_rat(nd["y"][0])
    yy = parse_strict_rat(nd["y"][1])
    ym_lo, ym_hi, ph_lo, ph_hi = prepare_center_s(yx, yy, R)
    Kbins = nd["K"]
    if not isinstance(Kbins, int) or isinstance(Kbins, bool) or Kbins < 4 or Kbins > 1024:
        raise ValueError(f"Invalid K={Kbins}")
    fsub = nd.get("f", 1)
    if not isinstance(fsub, int) or isinstance(fsub, bool) or fsub < 1 or fsub > 16:
        raise ValueError(f"Invalid f={fsub}")
    use_vor = nd.get("v", 1)
    if not isinstance(use_vor, int) or isinstance(use_vor, bool) or use_vor not in (0, 1):
        raise ValueError(f"Invalid v={use_vor}")

    R_hi = frac_to_iv_s(R)[1]
    a0_lo = frac_to_iv_s(a0)[0]
    b0_lo = frac_to_iv_s(b0)[0]
    d0_hi = frac_to_iv_s(delta0)[1]

    items: list[tuple] = []
    emitted_base = False

    def emit_outside(t0_s: int, t1_s: int):
        nonlocal emitted_base
        if emitted_base:
            return
        dp = min_ang_dist_lo_s(t0_s, t1_s, -h1_hi, -h0_lo)
        mm = b0_lo if dp >= d0_hi else a0_lo
        if cmax_interval_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, t0_s, t1_s) >= mm:
            emitted_base = True
            items.append((base_s0, None))

    out_end = sec_L + TWO_PI_S[1]
    if out_end > sec_R:
        out_span = out_end - sec_R
        K_out = 24 if Kbins < 48 else (Kbins >> 1)
        for j in range(K_out):
            if emitted_base:
                break
            a_s = sec_R + (out_span * j) // K_out
            b_s = sec_R + ceil_div(out_span * (j + 1), K_out)
            dp = min_ang_dist_lo_s(a_s, b_s, -h1_hi, -h0_lo)
            mm = b0_lo if dp >= d0_hi else a0_lo
            if cmax_interval_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, a_s, b_s) < mm:
                continue
            f_out = fsub if fsub > 4 else 4
            sub_span = b_s - a_s
            for s in range(f_out):
                sa = a_s + (sub_span * s) // f_out
                sb = a_s + ceil_div(sub_span * (s + 1), f_out)
                emit_outside(sa, sb)

    in_span = sec_R - sec_L
    qtr_s = S >> 2
    a0_arr = tbl.a0_arr

    def process_inside(t_lo: int, t_hi: int, c_hi: int | None = None):
        nonlocal emitted_base
        if c_hi is None:
            dp = min_ang_dist_lo_s(t_lo, t_hi, -h1_hi, -h0_lo)
            mm = b0_lo if dp >= d0_hi else a0_lo
            c_hi = cmax_interval_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, t_lo, t_hi)
            if c_hi < mm:
                return
        ic_m = tbl.grid_index(c_hi)
        if ic_m >= tbl.NC:
            if not emitted_base:
                emitted_base = True
                items.append((base_s0, None))
            return
        if use_vor:
            tm = (t_lo + t_hi) >> 1
            c_sq = (c_hi * c_hi) >> SHIFT
            twor_m = (r_s * c_hi) >> (SHIFT - 1)
            u0 = choose_cut_fast_s(tbl, L_c_sq, twor_L, L_mid, c_sq, twor_m, tm, sec_L, t_lo)
            u1 = choose_cut_fast_s(tbl, c_sq, twor_m, tm, R_c_sq, twor_R, R_mid, t_hi, sec_R)
        else:
            sh_l = ((c_hi - L_c) * 45) // 100
            if sh_l < -qtr_s: sh_l = -qtr_s
            elif sh_l > qtr_s: sh_l = qtr_s
            u0 = ((sec_L + t_lo) >> 1) + sh_l
            if u0 < sec_L: u0 = sec_L
            elif u0 > t_lo: u0 = t_lo
            sh_r = ((c_hi - R_c) * 45) // 100
            if sh_r < -qtr_s: sh_r = -qtr_s
            elif sh_r > qtr_s: sh_r = qtr_s
            u1 = ((t_hi + sec_R) >> 1) - sh_r
            if u1 > sec_R: u1 = sec_R
            elif u1 < t_hi: u1 = t_hi
        # Fast scalar s0 computation ONLY (ZERO trig, ZERO iv_mul_s, lazy A0-only row!)
        s0_L = 0
        if A0_L is not None:
            ee_L = u0 - sec_L
            if ee_L > 0:
                ke_L = ee_L // dt_hi
                s0_L = A0_L[m_L if ke_L > m_L else ke_L]
        a0_entry = a0_arr[ic_m]
        if a0_entry is None:
            a0_entry = tbl.get_a0(ic_m)
        A0_m, _, m_m = a0_entry
        ell_m = t_lo - u0
        ee_m = u1 - t_hi
        kl_m = (m_m if (ell_m // dt_hi) > m_m else (ell_m // dt_hi)) if ell_m > 0 else 0
        ke_m = (m_m if (ee_m // dt_hi) > m_m else (ee_m // dt_hi)) if ee_m > 0 else 0
        s0_M = A0_m[kl_m] + A0_m[ke_m]
        s0_R = 0
        if A0_R is not None:
            ell_R = sec_R - u1
            if ell_R > 0:
                kl_R = ell_R // dt_hi
                s0_R = A0_R[m_R if kl_R > m_R else kl_R]
        s0_sum = s0_L + s0_M + s0_R
        if s0_sum >= base_s0:
            items.append((s0_sum, (ic_m, t_lo, t_hi, u0, u1)))
        else:
            if not emitted_base:
                emitted_base = True
                items.append((base_s0, None))

    thresh_04 = (4 * S) // 100
    for j in range(Kbins):
        a_s = sec_L + (in_span * j) // Kbins
        b_s = sec_L + ceil_div(in_span * (j + 1), Kbins)
        if b_s > sec_R:
            b_s = sec_R
        if fsub > 1:
            dp = min_ang_dist_lo_s(a_s, b_s, -h1_hi, -h0_lo)
            mm = b0_lo if dp >= d0_hi else a0_lo
            cm = cmax_interval_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, a_s, b_s)
            if cm < mm:
                continue
            if j < 2 or j >= Kbins - 2 or cm < mm + thresh_04:
                sub_span = b_s - a_s
                for s in range(fsub):
                    sa = a_s + (sub_span * s) // fsub
                    sb = a_s + ceil_div(sub_span * (s + 1), fsub)
                    if sb > b_s:
                        sb = b_s
                    process_inside(sa, sb)
                continue
            process_inside(a_s, b_s, cm)
        else:
            process_inside(a_s, b_s)

    return (items, ctx)


def check_sector_pair_lazy(tbl: ExactArcTable, U_lazy: tuple, L_lazy: tuple, T0_hi: int, T1_hi: int, T2_hi: int) -> tuple[bool, int, int]:
    """Exact verification that EVERY (u, l) in U x L strictly violates T0, T1, or T2,
    skipping harmonic materialization for every bin already cleared by j=0 (s0 > T0_hi)."""
    u_items, u_ctx = U_lazy
    l_items, l_ctx = L_lazy
    if not u_items or not l_items:
        return (True, 0, 0)
    nU = len(u_items)
    nL = len(l_items)
    min_u0 = min(x[0] for x in u_items)
    min_l0 = min(x[0] for x in l_items)
    if min_u0 + min_l0 > T0_hi:
        return (True, 0, nU * nL)

    # Filter only bins that can actually form a pair with u0 + l0 <= T0_hi!
    u_thresh = T0_hi - min_l0
    l_thresh = T0_hi - min_u0
    u_need = [x for x in u_items if x[0] <= u_thresh]
    l_need = [x for x in l_items if x[0] <= l_thresh]
    skipped = nU * nL - len(u_need) * len(l_need)
    if not u_need or not l_need:
        return (True, 0, skipped)

    dt_hi = tbl.DT_S[1]
    nt_nz = tbl.NT_NZ
    u_vecs = [_eval_full_vec_from_spec(tbl, dt_hi, nt_nz, *u_ctx, spec) for _, spec in u_need]
    l_vecs = [_eval_full_vec_from_spec(tbl, dt_hi, nt_nz, *l_ctx, spec) for _, spec in l_need]
    ok, chk, sk2 = check_sector_pair_lists(u_vecs, l_vecs, T0_hi, T1_hi, T2_hi)
    return (ok, chk, skipped + sk2)


def eval_sector_aligned_s(
    tbl: ExactArcTable,
    side: int,
    R: Fraction,
    h0: Fraction,
    h1: Fraction,
    a0: Fraction,
    a1: Fraction,
    b0: Fraction,
    b1: Fraction,
    delta0: Fraction,
    nd: dict,
) -> list[tuple]:
    """Full-materialization wrapper (kept for compatibility/testing)."""
    items, ctx = eval_sector_lazy_s(tbl, side, R, h0, h1, a0, a1, b0, b1, delta0, nd)
    dt_hi = tbl.DT_S[1]
    nt_nz = tbl.NT_NZ
    return [_eval_full_vec_from_spec(tbl, dt_hi, nt_nz, *ctx, spec) for _, spec in items]


def _make_blocks(vecs: list[tuple], blk_sz: int = 8) -> list[tuple]:
    """Partition sorted vecs into contiguous blocks with exact outward-rounded bounding boxes."""
    blocks = []
    n = len(vecs)
    for i in range(0, n, blk_sz):
        sub = vecs[i:i + blk_sz]
        b0 = sub[0][0]
        c1l = sub[0][1]; c1h = sub[0][2]
        s1l = sub[0][3]; s1h = sub[0][4]
        c2l = sub[0][5]; c2h = sub[0][6]
        s2l = sub[0][7]; s2h = sub[0][8]
        for v in sub[1:]:
            if v[0] < b0: b0 = v[0]
            if v[1] < c1l: c1l = v[1]
            if v[2] > c1h: c1h = v[2]
            if v[3] < s1l: s1l = v[3]
            if v[4] > s1h: s1h = v[4]
            if v[5] < c2l: c2l = v[5]
            if v[6] > c2h: c2h = v[6]
            if v[7] < s2l: s2l = v[7]
            if v[8] > s2h: s2h = v[8]
        blocks.append(((b0, c1l, c1h, s1l, s1h, c2l, c2h, s2l, s2h), sub))
    return blocks


def check_sector_pair_lists(U_vecs: list[tuple], L_vecs: list[tuple], T0_hi: int, T1_hi: int, T2_hi: int) -> tuple[bool, int, int]:
    """Exact verification that EVERY (u, l) in U_vecs x L_vecs strictly violates T0, T1, or T2.
    Uses exact block-interval bounding boxes (8x8) to certify 64 pairs in O(1) whenever possible,
    falling back to exact element-wise checks on boundary blocks."""
    if not U_vecs or not L_vecs:
        return (True, 0, 0)
    U_s = sorted(U_vecs, key=lambda v: v[0])
    L_s = sorted(L_vecs, key=lambda v: v[0])
    nU = len(U_s)
    nL = len(L_s)
    if nU <= 8 or nL <= 8:
        min_l0 = L_s[0][0]
        checked = 0
        skipped = 0
        for u0, u1, u2, u3, u4, u5, u6, u7, u8 in U_s:
            if u0 + min_l0 > T0_hi:
                skipped += nL
                continue
            rem0 = T0_hi - u0
            for idx, (w0, w1, w2, w3, w4, w5, w6, w7, w8) in enumerate(L_s):
                if w0 > rem0:
                    skipped += nL - idx
                    break
                checked += 1
                s0 = u0 + w0
                if s0 > T1_hi:
                    continue
                c1l = u1 + w1; c1h = u2 + w2
                n1 = 0 if (c1l <= 0 <= c1h) else (c1l if c1l > 0 else -c1h)
                s1l = u3 + w3; s1h = u4 + w4
                m1 = 0 if (s1l <= 0 <= s1h) else (s1l if s1l > 0 else -s1h)
                d1 = T1_hi - s0
                if d1 * d1 < n1 * n1 + m1 * m1:
                    continue
                if s0 > T2_hi:
                    continue
                c2l = u5 + w5; c2h = u6 + w6
                n2 = 0 if (c2l <= 0 <= c2h) else (c2l if c2l > 0 else -c2h)
                s2l = u7 + w7; s2h = u8 + w8
                m2 = 0 if (s2l <= 0 <= s2h) else (s2l if s2l > 0 else -s2h)
                d2 = T2_hi - s0
                if d2 * d2 < n2 * n2 + m2 * m2:
                    continue
                return (False, checked, skipped)
        return (True, checked, skipped)

    U_blks = _make_blocks(U_s, 8)
    L_blks = _make_blocks(L_s, 8)
    checked = 0
    skipped = 0
    for bu, sub_u in U_blks:
        bu0, bu1, bu2, bu3, bu4, bu5, bu6, bu7, bu8 = bu
        lu = len(sub_u)
        for bl, sub_l in L_blks:
            bl0, bl1, bl2, bl3, bl4, bl5, bl6, bl7, bl8 = bl
            ll = len(sub_l)
            s0b = bu0 + bl0
            if s0b > T0_hi:
                skipped += lu * ll
                continue
            # Try certifying entire 8x8 block in O(1) via j=1 or j=2!
            if s0b > T1_hi:
                skipped += lu * ll
                continue
            c1l = bu1 + bl1; c1h = bu2 + bl2
            n1 = 0 if (c1l <= 0 <= c1h) else (c1l if c1l > 0 else -c1h)
            s1l = bu3 + bl3; s1h = bu4 + bl4
            m1 = 0 if (s1l <= 0 <= s1h) else (s1l if s1l > 0 else -s1h)
            d1 = T1_hi - s0b
            if d1 * d1 < n1 * n1 + m1 * m1:
                checked += 1
                skipped += lu * ll - 1
                continue
            if s0b > T2_hi:
                skipped += lu * ll
                continue
            c2l = bu5 + bl5; c2h = bu6 + bl6
            n2 = 0 if (c2l <= 0 <= c2h) else (c2l if c2l > 0 else -c2h)
            s2l = bu7 + bl7; s2h = bu8 + bl8
            m2 = 0 if (s2l <= 0 <= s2h) else (s2l if s2l > 0 else -s2h)
            d2 = T2_hi - s0b
            if d2 * d2 < n2 * n2 + m2 * m2:
                checked += 1
                skipped += lu * ll - 1
                continue
            # Fallback: exact element-wise verification inside this block pair
            for u0, u1, u2, u3, u4, u5, u6, u7, u8 in sub_u:
                rem0 = T0_hi - u0
                for idx, (w0, w1, w2, w3, w4, w5, w6, w7, w8) in enumerate(sub_l):
                    if w0 > rem0:
                        skipped += ll - idx
                        break
                    checked += 1
                    s0 = u0 + w0
                    if s0 > T1_hi:
                        continue
                    c1l = u1 + w1; c1h = u2 + w2
                    n1 = 0 if (c1l <= 0 <= c1h) else (c1l if c1l > 0 else -c1h)
                    s1l = u3 + w3; s1h = u4 + w4
                    m1 = 0 if (s1l <= 0 <= s1h) else (s1l if s1l > 0 else -s1h)
                    d1 = T1_hi - s0
                    if d1 * d1 < n1 * n1 + m1 * m1:
                        continue
                    if s0 > T2_hi:
                        continue
                    c2l = u5 + w5; c2h = u6 + w6
                    n2 = 0 if (c2l <= 0 <= c2h) else (c2l if c2l > 0 else -c2h)
                    s2l = u7 + w7; s2h = u8 + w8
                    m2 = 0 if (s2l <= 0 <= s2h) else (s2l if s2l > 0 else -s2h)
                    d2 = T2_hi - s0
                    if d2 * d2 < n2 * n2 + m2 * m2:
                        continue
                    return (False, checked, skipped)
    return (True, checked, skipped)


# ---------------------------------------------------------------------------
# Layer 1B + 1C: Full Certificate Verification
# ---------------------------------------------------------------------------
def verify_certificate(cert: dict, tbl: ExactArcTable | None = None) -> dict:
    if cert.get("schema") != "landau_c57b_sector_aligned_v3":
        raise ValueError(f"Unsupported schema: {cert.get('schema')!r}")

    target_L = parse_strict_rat(cert["target_L"])
    R = parse_strict_rat(cert["R"])
    if 2 * target_L != R or R <= 1:
        raise ValueError(f"Inconsistent target_L={target_L} and R={R}")

    r = parse_strict_rat(cert["r"])
    M_K = cert["M_K"]
    K = parse_strict_rat(cert["K"])
    delta0 = parse_strict_rat(cert["delta0"])
    h_top = parse_strict_rat(cert["h_top"])
    b_top = parse_strict_rat(cert["b_top"])
    T0 = parse_strict_rat(cert["T0"])
    T1 = parse_strict_rat(cert["T1"])
    T2 = parse_strict_rat(cert["T2"])

    raw_lspecs = cert["l_specs"]
    if not isinstance(raw_lspecs, list) or len(raw_lspecs) != 3:
        raise ValueError("Invalid l_specs")
    l_specs = [(entry[0], parse_strict_rat(entry[1]), parse_strict_rat(entry[2])) for entry in raw_lspecs]

    # Layer 1A: Verify Lemma 1 from scratch
    l1 = verify_lemma1(r, M_K, K, l_specs, T0, T1, T2)

    # Layer 1B: Verify global domain coverage
    d0_lo_g, d0_hi_g = frac_to_iv_g(delta0)
    if not (0 < d0_lo_g and d0_hi_g < HALF_PI_G[0]):
        raise ValueError("delta0 out of (0, pi/2)")
    htop_lo_g = frac_to_iv_g(h_top)[0]
    if not (2 * htop_lo_g > PI_G[1] - d0_lo_g):
        raise ValueError("h_top <= (pi - delta0)/2: angular cover incomplete")
    btop_lo_s = frac_to_iv_s(b_top)[0]
    if btop_lo_s < bmax_hi_s(R, Fraction(1, 1), delta0):
        raise ValueError("b_top < b_max(R, 1, delta0): modulus cover incomplete")

    h_cuts = [parse_strict_rat(x) for x in cert["h_cuts"]]
    trees = cert["trees"]
    if len(h_cuts) < 2 or h_cuts[0] != 0 or h_cuts[-1] != h_top:
        raise ValueError("h_cuts must span [0, h_top]")
    for i in range(len(h_cuts) - 1):
        if not (h_cuts[i] < h_cuts[i + 1]):
            raise ValueError(f"Non-increasing h_cuts at index {i}")
    if len(trees) != len(h_cuts) - 1:
        raise ValueError("trees count does not match h_cuts")

    tcfg = cert.get("table")
    if not isinstance(tcfg, dict):
        raise ValueError("Missing or malformed table config")
    t_nc = parse_strict_pos_int(tcfg.get("NC"), "table.NC")
    t_nt = parse_strict_pos_int(tcfg.get("NT"), "table.NT")
    t_nt_nz = parse_strict_pos_int(tcfg.get("NT_NZ"), "table.NT_NZ")
    if t_nt_nz > t_nt:
        raise ValueError(f"table.NT_NZ={t_nt_nz} > table.NT={t_nt}")
    t_cmin = parse_strict_rat(tcfg.get("C_MIN"))
    t_dc = parse_strict_rat(tcfg.get("DC"))
    t_qtab = parse_strict_pos_int(tcfg.get("Q_TAB_N", 4096), "table.Q_TAB_N")
    if t_cmin < 1:
        raise ValueError(f"table.C_MIN={t_cmin} < 1")
    if t_dc <= 0:
        raise ValueError(f"table.DC={t_dc} <= 0")
    if (
        tbl is None
        or tbl.r != r
        or tbl.K != K
        or tbl.NC != t_nc
        or tbl.NT != t_nt
        or tbl.NT_NZ != t_nt_nz
        or tbl.C_MIN != t_cmin
        or tbl.DC != t_dc
        or tbl.q_tab_n != t_qtab
    ):
        tbl = ExactArcTable(r, K, t_nc, t_nt, t_nt_nz, t_cmin, t_dc, q_tab_n=t_qtab)

    T0_hi = frac_to_iv_s(T0)[1]
    T1_hi = frac_to_iv_s(T1)[1]
    T2_hi = frac_to_iv_s(T2)[1]

    stats = {
        "nodes": 0, "splits": 0, "leaves": 0, "2pt": 0, "3pt": 0, "4pt": 0,
        "prune": 0, "pairs_checked": 0, "pairs_skipped_fast": 0,
    }

    def check_node(nd: dict, h0: Fraction, h1: Fraction, a0: Fraction, a1: Fraction, b0: Fraction, b1: Fraction):
        stats["nodes"] += 1
        if not (h0 < h1 and a0 < a1):
            raise ValueError("Degenerate box in tree")
        bm = parse_strict_rat(nd["bm"])
        bm_lo_s = frac_to_iv_s(bm)[0]
        if bm_lo_s < bmax_hi_s(R, a0, delta0):
            raise ValueError(f"Unsound bm={bm} < b_max(R, a0={a0}, delta0)")
        b0_eff = a0 if b0 < a0 else b0
        b1_eff = bm if b1 > bm else b1

        t = nd["t"]
        if t == "prune":
            if b0_eff < b1_eff:
                raise ValueError(f"Unsound prune on non-empty box b=[{b0_eff}, {b1_eff}]")
            stats["prune"] += 1
            return

        if b0_eff >= b1_eff:
            # Empty box may still carry a split/leaf, or be pruned; if non-prune, still valid if subtree checked,
            # but reject malformed split midpoints below.
            pass

        if t == "split":
            ax = nd["ax"]
            mid = parse_strict_rat(nd["m"])
            stats["splits"] += 1
            if ax == "h":
                if not (h0 < mid < h1):
                    raise ValueError(f"Split midpoint {mid} outside h=[{h0}, {h1}]")
                check_node(nd["L"], h0, mid, a0, a1, b0_eff, b1_eff)
                check_node(nd["R"], mid, h1, a0, a1, b0_eff, b1_eff)
                return
            if ax == "a":
                if not (a0 < mid < a1):
                    raise ValueError(f"Split midpoint {mid} outside a=[{a0}, {a1}]")
                check_node(nd["L"], h0, h1, a0, mid, b0_eff, b1_eff)
                check_node(nd["R"], h0, h1, mid, a1, b0_eff, b1_eff)
                return
            if ax == "b":
                if not (b0_eff < mid < b1_eff):
                    raise ValueError(f"Split midpoint {mid} outside b=[{b0_eff}, {b1_eff}]")
                check_node(nd["L"], h0, h1, a0, a1, b0_eff, mid)
                check_node(nd["R"], h0, h1, a0, a1, mid, b1_eff)
                return
            raise ValueError(f"Unknown split axis: {ax!r}")

        if t == "leaf":
            U_tr = nd["U"]
            L_tr = nd["L"]
            U_lazy = eval_sector_lazy_s(tbl, 1, R, h0, h1, a0, a1, b0_eff, b1_eff, delta0, U_tr)
            L_lazy = eval_sector_lazy_s(tbl, -1, R, h0, h1, a0, a1, b0_eff, b1_eff, delta0, L_tr)
            ok, c_cnt, sk_cnt = check_sector_pair_lazy(tbl, U_lazy, L_lazy, T0_hi, T1_hi, T2_hi)
            if not ok:
                raise ValueError(f"Leaf FAILED on h=[{h0},{h1}] a=[{a0},{a1}] b=[{b0_eff},{b1_eff}]")
            stats["leaves"] += 1
            stats["pairs_checked"] += c_cnt
            stats["pairs_skipped_fast"] += sk_cnt
            if U_tr["t"] == "L" and L_tr["t"] == "L":
                stats["2pt"] += 1
            elif U_tr["t"] == "L" or L_tr["t"] == "L":
                stats["3pt"] += 1
            else:
                stats["4pt"] += 1
            return

        raise ValueError(f"Unknown node type: {t!r}")

    for i, root in enumerate(trees):
        check_node(root, h_cuts[i], h_cuts[i + 1], Fraction(1, 1), R, Fraction(1, 1), b_top)

    stats["unique_ic_rows"] = len(tbl.rows)
    stats["lemma1"] = l1
    return stats


# ---------------------------------------------------------------------------
# Layer 2: Independent Positive Controls & Soundness Cross-Checks
# ---------------------------------------------------------------------------
def run_layer2_positive_controls(tbl: ExactArcTable, r: Fraction, K: Fraction,
                                 T0: Fraction, T1: Fraction, T2: Fraction) -> dict:
    # P1: Elementary trig (both guard G and fast Taylor LUT S) & log identities
    for k in range(-12, 13):
        x_g = (k * PI_G[0]) // 7
        sl, sh, cl, ch = iv_sin_cos_g(x_g, x_g)
        s2_lo = min(sl * sl, sh * sh) if (sl > 0 or sh < 0) else 0
        s2_hi = max(sl * sl, sh * sh)
        c2_lo = min(cl * cl, ch * ch) if (cl > 0 or ch < 0) else 0
        c2_hi = max(cl * cl, ch * ch)
        if not (s2_lo + c2_lo <= G * G <= s2_hi + c2_hi):
            raise RuntimeError("P1 failed: guard sin^2 + cos^2 does not bracket 1")
        x_s = (k * PI_S[0]) // 7
        sl_s, sh_s, cl_s, ch_s = fast_sin_cos_pt_s(x_s)
        s2_lo_s = min(sl_s * sl_s, sh_s * sh_s) if (sl_s > 0 or sh_s < 0) else 0
        s2_hi_s = max(sl_s * sl_s, sh_s * sh_s)
        c2_lo_s = min(cl_s * cl_s, ch_s * ch_s) if (cl_s > 0 or ch_s < 0) else 0
        c2_hi_s = max(cl_s * cl_s, ch_s * ch_s)
        if not (s2_lo_s + c2_lo_s <= S * S <= s2_hi_s + c2_hi_s):
            raise RuntimeError("P1 failed: fast LUT sin^2 + cos^2 does not bracket 1")
    la = iv_log_ratio_g(7, 13)
    lb = iv_log_ratio_g(19, 11)
    lab = iv_log_ratio_g(133, 143)
    if not (la[0] + lb[0] <= lab[1] and lab[0] <= la[1] + lb[1]):
        raise RuntimeError("P1 failed: log(a*b) != log(a)+log(b)")

    # P2: Disk B(0, 2) -> exact integral 2*pi*B < T0
    U = Fraction(1, 1) - r * r * Fraction(1, 4)
    lU_lo, _ = iv_log_ratio_g(U.numerator, U.denominator)
    invU2 = Fraction(U.denominator * U.denominator, U.numerator * U.numerator)
    pen = K * (invU2 - Fraction(1))
    B_hi = -lU_lo - (pen.numerator * G) // pen.denominator
    T0_lo_g = frac_to_iv_g(T0)[0]
    if not (2 * PI_G[1] * B_hi < T0_lo_g * G):
        raise RuntimeError("P2 failed: Disk B(0,2) integral >= T0")

    # P3: Vertical strip |Re w| < pi/2 (rho(w) = sec(Re w), inradius pi/2 > R)
    # Rigorous 1024-subinterval enclosure over [0, 2*pi] (NOT midpoint sampling!)
    M_strip = 1024
    r_g = frac_to_iv_g(r)
    I0_strip_hi = 0
    I2_strip_hi = 0
    dt_g_hi = ceil_div(TWO_PI_G[1], M_strip)
    for m in range(M_strip):
        u_lo = (2 * m * PI_G[0]) // M_strip
        u_hi = ceil_div((2 * m + 2) * PI_G[1], M_strip)
        _, _, cu_lo, cu_hi = iv_sin_cos_g(u_lo, u_hi)
        rc_lo = min(r_g[0] * cu_lo, r_g[0] * cu_hi, r_g[1] * cu_lo, r_g[1] * cu_hi) // G
        rc_hi = ceil_div(max(r_g[0] * cu_lo, r_g[0] * cu_hi, r_g[1] * cu_lo, r_g[1] * cu_hi), G)
        _, _, c_rc_lo, c_rc_hi = iv_sin_cos_g(rc_lo, rc_hi)
        sec_hi = ceil_div(G * G, c_rc_lo)
        sec_lo = (G * G) // c_rc_hi
        lsec_hi = iv_log_ratio_g(sec_hi, G)[1]
        sec2_lo = (sec_lo * sec_lo) // G
        pen_lo = (K.numerator * (sec2_lo - G)) // K.denominator
        val_hi = lsec_hi - pen_lo
        I0_strip_hi += ceil_div(val_hi * dt_g_hi, G)
        _, _, c2u_lo, c2u_hi = iv_sin_cos_g(u_lo << 1, u_hi << 1)
        w2_hi = G + c2u_hi
        I2_strip_hi += ceil_div(ceil_div(val_hi * w2_hi, G) * dt_g_hi, G)
    if not (I0_strip_hi < frac_to_iv_g(T0)[0] and I2_strip_hi < frac_to_iv_g(T2)[0]):
        raise RuntimeError("P3 failed: strip |Re w| < pi/2 must satisfy I0 < T0 and I2 < T2")

    # P4: Rademacher extremal 3-gon at |p_k| = 108652/100000 cannot be falsely refuted
    rad_c_hi = frac_to_iv_s(Fraction(108652, 100000))[1]
    ic_rad = tbl.grid_index(rad_c_hi)
    A0_rad, _, m_rad = tbl.get_a0(ic_rad)
    rad_full_s0 = 3 * (2 * A0_rad[m_rad])
    if not (rad_full_s0 < frac_to_iv_s(T0)[0]):
        raise RuntimeError("P4 failed: Rademacher 3-gon lower bound exceeded T0")

    # P5: Table monotonicity in m and c + q_tab monotonicity
    for j in range(tbl.q_tab_n):
        if tbl.q_tab[j] < tbl.q_tab[j + 1]:
            raise RuntimeError(f"P5 failed: q_tab non-monotone at j={j}")
    for ic_chk in (0, 20, 60, 120, 240, 480):
        if ic_chk >= tbl.NC:
            continue
        A0, _, m_stop = tbl.get_a0(ic_chk)
        for m in range(m_stop):
            if A0[m + 1] < A0[m]:
                raise RuntimeError(f"P5 failed: A0 non-monotone at ic={ic_chk}, m={m}")
        if ic_chk > 0:
            A0_prev, _, m_prev = tbl.get_a0(ic_chk - 1)
            if A0[m_stop] > A0_prev[m_prev]:
                raise RuntimeError("P5 failed: A0 not decreasing in c")

    return {"P1_identities": True, "P2_disk": True, "P3_strip": True, "P4_rademacher": True, "P5_table_monotone": True}


# ---------------------------------------------------------------------------
# Layer 3: 13 Surgical Hostile Mutations & Negative Controls
# ---------------------------------------------------------------------------
def run_layer3_negative_controls(cert: dict, tbl: ExactArcTable) -> dict:
    def deep_copy(obj):
        return json.loads(json.dumps(obj))

    def must_reject(name: str, fn):
        try:
            fn()
        except ValueError as exc:
            return f"REJECTED(ValueError: {str(exc)[:64]})"
        raise RuntimeError(f"HOSTILE MUTATION {name} WAS NOT REJECTED!")

    results = {}

    # N1: Replace first certified leaf with bogus prune
    c1 = deep_copy(cert)
    nd = c1["trees"][0]
    while nd["t"] == "split":
        nd = nd["L"]
    nd["t"] = "prune"
    results["N1_bogus_prune"] = must_reject("N1", lambda: verify_certificate(c1, tbl))

    # N2: Shrink h_top below (pi - delta0)/2
    c2 = deep_copy(cert)
    c2["h_top"] = "139/100"
    c2["h_cuts"][-1] = "139/100"
    results["N2_short_htop"] = must_reject("N2", lambda: verify_certificate(c2, tbl))

    # N3: Shrink b_top below b_max(R, 1, delta0)
    c3 = deep_copy(cert)
    c3["b_top"] = "108/100"
    results["N3_short_btop"] = must_reject("N3", lambda: verify_certificate(c3, tbl))

    # N4: Tamper bm clamp below b_max(R, a0, delta0)
    c4 = deep_copy(cert)
    c4["trees"][0]["bm"] = "105/100"
    results["N4_bad_bm_clamp"] = must_reject("N4", lambda: verify_certificate(c4, tbl))

    # N5: Claim R above Rademacher (5433/5000 = 1.0866)
    c5 = deep_copy(cert)
    c5["R"] = "5433/5000"
    c5["target_L"] = "5433/10000"
    results["N5_above_rademacher"] = must_reject("N5", lambda: verify_certificate(c5, tbl))

    # N6: Move a leaf test center outside |y| < R
    c6 = deep_copy(cert)
    def find_disk_leaf(node):
        if node["t"] == "leaf" and (node["U"]["t"] == "B" or node["L"]["t"] == "B"):
            return node
        if node["t"] == "split":
            return find_disk_leaf(node["L"]) or find_disk_leaf(node["R"])
        return None
    dl = None
    for tr in c6["trees"]:
        dl = find_disk_leaf(tr)
        if dl is not None:
            break
    if dl is None:
        raise RuntimeError("N6 setup failed: no disk leaf found")
    if dl["U"]["t"] == "B":
        dl["U"]["y"] = ["11/10", "0"]
    else:
        dl["L"]["y"] = ["11/10", "0"]
    results["N6_center_outside_R"] = must_reject("N6", lambda: verify_certificate(c6, tbl))

    # N7: Tamper M_K to 36 (breaks n >= 7 tail cancellation 7*5 = 35 < 36)
    c7 = deep_copy(cert)
    c7["M_K"] = 36
    c7["K"] = "8649/1440000"
    results["N7_MK_36_tail_break"] = must_reject("N7", lambda: verify_certificate(c7, tbl))

    # N8: Tamper M_K to 18 (breaks Condition 2: F(2/(1-r^2)) > Q(1-r))
    c8 = deep_copy(cert)
    c8["M_K"] = 18
    c8["K"] = "8649/720000"
    results["N8_MK_18_cond2_break"] = must_reject("N8", lambda: verify_certificate(c8, tbl))

    # N9: Inject decimal float string into rational field
    c9 = deep_copy(cert)
    c9["R"] = "1.048"
    results["N9_decimal_float_str"] = must_reject("N9", lambda: verify_certificate(c9, tbl))

    # N10: Tamper split midpoint outside interval
    c10 = deep_copy(cert)
    if c10["trees"][0]["t"] == "split":
        c10["trees"][0]["m"] = "99/100"
    else:
        raise RuntimeError("N10 setup failed: trees[0] is not a split")
    results["N10_bad_split_mid"] = must_reject("N10", lambda: verify_certificate(c10, tbl))

    # N11: Tamper T0 below 2*pi*(B + E0)
    c11 = deep_copy(cert)
    c11["T0"] = "1500/1000"
    results["N11_unsound_T0"] = must_reject("N11", lambda: verify_certificate(c11, tbl))

    # N12: Tamper target_L inconsistent with R/2
    c12 = deep_copy(cert)
    c12["target_L"] = "525/1000"
    results["N12_bad_target_L"] = must_reject("N12", lambda: verify_certificate(c12, tbl))

    # N13: Adversarial negative table DC (would cause negative-index wraparound if unvalidated)
    c13 = deep_copy(cert)
    c13["table"]["DC"] = "-1/8"
    results["N13_bad_table_DC"] = must_reject("N13", lambda: verify_certificate(c13, tbl))

    return results


# ---------------------------------------------------------------------------
# Built-In AST Self-Audit (Zero Floats, Zero Asserts, Zero '/', Zero Banned)
# ---------------------------------------------------------------------------
def run_ast_self_audit(script_path: str) -> dict:
    with open(script_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    float_lits = 0
    div_ops = 0
    assert_stmts = 0
    banned_names = 0
    banned = {"float", "complex", "round", "math", "cmath", "numpy", "scipy", "flint", "mpmath", "arb", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            float_lits += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            div_ops += 1
        elif isinstance(node, ast.Assert):
            assert_stmts += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    banned_names += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                banned_names += 1
        elif isinstance(node, ast.Name) and node.id in banned:
            banned_names += 1
    if float_lits != 0 or div_ops != 0 or assert_stmts != 0 or banned_names != 0:
        raise RuntimeError(
            f"AST audit FAILED: float_lits={float_lits}, div_ops={div_ops}, "
            f"assert_stmts={assert_stmts}, banned_names={banned_names}"
        )
    return {"float_literals": 0, "div_ops": 0, "assert_stmts": 0, "banned_names": 0}


def main() -> int:
    t_start_ns = time.perf_counter_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "cert_c57b_v2.json")

    ast_res = run_ast_self_audit(__file__)
    with open(cert_path, "rb") as fh:
        raw_bytes = fh.read()
    cert_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))

    r = parse_strict_rat(cert["r"])
    K = parse_strict_rat(cert["K"])
    tcfg = cert.get("table")
    if not isinstance(tcfg, dict):
        raise ValueError("Missing or malformed table config")
    tbl = ExactArcTable(
        r, K,
        parse_strict_pos_int(tcfg.get("NC"), "table.NC"),
        parse_strict_pos_int(tcfg.get("NT"), "table.NT"),
        parse_strict_pos_int(tcfg.get("NT_NZ"), "table.NT_NZ"),
        parse_strict_rat(tcfg.get("C_MIN")), parse_strict_rat(tcfg.get("DC")),
        q_tab_n=parse_strict_pos_int(tcfg.get("Q_TAB_N", 4096), "table.Q_TAB_N"),
    )

    l1_stats = verify_certificate(cert, tbl)
    l2_res = run_layer2_positive_controls(
        tbl, r, K,
        parse_strict_rat(cert["T0"]), parse_strict_rat(cert["T1"]), parse_strict_rat(cert["T2"]),
    )
    l3_res = run_layer3_negative_controls(cert, tbl)

    canonical_payload = {
        "schema": cert["schema"],
        "target_L": cert["target_L"],
        "R": cert["R"],
        "r": cert["r"],
        "M_K": cert["M_K"],
        "K": cert["K"],
        "delta0": cert["delta0"],
        "T0": cert["T0"],
        "T1": cert["T1"],
        "T2": cert["T2"],
        "cert_sha256": cert_sha256,
        "ast_audit": ast_res,
        "layer1_stats": l1_stats,
        "layer2_positive": l2_res,
        "layer3_negative_count": len(l3_res),
        "layer3_all_rejected": True,
    }
    canon_str = json.dumps(canonical_payload, sort_keys=True, separators=(",", ":"))
    canon_sha256 = hashlib.sha256(canon_str.encode("utf-8")).hexdigest()
    elapsed_ms = (time.perf_counter_ns() - t_start_ns) // 1000000

    print("================================================================")
    print("  LANDAU CONSTANT (C_57b v2) ZERO-FLOAT EXACT VERIFICATION: PASS")
    print("================================================================")
    print(f"Target Bound      : L >= {cert['target_L']} (R >= {cert['R']})")
    print(f"Parameters        : r={cert['r']}, M_K={cert['M_K']}, K={cert['K']}, delta0={cert['delta0']}")
    print(f"Lemma 1 Bounds    : T0={cert['T0']}, T1={cert['T1']}, T2={cert['T2']}")
    print(f"AST Self-Audit    : {ast_res}")
    print(f"Layer 1 Tree      : nodes={l1_stats['nodes']} (2pt={l1_stats['2pt']}, 3pt={l1_stats['3pt']}, 4pt={l1_stats['4pt']}, prune={l1_stats['prune']})")
    print(f"Layer 1 Work      : pairs_checked={l1_stats['pairs_checked']}, pairs_skipped_fast={l1_stats['pairs_skipped_fast']}, unique_ic_rows={l1_stats['unique_ic_rows']}")
    print(f"Layer 2 Positive  : {l2_res}")
    print(f"Layer 3 Negative  : {len(l3_res)}/13 hostile mutations cleanly rejected")
    print(f"CERT_SHA256       : {cert_sha256}")
    print(f"CANONICAL_SHA256  : {canon_sha256}")
    print(f"Elapsed (ms)      : {elapsed_ms}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
