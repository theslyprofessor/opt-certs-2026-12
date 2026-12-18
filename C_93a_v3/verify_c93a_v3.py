#!/usr/bin/env python3
"""
Unconditional AST-zero-float pure-Python stdlib verifier for Tao Row 93a:
  C_93a = A_+(1)^2 <= r^2 = 485276841 / 1600000000 = 0.303298025625
  (r = 22029 / 40000 = 0.550725).

Certifies a self-Fourier multi-scale Gaussian-pair witness g(x) = F(g)(x):
  g(x) = sum_j c_j [ exp(-pi a_j (x - s_j)^2)
                   + exp(-pi a_j (x + s_j)^2)
                   + (2 / sqrt(a_j)) exp(-pi x^2 / a_j) cos(2 pi s_j x) ]

Unconditional verification across ALL of [0, inf):
  1. Strict schema, exact rational parameters, and AST zero-float / zero-assert audit.
  2. Exact dyadic-2^80 origin certification: g(0) < 0.
  3. Analytic dominant-tail proof on [Y, inf) (Y = 235): M_tail > 0.
  4. Order-K Taylor-jet + exact Clenshaw recurrence + Cauchy integral remainder
     proof across all of [r, Y] with adaptive Mean-Value-Form bisection.
  5. >= 6/6 planted-error negative controls that MUST be rejected.

Pure Python 3 stdlib (int + Fraction only). Zero float literals, zero float()
calls, zero math/decimal imports, zero assert statements.
"""

import ast
import copy
import hashlib
import json
import os
import sys
import time
from fractions import Fraction

BITS = 80
SCALE = 1 << BITS
HALF_SCALE = 1 << (BITS - 1)


# ---------------------------------------------------------------------------
# Exact integer / dyadic ball arithmetic: ball = (mid, rad) with rad >= 0
# represents [(mid - rad) / 2^BITS, (mid + rad) / 2^BITS].
# ---------------------------------------------------------------------------

def fdiv(num, den):
    return num // den


def cdiv(num, den):
    return -((-num) // den)


def b_of_rat(q):
    num = q.numerator << BITS
    den = q.denominator
    lo = fdiv(num, den)
    hi = cdiv(num, den)
    if lo == hi:
        return (lo, 0)
    return (lo, 1)  # lo + 1 == hi, so [lo, lo+1] subset of [lo-1, lo+1]


def b_of_int(n):
    return (n << BITS, 0)


def b_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def b_sub(a, b):
    return (a[0] - b[0], a[1] + b[1])


def b_neg(a):
    return (-a[0], a[1])


def b_mul(a, b):
    am, ar = a
    bm, br = b
    prod = am * bm
    m = prod >> BITS
    # |prod / 2^BITS - m| <= 1, plus error terms:
    # (|am|*br + |bm|*ar + ar*br) / 2^BITS
    aam = -am if am < 0 else am
    abm = -bm if bm < 0 else bm
    err_num = aam * br + abm * ar + ar * br
    r = ((err_num + SCALE - 1) >> BITS) + 1
    return (m, r)


def b_sqr(a):
    am, ar = a
    aam = -am if am < 0 else am
    prod = am * am
    m = prod >> BITS
    err_num = 2 * aam * ar + ar * ar
    r = ((err_num + SCALE - 1) >> BITS) + 1
    return (m, r)


def b_scale_rat(a, q):
    n = q.numerator
    d = q.denominator
    am, ar = a
    an = -n if n < 0 else n
    # exact interval [ (am - ar)*n/d, (am + ar)*n/d ]
    lo = fdiv((am - ar) * n, d) if n >= 0 else fdiv((am + ar) * n, d)
    hi = cdiv((am + ar) * n, d) if n >= 0 else cdiv((am - ar) * n, d)
    mid = (lo + hi) >> 1
    rad = hi - mid
    return (mid, rad)


def b_scale_int_div(a, mul_int, div_int):
    am, ar = a
    if mul_int >= 0:
        lo = fdiv((am - ar) * mul_int, div_int)
        hi = cdiv((am + ar) * mul_int, div_int)
    else:
        lo = fdiv((am + ar) * mul_int, div_int)
        hi = cdiv((am - ar) * mul_int, div_int)
    mid = (lo + hi) >> 1
    return (mid, hi - mid)


def b_abs_hi(a):
    am, ar = a
    return (am if am >= 0 else -am) + ar


def b_inv_sqrt_rat(q):
    """Exact ball enclosure of 1 / sqrt(q) for positive Fraction q."""
    rhs = (SCALE * SCALE) * q.denominator
    n = q.numerator
    target = rhs // n
    if target == 0:
        return (0, 1)
    x = 1 << ((target.bit_length() + 1) >> 1)
    while True:
        nx = (x + target // x) >> 1
        if nx >= x:
            break
        x = nx
    while (x + 1) * (x + 1) * n <= rhs:
        x += 1
    while x * x * n > rhs:
        x -= 1
    if x * x * n == rhs:
        return (x, 0)
    return (x, 1)


def compute_constants():
    """Certify pi and ln(2) in exact dyadic 2^BITS ball arithmetic."""
    def atan_b(inv_x, pairs):
        s = Fraction(0)
        p = inv_x
        inv_x2 = inv_x * inv_x
        for k in range(2 * pairs):
            t = Fraction(1, (2 * k + 1) * p)
            s = s + t if (k % 2 == 0) else s - t
            p *= inv_x2
        return s, s + Fraction(1, (4 * pairs + 1) * p)

    a5_lo, a5_hi = atan_b(5, 24)
    a239_lo, a239_hi = atan_b(239, 9)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    lo_i = fdiv(pi_lo.numerator << BITS, pi_lo.denominator)
    hi_i = cdiv(pi_hi.numerator << BITS, pi_hi.denominator)
    pi_mid = (lo_i + hi_i) >> 1
    pi_b = (pi_mid, hi_i - pi_mid)

    s_ln = Fraction(0)
    p3 = 3
    K_ln = 36
    for k in range(K_ln):
        s_ln += Fraction(2, (2 * k + 1) * p3)
        p3 *= 9
    rem_ln = Fraction(2, (2 * K_ln + 1) * p3) * Fraction(9, 8)
    ln_lo = fdiv(s_ln.numerator << BITS, s_ln.denominator)
    ln_hi = cdiv((s_ln + rem_ln).numerator << BITS, (s_ln + rem_ln).denominator)
    ln_mid = (ln_lo + ln_hi) >> 1
    ln2_b = (ln_mid, ln_hi - ln_mid)
    return pi_b, ln2_b


INV_FACT_N = 16
INV_FACT = [0] * INV_FACT_N
_f = 1
for _j in range(INV_FACT_N):
    if _j > 0:
        _f *= _j
    INV_FACT[_j] = (SCALE + (_f >> 1)) // _f


def b_exp_neg(u_b, ln2_b):
    """Exact ball enclosure of exp(-u) for u in u_b."""
    um, ur = u_b
    if um - ur >= 60 * SCALE:
        return (0, 1)
    ln2_m, ln2_r = ln2_b
    m = (um + (ln2_m >> 1)) // ln2_m
    r_m = um - m * ln2_m
    am = -m if m < 0 else m
    r_r = ur + am * ln2_r
    nr_m = -r_m
    # Fast single-int Taylor sum for exp(-r), |r| <= ln2/2 + r_r, with rigorous error bound:
    # Since |nr_m| <= 0.35 * SCALE (typically), N = 14 gives |r|^14/14! < 4e-18.
    N = 14
    r_abs = (-r_m if r_m < 0 else r_m) + r_r
    if r_abs > SCALE:
        # Rare large-radius fallback: still sound via higher N or simple shift
        N = 15
    acc = SCALE
    pw = SCALE
    for j in range(1, N):
        pw = (pw * nr_m) >> BITS
        acc += (pw * INV_FACT[j]) >> BITS
    # Error from: (1) truncation <= exp(r_abs) * r_abs^N / N!
    #             (2) perturbation |exp(-r) - exp(-r_m)| <= exp(r_abs) * r_r
    #             (3) rounding in N-1 steps <= 4 * N (scaled by 1 ULP)
    pw_abs = SCALE
    for _ in range(N):
        pw_abs = ((pw_abs * r_abs) >> BITS) + 1
    sh_up = cdiv(r_abs, ln2_m - ln2_r) + 1
    # N! for N=14 is 87178291200, for N=15 is 1307674368000
    n_fact = 87178291200 if N == 14 else 1307674368000
    rem = cdiv(pw_abs << sh_up, n_fact) + (r_r << sh_up) + 8 * N

    e_lo = acc - rem
    e_hi = acc + rem
    if e_lo < 0:
        e_lo = 0
    if m > 0:
        e_lo = e_lo >> m
        e_hi = -((-e_hi) >> m)
    elif m < 0:
        e_lo = e_lo << (-m)
        e_hi = e_hi << (-m)
    mid = (e_lo + e_hi) >> 1
    return (mid, e_hi - mid)


def b_exp_pos_upper(u_hi_int, ln2_b):
    """Exact integer upper bound (scaled by SCALE) on exp(u) for u <= u_hi_int / SCALE."""
    if u_hi_int <= 0:
        return SCALE
    res = b_exp_neg((-u_hi_int, 0), ln2_b)
    return res[0] + res[1]


def b_trig(x_b, two_pi_b):
    """Exact ball enclosures (cos_b, sin_b) for x in x_b."""
    tp_m, tp_r = two_pi_b
    xm, xr = x_b
    k = (xm + (tp_m >> 1)) // tp_m
    ak = -k if k < 0 else k
    r_m = xm - k * tp_m
    r_r = xr + ak * tp_r
    r_b = (r_m, r_r)
    r_abs = (-r_m if r_m < 0 else r_m) + r_r
    r2 = b_sqr(r_b)

    cos_acc = (SCALE, 0)
    sin_acc = r_b
    pow_even = (SCALE, 0)
    pow_odd = r_b
    fact_even = 1
    fact_odd = 1
    N = 14
    for j in range(1, N):
        pow_even = b_mul(pow_even, r2)
        pow_odd = b_mul(pow_odd, r2)
        fact_even *= (2 * j - 1) * (2 * j)
        fact_odd *= (2 * j) * (2 * j + 1)
        sgn = 1 if (j % 2 == 0) else -1
        cos_acc = b_add(cos_acc, b_scale_int_div(pow_even, sgn, fact_even))
        sin_acc = b_add(sin_acc, b_scale_int_div(pow_odd, sgn, fact_odd))

    fact_rem_c = fact_even * (2 * N - 1) * (2 * N)
    fact_rem_s = fact_rem_c * (2 * N + 1)
    ra2 = ((r_abs * r_abs) >> BITS) + 1
    p_abs = SCALE
    for _ in range(N):
        p_abs = ((p_abs * ra2) >> BITS) + 1
    rem_c = cdiv(p_abs, fact_rem_c) + 1
    rem_s = cdiv(((p_abs * r_abs) >> BITS) + 1, fact_rem_s) + 1

    c_lo = max(-SCALE, cos_acc[0] - cos_acc[1] - rem_c)
    c_hi = min(SCALE, cos_acc[0] + cos_acc[1] + rem_c)
    s_lo = max(-SCALE, sin_acc[0] - sin_acc[1] - rem_s)
    s_hi = min(SCALE, sin_acc[0] + sin_acc[1] + rem_s)
    cm = (c_lo + c_hi) >> 1
    sm = (s_lo + s_hi) >> 1
    return (cm, c_hi - cm), (sm, s_hi - sm)


# ---------------------------------------------------------------------------
# Fast Clenshaw recurrence with exact Chebyshev impulse-response error bound
# ---------------------------------------------------------------------------

def clenshaw_cos_sin(d_rev, d_rad_sum, cos_t, sin_t):
    """
    Evaluate sum_{k=0}^{N-1} d_k cos(k theta) and sum_{k=0}^{N-1} d_k sin(k theta)
    where d_rev = [d_{N-1}, d_{N-2}, ..., d_0] (integers scaled by SCALE) and
    cos_t = (cm, cr), sin_t = (sm, sr).
    Returns exact balls (C_ball, S_ball).
    """
    n = len(d_rev)
    cm, cr = cos_t
    sm, sr = sin_t
    c2m = cm << 1
    c2r = cr << 1

    b1 = 0
    b2 = 0
    bmax = 0
    for d in d_rev:
        b0 = d + ((c2m * b1) >> BITS) - b2
        ab = -b0 if b0 < 0 else b0
        if ab > bmax:
            bmax = ab
        b2 = b1
        b1 = b0
    # After loop: b1 = b_0, b2 = b_1
    # Local step error delta_k <= 1 + ceil(c2r * bmax / SCALE)
    # Impulse response |U_j(cos t)| <= j + 1, sum_{j=0}^{n-1} (j+1) = n*(n+1)//2
    delta = 1 + ((c2r * bmax + SCALE - 1) >> BITS)
    err_b0 = (n * (n + 1) >> 1) * delta
    err_b1 = (n * (n - 1) >> 1) * delta

    # C = b0 - cos(t) * b1
    b0_ball = (b1, err_b0)
    b1_ball = (b2, err_b1)
    cb = b_sub(b0_ball, b_mul(cos_t, b1_ball))
    sb = b_mul(sin_t, b1_ball)
    return (cb[0], cb[1] + d_rad_sum), (sb[0], sb[1] + d_rad_sum)


# ---------------------------------------------------------------------------
# Parse & validate certificate
# ---------------------------------------------------------------------------

def rat(pair):
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError(f"Expected [num, den] rational pair, got {pair}")
    n, d = pair
    if isinstance(n, bool) or isinstance(d, bool) or not isinstance(n, int) or not isinstance(d, int) or d <= 0:
        raise ValueError(f"Invalid rational pair: {pair}")
    return Fraction(n, d)


def parse_cert(cert):
    if cert.get("schema") != "c93a-self-fourier-gaussian-v3-grouped":
        raise ValueError(f"Unexpected schema: {cert.get('schema')}")
    r = rat(cert["radius_r"])
    ub = rat(cert["claimed_ub_r2"])
    Y = rat(cert["tail_threshold_Y"])
    shift = cert["coeff_shift"]
    if isinstance(shift, bool) or not isinstance(shift, int) or shift <= 0 or shift > BITS:
        raise ValueError(f"Invalid coeff_shift: {shift}")
    if r <= 0 or Y <= r or r * r > ub:
        raise ValueError("Invalid radius / bound / tail threshold")

    groups = []
    total_pairs = 0
    for g in cert["groups"]:
        a = rat(g["a"])
        s0 = rat(g["s0"])
        ds = rat(g["ds"])
        c_num = g["c_num"]
        if a <= 0 or s0 < 0 or ds <= 0 or not isinstance(c_num, list) or len(c_num) == 0:
            raise ValueError("Invalid group parameters")
        for v in c_num:
            if isinstance(v, bool) or not isinstance(v, int):
                raise ValueError("Non-integer coefficient in c_num")
        groups.append((a, s0, ds, c_num))
        total_pairs += len(c_num)

    tp = cert["tail_pair"]
    aT = rat(tp["a"])
    sT = rat(tp["s"])
    cT_num = tp["c_num"]
    if aT <= 0 or sT < 0 or isinstance(cT_num, bool) or not isinstance(cT_num, int) or cT_num <= 0:
        raise ValueError("Invalid tail_pair")
    total_pairs += 1
    if total_pairs != cert.get("num_pairs"):
        raise ValueError(f"Pair count mismatch: {total_pairs} vs {cert.get('num_pairs')}")

    return r, ub, Y, shift, groups, (aT, sT, cT_num)


# ---------------------------------------------------------------------------
# Stage 1: Exact origin check g(0) < 0
# ---------------------------------------------------------------------------

def check_origin(groups, tail_pair, shift, pi_b, ln2_b):
    acc_m = 0
    acc_r = 0
    lshift = BITS - shift
    for a, s0, ds, c_num in groups:
        pi_a = b_scale_rat(pi_b, a)
        two_inv_sqa = b_scale_int_div(b_inv_sqrt_rat(a), 2, 1)
        for k, ci in enumerate(c_num):
            s = s0 + k * ds
            u = b_scale_rat(pi_a, s * s)
            e = b_exp_neg(u, ln2_b)
            # 2*exp(-pi a s^2) + 2/sqrt(a)
            val = b_add((e[0] << 1, e[1] << 1), two_inv_sqa)
            c_b = (ci << lshift, 0)
            term = b_mul(c_b, val)
            acc_m += term[0]
            acc_r += term[1]
    aT, sT, cT_num = tail_pair
    pi_aT = b_scale_rat(pi_b, aT)
    two_inv_sqaT = b_scale_int_div(b_inv_sqrt_rat(aT), 2, 1)
    eT = b_exp_neg(b_scale_rat(pi_aT, sT * sT), ln2_b)
    valT = b_add((eT[0] << 1, eT[1] << 1), two_inv_sqaT)
    termT = b_mul((cT_num << lshift, 0), valT)
    acc_m += termT[0]
    acc_r += termT[1]
    g0_hi = acc_m + acc_r
    if g0_hi >= 0:
        raise ValueError(f"Origin check FAILED: g(0)_hi = {g0_hi} >= 0")
    return (acc_m, acc_r)


# ---------------------------------------------------------------------------
# Stage 2: Exact analytic dominant-tail check on [Y, inf)
# ---------------------------------------------------------------------------

def check_tail(Y, groups, tail_pair, shift, pi_b, ln2_b):
    aT, sT, cT_num = tail_pair
    if not (sT < Y):
        raise ValueError("Require sT < Y for analytic tail")
    lshift = BITS - shift
    e_dom = b_scale_rat(pi_b, aT * (Y - sT) * (Y - sT))
    dom_hi = e_dom[0] + e_dom[1]

    # Sum upper bounds of |c_j| * ratio_j(Y)
    bad_hi = 0
    for a, s0, ds, c_num in groups:
        if not (a > aT):
            raise ValueError(f"Tail monotonicity requires a > aT: {a} <= {aT}")
        if not (a * aT < 1):
            raise ValueError(f"Fourier tail monotonicity requires 1/a > aT: {a} * {aT} >= 1")
        s_last = s0 + (len(c_num) - 1) * ds
        if not (s_last <= sT):
            raise ValueError(f"Tail monotonicity requires s_j <= sT: {s_last} > {sT}")

        inv_a = Fraction(1, 1) / a
        two_inv_sqa = b_scale_int_div(b_inv_sqrt_rat(a), 2, 1)
        # Fourier ratio at Y is same for all k in this group:
        u_f = b_scale_rat(pi_b, Y * Y * inv_a)
        diff_f = (u_f[0] - dom_hi, u_f[1])
        ef = b_exp_neg(diff_f, ln2_b)
        rf_hi = b_abs_hi(b_mul(two_inv_sqa, ef))

        sum_abs_c = 0
        for k, ci in enumerate(c_num):
            aci = -ci if ci < 0 else ci
            sum_abs_c += aci
            s = s0 + k * ds
            u1 = b_scale_rat(pi_b, a * (Y - s) * (Y - s))
            diff1 = (u1[0] - dom_hi, u1[1])
            if diff1[0] - diff1[1] < 60 * SCALE:
                e1 = b_exp_neg(diff1, ln2_b)
                r1_hi = e1[0] + e1[1]
                bad_hi += (((aci << lshift) * r1_hi) >> BITS) + 1
            u2 = b_scale_rat(pi_b, a * (Y + s) * (Y + s))
            diff2 = (u2[0] - dom_hi, u2[1])
            if diff2[0] - diff2[1] < 60 * SCALE:
                e2 = b_exp_neg(diff2, ln2_b)
                r2_hi = e2[0] + e2[1]
                bad_hi += (((aci << lshift) * r2_hi) >> BITS) + 1

        if rf_hi > 0:
            bad_hi += (((sum_abs_c << lshift) * rf_hi) >> BITS) + 1

    # Tail pair's own Fourier term at Y:
    inv_aT = Fraction(1, 1) / aT
    u_Tf = b_scale_rat(pi_b, Y * Y * inv_aT)
    diff_Tf = (u_Tf[0] - dom_hi, u_Tf[1])
    if diff_Tf[0] - diff_Tf[1] < 60 * SCALE:
        two_inv_sqaT = b_scale_int_div(b_inv_sqrt_rat(aT), 2, 1)
        eTf = b_exp_neg(diff_Tf, ln2_b)
        rTf_hi = b_abs_hi(b_mul(two_inv_sqaT, eTf))
        bad_hi += (((cT_num << lshift) * rTf_hi) >> BITS) + 1

    cT_scaled = cT_num << lshift
    M_tail_lo = cT_scaled - bad_hi
    if M_tail_lo <= 0:
        raise ValueError(f"Analytic tail check FAILED at Y={Y}: M_tail_lo = {M_tail_lo} <= 0")
    return M_tail_lo


# ---------------------------------------------------------------------------
# Stage 3: Order-K Taylor jet + Clenshaw + Cauchy remainder on [r, Y]
# ---------------------------------------------------------------------------

def cauchy_phi_lo(z_b, rho_b):
    """
    Lower bound on Re((z + w)^2) for |w| = rho:
      Re((z + w)^2) >= (|z| - rho)^2   if |z| >= 2 rho
                    >= z^2/2 - rho^2   always.
    Returns integer lower bound (scaled by SCALE).
    """
    zm, zr = z_b
    az_lo = (zm if zm >= 0 else -zm) - zr
    if az_lo < 0:
        az_lo = 0
    rho_hi = rho_b[0] + rho_b[1]
    if az_lo >= (rho_hi << 1):
        d = az_lo - rho_hi
        return (d * d) >> BITS
    z2_lo = (az_lo * az_lo) >> BITS
    r2_hi = ((rho_hi * rho_hi) >> BITS) + 1
    return (z2_lo >> 1) - r2_hi


INV_P = [(0, 0)] * 32
for _p in range(1, 32):
    INV_P[_p] = b_of_rat(Fraction(1, _p))


def gauss_jet(alpha_b, z_b, h_b, K, ln2_b):
    """
    Compute exact Taylor ball coefficients P[0..K-1] of exp(-alpha * (z + h*v)^2)
    in v in [-1, 1], via recurrence:
      P[0] = exp(-alpha z^2)
      P[1] = -2 alpha h z P[0]
      (p+1) P[p+1] = -2 alpha h z P[p] - 2 alpha h^2 P[p-1]
    """
    z2 = b_sqr(z_b)
    e0 = b_exp_neg(b_mul(alpha_b, z2), ln2_b)
    ah = b_mul(alpha_b, h_b)
    ah2 = (ah[0] << 1, ah[1] << 1)
    c1m, c1r = b_neg(b_mul(ah2, z_b))
    c2m, c2r = b_neg(b_mul(ah2, h_b))
    ac1m = -c1m if c1m < 0 else c1m
    ac2m = -c2m if c2m < 0 else c2m

    P = [e0]
    if K > 1:
        e0m, e0r = e0
        ae0m = -e0m if e0m < 0 else e0m
        p1m = (c1m * e0m) >> BITS
        p1r = ((ac1m * e0r + ae0m * c1r + c1r * e0r + SCALE - 1) >> BITS) + 1
        P.append((p1m, p1r))

    pm, pr = P[1] if K > 1 else e0
    qm, qr = e0
    for p in range(1, K - 1):
        apm = -pm if pm < 0 else pm
        aqm = -qm if qm < 0 else qm
        # t1 = c1 * P[p], t2 = c2 * P[p-1]
        t1m = (c1m * pm) >> BITS
        t1r = ((ac1m * pr + apm * c1r + c1r * pr + SCALE - 1) >> BITS) + 1
        t2m = (c2m * qm) >> BITS
        t2r = ((ac2m * qr + aqm * c2r + c2r * qr + SCALE - 1) >> BITS) + 1
        sm = t1m + t2m
        sr = t1r + t2r
        # divide by (p + 1) via INV_P[p + 1]
        im, ir = INV_P[p + 1]
        asm = -sm if sm < 0 else sm
        nm = (sm * im) >> BITS
        nr = ((asm * ir + im * sr + ir * sr + SCALE - 1) >> BITS) + 1
        P.append((nm, nr))
        qm, qr = pm, pr
        pm, pr = nm, nr
    return P


def certify_poly_on_unit(T, rem_hi, max_depth=14):
    """
    Certify sum_{p=0}^{K-1} T[p] v^p - rem_hi > 0 for all v in [-1, 1]
    using Mean-Value Form with adaptive dyadic bisection.
    Returns (min_lb_int, leaves_count).
    """
    K = len(T)
    # Precompute |T[p]|_hi for derivative bound
    T_abs = [b_abs_hi(t) for t in T]

    # Stack of (v_lo_int, v_hi_int, depth) scaled by SCALE (so [-SCALE, SCALE])
    stack = [(-SCALE, SCALE, 0)]
    min_lb = None
    leaves = 0

    while stack:
        vlo, vhi, depth = stack.pop()
        vm = (vlo + vhi) >> 1
        delta = (vhi - vlo + 1) >> 1
        vmax = -vlo if (-vlo > vhi) else vhi

        # Evaluate P(vm) via Horner (exact ball arithmetic)
        acc_m, acc_r = T[K - 1]
        for p in range(K - 2, -1, -1):
            # acc = acc * vm + T[p]
            prod = acc_m * vm
            am = prod >> BITS
            avm = -vm if vm < 0 else vm
            ar = ((avm * acc_r + SCALE - 1) >> BITS) + 1
            tm, tr = T[p]
            acc_m = am + tm
            acc_r = ar + tr

        # Bound max_{|v|<=vmax} |P'(v)| <= sum_{p=1}^{K-1} p * T_abs[p] * vmax^{p-1}
        dmax = 0
        pw = SCALE
        for p in range(1, K):
            dmax += ((p * T_abs[p] * pw) >> BITS) + 1
            pw = ((pw * vmax) >> BITS) + 1

        # Lower bound on [vlo, vhi]:
        slope_err = ((delta * dmax + SCALE - 1) >> BITS) + 1
        lb = acc_m - acc_r - slope_err - rem_hi
        if lb > 0:
            leaves += 1
            if min_lb is None or lb < min_lb:
                min_lb = lb
            continue
        if depth >= max_depth:
            return None, leaves
        stack.append((vm, vhi, depth + 1))
        stack.append((vlo, vm, depth + 1))

    return min_lb, leaves


def precompute_zone_fourier(groups, shift, h_frac, rho_frac, K, pi_b, ln2_b):
    """
    Precompute per-group Clenshaw tables d_rev[p] (for p=0..K-1) and
    Cauchy weight C_rho = sum_k |c_k| exp(2 pi s_k rho) for a zone's (h, rho, K).
    """
    lshift = BITS - shift
    two_pi_b = (pi_b[0] << 1, pi_b[1] << 1)
    two_pi_h = b_scale_rat(two_pi_b, h_frac)
    two_pi_rho = b_scale_rat(two_pi_b, rho_frac)
    two_pi_rho_hi = two_pi_rho[0] + two_pi_rho[1]

    # Precompute factorials
    facts = [1] * K
    for p in range(1, K):
        facts[p] = facts[p - 1] * p

    # Cauchy factor (h/rho)^K / (1 - h/rho)
    ratio = h_frac / rho_frac
    c_fac = (ratio ** K) / (Fraction(1, 1) - ratio)
    c_fac_hi = cdiv(c_fac.numerator << BITS, c_fac.denominator)

    group_tables = []
    for a, s0, ds, c_num in groups:
        n = len(c_num)
        inv_a = Fraction(1, 1) / a
        beta_b = b_scale_rat(pi_b, inv_a)
        two_inv_sqa = b_scale_int_div(b_inv_sqrt_rat(a), 2, 1)
        two_pi_s0 = b_scale_rat(two_pi_b, s0)
        two_pi_ds = b_scale_rat(two_pi_b, ds)

        # Cauchy bound sum_k |c_k| * exp(2 pi s_k rho) (scaled by SCALE)
        # Compute exp(2 pi s_k rho) upper bound
        c_rho_hi = 0
        sum_abs_c = 0
        for k, ci in enumerate(c_num):
            aci = -ci if ci < 0 else ci
            sum_abs_c += aci
            s = s0 + k * ds
            u_hi = cdiv(two_pi_rho_hi * s.numerator, s.denominator)
            e_hi = b_exp_pos_upper(u_hi, ln2_b)
            c_rho_hi += (((aci << lshift) * e_hi) >> BITS) + 1
        # Multiply by (2/sqrt(a)) and Cauchy factor
        c_rho_hi = (((b_abs_hi(two_inv_sqa) * c_rho_hi) >> BITS) + 1)
        cauchy_coeff = (((c_rho_hi * c_fac_hi) >> BITS) + 1)
        # Also trivial direct bound without Clenshaw: (2/sqrt(a)) * sum |c_k|
        direct_coeff = (((b_abs_hi(two_inv_sqa) * (sum_abs_c << lshift)) >> BITS) + 1)

        # Precompute d_rev[p] for p = 0..K-1
        # Q_p = sgn_p * sum_k c_k * ((2 pi h s_k)^p / p!) * (cos if even else sin)
        # Compute ((2 pi h s_k)^p / p!) iteratively per k so intermediate values stay O(1)!
        d_revs = [[0] * n for _ in range(K)]
        d_rads = [0] * K
        sgns = [0] * K
        for p in range(K):
            if p % 2 == 0:
                sgns[p] = 1 if ((p // 2) % 2 == 0) else -1
            else:
                sgns[p] = -1 if (((p - 1) // 2) % 2 == 0) else 1

        for k in range(n):
            ci = c_num[k]
            if ci == 0:
                continue
            sf = s0 + k * ds
            w_b = b_scale_rat(two_pi_h, sf)
            cur_b = (ci << lshift, 0)
            rev_idx = n - 1 - k
            d_revs[0][rev_idx] = sgns[0] * cur_b[0]
            d_rads[0] += cur_b[1]
            for p in range(1, K):
                cur_b = b_scale_int_div(b_mul(cur_b, w_b), 1, p)
                d_revs[p][rev_idx] = sgns[p] * cur_b[0]
                d_rads[p] += cur_b[1]

        # Trim trailing tiny p where sum_k |d_k^(p)| < 2^-48 (bound into cauchy_coeff? No, keep exact K_g!)
        K_g = K
        while K_g > 2:
            p_last = K_g - 1
            s_abs = 0
            for v in d_revs[p_last]:
                s_abs += (-v if v < 0 else v)
            if s_abs + d_rads[p_last] == 0:
                K_g -= 1
            else:
                break

        group_tables.append({
            "a": a,
            "beta_b": beta_b,
            "two_inv_sqa": two_inv_sqa,
            "two_pi_s0": two_pi_s0,
            "two_pi_ds": two_pi_ds,
            "has_s0": (s0 != 0),
            "cauchy_coeff": cauchy_coeff,
            "direct_coeff": direct_coeff,
            "d_revs": d_revs[:K_g],
            "d_rads": d_rads[:K_g],
            "K_g": K_g,
        })
    return group_tables, c_fac_hi


def precompute_spatial(groups, tail_pair, shift, pi_b, ln2_b):
    """Precompute spatial Gaussian groups sorted by shift s_k for fast local windowing."""
    lshift = BITS - shift
    sp_groups = []
    for a, s0, ds, c_num in groups:
        alpha_b = b_scale_rat(pi_b, a)
        s_balls = [b_of_rat(s0 + k * ds) for k in range(len(c_num))]
        c_scaled = [ci << lshift for ci in c_num]
        sum_abs_c = 0
        for cs in c_scaled:
            sum_abs_c += (-cs if cs < 0 else cs)
        inv_sqa = b_inv_sqrt_rat(a)
        win_hi = cdiv(33 * (inv_sqa[0] + inv_sqa[1]), 10)
        # Precompute exact upper bound on sum_k |c_k| * exp(-pi a win_hi^2)
        u_skip = ((alpha_b[0] - alpha_b[1]) * ((win_hi * win_hi) >> BITS)) >> BITS
        e_skip = b_exp_neg((u_skip, 0), ln2_b)
        e_sh = e_skip[0] + e_skip[1]
        skip_rem_hi = (((sum_abs_c * e_sh) >> BITS) + 1) if e_sh > 0 else 0
        sp_groups.append((a, s0, ds, alpha_b, s_balls, c_scaled, win_hi, skip_rem_hi))
    aT, sT, cT_num = tail_pair
    alphaT = b_scale_rat(pi_b, aT)
    sT_b = b_of_rat(sT)
    cT_sc = cT_num << lshift
    return sp_groups, (aT, sT, alphaT, sT_b, cT_sc)


def verify_interior(r, Y, groups, tail_pair, shift, pi_b, ln2_b):
    two_pi_b = (pi_b[0] << 1, pi_b[1] << 1)
    sp_groups, sp_tail = precompute_spatial(groups, tail_pair, shift, pi_b, ln2_b)

    # Zone schedule: (x_end, h_frac, rho_frac, K)
    # Every zone covers seamlessly from prev_x to x_end!
    # Zone schedule: (x_end, h_frac, rho_frac, K, K_sp, skip_shift)
    zones = [
        (Fraction(2, 1),   Fraction(1, 320), Fraction(1, 56), 24, 12, 29),
        (Fraction(45, 10), Fraction(1, 320), Fraction(1, 56), 24, 12, 29),
        (Fraction(8, 1),   Fraction(1, 256), Fraction(1, 48), 22, 12, 29),
        (Fraction(12, 1),  Fraction(1, 128), Fraction(1, 32), 18, 12, 29),
        (Fraction(50, 1),  Fraction(1, 32),  Fraction(1, 8),  16, 14, 34),
        (Y,                Fraction(1, 16),  Fraction(1, 4),  22, 22, 39),
    ]

    cur = r
    total_blocks = 0
    total_leaves = 0
    global_min_lb = None

    for z_idx, (z_end, h_frac, rho_frac, K, K_sp, skip_shift) in enumerate(zones):
        if z_end > Y:
            z_end = Y
        if cur >= z_end:
            continue
        f_tables, c_fac_hi = precompute_zone_fourier(groups, shift, h_frac, rho_frac, K, pi_b, ln2_b)
        ratio_sp = h_frac / rho_frac
        c_fac_sp = (ratio_sp ** K_sp) / (Fraction(1, 1) - ratio_sp)
        c_fac_sp_hi = cdiv(c_fac_sp.numerator << BITS, c_fac_sp.denominator)
        skip_thresh = SCALE >> skip_shift
        h_b = b_of_rat(h_frac)
        rho_b = b_of_rat(rho_frac)
        step = 2 * h_frac

        # Tail pair Fourier direct bound check: at x >= 0.55, exp(-pi x^2 / (1/700)) = exp(-700 pi x^2) < 2^-900 (0!)
        # We still include it rigorously via exp_neg!
        aT, sT, alphaT, sT_b, cT_sc = sp_tail
        betaT = b_scale_rat(pi_b, Fraction(1, 1) / aT)
        two_inv_sqaT = b_scale_int_div(b_inv_sqrt_rat(aT), 2, 1)
        cT_abs = -cT_sc if cT_sc < 0 else cT_sc

        while cur < z_end:
            nxt = cur + step
            if nxt > z_end:
                nxt = z_end
            # Actual center and half-width (if last block is shorter, we still certify [cur, cur+2h] or use h_b)
            # Using x0 = cur + h_frac covers [cur, cur + 2*h_frac] >= [cur, nxt], safe as long as nxt <= Y
            # Even safer: if nxt == z_end and nxt - cur < step, shift x0 = z_end - h_frac so [x0-h, x0+h] subset of [r, Y]!
            if nxt - cur < step and z_end - step >= r:
                x0 = z_end - h_frac
            else:
                x0 = cur + h_frac
            x0_b = b_of_rat(x0)

            # Accumulate Taylor jet T[0..K-1] and total Cauchy remainder rem_hi
            T_m = [0] * K
            T_r = [0] * K
            rem_hi = 0

            # --- A. Fourier (cosine-Gaussian) part ---
            phi_x0_lo = cauchy_phi_lo(x0_b, rho_b)
            # Also lower bound on x^2 over [x0 - h, x0 + h] for direct skip check
            x_lo = x0_b[0] - x0_b[1] - h_b[0] - h_b[1]
            if x_lo < 0:
                x_lo = 0
            x_lo2 = (x_lo * x_lo) >> BITS

            for gt in f_tables:
                beta_b = gt["beta_b"]
                # Check if entire group is tiny (< 2^-40) via direct bound on [x0-h, x0+h]
                u_dir_lo = ((beta_b[0] - beta_b[1]) * x_lo2) >> BITS
                e_dir = b_exp_neg((u_dir_lo, 0), ln2_b)
                e_dir_hi = e_dir[0] + e_dir[1]
                dir_bound = (((gt["direct_coeff"] * e_dir_hi) >> BITS) + 1)
                if dir_bound < skip_thresh:
                    # Entire Fourier group bounded by dir_bound across [x0-h, x0+h]!
                    rem_hi += dir_bound
                    continue

                # Active group: compute Gaussian jet P[0..K-1] for (2/sqrt(a)) * exp(-beta (x0 + h v)^2)
                K_g = gt["K_g"]
                P = gauss_jet(beta_b, x0_b, h_b, K, ln2_b)
                tis = gt["two_inv_sqa"]
                P = [b_mul(tis, p_b) for p_b in P]

                # Compute trig at theta = 2 pi ds x0 (and phi0 = 2 pi s0 x0 if s0 != 0)
                cos_t, sin_t = b_trig(b_mul(gt["two_pi_ds"], x0_b), two_pi_b)
                if gt["has_s0"]:
                    cos_p0, sin_p0 = b_trig(b_mul(gt["two_pi_s0"], x0_b), two_pi_b)

                # Compute Q[0..K_g-1] via Clenshaw (Q[p] == 0 for p >= K_g)
                Q = [None] * K_g
                d_revs = gt["d_revs"]
                d_rads = gt["d_rads"]
                for p in range(K_g):
                    cb, sb = clenshaw_cos_sin(d_revs[p], d_rads[p], cos_t, sin_t)
                    if p % 2 == 0:
                        if gt["has_s0"]:
                            Q[p] = b_sub(b_mul(cos_p0, cb), b_mul(sin_p0, sb))
                        else:
                            Q[p] = cb
                    else:
                        if gt["has_s0"]:
                            Q[p] = b_add(b_mul(sin_p0, cb), b_mul(cos_p0, sb))
                        else:
                            Q[p] = sb

                # Convolve P and Q into T
                for p in range(K):
                    sm = 0
                    sr = 0
                    i_start = p - K_g + 1
                    if i_start < 0:
                        i_start = 0
                    for i in range(i_start, p + 1):
                        pr = b_mul(P[i], Q[p - i])
                        sm += pr[0]
                        sr += pr[1]
                    T_m[p] += sm
                    T_r[p] += sr

                # Cauchy remainder for this Fourier group on |w| = rho:
                # |e^{-beta (x0+w)^2}| <= exp(-beta * phi_x0_lo)
                if phi_x0_lo >= 0:
                    u_c_lo = ((beta_b[0] - beta_b[1]) * phi_x0_lo) >> BITS
                else:
                    u_c_lo = -((((beta_b[0] + beta_b[1]) * (-phi_x0_lo)) >> BITS) + 1)
                e_c = b_exp_neg((u_c_lo, 0), ln2_b)
                e_c_hi = e_c[0] + e_c[1]
                rem_hi += (((gt["cauchy_coeff"] * e_c_hi) >> BITS) + 1)

            # Tail pair Fourier direct bound:
            u_Tf_lo = ((betaT[0] - betaT[1]) * x_lo2) >> BITS
            e_Tf = b_exp_neg((u_Tf_lo, 0), ln2_b)
            rem_hi += (((b_abs_hi(two_inv_sqaT) * (((cT_abs * (e_Tf[0] + e_Tf[1])) >> BITS) + 1)) >> BITS) + 1)

            # --- B. Spatial Gaussian part ---
            for a, s0, ds, alpha_b, s_balls, c_scaled, win_hi, skip_rem_hi in sp_groups:
                n = len(s_balls)
                rad_w = win_hi + rho_b[0] + rho_b[1] + h_b[0] + h_b[1]
                lo_s = x0 - Fraction(rad_w, SCALE)
                hi_s = x0 + Fraction(rad_w, SCALE)
                k_start = int(fdiv((lo_s - s0).numerator * ds.denominator, (lo_s - s0).denominator * ds.numerator))
                k_end = int(cdiv((hi_s - s0).numerator * ds.denominator, (hi_s - s0).denominator * ds.numerator))
                if k_start < 0:
                    k_start = 0
                if k_end >= n:
                    k_end = n - 1

                rem_hi += skip_rem_hi

                # Active (x - s_k) pairs:
                for k in range(k_start, k_end + 1):
                    ck = c_scaled[k]
                    if ck == 0:
                        continue
                    ack = -ck if ck < 0 else ck
                    z_b = b_sub(x0_b, s_balls[k])
                    P = gauss_jet(alpha_b, z_b, h_b, K_sp, ln2_b)
                    for p in range(K_sp):
                        pm, pr = P[p]
                        T_m[p] += (ck * pm) >> BITS
                        T_r[p] += ((ack * pr + SCALE - 1) >> BITS) + 1
                    # Cauchy remainder for this Gaussian
                    phi_z = cauchy_phi_lo(z_b, rho_b)
                    if phi_z >= 0:
                        u_cz = ((alpha_b[0] - alpha_b[1]) * phi_z) >> BITS
                    else:
                        u_cz = -((((alpha_b[0] + alpha_b[1]) * (-phi_z)) >> BITS) + 1)
                    e_cz = b_exp_neg((u_cz, 0), ln2_b)
                    rem_hi += ((((((ack * (e_cz[0] + e_cz[1])) >> BITS) + 1) * c_fac_sp_hi) >> BITS) + 1)

                # Active (x + s_k) pairs (only when x0 + s_k <= rad_w, i.e., small x0 and small s_k!):
                hi_sp = Fraction(rad_w, SCALE) - x0
                if hi_sp >= s0:
                    kp_end = int(cdiv((hi_sp - s0).numerator * ds.denominator, (hi_sp - s0).denominator * ds.numerator))
                    if kp_end >= n:
                        kp_end = n - 1
                    for k in range(0, kp_end + 1):
                        ck = c_scaled[k]
                        if ck == 0:
                            continue
                        ack = -ck if ck < 0 else ck
                        z_b = b_add(x0_b, s_balls[k])
                        P = gauss_jet(alpha_b, z_b, h_b, K_sp, ln2_b)
                        for p in range(K_sp):
                            pm, pr = P[p]
                            T_m[p] += (ck * pm) >> BITS
                            T_r[p] += ((ack * pr + SCALE - 1) >> BITS) + 1
                        phi_z = cauchy_phi_lo(z_b, rho_b)
                        if phi_z >= 0:
                            u_cz = ((alpha_b[0] - alpha_b[1]) * phi_z) >> BITS
                        else:
                            u_cz = -((((alpha_b[0] + alpha_b[1]) * (-phi_z)) >> BITS) + 1)
                        e_cz = b_exp_neg((u_cz, 0), ln2_b)
                        rem_hi += ((((((ack * (e_cz[0] + e_cz[1])) >> BITS) + 1) * c_fac_sp_hi) >> BITS) + 1)
                rem_hi += skip_rem_hi

            # Tail pair spatial Gaussians (always include directly — only 1 pair!):
            for z_b in (b_sub(x0_b, sT_b), b_add(x0_b, sT_b)):
                P = gauss_jet(alphaT, z_b, h_b, K, ln2_b)
                ck_b = (cT_sc, 0)
                for p in range(K):
                    pr = b_mul(ck_b, P[p])
                    T_m[p] += pr[0]
                    T_r[p] += pr[1]
                phi_z = cauchy_phi_lo(z_b, rho_b)
                if phi_z >= 0:
                    u_cz = ((alphaT[0] - alphaT[1]) * phi_z) >> BITS
                else:
                    u_cz = -((((alphaT[0] + alphaT[1]) * (-phi_z)) >> BITS) + 1)
                e_cz = b_exp_neg((u_cz, 0), ln2_b)
                rem_hi += ((((((cT_abs * (e_cz[0] + e_cz[1])) >> BITS) + 1) * c_fac_hi) >> BITS) + 1)

            T_balls = [(T_m[p], T_r[p]) for p in range(K)]
            lb, leaves = certify_poly_on_unit(T_balls, rem_hi, max_depth=20)
            if lb is None:
                raise ValueError(f"Interior certification FAILED on block [{cur}, {nxt}] (zone {z_idx})")
            total_blocks += 1
            total_leaves += leaves
            if global_min_lb is None or lb < global_min_lb:
                global_min_lb = lb
            cur = nxt

    return total_blocks, total_leaves, global_min_lb


def fmt_dy(val_int):
    """Exact decimal formatting of val_int / 2^BITS without floats."""
    sgn = "-" if val_int < 0 else "+"
    av = -val_int if val_int < 0 else val_int
    if av == 0:
        return "0"
    # Scale to 12 decimal places after leading digit
    q = Fraction(av, SCALE)
    # Find exponent e such that 1 <= q * 10^(-e) < 10
    e = 0
    v = q
    while v >= 10:
        v /= 10
        e += 1
    while v < 1:
        v *= 10
        e -= 1
    scaled = int(v * 1000000)
    lead = scaled // 1000000
    frac = scaled % 1000000
    esgn = "+" if e >= 0 else "-"
    ae = -e if e < 0 else e
    return f"{sgn}{lead}.{frac:06d}e{esgn}{ae:02d}"


def check_ast_zero_float_zero_assert(script_path):
    with open(script_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=script_path)
    float_lits = 0
    float_calls = 0
    asserts = 0
    banned_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Assert):
            asserts += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("math", "cmath", "decimal", "numpy", "scipy", "mpmath", "flint"):
                    banned_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module in ("math", "cmath", "decimal", "numpy", "scipy", "mpmath", "flint"):
                banned_imports.append(node.module)
    if float_lits or float_calls or asserts or banned_imports:
        raise ValueError(
            f"AST audit FAILED: float_lits={float_lits}, float_calls={float_calls}, "
            f"asserts={asserts}, banned_imports={banned_imports}"
        )
    return 0


def run_negative_controls(cert, pi_b, ln2_b):
    """Run 6 planted-error negative controls; every single one MUST fail."""
    cases = []

    # NC1: Claim tighter radius below zero crossing (r = 0.550720 where g(r) < 0)
    c1 = copy.deepcopy(cert)
    c1["radius_r"] = [55072, 100000]
    c1["claimed_ub_r2"] = [3032925184, 10000000000]
    cases.append(("NC1_radius_too_small_g_neg", c1, "interior_near_r"))

    # NC2: Claimed upper bound strictly below r^2
    c2 = copy.deepcopy(cert)
    c2["claimed_ub_r2"] = [cert["claimed_ub_r2"][0] - 1, cert["claimed_ub_r2"][1]]
    cases.append(("NC2_ub_below_r2", c2, "parse"))

    # NC3: Flip sign of tail pair coefficient (breaks tail positivity)
    c3 = copy.deepcopy(cert)
    c3["tail_pair"]["c_num"] = -c3["tail_pair"]["c_num"]
    cases.append(("NC3_negative_tail_coeff", c3, "parse"))

    # NC4: Corrupt tail scale aT = 1/400 > 1/512 (breaks Fourier tail monotonicity)
    c4 = copy.deepcopy(cert)
    c4["tail_pair"]["a"] = [1, 400]
    cases.append(("NC4_invalid_tail_scale", c4, "tail"))

    # NC5: Add huge positive bump to c_0 at s=0 (flips g(0) > 0)
    c5 = copy.deepcopy(cert)
    c5["groups"][0]["c_num"][0] += (1 << cert["coeff_shift"])
    cases.append(("NC5_origin_positive", c5, "origin"))

    # NC6: Planted interior dip at x ~ 0.8 (subtract Gaussian at s=4/5)
    c6 = copy.deepcopy(cert)
    c6["groups"][2]["c_num"][2] -= (1 << (cert["coeff_shift"] - 4))
    cases.append(("NC6_planted_interior_dip_near_0.8", c6, "interior_near_1"))

    # NC7: Planted deep-zone interior dip at x ~ 161.33 (remove the +3e-8 patch!)
    c7 = copy.deepcopy(cert)
    c7["groups"][0]["c_num"][215] -= 527766
    cases.append(("NC7_planted_deep_dip_161.33", c7, "interior_161"))

    # NC8: Corrupt tail threshold Y = 221 (too close to X=220 -> M_tail < 0)
    c8 = copy.deepcopy(cert)
    c8["tail_threshold_Y"] = [221, 1]
    cases.append(("NC8_tail_threshold_too_small", c8, "tail"))

    passed = 0
    for name, mut, mode in cases:
        rejected = False
        try:
            r, ub, Y, shift, groups, tail_pair = parse_cert(mut)
            if mode == "parse":
                pass
            elif mode == "origin":
                check_origin(groups, tail_pair, shift, pi_b, ln2_b)
            elif mode == "tail":
                check_tail(Y, groups, tail_pair, shift, pi_b, ln2_b)
            elif mode == "interior_near_r":
                verify_interior(r, r + Fraction(1, 128), groups, tail_pair, shift, pi_b, ln2_b)
            elif mode == "interior_near_1":
                verify_interior(Fraction(7, 10), Fraction(9, 10), groups, tail_pair, shift, pi_b, ln2_b)
            elif mode == "interior_161":
                verify_interior(Fraction(645, 4), Fraction(1291, 8), groups, tail_pair, shift, pi_b, ln2_b)
        except ValueError:
            rejected = True
        if not rejected:
            raise ValueError(f"Negative control {name} was NOT rejected!")
        passed += 1
    return passed, len(cases)


def main():
    t0 = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "cert_c93a_v3.json")

    # 1. Self AST audit: zero float literals, zero float() calls, zero assert statements
    check_ast_zero_float_zero_assert(os.path.abspath(__file__))
    with open(cert_path, "rb") as f:
        raw = f.read()
    cert_sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))

    r, ub, Y, shift, groups, tail_pair = parse_cert(cert)
    pi_b, ln2_b = compute_constants()

    g0_b = check_origin(groups, tail_pair, shift, pi_b, ln2_b)
    M_tail_lo = check_tail(Y, groups, tail_pair, shift, pi_b, ln2_b)
    t_pre = time.monotonic_ns()

    blocks, leaves, min_lb = verify_interior(r, Y, groups, tail_pair, shift, pi_b, ln2_b)
    t_int = time.monotonic_ns()

    nc_pass, nc_tot = run_negative_controls(cert, pi_b, ln2_b)
    t_end = time.monotonic_ns()

    print(f"Certificate SHA-256 : {cert_sha}")
    print(f"Radius r            : {r.numerator}/{r.denominator}")
    print(f"Upper bound C_93a   : <= {ub.numerator}/{ub.denominator}")
    print(f"Origin g(0) upper   : {fmt_dy(g0_b[0] + g0_b[1])} < 0  [PASS]")
    print(f"Tail M_tail on [{Y},inf): {fmt_dy(M_tail_lo)} > 0  [PASS]")
    print(f"Interior [{r},{Y}] : blocks={blocks}, leaves={leaves}, min_lb={fmt_dy(min_lb)} > 0  [PASS]")
    print(f"Negative controls   : {nc_pass}/{nc_tot} rejected  [PASS]")
    ms_int = (t_int - t_pre) // 1000000
    ms_tot = (t_end - t0) // 1000000
    print(f"Timing              : interior={ms_int}ms, total={ms_tot}ms")
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
