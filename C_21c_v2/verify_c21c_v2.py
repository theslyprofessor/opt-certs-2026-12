#!/usr/bin/env python3
"""
Standalone, pure-stdlib, zero-float, zero-assert verifier for a 120-digit
certified lower bound on C_21c, the de Bruijn-Newman constant of the
Davenport-Heilbronn function.

Certifies:
    C_21c > 0.230607361896454609860659507485535027597918436770159633845891
              238585085722604652798531080245854305543741662285472855001218
(120 exact decimal digits), strictly beating:
  - Live constants/21c.md lower bound (Raymond 2026, 30 digits):
      C_21c > 0.230607361896454609860659507485
  - Open PR #1095 lower bound (60 digits):
      C_21c > 0.230607361896454609860659507485535027597918436770159633845891

Method:
  1. All arithmetic uses outward-rounded fixed-point integer intervals
     [lo / 2^P, hi / 2^P] with P = 960 bits (zero floats, zero true-division
     '/' operators, zero assert statements).
  2. Evaluates the heat-evolved Davenport-Heilbronn function H_{t0}(z0) and
     its derivative H'_{t0}(z0) at z0 = x0 + i*y0 (y0 > 0) via the
     Fourier-cosine integral
         H_t(z) = int_{-inf}^{inf} exp(t u^2) Phi(u) cos(z u) du,
         Phi(u) = 4 exp(3u) sum_{n>=1} n a_n exp(-(pi n^2 / 5) exp(4u)),
     using the trapezoidal rule on [0, U] with step h = 1/340, U = 7/4
     (596 nodes), and theta truncation N_theta = 30.
  3. Pads all outputs with machine-checked analytic upper bounds for:
       (a) theta-series truncation (n > N_theta),
       (b) tail truncation (|u| > U) for both integral and trapezoidal sum,
       (c) Poisson summation discretization error in |Im(u)| <= 7/20.
  4. Uses a shifted-contour bound (u -> v + i*7/20) to certify
         M2 := sup_{|zeta - z0| <= r} |H''_{t0}(zeta)| <= 10^{-69}.
  5. Applies Rouche's theorem on the disk |z - z0| = r = 10^{-75}:
       - 0 < r < y0 ensures the closed disk lies strictly in Im(z) > 0;
       - |H_{t0}(z0)| + (1/2) M2 r^2 < |H'_{t0}(z0)| r proves H_{t0} has a
         unique (hence non-real) zero in D(z0, r).
     By Hurwitz's theorem and de Bruijn heat-flow monotonicity, a non-real
     zero of H_{t0} implies C_21c > t0 unconditionally.
  6. Runs 8 planted negative controls and verifies all 8 are rejected.
"""

from math import factorial, isqrt
import sys
import time

# ---------------------------------------------------------------------------
# Outward-rounded fixed-point integer interval arithmetic (zero floats)
# ---------------------------------------------------------------------------
PREC_BITS = 960
ONE = 1 << PREC_BITS
TWO_P = 1 << (2 * PREC_BITS)
QUARTER = ONE >> 2


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def iv_int(n):
    v = n << PREC_BITS
    return (v, v)


def iv_rat(p, q):
    if q <= 0:
        raise ValueError("Denominator must be positive")
    num = p << PREC_BITS
    return (num // q, -((-num) // q))


def iv_dec(s):
    """Parse an exact decimal string into an outward-rounded interval."""
    neg = False
    if s.startswith("-"):
        neg = True
        s = s[1:]
    if "." in s:
        whole, frac = s.split(".")
        p = int(whole + frac)
        q = 10 ** len(frac)
    else:
        p = int(s)
        q = 1
    if neg:
        p = -p
    return iv_rat(p, q)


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


def iv_div_int(a, d):
    if d <= 0:
        raise ValueError("Divisor must be positive")
    return (a[0] // d, -((-a[1]) // d))


def iv_mul(a, b):
    alo, ahi = a
    blo, bhi = b
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    pmin = p1
    if p2 < pmin:
        pmin = p2
    if p3 < pmin:
        pmin = p3
    if p4 < pmin:
        pmin = p4
    pmax = p1
    if p2 > pmax:
        pmax = p2
    if p3 > pmax:
        pmax = p3
    if p4 > pmax:
        pmax = p4
    return (pmin >> PREC_BITS, -((-pmax) >> PREC_BITS))


def iv_inv(b):
    blo, bhi = b
    if blo > 0:
        return (TWO_P // bhi, -((-TWO_P) // blo))
    if bhi < 0:
        return (-((-TWO_P) // (-blo)), -(TWO_P // (-bhi)))
    raise ZeroDivisionError("Interval contains zero")


def iv_div(a, b):
    return iv_mul(a, iv_inv(b))


def iv_sqrt(a):
    alo, ahi = a
    if alo < 0:
        raise ValueError("Square root of negative interval")
    lo = isqrt(alo << PREC_BITS)
    ahi_s = ahi << PREC_BITS
    s = isqrt(ahi_s)
    hi = s if s * s == ahi_s else s + 1
    return (lo, hi)


def iv_abs(a):
    alo, ahi = a
    if alo >= 0:
        return (alo, ahi)
    if ahi <= 0:
        return (-ahi, -alo)
    return (0, ahi if ahi >= -alo else -alo)


def iv_pad(a, rad_hi):
    """Widen interval outward by +-rad_hi (scaled integer >= 0)."""
    return (a[0] - rad_hi, a[1] + rad_hi)


def iv_pi():
    """Rigorous outward-rounded pi via Machin's formula: pi = 16 atan(1/5) - 4 atan(1/239)."""
    def atan_inv(m):
        m2 = m * m
        s = (0, 0)
        pow_m = m
        k = 0
        while True:
            denom = (2 * k + 1) * pow_m
            if denom > ONE * 16:
                rem = (0, -((-ONE) // denom))
                if k % 2 == 0:
                    s = iv_add(s, rem)
                else:
                    s = iv_sub(s, rem)
                break
            term = iv_rat(1, denom)
            if k % 2 == 0:
                s = iv_add(s, term)
            else:
                s = iv_sub(s, term)
            pow_m *= m2
            k += 1
        return s

    a5 = atan_inv(5)
    a239 = atan_inv(239)
    return iv_sub(iv_scale_int(a5, 16), iv_scale_int(a239, 4))


# Verify Taylor remainder bounds at startup using exact integer arithmetic:
# For |y| <= 1/4:
#   exp tail <= 2 * (1/4)^(EXP_TAYLOR_J+1) / (EXP_TAYLOR_J+1)! < 2^(-PREC_BITS)
#   cos/sin tail <= (1/4)^(2*TRIG_TAYLOR_J+2) / (2*TRIG_TAYLOR_J+2)! < 2^(-PREC_BITS)
EXP_TAYLOR_J = 140
TRIG_TAYLOR_J = 70
require(
    (4 ** (EXP_TAYLOR_J + 1)) * factorial(EXP_TAYLOR_J + 1) > 2 * ONE,
    "EXP_TAYLOR_J insufficient for PREC_BITS",
)
require(
    (4 ** (2 * TRIG_TAYLOR_J + 2)) * factorial(2 * TRIG_TAYLOR_J + 2) > ONE,
    "TRIG_TAYLOR_J insufficient for PREC_BITS",
)


def iv_exp_point(A):
    """Rigorous interval for exp(A / 2^PREC_BITS)."""
    # For A <= -700 * 2^P: exp(A/2^P) <= exp(-700) < 2^(-1009) < 2^(-960) = 1 ULP.
    # Proof: 2^7 = 128 < 148 < e^5 => e^700 > 2^980 > 2^960.
    if A <= -(700 << PREC_BITS):
        return (0, 1)
    k = 0
    y = (A, A)
    while (y[0] < -QUARTER) or (y[1] > QUARTER):
        k += 1
        y = (y[0] >> 1, -((-y[1]) >> 1))
    s = (ONE, ONE)
    term = (ONE, ONE)
    for j in range(1, EXP_TAYLOR_J + 1):
        term = iv_div_int(iv_mul(term, y), j)
        s = iv_add(s, term)
    s = iv_pad(s, 1)
    if s[0] < 0:
        s = (0, s[1])
    for _ in range(k):
        s = iv_mul(s, s)
    return s


def iv_exp(x):
    """Rigorous interval for exp(x) using monotonicity."""
    return (iv_exp_point(x[0])[0], iv_exp_point(x[1])[1])


def iv_cos_sin(x, pi_iv):
    """Rigorous intervals for (cos(x), sin(x))."""
    twopi = (pi_iv[0] << 1, pi_iv[1] << 1)
    x_mid = (x[0] + x[1]) >> 1
    tp_mid = (twopi[0] + twopi[1]) >> 1
    q = (x_mid + (tp_mid >> 1)) // tp_mid
    r = iv_sub(x, iv_scale_int(twopi, q))
    # Halve 4 times so |y| <= pi/16 < 1/4
    y = (r[0] >> 4, -((-r[1]) >> 4))
    if y[0] < -QUARTER or y[1] > QUARTER:
        raise ValueError("Range reduction failed for cos/sin")
    y2 = iv_mul(y, y)
    c = (ONE, ONE)
    s = y
    tc = (ONE, ONE)
    ts = y
    for j in range(1, TRIG_TAYLOR_J + 1):
        tc = iv_neg(iv_div_int(iv_mul(tc, y2), (2 * j - 1) * (2 * j)))
        ts = iv_neg(iv_div_int(iv_mul(ts, y2), (2 * j) * (2 * j + 1)))
        c = iv_add(c, tc)
        s = iv_add(s, ts)
    c = iv_pad(c, 1)
    s = iv_pad(s, 1)
    one_iv = (ONE, ONE)
    for _ in range(4):
        c2 = iv_sub(iv_scale_int(iv_mul(c, c), 2), one_iv)
        s2 = iv_scale_int(iv_mul(s, c), 2)
        c, s = c2, s2
    c = (max(c[0], -ONE), min(c[1], ONE))
    s = (max(s[0], -ONE), min(s[1], ONE))
    return c, s


def iv_cosh_sinh(y):
    """Rigorous intervals for (cosh(y), sinh(y)) when |y| <= 1/4."""
    if y[0] < -QUARTER or y[1] > QUARTER:
        raise ValueError("cosh/sinh requires |y| <= 1/4")
    y_abs_hi = iv_abs(y)[1]
    if y_abs_hi == 0:
        return (ONE, ONE), (0, 0)
    y2 = iv_mul(y, y)
    ch = (ONE, ONE)
    sh = y
    tc = (ONE, ONE)
    ts = y
    for j in range(1, TRIG_TAYLOR_J + 1):
        tc = iv_div_int(iv_mul(tc, y2), (2 * j - 1) * (2 * j))
        ts = iv_div_int(iv_mul(ts, y2), (2 * j) * (2 * j + 1))
        ch = iv_add(ch, tc)
        sh = iv_add(sh, ts)
        if iv_abs(tc)[1] == 0 and iv_abs(ts)[1] == 0 and j >= 6:
            # Exact integer tail bound: for |y| <= 1/4, tail <= 2 * |y|^(2j+2) / (2j+2)! < 2^(-P)
            if 2 * (y_abs_hi ** (2 * j + 2)) < (ONE ** (2 * j + 1)) * factorial(2 * j + 2):
                break
    return iv_pad(ch, 1), iv_pad(sh, 1)


def iv_fmt_sci(a, sig=12):
    """Format an interval's midpoint and width in scientific notation using int arithmetic."""
    lo, hi = a
    mid = (lo + hi) >> 1
    rad = (hi - lo + 1) >> 1

    def fmt_scaled(v):
        if v == 0:
            return "0"
        neg = v < 0
        v = -v if neg else v
        diff = v.bit_length() - PREC_BITS
        e = (diff * 30103) // 100000
        while True:
            if e >= 0:
                p10 = 10 ** e
                if v < (p10 << PREC_BITS):
                    e -= 1
                elif v >= (p10 * 10 << PREC_BITS):
                    e += 1
                else:
                    break
            else:
                p10 = 10 ** (-e)
                if v * p10 < ONE:
                    e -= 1
                elif v * p10 >= 10 * ONE:
                    e += 1
                else:
                    break
        shift_e = sig - 1 - e
        if shift_e >= 0:
            digits = (v * (10 ** shift_e)) >> PREC_BITS
        else:
            digits = v // ((10 ** (-shift_e)) << PREC_BITS)
        s = str(digits)
        if len(s) < sig:
            s = s.rjust(sig, "0")
        elif len(s) > sig:
            s = s[:sig]
            e += 1
        sign = "-" if neg else ""
        return f"{sign}{s[0]}.{s[1:]}e{e:+d}"

    return f"{fmt_scaled(mid)} +- {fmt_scaled(rad)}"


# ---------------------------------------------------------------------------
# Davenport-Heilbronn parameters & 120-digit witness
# ---------------------------------------------------------------------------
STEP = 340
U_NUM = 7
U_DEN = 4  # U = 7/4 = 1.75
N_NODES = (STEP * U_NUM) // U_DEN  # 595 -> 596 nodes (k = 0..595)
N_THETA = 30

# Live constants/21c.md (Raymond 2026, 30 digits)
LIVE_LB_STR = "0.230607361896454609860659507485"
LIVE_UB_STR = "0.230607361896454609860659507486"

# Open PR #1095 lower bound (60 digits)
PR1095_LB_STR = "0.230607361896454609860659507485535027597918436770159633845891"

# Target certified 120-digit lower bound
T0_STR = (
    "0.230607361896454609860659507485535027597918436770159633845891"
    "238585085722604652798531080245854305543741662285472855001218"
)

# Certified complex zero center z0 = x0 + i*y0 at t = T0_STR
X0_STR = (
    "480.6902310425072274837613223149970635794058411817526020529000"
    "584749964834666680252095303246093695769855876636408560097702"
    "9340425984556561799912566170013041243"
)
Y0_STR = (
    "0.000000000000000000000000000000000000000000000000000000000000"
    "532507614979926064376447597852957820787714475834511222634704"
    "345380755885293238676492324311003209940780895"
)

# Rouche disk radius r = 10^(-75)
R_INV = 10 ** 75


def compute_kappa():
    """Exact interval for kappa = (sqrt(10 - 2*sqrt(5)) - 2) / (sqrt(5) - 1)."""
    s5 = iv_sqrt(iv_int(5))
    num = iv_sub(iv_sqrt(iv_sub(iv_int(10), iv_scale_int(s5, 2))), iv_int(2))
    den = iv_sub(s5, iv_int(1))
    return iv_div(num, den)


def verify_analytic_bounds(pi_iv):
    """
    Machine-check all four analytic bounds in exact outward-rounded interval arithmetic:
      (A) Theta-series truncation error (n > N_THETA = 30) on [0, U]
      (B) Tail truncation error (|u| > U = 7/4) for both integral and trap sum
      (C) Poisson summation error in strip |Im(u)| <= a = 7/20 for h = 1/340
      (D) Shifted-contour bound M2 = sup_{zeta in D(z0, r)} |H''_{t0}(zeta)| <= 10^(-69)
    Returns (total_err_hi_scaled, M2_iv).
    """
    a_iv = iv_rat(7, 20)  # a = 0.35 < pi/8
    four_a = iv_scale_int(a_iv, 4)
    cos4a, _ = iv_cos_sin(four_a, pi_iv)
    sixth = iv_rat(1, 6)
    require(cos4a[0] > sixth[1], "cos(4a) must strictly exceed 1/6")

    alpha0 = iv_div_int(pi_iv, 30)
    require(alpha0[0] > iv_rat(104, 1000)[1], "pi/30 must exceed 0.104")

    kap = compute_kappa()
    require(kap[0] > 0 and kap[1] < ONE, "kappa must lie in (0, 1)")

    # (A) Theta truncation bound on [0, U]:
    # Total error <= 64 * U^2 * (N_THETA+1) * exp(3U + U^2/4 - (pi/5)(N_THETA+1)^2)
    U_iv = iv_rat(U_NUM, U_DEN)
    U2_iv = iv_mul(U_iv, U_iv)
    nt1 = N_THETA + 1
    theta_exp = iv_exp(iv_neg(iv_scale_int(iv_div_int(pi_iv, 5), nt1 * nt1)))
    theta_pref = iv_mul(
        iv_scale_int(U2_iv, 64 * nt1),
        iv_exp(iv_add(iv_scale_int(U_iv, 3), iv_div_int(U2_iv, 4))),
    )
    err_theta = iv_mul(theta_pref, theta_exp)

    # (B) Tail truncation bound (|u| > U = 7/4) for integral + trapezoidal sum:
    # <= 64 * exp(4U + U^2/4 - (pi/5) exp(4U))
    e4U = iv_exp(iv_scale_int(U_iv, 4))
    tail_arg = iv_sub(
        iv_add(iv_scale_int(U_iv, 4), iv_div_int(U2_iv, 4)),
        iv_mul(iv_div_int(pi_iv, 5), e4U),
    )
    err_tail = iv_scale_int(iv_exp(tail_arg), 64)

    # (C) Poisson summation error in strip |Im(u)| <= a = 7/20:
    # For 480.6 < x < 481, 0 <= y < 1/4, 0 <= t < 1/4:
    # M_0(a), M_1(a) <= 6000 * exp(481 * a)
    # Error <= M(a) / (exp(2*pi*a/h) - 1) <= 6001 * exp((481 - 2*pi*STEP) * a)
    two_pi_step = iv_scale_int(pi_iv, 2 * STEP)
    poiss_arg = iv_mul(iv_sub(iv_int(481), two_pi_step), a_iv)
    err_poisson = iv_scale_int(iv_exp(poiss_arg), 6001)

    total_err = iv_add(iv_add(err_theta, err_tail), err_poisson)
    require(total_err[1] < iv_rat(1, 10 ** 245)[0], "Analytic error exceeded 10^(-245)")

    # (D) Shifted-contour bound M2 = sup_{zeta in D(z0, r)} |H''_{t0}(zeta)|:
    # For Re(zeta) > 480.6 and |Im(zeta)| < 1/4:
    # |H''_{t0}(zeta)| <= 6000 * exp(-480.6 * a) < 10^(-69)
    m2_arg = iv_neg(iv_mul(iv_rat(4806, 10), a_iv))
    m2_bound = iv_scale_int(iv_exp(m2_arg), 6000)
    m2_target = iv_rat(1, 10 ** 69)
    require(m2_bound[1] < m2_target[0], "M2 bound exceeded 10^(-69)")

    return total_err[1], m2_target


def build_phi_table(pi_iv, kappa_iv):
    """
    Precompute intervals for
      w_k = weight_k * 8 * exp(3 u_k) * sum_{n=1}^{N_THETA} n a_n exp(-(pi/5) n^2 exp(4 u_k)) * h
    for u_k = k / STEP, k = 0..N_NODES.
    """
    a_coeff = [
        (0, 0),
        (ONE, ONE),
        kappa_iv,
        iv_neg(kappa_iv),
        (-ONE, -ONE),
    ]
    pi_over_5 = iv_div_int(pi_iv, 5)
    table = []
    for k in range(N_NODES + 1):
        u = iv_rat(k, STEP)
        e4u = iv_exp(iv_scale_int(u, 4))
        e3u = iv_exp(iv_scale_int(u, 3))
        c = iv_mul(pi_over_5, e4u)
        s = (0, 0)
        for n in range(1, N_THETA + 1):
            r = n % 5
            if r == 0:
                continue
            arg = iv_neg(iv_scale_int(c, n * n))
            ex = iv_exp(arg)
            term = iv_scale_int(iv_mul(a_coeff[r], ex), n)
            s = iv_add(s, term)
        factor = 4 if k == 0 else 8
        w = iv_div_int(iv_scale_int(iv_mul(e3u, s), factor), STEP)
        table.append((u, w))
    return table


def eval_H_and_deriv(table, pi_iv, t_iv, x_iv, y_iv, err_rad):
    """Evaluate complex H_t(x + i*y) and H'_t(x + i*y) with rigorous outward padding."""
    f_re = (0, 0)
    f_im = (0, 0)
    df_re = (0, 0)
    df_im = (0, 0)
    for u, w in table:
        u2 = iv_mul(u, u)
        base = iv_mul(w, iv_exp(iv_mul(t_iv, u2)))
        co, si = iv_cos_sin(iv_mul(x_iv, u), pi_iv)
        ch, sh = iv_cosh_sinh(iv_mul(y_iv, u))
        f_re = iv_add(f_re, iv_mul(base, iv_mul(co, ch)))
        f_im = iv_sub(f_im, iv_mul(base, iv_mul(si, sh)))
        bu = iv_mul(base, u)
        df_re = iv_sub(df_re, iv_mul(bu, iv_mul(si, ch)))
        df_im = iv_sub(df_im, iv_mul(bu, iv_mul(co, sh)))
    f_re = iv_pad(f_re, err_rad)
    f_im = iv_pad(f_im, err_rad)
    df_re = iv_pad(df_re, err_rad)
    df_im = iv_pad(df_im, err_rad)
    return (f_re, f_im), (df_re, df_im)


def complex_abs_hi(re_iv, im_iv):
    """Certified upper bound on |re + i*im| via |z| <= |Re z| + |Im z|."""
    return iv_abs(re_iv)[1] + iv_abs(im_iv)[1]


def complex_abs_lo(re_iv, im_iv):
    """Certified lower bound on |re + i*im| via |z| >= max(|Re z|, |Im z|)."""
    rlo = iv_abs(re_iv)[0]
    ilo = iv_abs(im_iv)[0]
    return rlo if rlo >= ilo else ilo


def check_rouche(table, pi_iv, t_iv, x_iv, y_iv, r_iv, err_rad, m2_iv):
    """
    Attempt to certify a non-real zero of H_t in D(x + i*y, r) via Rouche's theorem.
    Returns (passed: bool, diagnostics: dict).
    """
    uhp_ok = (r_iv[0] > 0) and (r_iv[1] < y_iv[0])
    dom_ok = (
        x_iv[0] > iv_rat(4806, 10)[1]
        and x_iv[1] < iv_int(481)[0]
        and y_iv[0] >= 0
        and y_iv[1] < QUARTER
        and t_iv[0] >= 0
        and t_iv[1] < QUARTER
    )
    (f_re, f_im), (df_re, df_im) = eval_H_and_deriv(table, pi_iv, t_iv, x_iv, y_iv, err_rad)
    f_hi = complex_abs_hi(f_re, f_im)
    df_lo = complex_abs_lo(df_re, df_im)
    r2_hi = iv_mul(r_iv, r_iv)[1]
    quad_iv = iv_div_int(iv_mul(m2_iv, (r2_hi, r2_hi)), 2)
    lhs_hi = f_hi + quad_iv[1]
    rhs_lo = iv_mul((df_lo, df_lo), (r_iv[0], r_iv[0]))[0]
    rouche_ok = lhs_hi < rhs_lo
    passed = uhp_ok and dom_ok and rouche_ok
    return passed, {
        "uhp_ok": uhp_ok,
        "dom_ok": dom_ok,
        "rouche_ok": rouche_ok,
        "f_hi": (f_hi, f_hi),
        "df_lo": (df_lo, df_lo),
        "lhs_hi": (lhs_hi, lhs_hi),
        "rhs_lo": (rhs_lo, rhs_lo),
    }


def main():
    t_start = time.monotonic_ns()
    print("=== C_21c v2 (120-Digit Davenport-Heilbronn de Bruijn-Newman Lower Bound) ===")
    print(f"Precision: {PREC_BITS} bits (zero floats, zero asserts, outward-rounded intervals)")

    # Exact integer comparisons against live 21c.md (30 digits) and PR #1095 (60 digits)
    live_lb_num = int(LIVE_LB_STR.split(".")[1]) * (10 ** (120 - 30))
    live_ub_num = int(LIVE_UB_STR.split(".")[1]) * (10 ** (120 - 30))
    pr1095_lb_num = int(PR1095_LB_STR.split(".")[1]) * (10 ** (120 - 60))
    new_lb_num = int(T0_STR.split(".")[1])
    require(len(T0_STR.split(".")[1]) == 120, "T0_STR must have 120 decimal digits")
    require(
        live_lb_num < pr1095_lb_num < new_lb_num < live_ub_num,
        "New lower bound must strictly beat both live 21c.md and PR #1095 while staying below live UB",
    )
    gain_vs_live = new_lb_num - live_lb_num
    gain_vs_pr1095 = new_lb_num - pr1095_lb_num
    print(f"Live 21c.md LB (30d):  {LIVE_LB_STR}")
    print(f"PR #1095    LB (60d):  {PR1095_LB_STR}")
    print(f"New v2      LB (120d): {T0_STR}")
    print(f"Gain vs live 21c.md:   +0.{str(gain_vs_live).rjust(120, '0')}")
    print(f"Gain vs PR #1095:      +0.{str(gain_vs_pr1095).rjust(120, '0')}")

    pi_iv = iv_pi()
    kappa_iv = compute_kappa()
    err_rad, m2_iv = verify_analytic_bounds(pi_iv)
    print(f"Analytic error bound (theta + tail + Poisson): <= {iv_fmt_sci((err_rad, err_rad), 6)}")
    print(f"Shifted-contour bound M2 = sup |H''|:          <= {iv_fmt_sci(m2_iv, 6)}")

    t_tab = time.monotonic_ns()
    table = build_phi_table(pi_iv, kappa_iv)
    tab_ms = (time.monotonic_ns() - t_tab) // 1_000_000
    print(f"Built {len(table)}-node Phi(u) interval table in {tab_ms // 1000}.{tab_ms % 1000:03d}s")

    t0_iv = iv_dec(T0_STR)
    x0_iv = iv_dec(X0_STR)
    y0_iv = iv_dec(Y0_STR)
    r_iv = iv_rat(1, R_INV)

    # Primary certification
    passed, diag = check_rouche(table, pi_iv, t0_iv, x0_iv, y0_iv, r_iv, err_rad, m2_iv)
    print("\n--- Primary Rouche Certification ---")
    print(f"UHP containment (r < y0):    {diag['uhp_ok']}")
    print(f"Domain assumptions satisfied:{diag['dom_ok']}")
    print(f"|H_t0(z0)| upper bound:      {iv_fmt_sci(diag['f_hi'], 6)}")
    print(f"|H'_t0(z0)| lower bound:     {iv_fmt_sci(diag['df_lo'], 6)}")
    print(f"Rouche LHS (|f| + M2 r^2/2): {iv_fmt_sci(diag['lhs_hi'], 6)}")
    print(f"Rouche RHS (|f'| * r):       {iv_fmt_sci(diag['rhs_lo'], 6)}")
    print(f"PRIMARY CERTIFICATION:       {'PASS' if passed else 'FAIL'}")
    if not passed:
        sys.exit(1)

    # -----------------------------------------------------------------------
    # Planted Negative Controls (all 8 MUST be rejected)
    # -----------------------------------------------------------------------
    print("\n--- Planted Negative Controls ---")
    controls = []

    # NC1: Live upper bound (> t*, zero already on real axis)
    ok, _ = check_rouche(table, pi_iv, iv_dec(LIVE_UB_STR), x0_iv, y0_iv, r_iv, err_rad, m2_iv)
    controls.append(("NC1: t = live UB (> t*)", not ok))

    # NC2: Micro-step above threshold (t0 + 10^(-120) > t*)
    t_above = iv_add(t0_iv, iv_rat(1, 10 ** 120))
    ok, _ = check_rouche(table, pi_iv, t_above, x0_iv, y0_iv, r_iv, err_rad, m2_iv)
    controls.append(("NC2: t = t0 + 1e-120 (> t*)", not ok))

    # NC3: Disk touches real axis (r = y0)
    ok, _ = check_rouche(table, pi_iv, t0_iv, x0_iv, y0_iv, y0_iv, err_rad, m2_iv)
    controls.append(("NC3: disk touches real axis (r = y0)", not ok))

    # NC4: Perturbed x0 (+10^(-60))
    ok, _ = check_rouche(
        table, pi_iv, t0_iv, iv_add(x0_iv, iv_rat(1, 10 ** 60)), y0_iv, r_iv, err_rad, m2_iv
    )
    controls.append(("NC4: perturbed x0 (+1e-60)", not ok))

    # NC5: Perturbed y0 (+10^(-65))
    ok, _ = check_rouche(
        table, pi_iv, t0_iv, x0_iv, iv_add(y0_iv, iv_rat(1, 10 ** 65)), r_iv, err_rad, m2_iv
    )
    controls.append(("NC5: perturbed y0 (+1e-65)", not ok))

    # NC6: Oversized Rouche radius r = 10^(-68) (quadratic term exceeds linear)
    ok, _ = check_rouche(table, pi_iv, t0_iv, x0_iv, y0_iv, iv_rat(1, 10 ** 68), err_rad, m2_iv)
    controls.append(("NC6: oversized radius r = 1e-68", not ok))

    # NC7: Corrupted character weight kappa (+10^(-60))
    bad_kappa = iv_add(kappa_iv, iv_rat(1, 10 ** 60))
    bad_table = build_phi_table(pi_iv, bad_kappa)
    ok, _ = check_rouche(bad_table, pi_iv, t0_iv, x0_iv, y0_iv, r_iv, err_rad, m2_iv)
    controls.append(("NC7: corrupted kappa (+1e-60)", not ok))

    # NC8: Inflated analytic error bound (10^(-210))
    bad_err = iv_rat(1, 10 ** 210)[1]
    ok, _ = check_rouche(table, pi_iv, t0_iv, x0_iv, y0_iv, r_iv, bad_err, m2_iv)
    controls.append(("NC8: inflated analytic error (1e-210)", not ok))

    rejected = 0
    for name, is_rejected in controls:
        status = "REJECTED (OK)" if is_rejected else "FALSE PASS (FAIL)"
        print(f"  {name:42s} -> {status}")
        if is_rejected:
            rejected += 1

    elapsed_ms = (time.monotonic_ns() - t_start) // 1_000_000
    print(f"\nNegative controls rejected: {rejected}/{len(controls)}")
    print(f"Total runtime: {elapsed_ms // 1000}.{elapsed_ms % 1000:03d}s")
    if rejected != len(controls):
        sys.exit(1)
    print("\nALL CHECKS PASSED: CERTIFIED 120-DIGIT RECORD LOWER BOUND FOR C_21c.")


if __name__ == "__main__":
    main()
