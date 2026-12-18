#!/usr/bin/env python3
"""Zero-float 100-digit two-sided verifier for Ising perceptron capacity C_80a.

Certifies the exact Krauth-Mezard / Gardner root bracket of width 10^-100:
    alpha_lb = 8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498722 / 10^100
    alpha_ub = 8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498723 / 10^100
with alpha_lb < alpha* < alpha_ub.

Method:
  - Pure Python stdlib int and Fraction arithmetic only (zero floats, zero asserts,
    zero external dependencies).
  - 512-bit outward-rounded integer ball arithmetic (midpoint, radius) for point-center
    Taylor jets + 128-bit outward-rounded integer intervals for rigorous panel remainders.
  - Underflow-free Mills ratio M(x) = Psi(x)/phi(x) alternating asymptotic bracket for x >= 18,
    and backward Taylor-jet Psi(x) table on [0, 20] with 1/2 in Psi(0) self-calibration.
  - Rigorous Mean-Value Theorem (MVT) enclosure around a single base point (q_0, psi_0)
    using exact Gaussian integration-by-parts identities
        I_G3'(s) = -(s / (1 + s^2)) * I_R(s),
        I_G1'(psi) = (1 - I_P(psi)) / 2,
    together with rigorous interval enclosures of I_R'(s) and I_P'(psi) over the full
    parameter envelope.
  - Certifies fixed-point existence by IVT (F(q_lo) > 0 > F(q_hi)) and strict sign of
    G_ising(alpha, q, psi) across the ENTIRE fixed-point box [q_lo, q_hi] x psi(alpha, [q_lo, q_hi]).
  - Refuses 6/6 planted-error negative controls.
"""
from fractions import Fraction as F

BITS = 576
SCALE = 1 << BITS

BITS_REM = 128
SHIFT_REM = BITS - BITS_REM
SCALE_REM = 1 << BITS_REM

ALPHA_LO_STR = (
    "0.83307859973957923368908689326696590805213275026266"
    "44995121153545894613629680905334138135980275498722"
)
ALPHA_HI_STR = (
    "0.83307859973957923368908689326696590805213275026266"
    "44995121153545894613629680905334138135980275498723"
)

Q_LO_L_STR = (
    "0.56394908008456163626046971856729569418844399367478"
    "563950864742519869855852037301684125516649785181680452"
)
Q_HI_L_STR = (
    "0.56394908008456163626046971856729569418844399367478"
    "563950864742519869855852037301684125516649785181680455"
)

Q_LO_H_STR = (
    "0.56394908008456163626046971856729569418844399367478"
    "563950864742519869855852037301684125516649785181688407"
)
Q_HI_H_STR = (
    "0.56394908008456163626046971856729569418844399367478"
    "563950864742519869855852037301684125516649785181688410"
)


# ---------------------------------------------------------------------------
# Exact integer sqrt & 512-bit outward-rounded ball arithmetic (mid, rad)
# ---------------------------------------------------------------------------

def isqrt_exact(n):
    if n < 0:
        raise ValueError("negative sqrt")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    if not (x * x <= n < (x + 1) * (x + 1)):
        raise ValueError("isqrt check failed")
    return x


def iv_frac(fr):
    lo = (fr.numerator << BITS) // fr.denominator
    hi = -(((-fr.numerator) << BITS) // fr.denominator)
    return (lo, hi)


def iv_to_ball(iv):
    m = (iv[0] + iv[1]) >> 1
    r = iv[1] - m
    return (m, r)


def ball_to_iv(b):
    return (b[0] - b[1], b[0] + b[1])


def b_frac(fr):
    return iv_to_ball(iv_frac(fr))


def b_int(k):
    return (k << BITS, 0)


def b_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def b_sub(a, b):
    return (a[0] - b[0], a[1] + b[1])


def b_neg(a):
    return (-a[0], a[1])


def b_mul(a, b):
    if (a[0] == 0 and a[1] == 0) or (b[0] == 0 and b[1] == 0):
        return (0, 0)
    m = (a[0] * b[0]) >> BITS
    e = abs(a[0]) * b[1] + abs(b[0]) * a[1] + a[1] * b[1]
    return (m, (e >> BITS) + 2)


def b_scale_int(a, k):
    return (a[0] * k, a[1] * abs(k))


def b_div_int(a, d):
    if d <= 0:
        raise ValueError("b_div_int requires positive d")
    lo = (a[0] - a[1]) // d
    hi = -((-(a[0] + a[1])) // d)
    m = (lo + hi) >> 1
    return (m, hi - m)


def b_div(a, b):
    blo = b[0] - b[1]
    bhi = b[0] + b[1]
    if blo <= 0 <= bhi:
        raise ValueError("division by zero ball")
    alo = a[0] - a[1]
    ahi = a[0] + a[1]
    cands = []
    for num in (alo, ahi):
        n_sh = num << BITS
        for den in (blo, bhi):
            if den > 0:
                cands.append(n_sh // den)
                cands.append(-((-n_sh) // den))
            else:
                cands.append((-n_sh) // (-den))
                cands.append(-(n_sh // (-den)))
    lo = min(cands)
    hi = max(cands)
    m = (lo + hi) >> 1
    return (m, hi - m)


def b_sqrt(a):
    alo = a[0] - a[1]
    ahi = a[0] + a[1]
    if alo < 0:
        raise ValueError("sqrt of negative ball")
    lo = isqrt_exact(alo << BITS)
    hi_in = ahi << BITS
    hi = isqrt_exact(hi_in)
    if hi * hi < hi_in:
        hi += 1
    m = (lo + hi) >> 1
    return (m, hi - m)


def b_hull(a, b):
    alo, ahi = a[0] - a[1], a[0] + a[1]
    blo, bhi = b[0] - b[1], b[0] + b[1]
    lo = alo if alo < blo else blo
    hi = ahi if ahi > bhi else bhi
    m = (lo + hi) >> 1
    return (m, hi - m)


# ---------------------------------------------------------------------------
# 128-bit outward-rounded interval arithmetic for rigorous Taylor remainders
# ---------------------------------------------------------------------------

def iv_to_rem(iv):
    return (iv[0] >> SHIFT_REM, -((-iv[1]) >> SHIFT_REM))


def b_to_rem(b):
    return ((b[0] - b[1]) >> SHIFT_REM, -((-(b[0] + b[1])) >> SHIFT_REM))


def rem_to_ball(rv):
    return iv_to_ball((rv[0] << SHIFT_REM, rv[1] << SHIFT_REM))


def r_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def r_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def r_neg(a):
    return (-a[1], -a[0])


def r_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    lo = min(p0, p1, p2, p3) >> BITS_REM
    hi = -((-max(p0, p1, p2, p3)) >> BITS_REM)
    return (lo, hi)


def r_div(a, b):
    if b[0] <= 0 <= b[1]:
        raise ValueError("r_div by zero")
    cands = []
    for num in (a[0], a[1]):
        n_sh = num << BITS_REM
        for den in (b[0], b[1]):
            if den > 0:
                cands.append(n_sh // den)
                cands.append(-((-n_sh) // den))
            else:
                cands.append((-n_sh) // (-den))
                cands.append(-(n_sh // (-den)))
    return (min(cands), max(cands))


def r_div_int(a, d):
    return (a[0] // d, -((-a[1]) // d))


def r_conv(a_list, b_list, k):
    acc_lo = 0
    acc_hi = 0
    for j in range(k + 1):
        a0, a1 = a_list[j]
        b0, b1 = b_list[k - j]
        p0 = a0 * b0
        p1 = a0 * b1
        p2 = a1 * b0
        p3 = a1 * b1
        acc_lo += min(p0, p1, p2, p3)
        acc_hi += max(p0, p1, p2, p3)
    return (acc_lo >> BITS_REM, -((-acc_hi) >> BITS_REM))


# ---------------------------------------------------------------------------
# Elementary functions & Gaussian tail Psi(x) / Mills ratio M(x)
# ---------------------------------------------------------------------------

def iv_atan_inv(m):
    m2 = m * m
    pow_m = m
    lo = 0
    hi = 0
    k = 0
    while True:
        denom = (2 * k + 1) * pow_m
        t_lo = SCALE // denom
        t_hi = -((-SCALE) // denom)
        if t_lo == 0:
            if k % 2 == 0:
                hi += 1
            else:
                lo -= 1
            break
        if k % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        pow_m *= m2
        k += 1
    return (lo, hi)


def b_pi():
    a5 = iv_atan_inv(5)
    a239 = iv_atan_inv(239)
    return iv_to_ball((16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0]))


def b_ln2():
    lo = 0
    hi = 0
    pow3 = 3
    k = 0
    while True:
        denom = (2 * k + 1) * pow3
        t_lo = (2 * SCALE) // denom
        t_hi = -((-(2 * SCALE)) // denom)
        if t_lo == 0:
            hi += 2
            break
        lo += t_lo
        hi += t_hi
        pow3 *= 9
        k += 1
    return iv_to_ball((lo, hi))


def b_exp_neg(x):
    xlo = x[0] - x[1]
    xhi = x[0] + x[1]
    if xlo < 0:
        raise ValueError("b_exp_neg requires x >= 0")
    m = 0
    hi_cur = xhi
    while hi_cur > (SCALE >> 3):
        hi_cur = (hi_cur + 1) >> 1
        m += 1
    y_lo = xlo >> m
    y_hi = (xhi + (1 << m) - 1) >> m

    def exp_pt(yp):
        t_lo = SCALE
        t_hi = SCALE
        s_lo = SCALE
        s_hi = SCALE
        k = 1
        while True:
            t_lo = (t_lo * yp) // (k * SCALE)
            t_hi = -((-t_hi * yp) // (k * SCALE))
            if t_lo == 0:
                if k % 2 == 0:
                    s_hi += 2
                else:
                    s_lo -= 2
                break
            if k % 2 == 0:
                s_lo += t_lo
                s_hi += t_hi
            else:
                s_lo -= t_hi
                s_hi -= t_lo
            k += 1
        return (s_lo, s_hi)

    e_hi = exp_pt(y_hi)
    e_lo = exp_pt(y_lo)
    res = iv_to_ball((e_hi[0], e_lo[1]))
    for _ in range(m):
        res = b_mul(res, res)
    return res


def b_ln(x, ln2_b):
    xlo = x[0] - x[1]
    xhi = x[0] + x[1]
    if xlo <= 0:
        raise ValueError("b_ln of nonpositive ball")

    def ln_pt(xp):
        e = 0
        y_lo = xp
        y_hi = xp
        three_half = (3 * SCALE) >> 1
        three_qtr = (3 * SCALE) >> 2
        while y_hi > three_half:
            y_lo = y_lo >> 1
            y_hi = (y_hi + 1) >> 1
            e += 1
        while y_lo < three_qtr:
            y_lo = y_lo << 1
            y_hi = y_hi << 1
            e -= 1
        yb = iv_to_ball((y_lo, y_hi))
        one = (SCALE, 0)
        u = b_div(b_sub(yb, one), b_add(yb, one))
        u2 = b_mul(u, u)
        pwr = u
        acc = (0, 0)
        k = 0
        while True:
            denom = 2 * k + 1
            t = b_div_int((2 * pwr[0], 2 * pwr[1]), denom)
            acc = b_add(acc, t)
            pwr = b_mul(pwr, u2)
            if abs(pwr[0]) + pwr[1] <= 4:
                break
            k += 1
        tail_mag = 3 * (abs(pwr[0]) + pwr[1]) + 4
        acc = (acc[0], acc[1] + tail_mag)
        return b_add(acc, b_scale_int(ln2_b, e))

    l1 = ball_to_iv(ln_pt(xlo))
    l2 = ball_to_iv(ln_pt(xhi))
    return iv_to_ball((l1[0], l2[1]))


def phi_b(x, inv_sqrt2pi):
    x2_half = b_div_int(b_mul(x, x), 2)
    lo = x2_half[0] - x2_half[1]
    hi = x2_half[0] + x2_half[1]
    if lo < 0:
        lo = 0
        if hi & 1:
            hi += 1
    return b_mul(inv_sqrt2pi, b_exp_neg(iv_to_ball((lo, hi))))


def mills_asymp_b(x_b, max_terms=160):
    """Exact alternating asymptotic bracket for Mills ratio M(x) = Psi(x)/phi(x), x > 0.

    For any even m >= 0:
        S_m - (2m+1)!!/x^(2m+2) < x * M(x) < S_m,
    where S_m = sum_{k=0}^m (-1)^k (2k-1)!! / x^(2k).
    """
    x_lo = x_b[0] - x_b[1]
    if x_lo <= 0:
        raise ValueError("mills_asymp_b requires x > 0")
    inv_x = b_div((SCALE, 0), x_b)
    inv_x2 = b_mul(inv_x, inv_x)
    x_int = x_lo >> BITS
    m_terms = min(max_terms, (x_int * x_int) // 2)
    if m_terms % 2 == 1:
        m_terms -= 1
    acc = (SCALE, 0)
    term = (SCALE, 0)
    for k in range(1, m_terms + 1):
        term = b_mul(b_scale_int(term, 2 * k - 1), inv_x2)
        if k % 2 == 1:
            acc = b_sub(acc, term)
        else:
            acc = b_add(acc, term)
    nxt = b_mul(b_scale_int(term, 2 * m_terms + 1), inv_x2)
    nxt_hi = nxt[0] + nxt[1]
    alo, ahi = ball_to_iv(acc)
    acc = iv_to_ball((alo - nxt_hi, ahi))
    return b_mul(inv_x, acc)


def psi_asymp_b(x_b, inv_sqrt2pi, max_terms=160):
    return b_mul(phi_b(x_b, inv_sqrt2pi), mills_asymp_b(x_b, max_terms=max_terms))


def phi_rem_jet(dom_r, phi_dom_r, order):
    """Build 128-bit interval enclosure of Taylor coeffs a_k = phi^(k)(z)/k! over dom_r."""
    ad = [None] * (order + 1)
    ad[0] = phi_dom_r
    ad[1] = r_neg(r_mul(dom_r, ad[0]))
    for k in range(1, order):
        ad[k + 1] = r_div_int(r_neg(r_add(r_mul(dom_r, ad[k]), ad[k - 1])), k + 1)
    return ad


def build_psi_table(x_max_int, step_den, inv_sqrt2pi, order=68):
    """Build rigorous table of Psi(j / step_den) for j = 0 .. x_max_int * step_den.

    Integrates Psi'(x) = -phi(x) backward from x_max_int using order-68 Taylor jets
    with rigorous 128-bit interval remainders, and self-checks 1/2 in Psi(0).
    """
    n_pos = x_max_int * step_den
    r_b = b_frac(F(1, 2 * step_den))
    r_pows = [(SCALE, 0)]
    for _ in range(order + 2):
        r_pows.append(b_mul(r_pows[-1], r_b))
    even_w = [b_div_int(b_scale_int(r_pows[k + 1], 2), k + 1) for k in range(order + 1)]

    psi_pos = [None] * (n_pos + 1)
    psi_pos[n_pos] = psi_asymp_b(b_int(x_max_int), inv_sqrt2pi)

    for j in range(n_pos, 0, -1):
        c_b = b_frac(F(2 * j - 1, 2 * step_den))
        dom_lo_iv = iv_frac(F(j - 1, step_den))
        dom_hi_iv = iv_frac(F(j, step_den))
        dom_iv = (dom_lo_iv[0], dom_hi_iv[1])

        # Center Taylor jet of phi at c_b
        am = [0] * (order + 1)
        ar = [0] * (order + 1)
        a0 = phi_b(c_b, inv_sqrt2pi)
        a1 = b_neg(b_mul(c_b, a0))
        am[0], ar[0] = a0
        am[1], ar[1] = a1
        cm, cr = c_b
        for k in range(1, order):
            pm = (cm * am[k]) >> BITS
            pe = ((abs(cm) * ar[k] + abs(am[k]) * cr + cr * ar[k]) >> BITS) + 2
            am[k + 1], ar[k + 1] = b_div_int((-pm - am[k - 1], pe + ar[k - 1]), k + 1)

        integ = (0, 0)
        for k in range(0, order, 2):
            integ = b_add(integ, b_mul((am[k], ar[k]), even_w[k]))

        # Rigorous interval remainder over dom_iv (phi is decreasing on [0, infty))
        # Scale out phi_max = phi(dom_lo) so 128-bit ad never underflows at large x
        p_lo = phi_b((dom_lo_iv[0], 0), inv_sqrt2pi)
        phi_max_b = (p_lo[0] + p_lo[1], 0)
        ad = phi_rem_jet(iv_to_rem(dom_iv), (0, SCALE_REM), order)
        rem_b = b_mul(rem_to_ball(ad[order]), b_mul(phi_max_b, even_w[order]))
        psi_pos[j - 1] = b_add(psi_pos[j], b_add(integ, rem_b))

    half = SCALE >> 1
    p0_lo, p0_hi = ball_to_iv(psi_pos[0])
    if not (p0_lo <= half <= p0_hi):
        raise ValueError("Psi(0) self-check failed: 1/2 not enclosed")
    return psi_pos


def eval_psi_at(x_b, step_den, psi_pos, inv_sqrt2pi, order=48):
    """Rigorous enclosure of Psi(x) for point-like ball x_b."""
    x_lo, x_hi = ball_to_iv(x_b)
    if x_hi < 0:
        p = eval_psi_at(b_neg(x_b), step_den, psi_pos, inv_sqrt2pi, order=order)
        return b_sub((SCALE, 0), p)
    if x_lo < 0:
        raise ValueError("eval_psi_at straddles zero")
    j = (x_b[0] * step_den + (SCALE >> 1)) >> BITS
    if j >= len(psi_pos):
        return psi_asymp_b(x_b, inv_sqrt2pi)
    x0 = b_frac(F(j, step_den))
    dx = b_sub(x_b, x0)

    am = [0] * (order + 1)
    ar = [0] * (order + 1)
    a0 = phi_b(x0, inv_sqrt2pi)
    a1 = b_neg(b_mul(x0, a0))
    am[0], ar[0] = a0
    am[1], ar[1] = a1
    xm, xr = x0
    for k in range(1, order):
        pm = (xm * am[k]) >> BITS
        pe = ((abs(xm) * ar[k] + abs(am[k]) * xr + xr * ar[k]) >> BITS) + 2
        am[k + 1], ar[k + 1] = b_div_int((-pm - am[k - 1], pe + ar[k - 1]), k + 1)

    acc = psi_pos[j]
    dx_pow = dx
    for k in range(order):
        term = b_div_int(b_mul((am[k], ar[k]), dx_pow), k + 1)
        acc = b_sub(acc, term)
        dx_pow = b_mul(dx_pow, dx)

    # Rigorous interval remainder over hull(x0, x_b) with phi_max scaled out
    dom_b = b_hull(x0, x_b)
    d_lo, d_hi = ball_to_iv(dom_b)
    p_lo = phi_b((d_lo, 0), inv_sqrt2pi)
    phi_max_b = (p_lo[0] + p_lo[1], 0)
    ad = phi_rem_jet(iv_to_rem((d_lo, d_hi)), (0, SCALE_REM), order)
    rem = b_div_int(b_mul(rem_to_ball(ad[order]), b_mul(phi_max_b, dx_pow)), order + 1)
    return b_sub(acc, rem)


def eval_E_and_lnPsi(x_b, step_den, psi_pos, inv_sqrt2pi, ln2_b, half_ln2pi_b, order=48):
    """Rigorous (E(x), ln(Psi(x))) without underflow for any point-like ball x_b."""
    if (x_b[0] - x_b[1]) >= (18 << BITS):
        m_b = mills_asymp_b(x_b)
        e_b = b_div((SCALE, 0), m_b)
        x2_half = b_div_int(b_mul(x_b, x_b), 2)
        ln_psi = b_sub(b_sub(b_ln(m_b, ln2_b), x2_half), half_ln2pi_b)
        return e_b, ln_psi
    psi_c = eval_psi_at(x_b, step_den, psi_pos, inv_sqrt2pi, order=order)
    e_b = b_div(phi_b(x_b, inv_sqrt2pi), psi_c)
    ln_psi = b_ln(psi_c, ln2_b)
    return e_b, ln_psi


# ---------------------------------------------------------------------------
# High-precision rigorous integrators for (I_R, I_G3) and (I_P, I_G1)
# ---------------------------------------------------------------------------

def adaptive_order(z_abs_int, base_digs, digs_per_ord_num, digs_per_ord_den, max_order, min_order=16):
    # phi(z) contributes ~0.2171 * z^2 decimal digits of decay
    rem_digs = base_digs - (217 * z_abs_int * z_abs_int) // 1000
    if rem_digs < min_order:
        return min_order
    ord_val = (rem_digs * digs_per_ord_den) // digs_per_ord_num + 2
    if ord_val % 2 == 1:
        ord_val += 1
    if ord_val < min_order:
        return min_order
    if ord_val > max_order:
        return max_order
    return ord_val


def integrate_R_and_G3(s_b, psi_pos, step_den_psi, inv_sqrt2pi, ln2_b, half_ln2pi_b, L=24, p_den=12, max_order=68, refine_pos=True):
    """Rigorous enclosure of I_R(s) = int E(sz)^2 phi(z) dz and I_G3(s) = int ln(Psi(sz)) phi(z) dz."""
    # Verify s in [1, 3/2] for analytic tail bounds
    s_lo, s_hi = ball_to_iv(s_b)
    if s_lo < SCALE or s_hi > ((3 * SCALE) >> 1):
        raise ValueError("s out of tail-bound range [1, 3/2]")

    s_r = b_to_rem(s_b)
    one_r = (SCALE_REM, SCALE_REM)

    def make_even_w(pd, mo):
        r_b = b_frac(F(1, 2 * pd))
        r_pows = [(SCALE, 0)]
        for _ in range(mo + 2):
            r_pows.append(b_mul(r_pows[-1], r_b))
        return [b_div_int(b_scale_int(r_pows[k + 1], 2), k + 1) for k in range(mo + 1)]

    even_w_base = make_even_w(p_den, max_order)
    p_den_fine = 20
    max_order_fine = max_order + 4 if refine_pos else max_order
    even_w_fine = make_even_w(p_den_fine, max_order_fine) if refine_pos else even_w_base

    # Build panel list: fine grid on [-2, 4] when refine_pos=True, base grid elsewhere
    panels = []
    if refine_pos and L >= 4:
        for idx in range(-L * p_den, -2 * p_den):
            panels.append((idx, p_den, even_w_base, max_order))
        for idx in range(-2 * p_den_fine, 4 * p_den_fine):
            panels.append((idx, p_den_fine, even_w_fine, max_order_fine))
        for idx in range(4 * p_den, L * p_den):
            panels.append((idx, p_den, even_w_base, max_order))
    else:
        for idx in range(-L * p_den, L * p_den):
            panels.append((idx, p_den, even_w_base, max_order))

    tot_R = (0, 0)
    tot_G3 = (0, 0)
    for idx, pd, even_w, mo in panels:
        c_num = 2 * idx + 1
        c_den = 2 * pd
        c_b = b_frac(F(c_num, c_den))
        dom_lo_iv = iv_frac(F(idx, pd))
        dom_hi_iv = iv_frac(F(idx + 1, pd))
        dom_iv = (dom_lo_iv[0], dom_hi_iv[1])

        z_abs = abs(c_num) // c_den
        order = adaptive_order(z_abs, 126, 15, 10, mo, min_order=16)

        # Center jet of phi(z)
        am = [0] * (order + 1)
        ar = [0] * (order + 1)
        a0 = phi_b(c_b, inv_sqrt2pi)
        a1 = b_neg(b_mul(c_b, a0))
        am[0], ar[0] = a0
        am[1], ar[1] = a1
        cm, cr = c_b
        for k in range(1, order):
            pm = (cm * am[k]) >> BITS
            pe = ((abs(cm) * ar[k] + abs(am[k]) * cr + cr * ar[k]) >> BITS) + 2
            am[k + 1], ar[k + 1] = b_div_int((-pm - am[k - 1], pe + ar[k - 1]), k + 1)

        # Center jet of E(sz): E'(z) = s * E(z) * (E(z) - sz)
        x_c = b_mul(s_b, c_b)
        e0, l0 = eval_E_and_lnPsi(x_c, step_den_psi, psi_pos, inv_sqrt2pi, ln2_b, half_ln2pi_b, order=64)
        em = [0] * (order + 1)
        er = [0] * (order + 1)
        um = [0] * (order + 1)
        ur = [0] * (order + 1)
        em[0], er[0] = e0
        um[0], ur[0] = b_sub(e0, x_c)
        for k in range(order):
            acc_m = 0
            acc_e = 0
            for j in range(k + 1):
                mj = em[j]
                rj = er[j]
                nk = um[k - j]
                sk = ur[k - j]
                acc_m += mj * nk
                acc_e += abs(mj) * sk + abs(nk) * rj + rj * sk
            cb = (acc_m >> BITS, (acc_e >> BITS) + 2)
            ek1 = b_div_int(b_mul(s_b, cb), k + 1)
            em[k + 1], er[k + 1] = ek1
            if k == 0:
                um[1], ur[1] = b_sub(ek1, s_b)
            else:
                um[k + 1], ur[k + 1] = ek1

        qm = [0] * (order + 1)
        qr = [0] * (order + 1)
        for k in range(order):
            acc_m = 0
            acc_e = 0
            for j in range(k + 1):
                mj = em[j]
                rj = er[j]
                nk = em[k - j]
                sk = er[k - j]
                acc_m += mj * nk
                acc_e += abs(mj) * sk + abs(nk) * rj + rj * sk
            qm[k] = acc_m >> BITS
            qr[k] = (acc_e >> BITS) + 2

        lm = [0] * (order + 1)
        lr = [0] * (order + 1)
        lm[0], lr[0] = l0
        for k in range(order):
            lm[k + 1], lr[k + 1] = b_div_int(b_neg(b_mul(s_b, (em[k], er[k]))), k + 1)

        pR = (0, 0)
        pG = (0, 0)
        for k in range(0, order, 2):
            crm = 0
            cre = 0
            cgm = 0
            cge = 0
            for j in range(k + 1):
                ak = am[k - j]
                rak = ar[k - j]
                crm += qm[j] * ak
                cre += abs(qm[j]) * rak + abs(ak) * qr[j] + qr[j] * rak
                cgm += lm[j] * ak
                cge += abs(lm[j]) * rak + abs(ak) * lr[j] + lr[j] * rak
            pR = b_add(pR, b_mul((crm >> BITS, (cre >> BITS) + 2), even_w[k]))
            pG = b_add(pG, b_mul((cgm >> BITS, (cge >> BITS) + 2), even_w[k]))

        # Rigorous 128-bit interval remainder over dom_iv
        # E(x) is strictly increasing, ln(Psi(x)) is strictly decreasing
        x_lo = b_mul(s_b, (dom_iv[0], 0))
        x_hi = b_mul(s_b, (dom_iv[1], 0))
        e_lo, l_hi = eval_E_and_lnPsi(x_lo, step_den_psi, psi_pos, inv_sqrt2pi, ln2_b, half_ln2pi_b, order=52)
        e_hi, l_lo = eval_E_and_lnPsi(x_hi, step_den_psi, psi_pos, inv_sqrt2pi, ln2_b, half_ln2pi_b, order=52)
        ed0 = iv_to_rem((e_lo[0] - e_lo[1], e_hi[0] + e_hi[1]))
        ld0 = iv_to_rem((l_lo[0] - l_lo[1], l_hi[0] + l_hi[1]))

        # Scale out phi_max on dom_iv so 128-bit ad never underflows at large |z|
        p1 = phi_b((dom_iv[0], 0), inv_sqrt2pi)
        p2 = phi_b((dom_iv[1], 0), inv_sqrt2pi)
        if dom_iv[0] >= 0:
            phi_max_b = (p1[0] + p1[1], 0)
        elif dom_iv[1] <= 0:
            phi_max_b = (p2[0] + p2[1], 0)
        else:
            phi_max_b = (inv_sqrt2pi[0] + inv_sqrt2pi[1], 0)

        dom_r = iv_to_rem(dom_iv)
        ad = phi_rem_jet(dom_r, (0, SCALE_REM), order)

        ed = [None] * (order + 1)
        ed[0] = ed0
        if idx >= 2 * pd:
            # Exact Mills-integral majorant for z >= 2:
            # M(x) = int_0^infty exp(-xt - t^2/2) dt => |M^(k)(x)/k!| <= 1/x^(k+1),
            # hence by Leibniz on M*E = 1: |E^(k)(sz)/(k! dz^k)| <= E_max * c * (c+1)^(k-1) / z_lo^k
            z_lo_r = (dom_r[0], dom_r[0])
            x_min_r = r_mul(s_r, z_lo_r)
            e_max_r = (ed0[1], ed0[1])
            c_max_r = r_div(e_max_r, x_min_r)
            ratio_r = r_div(r_add(c_max_r, one_r), z_lo_r)
            b_cur = r_div(r_mul(e_max_r, c_max_r), z_lo_r)[1]
            for k in range(1, order + 1):
                ed[k] = (-b_cur, b_cur)
                b_cur = -((-(b_cur * ratio_r[1])) >> BITS_REM)
        else:
            ud = [None] * (order + 1)
            x_dom_r = r_mul(s_r, dom_r)
            ud[0] = r_sub(ed0, x_dom_r)
            for k in range(order):
                cv = r_conv(ed, ud, k)
                ek1 = r_div_int(r_mul(s_r, cv), k + 1)
                ed[k + 1] = ek1
                if k == 0:
                    ud[1] = r_sub(ek1, s_r)
                else:
                    ud[k + 1] = ek1

        qd = [r_conv(ed, ed, k) for k in range(order + 1)]
        elld = [None] * (order + 1)
        elld[0] = ld0
        for k in range(order):
            elld[k + 1] = r_div_int(r_neg(r_mul(s_r, ed[k])), k + 1)

        rem_r = r_conv(qd, ad, order)
        rem_g = r_conv(elld, ad, order)
        scale_rem_b = b_mul(phi_max_b, even_w[order])
        pR = b_add(pR, b_mul(rem_to_ball(rem_r), scale_rem_b))
        pG = b_add(pG, b_mul(rem_to_ball(rem_g), scale_rem_b))
        tot_R = b_add(tot_R, pR)
        tot_G3 = b_add(tot_G3, pG)

    # Analytic tails for |z| >= L (L = 24 -> phi(24) < 10^-125):
    # I_R tail in [0, (4*L + 2)*phi(L)]; I_G3 tail in [-(2*L + 2)*phi(L), 0]
    ph_L = phi_b(b_int(L), inv_sqrt2pi)
    ph_L_hi = ph_L[0] + ph_L[1]
    tR_hi = (4 * L + 2) * ph_L_hi
    tG_hi = (2 * L + 2) * ph_L_hi
    r_lo, r_hi = ball_to_iv(tot_R)
    g_lo, g_hi = ball_to_iv(tot_G3)
    return iv_to_ball((r_lo, r_hi + tR_hi)), iv_to_ball((g_lo - tG_hi, g_hi))


def integrate_P_and_G1(psi_b, inv_sqrt2pi, ln2_b, L=24, p_den=10, max_order=92):
    """Rigorous enclosure of I_P(psi) = 2 int_0^infty tanh^2(sqrt(psi) z) phi(z) dz
    and I_G1(psi) = 2 int_0^infty ln(2 cosh(sqrt(psi) z)) phi(z) dz."""
    sp = b_sqrt(psi_b)
    sp_lo, sp_hi = ball_to_iv(sp)
    if sp_lo <= 0 or sp_hi > (2 << BITS):
        raise ValueError("sqrt(psi) out of tail-bound range (0, 2]")

    r_b = b_frac(F(1, 2 * p_den))
    r_pows = [(SCALE, 0)]
    for _ in range(max_order + 2):
        r_pows.append(b_mul(r_pows[-1], r_b))
    even_w = [b_div_int(b_scale_int(r_pows[k + 1], 2), k + 1) for k in range(max_order + 1)]
    one = (SCALE, 0)
    one_r = (SCALE_REM, SCALE_REM)
    sp_r = b_to_rem(sp)

    def tanh_l2c(u):
        e2u = b_exp_neg(b_scale_int(u, 2))
        th = b_div(b_sub(one, e2u), b_add(one, e2u))
        l2c = b_add(u, b_ln(b_add(one, e2u), ln2_b))
        return th, l2c

    tot_P = (0, 0)
    tot_G1 = (0, 0)
    for idx in range(0, L * p_den):
        c_num = 2 * idx + 1
        c_den = 2 * p_den
        c_b = b_frac(F(c_num, c_den))
        dom_lo_iv = iv_frac(F(idx, p_den))
        dom_hi_iv = iv_frac(F(idx + 1, p_den))
        dom_iv = (dom_lo_iv[0], dom_hi_iv[1])

        z_abs = c_num // c_den
        order = adaptive_order(z_abs, 126, 14, 10, max_order, min_order=16)

        am = [0] * (order + 1)
        ar = [0] * (order + 1)
        a0 = phi_b(c_b, inv_sqrt2pi)
        a1 = b_neg(b_mul(c_b, a0))
        am[0], ar[0] = a0
        am[1], ar[1] = a1
        cm, cr = c_b
        for k in range(1, order):
            pm = (cm * am[k]) >> BITS
            pe = ((abs(cm) * ar[k] + abs(am[k]) * cr + cr * ar[k]) >> BITS) + 2
            am[k + 1], ar[k + 1] = b_div_int((-pm - am[k - 1], pe + ar[k - 1]), k + 1)

        u_c = b_mul(sp, c_b)
        t0, g0 = tanh_l2c(u_c)
        tm = [0] * (order + 1)
        tr = [0] * (order + 1)
        tsqm = [0] * (order + 1)
        tsqr = [0] * (order + 1)
        tm[0], tr[0] = t0
        t0sq = b_mul(t0, t0)
        tsqm[0], tsqr[0] = t0sq
        tm[1], tr[1] = b_mul(sp, b_sub(one, t0sq))
        for k in range(1, order):
            acc_m = 0
            acc_e = 0
            for j in range(k + 1):
                mj = tm[j]
                rj = tr[j]
                nk = tm[k - j]
                sk = tr[k - j]
                acc_m += mj * nk
                acc_e += abs(mj) * sk + abs(nk) * rj + rj * sk
            sq = (acc_m >> BITS, (acc_e >> BITS) + 2)
            tsqm[k], tsqr[k] = sq
            tm[k + 1], tr[k + 1] = b_div_int(b_neg(b_mul(sp, sq)), k + 1)

        gm = [0] * (order + 1)
        gr = [0] * (order + 1)
        gm[0], gr[0] = g0
        for k in range(order):
            gm[k + 1], gr[k + 1] = b_div_int(b_mul(sp, (tm[k], tr[k])), k + 1)

        pP = (0, 0)
        pG = (0, 0)
        for k in range(0, order, 2):
            cpm = 0
            cpe = 0
            cgm = 0
            cge = 0
            for j in range(k + 1):
                ak = am[k - j]
                rak = ar[k - j]
                cpm += tsqm[j] * ak
                cpe += abs(tsqm[j]) * rak + abs(ak) * tsqr[j] + tsqr[j] * rak
                cgm += gm[j] * ak
                cge += abs(gm[j]) * rak + abs(ak) * gr[j] + gr[j] * rak
            pP = b_add(pP, b_mul((cpm >> BITS, (cpe >> BITS) + 2), even_w[k]))
            pG = b_add(pG, b_mul((cgm >> BITS, (cge >> BITS) + 2), even_w[k]))

        # Rigorous 128-bit interval remainder over dom_iv (T, g increasing; phi decreasing)
        u_lo = b_mul(sp, (dom_iv[0], 0))
        u_hi = b_mul(sp, (dom_iv[1], 0))
        t_lo, g_lo = tanh_l2c(u_lo)
        t_hi, g_hi = tanh_l2c(u_hi)
        td0 = iv_to_rem((t_lo[0] - t_lo[1], t_hi[0] + t_hi[1]))
        gd0 = iv_to_rem((g_lo[0] - g_lo[1], g_hi[0] + g_hi[1]))

        # Scale out phi_max = phi(dom_lo) so 128-bit ad never underflows at large z
        p2 = phi_b((dom_iv[0], 0), inv_sqrt2pi)
        phi_max_b = (p2[0] + p2[1], 0)
        ad = phi_rem_jet(iv_to_rem(dom_iv), (0, SCALE_REM), order)

        td = [None] * (order + 1)
        tsqd = [None] * (order + 1)
        td[0] = td0
        tsqd[0] = r_mul(td0, td0)
        td[1] = r_mul(sp_r, r_sub(one_r, tsqd[0]))
        for k in range(1, order):
            sq = r_conv(td, td, k)
            tsqd[k] = sq
            td[k + 1] = r_div_int(r_neg(r_mul(sp_r, sq)), k + 1)
        tsqd[order] = r_conv(td, td, order)

        gd = [None] * (order + 1)
        gd[0] = gd0
        for k in range(order):
            gd[k + 1] = r_div_int(r_mul(sp_r, td[k]), k + 1)

        rem_p = r_conv(tsqd, ad, order)
        rem_g = r_conv(gd, ad, order)
        scale_rem_b = b_mul(phi_max_b, even_w[order])
        pP = b_add(pP, b_mul(rem_to_ball(rem_p), scale_rem_b))
        pG = b_add(pG, b_mul(rem_to_ball(rem_g), scale_rem_b))
        tot_P = b_add(tot_P, pP)
        tot_G1 = b_add(tot_G1, pG)

    ph_L = phi_b(b_int(L), inv_sqrt2pi)
    ph_L_hi = ph_L[0] + ph_L[1]
    tot_P = b_scale_int(tot_P, 2)
    tot_G1 = b_scale_int(tot_G1, 2)
    p_lo, p_hi = ball_to_iv(tot_P)
    g_lo, g_hi = ball_to_iv(tot_G1)
    return iv_to_ball((p_lo, p_hi + 2 * ph_L_hi)), iv_to_ball((g_lo, g_hi + 6 * ph_L_hi))


# ---------------------------------------------------------------------------
# Coarse 128-bit rigorous derivative enclosures for MVT: I_R'(s) and I_P'(psi)
# ---------------------------------------------------------------------------

def integrate_dR_coarse(s_env_b, psi_pos, step_den_psi, inv_sqrt2pi, ln2_b, half_ln2pi_b, L=12, p_den=4, order=16):
    """Rigorous enclosure of I_R'(s) = 2 int z E(sz)^2 (E(sz) - sz) phi(z) dz over s in s_env_b."""
    s_lo, s_hi = ball_to_iv(s_env_b)
    if s_lo < SCALE or s_hi > ((3 * SCALE) >> 1):
        raise ValueError("s_env out of [1, 3/2]")
    s_r = b_to_rem(s_env_b)
    r_r = iv_to_rem(iv_frac(F(1, 2 * p_den)))
    r_pows = [(SCALE_REM, SCALE_REM)]
    for _ in range(order + 2):
        r_pows.append(r_mul(r_pows[-1], r_r))
    even_w = [r_div_int((2 * r_pows[k + 1][0], 2 * r_pows[k + 1][1]), k + 1) for k in range(order + 1)]
    one_r = (SCALE_REM, SCALE_REM)

    tot = (0, 0)
    for idx in range(-L * p_den, L * p_den):
        c_iv = iv_frac(F(2 * idx + 1, 2 * p_den))
        dom_iv = (iv_frac(F(idx, p_den))[0], iv_frac(F(idx + 1, p_den))[1])
        c_r = iv_to_rem(c_iv)
        dom_r = iv_to_rem(dom_iv)

        # Center jet at c_r (for s in s_r)
        # Note: since s_env_b has width ~10^-100, s_r is a ~128-bit point-like interval!
        a0_b = phi_b(iv_to_ball(c_iv), inv_sqrt2pi)
        a_j = phi_rem_jet(c_r, b_to_rem(a0_b), order)
        x_c_b = b_mul(s_env_b, iv_to_ball(c_iv))
        # Evaluate E(x_c) across x_c_b using monotonicity of E
        xc_lo, xc_hi = ball_to_iv(x_c_b)
        ec_lo, _ = eval_E_and_lnPsi((xc_lo, 0), step_den_psi, psi_pos, inv_sqrt2pi, ln2_b, half_ln2pi_b, order=48)
        ec_hi, _ = eval_E_and_lnPsi((xc_hi, 0), step_den_psi, psi_pos, inv_sqrt2pi, ln2_b, half_ln2pi_b, order=48)
        e_j = [None] * (order + 1)
        u_j = [None] * (order + 1)
        e_j[0] = iv_to_rem((ec_lo[0] - ec_lo[1], ec_hi[0] + ec_hi[1]))
        u_j[0] = r_sub(e_j[0], r_mul(s_r, c_r))
        for k in range(order):
            ek1 = r_div_int(r_mul(s_r, r_conv(e_j, u_j, k)), k + 1)
            e_j[k + 1] = ek1
            u_j[k + 1] = r_sub(ek1, s_r) if k == 0 else ek1
        q_j = [r_conv(e_j, e_j, k) for k in range(order + 1)]
        # h(z) = E(sz)^2 * (E(sz) - sz) = q * u
        h_j = [r_conv(q_j, u_j, k) for k in range(order + 1)]
        # z * phi(z): (z*a)_0 = c*a_0, (z*a)_k = c*a_k + a_{k-1}
        za_j = [None] * (order + 1)
        za_j[0] = r_mul(c_r, a_j[0])
        for k in range(1, order + 1):
            za_j[k] = r_add(r_mul(c_r, a_j[k]), a_j[k - 1])

        panel = (0, 0)
        for k in range(0, order, 2):
            panel = r_add(panel, r_mul(r_conv(h_j, za_j, k), even_w[k]))

        # Remainder over dom_r
        xd_lo_b = b_mul(s_env_b, (dom_iv[0], 0))
        xd_hi_b = b_mul(s_env_b, (dom_iv[1], 0))
        ed_lo, _ = eval_E_and_lnPsi((xd_lo_b[0] - xd_lo_b[1], 0), step_den_psi, psi_pos, inv_sqrt2pi, ln2_b, half_ln2pi_b, order=48)
        ed_hi, _ = eval_E_and_lnPsi((xd_hi_b[0] + xd_hi_b[1], 0), step_den_psi, psi_pos, inv_sqrt2pi, ln2_b, half_ln2pi_b, order=48)
        ed = [None] * (order + 1)
        ud = [None] * (order + 1)
        ed[0] = iv_to_rem((ed_lo[0] - ed_lo[1], ed_hi[0] + ed_hi[1]))
        ud[0] = r_sub(ed[0], r_mul(s_r, dom_r))
        for k in range(order):
            ek1 = r_div_int(r_mul(s_r, r_conv(ed, ud, k)), k + 1)
            ed[k + 1] = ek1
            ud[k + 1] = r_sub(ek1, s_r) if k == 0 else ek1
        qd = [r_conv(ed, ed, k) for k in range(order + 1)]
        hd = [r_conv(qd, ud, k) for k in range(order + 1)]
        if dom_iv[0] >= 0:
            p1 = phi_b((dom_iv[1], 0), inv_sqrt2pi)
            p2 = phi_b((dom_iv[0], 0), inv_sqrt2pi)
            ad0 = iv_to_rem((p1[0] - p1[1], p2[0] + p2[1]))
        elif dom_iv[1] <= 0:
            p1 = phi_b((dom_iv[0], 0), inv_sqrt2pi)
            p2 = phi_b((dom_iv[1], 0), inv_sqrt2pi)
            ad0 = iv_to_rem((p1[0] - p1[1], p2[0] + p2[1]))
        else:
            p1 = phi_b((dom_iv[0], 0), inv_sqrt2pi)
            p2 = phi_b((dom_iv[1], 0), inv_sqrt2pi)
            ad0 = iv_to_rem((min(p1[0] - p1[1], p2[0] - p2[1]), inv_sqrt2pi[0] + inv_sqrt2pi[1]))
        ad = phi_rem_jet(dom_r, ad0, order)
        zad = [None] * (order + 1)
        zad[0] = r_mul(dom_r, ad[0])
        for k in range(1, order + 1):
            zad[k] = r_add(r_mul(dom_r, ad[k]), ad[k - 1])
        rem = r_conv(hd, zad, order)
        panel = r_add(panel, r_mul(rem, even_w[order]))
        tot = r_add(tot, panel)

    # Multiply by 2 and add analytic tail for |z| >= L:
    # z >= L: [0, 8*(L^2+2)*phi(L)], z <= -L: [-6*(L+1)*phi(L), 0]
    tot_b = b_scale_int(rem_to_ball(tot), 2)
    ph_L = phi_b(b_int(L), inv_sqrt2pi)
    ph_L_hi = ph_L[0] + ph_L[1]
    t_lo, t_hi = ball_to_iv(tot_b)
    return iv_to_ball((t_lo - 6 * (L + 1) * ph_L_hi, t_hi + 8 * (L * L + 2) * ph_L_hi))


def integrate_dP_coarse(psi_env_b, inv_sqrt2pi, L=12, p_den=6, order=18):
    """Rigorous enclosure of I_P'(psi) = 2 int_0^infty (1 - T^2)(1 - 3 T^2) phi(z) dz over psi_env_b."""
    sp = b_sqrt(psi_env_b)
    sp_r = b_to_rem(sp)
    r_r = iv_to_rem(iv_frac(F(1, 2 * p_den)))
    r_pows = [(SCALE_REM, SCALE_REM)]
    for _ in range(order + 2):
        r_pows.append(r_mul(r_pows[-1], r_r))
    even_w = [r_div_int((2 * r_pows[k + 1][0], 2 * r_pows[k + 1][1]), k + 1) for k in range(order + 1)]
    one = (SCALE, 0)
    one_r = (SCALE_REM, SCALE_REM)

    def tanh_b(u):
        e2u = b_exp_neg(b_scale_int(u, 2))
        return b_div(b_sub(one, e2u), b_add(one, e2u))

    def build_w_jet(t0_r):
        # W = (1 - T^2)(1 - 3 T^2) = 1 - 4 T^2 + 3 T^4
        td = [None] * (order + 1)
        tsq = [None] * (order + 1)
        td[0] = t0_r
        tsq[0] = r_mul(t0_r, t0_r)
        td[1] = r_mul(sp_r, r_sub(one_r, tsq[0]))
        for k in range(1, order):
            sq = r_conv(td, td, k)
            tsq[k] = sq
            td[k + 1] = r_div_int(r_neg(r_mul(sp_r, sq)), k + 1)
        tsq[order] = r_conv(td, td, order)
        w = [None] * (order + 1)
        for k in range(order + 1):
            t4k = r_conv(tsq, tsq, k)
            t2k = tsq[k]
            wk = (3 * t4k[0] - 4 * t2k[1], 3 * t4k[1] - 4 * t2k[0])
            if k == 0:
                wk = r_add(one_r, wk)
            w[k] = wk
        return w

    tot = (0, 0)
    for idx in range(0, L * p_den):
        c_iv = iv_frac(F(2 * idx + 1, 2 * p_den))
        dom_iv = (iv_frac(F(idx, p_den))[0], iv_frac(F(idx + 1, p_den))[1])
        c_r = iv_to_rem(c_iv)
        dom_r = iv_to_rem(dom_iv)

        a0_b = phi_b(iv_to_ball(c_iv), inv_sqrt2pi)
        a_j = phi_rem_jet(c_r, b_to_rem(a0_b), order)
        t0_c = tanh_b(b_mul(sp, iv_to_ball(c_iv)))
        w_j = build_w_jet(b_to_rem(t0_c))
        panel = (0, 0)
        for k in range(0, order, 2):
            panel = r_add(panel, r_mul(r_conv(w_j, a_j, k), even_w[k]))

        # Remainder over dom_r
        u_lo = b_mul(sp, (dom_iv[0], 0))
        u_hi = b_mul(sp, (dom_iv[1], 0))
        t_lo = tanh_b((u_lo[0] - u_lo[1], 0))
        t_hi = tanh_b((u_hi[0] + u_hi[1], 0))
        wd = build_w_jet(iv_to_rem((t_lo[0] - t_lo[1], t_hi[0] + t_hi[1])))
        p1 = phi_b((dom_iv[1], 0), inv_sqrt2pi)
        p2 = phi_b((dom_iv[0], 0), inv_sqrt2pi)
        ad = phi_rem_jet(dom_r, iv_to_rem((p1[0] - p1[1], p2[0] + p2[1])), order)
        panel = r_add(panel, r_mul(r_conv(wd, ad, order), even_w[order]))
        tot = r_add(tot, panel)

    tot_b = b_scale_int(rem_to_ball(tot), 2)
    ph_L = phi_b(b_int(L), inv_sqrt2pi)
    ph_L_hi = ph_L[0] + ph_L[1]
    t_lo, t_hi = ball_to_iv(tot_b)
    return iv_to_ball((t_lo - 4 * ph_L_hi, t_hi + 4 * ph_L_hi))


# ---------------------------------------------------------------------------
# Certification via MVT + direct coarse evaluator for macro-shifted NCs
# ---------------------------------------------------------------------------

def eval_endpoint_mvt(alpha_frac, q_lo_frac, q_hi_frac, sign_want, mvt_ctx):
    """Certify fixed point q in (q_lo, q_hi) and strict sign of G_ising on the full box."""
    if q_lo_frac >= q_hi_frac:
        raise ValueError("inverted q bracket")
    a_b = b_frac(alpha_frac)
    ql_b = b_frac(q_lo_frac)
    qh_b = b_frac(q_hi_frac)
    one = (SCALE, 0)

    s0 = mvt_ctx["s0"]
    iR0 = mvt_ctx["iR0"]
    iG3_0 = mvt_ctx["iG3_0"]
    dR_env = mvt_ctx["dR_env"]
    dG3_env = mvt_ctx["dG3_env"]
    s_env_lo, s_env_hi = mvt_ctx["s_env_iv"]

    psi0 = mvt_ctx["psi0"]
    iP0 = mvt_ctx["iP0"]
    iG1_0 = mvt_ctx["iG1_0"]
    dP_env = mvt_ctx["dP_env"]
    dG1_env = mvt_ctx["dG1_env"]
    psi_env_lo, psi_env_hi = mvt_ctx["psi_env_iv"]

    def eval_s_mvt(s_b):
        slo, shi = ball_to_iv(s_b)
        if slo < s_env_lo or shi > s_env_hi:
            raise ValueError("s outside MVT envelope")
        ds = b_sub(s_b, s0)
        return b_add(iR0, b_mul(ds, dR_env)), b_add(iG3_0, b_mul(ds, dG3_env))

    def eval_psi_mvt(psi_b):
        plo, phi_v = ball_to_iv(psi_b)
        if plo < psi_env_lo or phi_v > psi_env_hi:
            raise ValueError("psi outside MVT envelope")
        dp = b_sub(psi_b, psi0)
        return b_add(iP0, b_mul(dp, dP_env)), b_add(iG1_0, b_mul(dp, dG1_env))

    def eval_F(q_b):
        omq = b_sub(one, q_b)
        s_b = b_sqrt(b_div(q_b, omq))
        iR, _ = eval_s_mvt(s_b)
        psi_b = b_div(b_mul(a_b, iR), omq)
        iP, _ = eval_psi_mvt(psi_b)
        return b_sub(iP, q_b)

    fl = eval_F(ql_b)
    fh = eval_F(qh_b)
    if fl[0] - fl[1] <= 0:
        raise ValueError("F(q_lo) not strictly positive")
    if fh[0] + fh[1] >= 0:
        raise ValueError("F(q_hi) not strictly negative")

    # Rigorous enclosure of G(alpha, q, psi(alpha, q)) over the ENTIRE fixed-point box
    q_box = b_hull(ql_b, qh_b)
    omq_box = b_sub(one, q_box)
    s_box = b_sqrt(b_div(q_box, omq_box))
    iR_box, iG3_box = eval_s_mvt(s_box)
    psi_box = b_div(b_mul(a_b, iR_box), omq_box)
    _, iG1_box = eval_psi_mvt(psi_box)
    t2 = b_div_int(b_mul(psi_box, omq_box), 2)
    t3 = b_mul(a_b, iG3_box)
    G_box = b_add(b_sub(iG1_box, t2), t3)

    if sign_want > 0:
        if G_box[0] - G_box[1] <= 0:
            raise ValueError("G_box not strictly positive at lower endpoint")
    else:
        if G_box[0] + G_box[1] >= 0:
            raise ValueError("G_box not strictly negative at upper endpoint")
    return fl, fh, G_box


def eval_endpoint_coarse_direct(alpha_frac, q_lo_frac, q_hi_frac, sign_want, psi_pos, step_den_psi, inv_sqrt2pi, ln2_b, half_ln2pi_b):
    """Direct coarse evaluation (no MVT envelope restriction) for macro-shifted negative controls."""
    if q_lo_frac >= q_hi_frac:
        raise ValueError("inverted q bracket")
    a_b = b_frac(alpha_frac)
    ql_b = b_frac(q_lo_frac)
    qh_b = b_frac(q_hi_frac)
    one = (SCALE, 0)

    def eval_F_direct(q_b):
        omq = b_sub(one, q_b)
        s_b = b_sqrt(b_div(q_b, omq))
        iR, _ = integrate_R_and_G3(s_b, psi_pos, step_den_psi, inv_sqrt2pi, ln2_b, half_ln2pi_b, L=10, p_den=4, max_order=16, refine_pos=False)
        psi_b = b_div(b_mul(a_b, iR), omq)
        iP, _ = integrate_P_and_G1(psi_b, inv_sqrt2pi, ln2_b, L=10, p_den=4, max_order=16)
        return b_sub(iP, q_b)

    fl = eval_F_direct(ql_b)
    fh = eval_F_direct(qh_b)
    if fl[0] - fl[1] <= 0:
        raise ValueError("F(q_lo) not strictly positive")
    if fh[0] + fh[1] >= 0:
        raise ValueError("F(q_hi) not strictly negative")

    q_box = b_hull(ql_b, qh_b)
    omq_box = b_sub(one, q_box)
    s_box = b_sqrt(b_div(q_box, omq_box))
    iR_box, iG3_box = integrate_R_and_G3(s_box, psi_pos, step_den_psi, inv_sqrt2pi, ln2_b, half_ln2pi_b, L=10, p_den=4, max_order=16, refine_pos=False)
    psi_box = b_div(b_mul(a_b, iR_box), omq_box)
    _, iG1_box = integrate_P_and_G1(psi_box, inv_sqrt2pi, ln2_b, L=10, p_den=4, max_order=16)
    G_box = b_add(b_sub(iG1_box, b_div_int(b_mul(psi_box, omq_box), 2)), b_mul(a_b, iG3_box))
    if sign_want > 0:
        if G_box[0] - G_box[1] <= 0:
            raise ValueError("G_box not strictly positive at lower endpoint")
    else:
        if G_box[0] + G_box[1] >= 0:
            raise ValueError("G_box not strictly negative at upper endpoint")
    return fl, fh, G_box


def fmt_sci(val_int):
    if val_int == 0:
        return "0"
    sgn = "-" if val_int < 0 else "+"
    v = abs(val_int)
    exp10 = 0
    num = v
    den = SCALE
    while num < den:
        num *= 10
        exp10 -= 1
    while num >= 10 * den:
        den *= 10
        exp10 += 1
    d6 = (num * 1000000) // den
    return sgn + str(d6 // 1000000) + "." + str(d6 % 1000000).zfill(6) + "e" + str(exp10)


def main():
    pi_b = b_pi()
    ln2_b = b_ln2()
    two_pi = b_scale_int(pi_b, 2)
    inv_sqrt2pi = b_div((SCALE, 0), b_sqrt(two_pi))
    half_ln2pi_b = b_div_int(b_ln(two_pi, ln2_b), 2)
    step_den_psi = 8
    psi_pos = build_psi_table(20, step_den_psi, inv_sqrt2pi, order=76)

    a_lo = F(ALPHA_LO_STR)
    a_hi = F(ALPHA_HI_STR)
    ql_L, qh_L = F(Q_LO_L_STR), F(Q_HI_L_STR)
    ql_H, qh_H = F(Q_LO_H_STR), F(Q_HI_H_STR)
    if a_hi - a_lo != F(1, 10 ** 100):
        raise ValueError("Bracket width is not exactly 10^-100")

    one = (SCALE, 0)
    # Build single MVT context covering all 4 q endpoints and both alpha endpoints
    q0_frac = (ql_L + qh_H) * F(1, 2)
    q0_b = b_frac(q0_frac)
    s0 = b_sqrt(b_div(q0_b, b_sub(one, q0_b)))

    env_pad = F(1, 10 ** 98)
    q_env = b_hull(b_frac(ql_L - env_pad), b_frac(qh_H + env_pad))
    s_env = b_sqrt(b_div(q_env, b_sub(one, q_env)))
    s_env = b_hull(s_env, s0)

    iR0, iG3_0 = integrate_R_and_G3(s0, psi_pos, step_den_psi, inv_sqrt2pi, ln2_b, half_ln2pi_b)
    dR_env = integrate_dR_coarse(s_env, psi_pos, step_den_psi, inv_sqrt2pi, ln2_b, half_ln2pi_b)
    iR_env = b_add(iR0, b_mul(b_sub(s_env, s0), dR_env))
    # Exact Gaussian IBP identity: I_G3'(s) = -(s / (1 + s^2)) * I_R(s)
    dG3_env = b_neg(b_mul(b_div(s_env, b_add(one, b_mul(s_env, s_env))), iR_env))

    a_env = b_hull(b_frac(a_lo - env_pad), b_frac(a_hi + env_pad))
    psi_env = b_div(b_mul(a_env, iR_env), b_sub(one, q_env))
    psi0 = (psi_env[0], 0)
    psi_env = b_hull(psi_env, psi0)

    iP0, iG1_0 = integrate_P_and_G1(psi0, inv_sqrt2pi, ln2_b)
    dP_env = integrate_dP_coarse(psi_env, inv_sqrt2pi)
    iP_env = b_add(iP0, b_mul(b_sub(psi_env, psi0), dP_env))
    # Exact Gaussian IBP identity: I_G1'(psi) = (1 - I_P(psi)) / 2
    dG1_env = b_div_int(b_sub(one, iP_env), 2)

    mvt_ctx = {
        "s0": s0,
        "iR0": iR0,
        "iG3_0": iG3_0,
        "dR_env": dR_env,
        "dG3_env": dG3_env,
        "s_env_iv": ball_to_iv(s_env),
        "psi0": psi0,
        "iP0": iP0,
        "iG1_0": iG1_0,
        "dP_env": dP_env,
        "dG1_env": dG1_env,
        "psi_env_iv": ball_to_iv(psi_env),
    }

    print("=== Certification: Ising Perceptron C_80a (100-digit Two-Sided Bracket) ===")
    fl_L, fh_L, g_L = eval_endpoint_mvt(a_lo, ql_L, qh_L, +1, mvt_ctx)
    print("  [PASS] LOWER alpha =", ALPHA_LO_STR)
    print("         F(q_lo) >=", fmt_sci(fl_L[0] - fl_L[1]), " F(q_hi) <=", fmt_sci(fh_L[0] + fh_L[1]))
    print("         G_box   in [", fmt_sci(g_L[0] - g_L[1]), ",", fmt_sci(g_L[0] + g_L[1]), "] > 0")

    fl_H, fh_H, g_H = eval_endpoint_mvt(a_hi, ql_H, qh_H, -1, mvt_ctx)
    print("  [PASS] UPPER alpha =", ALPHA_HI_STR)
    print("         F(q_lo) >=", fmt_sci(fl_H[0] - fl_H[1]), " F(q_hi) <=", fmt_sci(fh_H[0] + fh_H[1]))
    print("         G_box   in [", fmt_sci(g_H[0] - g_H[1]), ",", fmt_sci(g_H[0] + g_H[1]), "] < 0")

    print("=== Planted-Error Negative Controls ===")
    # NC1: swapped q bracket
    try:
        eval_endpoint_mvt(a_lo, qh_L, ql_L, +1, mvt_ctx)
        raise RuntimeError("NC1 failed to reject")
    except ValueError as exc:
        print("  [PASS REJECT] NC1: swapped q bracket ->", exc)

    # NC2: upper alpha tested as lower bound (wrong sign +1)
    try:
        eval_endpoint_mvt(a_hi, ql_H, qh_H, +1, mvt_ctx)
        raise RuntimeError("NC2 failed to reject")
    except ValueError as exc:
        print("  [PASS REJECT] NC2: upper alpha tested as lower bound ->", exc)

    # NC3: lower alpha tested as upper bound (wrong sign -1)
    try:
        eval_endpoint_mvt(a_lo, ql_L, qh_L, -1, mvt_ctx)
        raise RuntimeError("NC3 failed to reject")
    except ValueError as exc:
        print("  [PASS REJECT] NC3: lower alpha tested as upper bound ->", exc)

    # NC4-NC6: macro-shifted / widened q brackets via direct coarse evaluator
    ncs_direct = [
        ("NC4: shifted q bracket (both below root)", a_lo, ql_L - F(1, 10 ** 6), qh_L - F(1, 10 ** 6), +1),
        ("NC5: shifted q bracket (both above root)", a_hi, ql_H + F(1, 10 ** 6), qh_H + F(1, 10 ** 6), -1),
        ("NC6: widened q bracket straddling zero in G", a_lo, ql_L - F(1, 10 ** 5), qh_L + F(1, 10 ** 5), +1),
    ]
    for label, al, q1, q2, sgn in ncs_direct:
        try:
            eval_endpoint_coarse_direct(al, q1, q2, sgn, psi_pos, step_den_psi, inv_sqrt2pi, ln2_b, half_ln2pi_b)
            raise RuntimeError("Negative control FAILED to reject: " + label)
        except ValueError as exc:
            print("  [PASS REJECT]", label, "->", exc)

    print("All 6/6 negative controls rejected.")


if __name__ == "__main__":
    main()
