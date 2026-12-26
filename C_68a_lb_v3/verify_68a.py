"""Standalone 100% pure-Python stdlib zero-float verifier for C_68a (Korenblum's constant).

Independent reimplementation and new certificate certifying Korenblum's constant
C_68a = c_2 >= 5275571 / 10000000 = 0.5275571 using the annular Hardy-space moment-duality
framework of Frank Wikstrom (arXiv:2611.39110v1, [Wik2026b]: Theorem 1.2 / thm:kernel,
Proposition 4.6 / prop:circle, Theorem 5.1 / thm:hybrid, and Lemma 6.1 / lem:terminal).
Note: [Wik2026b] itself certifies c = 0.52755 with R = 0.99999; this bundle provides a new
certificate at c = 5275571/10000000, R = 999999/1000000, r_1 = 9999998/10000000,
r_2 = 9999999/10000000, k_cut = 16080, k_A = 52250000, k_B = 25000000.

Zero external dependencies: pure Python 3 stdlib ONLY (no math import, no C compiler,
no float literals, no float() calls, no assert statements).

Verification stages:
  1. Built-in zero-float / zero-assert AST self-audit plus strict string-only JSON decoding.
  2. Exact SHA-256 verification and strict ASCII decimal parsing of certificate.json.
  3. Directed pure-rational enclosures (260-bit rounding; > 238-bit accuracy on artanh
     series at M=75, y <= 1/3) for Phi(x), kappa = Phi(c)^2, all beta_c(t_i), Lemma 6.1
     slope gamma_R, and logarithmic decay rates alpha_i = -ln(t_i / R), rho = -ln(R).
  4. Exact low-degree verification for ALL 0 <= k < k_cut using all kernel atoms
     in outward-rounded 160-bit pure-integer fixed-point + 140-bit directed dyadic arithmetic.
  5. Exact analytic infinite tails: Tail A (k >= k_A) and Tail B (k >= k_B with r_1, r_2 > R).
  6. Adaptive degree-8 pure-integer Taylor-Bernstein block sweeps covering EVERY integer
     k in [k_cut, k_A - 1] (for A_k > 0) and EVERY integer k in [k_cut, k_B - 1] (for B_k > 0)
     with zero gaps, plus 260-bit exact Fraction spot checks.
  7. Twelve planted-error negative controls (12/12 red controls strictly rejected across
     every stage: low-k A/B, tighter +1e-7 claim, kernel head/tail, gamma_R, Tail A,
     Tail B ratio, Tail B dominant bound, Bernstein A, and Bernstein B).
"""
import ast
import hashlib
import json
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CERT_PATH = os.path.join(HERE, "certificate.json")
RECEIPT_PATH = os.path.join(HERE, "receipt.json")
EXPECTED_SHA256 = "a60807e8ff215fd6f2f1044f15b9f7642d67c3ee4f7711fac0f93b9a47cb297f"
EXPECTED_C = Fraction(5275571, 10000000)
EXPECTED_R = Fraction(999999, 1000000)

F_BITS = 160
F_SCALE = 1 << F_BITS
F_MASK = F_SCALE - 1
K_BITS = 140
K_HALF = 1 << (K_BITS - 1)
K_INV_SHIFT = 2 * K_BITS


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def require_ascii_digits(s, label):
    require(isinstance(s, str) and len(s) > 0, f"{label} must be non-empty string")
    for ch in s:
        require("0" <= ch <= "9", f"{label} contains non-ASCII digit")


def reject_json_float(s):
    raise RuntimeError(f"VERIFICATION FAILED: unexpected JSON float token: {s}")


def parse_exact_decimal(s):
    """Parse strict ASCII decimal / scientific-notation string into exact Fraction."""
    require(isinstance(s, str), "Decimal input must be a string")
    s = s.strip()
    neg = False
    if s.startswith("-"):
        neg = True
        s = s[1:]
    elif s.startswith("+"):
        s = s[1:]
    exp = 0
    if "e" in s or "E" in s:
        mant, es = (s.split("e", 1) if "e" in s else s.split("E", 1))
        es_sign = 1
        if es.startswith("-"):
            es_sign = -1
            es = es[1:]
        elif es.startswith("+"):
            es = es[1:]
        require_ascii_digits(es, "decimal exponent")
        exp = es_sign * int(es)
    else:
        mant = s
    if "." in mant:
        ip, fp = mant.split(".", 1)
        require_ascii_digits(ip, "decimal integer part")
        require_ascii_digits(fp, "decimal fractional part")
        digits = ip + fp
        exp -= len(fp)
    else:
        require_ascii_digits(mant, "decimal mantissa")
        digits = mant
    val = int(digits)
    if neg:
        val = -val
    if exp >= 0:
        return Fraction(val * (10 ** exp), 1)
    neg_exp = -exp
    return Fraction(val, 10 ** neg_exp)


def sig_down(frac, bits=260):
    p, q = frac.numerator, frac.denominator
    if p == 0:
        return Fraction(0)
    sh = bits - (abs(p).bit_length() - q.bit_length())
    if sh >= 0:
        res = Fraction((p << sh) // q, 1 << sh)
    else:
        s = -sh
        res = Fraction((p // (q << s)) << s, 1)
    require(res <= frac, "sig_down rounding invariant violated")
    return res


def sig_up(frac, bits=260):
    p, q = frac.numerator, frac.denominator
    if p == 0:
        return Fraction(0)
    sh = bits - (abs(p).bit_length() - q.bit_length())
    if sh >= 0:
        res = Fraction(((p << sh) + q - 1) // q, 1 << sh)
    else:
        s = -sh
        qs = q << s
        res = Fraction(((p + qs - 1) // qs) << s, 1)
    require(res >= frac, "sig_up rounding invariant violated")
    return res


def iv_pow_pos(base_iv, exp, bits=260):
    """Exact directed interval power for strictly positive Fraction base interval."""
    lo_r, hi_r = Fraction(1), Fraction(1)
    bl, bh = base_iv
    require(bl > 0 and bl <= bh and exp >= 0, "iv_pow_pos domain invariant violated")
    e = exp
    while e > 0:
        if e & 1:
            lo_r = sig_down(lo_r * bl, bits)
            hi_r = sig_up(hi_r * bh, bits)
        e >>= 1
        if e > 0:
            bl = sig_down(bl * bl, bits)
            bh = sig_up(bh * bh, bits)
    return (lo_r, hi_r)


def fp_dn(frac):
    """Exact floor conversion: fp_dn(frac) / 2^F_BITS <= frac."""
    return (frac.numerator << F_BITS) // frac.denominator


def fp_up(frac):
    """Exact ceiling conversion: fp_up(frac) / 2^F_BITS >= frac."""
    return ((frac.numerator << F_BITS) + frac.denominator - 1) // frac.denominator


def fp_pow_dn(x, exp):
    """Pure-integer downward-rounded power for nonnegative x in 2^F_BITS fixed point."""
    r = F_SCALE
    b = x
    e = exp
    while e > 0:
        if e & 1:
            r = (r * b) >> F_BITS
        e >>= 1
        if e > 0:
            b = (b * b) >> F_BITS
    return r


def fp_pow_up(x, exp):
    """Pure-integer upward-rounded power for nonnegative x in 2^F_BITS fixed point."""
    r = F_SCALE
    b = x
    e = exp
    while e > 0:
        if e & 1:
            r = ((r * b) + F_MASK) >> F_BITS
        e >>= 1
        if e > 0:
            b = ((b * b) + F_MASK) >> F_BITS
    return r


# =============================================================================
# Directed 140-bit normalized dyadic interval arithmetic (lo * 2^e <= x <= hi * 2^e)
# Avoids giant 10^8800 Fraction denominators while keeping exact outward rounding.
# =============================================================================

def dyad_norm(lo, hi, e):
    require(lo > 0 and lo <= hi, "dyad_norm positive invariant violated")
    sh = lo.bit_length() - K_BITS
    if sh > 0:
        lo >>= sh
        hi = (hi + (1 << sh) - 1) >> sh
        e += sh
    elif sh < 0:
        s = -sh
        lo <<= s
        hi <<= s
        e -= s
    require(lo >= K_HALF and hi < (K_HALF << 2), "dyad width invariant violated")
    return (lo, hi, e)


def dyad_from_int(n):
    require(n > 0, "dyad_from_int must be positive")
    return dyad_norm(n, n, 0)


DYAD_1 = dyad_from_int(1)
DYAD_10 = dyad_from_int(10)


def dyad_from_frac(frac):
    p, den = frac.numerator, frac.denominator
    require(p > 0, "dyad_from_frac input must be positive")
    e = (p.bit_length() - den.bit_length()) - K_BITS
    if e >= 0:
        d_sh = den << e
        mlo = p // d_sh
        mhi = (p + d_sh - 1) // d_sh
    else:
        s = -e
        num = p << s
        mlo = num // den
        mhi = (num + den - 1) // den
    return dyad_norm(mlo, mhi, e)


def dyad_mul(a, b):
    return dyad_norm(a[0] * b[0], a[1] * b[1], a[2] + b[2])


def dyad_inv(a):
    alo, ahi, ea = a
    num = 1 << K_INV_SHIFT
    lo = num // ahi
    hi = (num + alo - 1) // alo
    return dyad_norm(lo, hi, -K_INV_SHIFT - ea)


def dyad_div(a, b):
    return dyad_mul(a, dyad_inv(b))


def dyad_add(a, b):
    alo, ahi, ea = a
    blo, bhi, eb = b
    if ea < eb:
        alo, ahi, ea, blo, bhi, eb = blo, bhi, eb, alo, ahi, ea
    d = ea - eb
    if bhi.bit_length() <= d:
        # Strict inequality: bhi * 2^eb < 2^ea, so ahi * 2^ea + bhi * 2^eb < (ahi + 1) * 2^ea
        return dyad_norm(alo, ahi + 1, ea)
    return dyad_norm((alo << d) + blo, (ahi << d) + bhi, eb)


def dyad_pow(base, exp):
    r = DYAD_1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            r = dyad_mul(r, b)
        e >>= 1
        if e > 0:
            b = dyad_mul(b, b)
    return r


def dyad_lt_strict(a_hi, ae, b_lo, be):
    """Strictly certify a_hi * 2^ae < b_lo * 2^be for positive integers a_hi, b_lo."""
    require(a_hi > 0 and b_lo > 0, "dyad_lt_strict inputs must be positive")
    ba = a_hi.bit_length() + ae
    bb = b_lo.bit_length() + be
    if ba < bb - 1:
        return True
    if ba > bb + 1:
        return False
    if ae >= be:
        return (a_hi << (ae - be)) < b_lo
    return a_hi < (b_lo << (be - ae))


def dyad_to_fp_dn(d):
    lo, _, e = d
    sh = e + F_BITS
    if sh >= 0:
        return lo << sh
    ns = -sh
    if lo.bit_length() <= ns:
        return 0
    return lo >> ns


def dyad_to_fp_up(d):
    _, hi, e = d
    sh = e + F_BITS
    if sh >= 0:
        return hi << sh
    ns = -sh
    if hi.bit_length() <= ns:
        return 1
    return (hi + (1 << ns) - 1) >> ns


def dyad_to_frac_hi(d):
    _, hi, e = d
    if e >= 0:
        return Fraction(hi << e, 1)
    return Fraction(hi, 1 << (-e))


_POW10_CACHE = {0: DYAD_1}


def dyad_pow10(exp_pos):
    """Cached directed 140-bit dyadic enclosure of 10^exp_pos (exp_pos >= 0)."""
    res = _POW10_CACHE.get(exp_pos)
    if res is not None:
        return res
    # Split into 256-step chunks to keep cached table small
    q256, rem = divmod(exp_pos, 256)
    if rem == 0:
        res = dyad_pow(DYAD_10, exp_pos)
        _POW10_CACHE[exp_pos] = res
        return res
    p_base = dyad_pow10(q256 * 256)
    p_rem = _POW10_CACHE.get(rem)
    if p_rem is None:
        p_rem = dyad_pow(DYAD_10, rem)
        _POW10_CACHE[rem] = p_rem
    return dyad_mul(p_base, p_rem)


def parse_pos_decimal_to_dyad(s):
    """Parse strict ASCII positive decimal / scientific string into directed 140-bit dyadic enclosure."""
    require(isinstance(s, str), "Decimal input must be a string")
    s = s.strip()
    require(not s.startswith("-"), "Expected positive decimal")
    if s.startswith("+"):
        s = s[1:]
    exp = 0
    if "e" in s or "E" in s:
        mant, es = (s.split("e", 1) if "e" in s else s.split("E", 1))
        es_sign = 1
        if es.startswith("-"):
            es_sign = -1
            es = es[1:]
        elif es.startswith("+"):
            es = es[1:]
        require_ascii_digits(es, "decimal exponent")
        exp = es_sign * int(es)
    else:
        mant = s
    if "." in mant:
        ip, fp = mant.split(".", 1)
        require_ascii_digits(ip, "decimal integer part")
        require_ascii_digits(fp, "decimal fractional part")
        digits = ip + fp
        exp -= len(fp)
    else:
        require_ascii_digits(mant, "decimal mantissa")
        digits = mant
    val = int(digits)
    require(val > 0, "Expected strictly positive decimal value")
    m_d = dyad_from_int(val)
    if exp == 0:
        return m_d
    if exp > 0:
        return dyad_mul(m_d, dyad_pow10(exp))
    return dyad_div(m_d, dyad_pow10(-exp))


def two_artanh_pos_enclosure(y, M=75, bits=260):
    """Rigorous enclosure [lo, hi] of 2 * artanh(y) = 2 * sum_{r>=0} y^(2r+1)/(2r+1) for 0 < y <= 1/3."""
    require(Fraction(0) < y <= Fraction(1, 3), "artanh domain invalid")
    y2 = y * y
    lo = Fraction(0)
    hi = Fraction(0)
    yp_dn = y
    yp_up = y
    for r in range(M):
        denom = Fraction(2 * r + 1)
        lo += sig_down(yp_dn / denom, bits)
        hi += sig_up(yp_up / denom, bits)
        yp_dn = sig_down(yp_dn * y2, bits)
        yp_up = sig_up(yp_up * y2, bits)
    y_tail_hi = iv_pow_pos((y, y), 2 * M + 1, bits)[1]
    tail_hi = sig_up(y_tail_hi / (Fraction(2 * M + 1) * (Fraction(1) - y2)), bits)
    lo_2 = sig_down(Fraction(2) * lo, bits)
    hi_2 = sig_up(Fraction(2) * (hi + tail_hi), bits)
    require(Fraction(0) < lo_2 <= hi_2, "artanh enclosure invalid")
    return (lo_2, hi_2)


def neg_ln_enclosure(u, bits=260):
    """Rigorous pure-rational enclosure [lo, hi] of -ln(u) for exact rational u in (0, 1]."""
    require(Fraction(0) < u <= Fraction(1), "neg_ln domain invalid")
    if u == Fraction(1):
        return (Fraction(0), Fraction(0))
    p = 0
    u_cur = u
    while u_cur < Fraction(1, 2):
        u_cur = u_cur * Fraction(2)
        p += 1
    lo_tot = Fraction(0)
    hi_tot = Fraction(0)
    if u_cur < Fraction(1):
        y = (Fraction(1) - u_cur) / (Fraction(1) + u_cur)
        l0, h0 = two_artanh_pos_enclosure(y, M=75, bits=bits)
        lo_tot += l0
        hi_tot += h0
    if p > 0:
        l2, h2 = two_artanh_pos_enclosure(Fraction(1, 3), M=85, bits=bits)
        lo_tot += sig_down(Fraction(p) * l2, bits)
        hi_tot += sig_up(Fraction(p) * h2, bits)
    require(Fraction(0) < lo_tot <= hi_tot, "neg_ln enclosure invalid")
    return (sig_down(lo_tot, bits), sig_up(hi_tot, bits))


def phi_enclosure(x, q, N_factors=100, bits=260):
    """Rigorous pure-rational enclosure [lo, hi] of Phi(x) = prod_{n>=0} (1 - x q^n)/(1 + x q^n)."""
    require(Fraction(0) < x < Fraction(1) and Fraction(0) < q < Fraction(1), "phi domain invalid")
    lo = Fraction(1)
    hi = Fraction(1)
    xq = x
    for _ in range(N_factors):
        fac = (Fraction(1) - xq) / (Fraction(1) + xq)
        lo = sig_down(lo * fac, bits)
        hi = sig_up(hi * fac, bits)
        xq = xq * q
    xq_hi = sig_up(xq, bits)
    require(xq_hi < Fraction(1), "phi tail xq_hi >= 1")
    eps_hi = sig_up((Fraction(2) * xq_hi) / ((Fraction(1) - xq_hi) * (Fraction(1) - q)), bits)
    require(eps_hi < Fraction(1), "phi tail eps_hi >= 1")
    lo_final = sig_down(lo * (Fraction(1) - eps_hi), bits)
    require(Fraction(0) < lo_final <= hi, "phi enclosure invalid")
    return (lo_final, hi)


def compute_geometry(c, R, radial_atoms, N_factors=100, bits=260):
    """Compute rigorous 260-bit enclosures for kappa, beta_c(t_i), gamma_R, alpha_i, rho."""
    q = c * c
    phi_c = phi_enclosure(c, q, N_factors, bits)
    kappa = (sig_down(phi_c[0] * phi_c[0], bits), sig_up(phi_c[1] * phi_c[1], bits))

    betas = []
    alphas = []
    for t_i, _ in radial_atoms:
        if t_i == q:
            betas.append((Fraction(1), Fraction(1)))
        else:
            require(q < t_i <= R, "radial atom t_i out of (q, R]")
            p1 = phi_enclosure(q * t_i, q, N_factors, bits)
            p2 = phi_enclosure(q / t_i, q, N_factors, bits)
            rat = (Fraction(1) - t_i) / (Fraction(1) + t_i)
            sig_lo = sig_down(kappa[0] * rat * p1[0] * p2[0], bits)
            sig_hi = sig_up(kappa[1] * rat * p1[1] * p2[1], bits)
            b_lo = sig_down((Fraction(1) - sig_hi) / (Fraction(1) + sig_hi), bits)
            b_hi = sig_up((Fraction(1) - sig_lo) / (Fraction(1) + sig_lo), bits)
            require(Fraction(0) < b_lo <= b_hi <= Fraction(1), "beta_c enclosure invalid")
            betas.append((b_lo, b_hi))
        u_i = t_i / R
        alphas.append(neg_ln_enclosure(u_i, bits=bits))

    pR1 = phi_enclosure(q * R, q, N_factors, bits)
    pR2 = phi_enclosure(q / R, q, N_factors, bits)
    kR_lo = sig_down((kappa[0] * Fraction(1, 2)) * pR1[0] * pR2[0], bits)
    kR_hi = sig_up((kappa[1] * Fraction(1, 2)) * pR1[1] * pR2[1], bits)
    gR_lo = sig_down((Fraction(2) * kR_lo) / (Fraction(1) + kR_lo * (Fraction(1) - R)), bits)
    gR_hi = sig_up((Fraction(2) * kR_hi) / (Fraction(1) + kR_hi * (Fraction(1) - R)), bits)
    rho_iv = neg_ln_enclosure(R, bits=bits)
    return q, kappa, betas, (gR_lo, gR_hi), alphas, rho_iv


def prepare_kernel_tables(kernel_dyads):
    """Sort kernel dyad pairs ascending by s_j and build prefix/suffix exact tables."""
    # Sort key (e, lo) sorts monotonically by s_j magnitude (addition is commutative)
    sorted_k = sorted(kernel_dyads, key=lambda kv: (kv[0][2], kv[0][0]))
    n_ker = len(sorted_k)
    k_dyad = []
    pref_w_lo = [0] * (n_ker + 1)
    pref_w_hi = [0] * (n_ker + 1)
    v1s_list = []
    for idx_k, (s_d, v_d) in enumerate(sorted_k):
        slo, shi, se = s_d
        v1s_d = dyad_mul(v_d, dyad_add(DYAD_1, s_d))
        wlo, whi, we = v1s_d
        k_dyad.append((slo, shi, se, wlo, whi, we))
        v1s_list.append(v1s_d)
        pref_w_lo[idx_k + 1] = pref_w_lo[idx_k] + dyad_to_fp_dn(v1s_d)
        pref_w_hi[idx_k + 1] = pref_w_hi[idx_k] + dyad_to_fp_up(v1s_d)

    suff_C_dyad = [None] * (n_ker + 1)
    acc_C = None
    for idx_k in range(n_ker - 1, -1, -1):
        s_d = sorted_k[idx_k][0]
        term_C = dyad_div(v1s_list[idx_k], s_d)
        acc_C = term_C if acc_C is None else dyad_add(acc_C, term_C)
        suff_C_dyad[idx_k] = (acc_C[1], acc_C[2])
    require(acc_C is not None, "Kernel atom list cannot be empty")
    C_nu_dyad = acc_C
    s_min_dyad = sorted_k[0][0]
    return (k_dyad, pref_w_lo, pref_w_hi, suff_C_dyad, C_nu_dyad, s_min_dyad)


def gcd_int(a, b):
    """Pure-Python integer gcd (no math import)."""
    while b:
        a, b = b, a % b
    return abs(a)


def build_bernstein_matrix(D):
    """Precompute exact integer matrix B[j][r] = M_D * C(j, r) / C(D, r) for 0 <= r <= j <= D."""
    C = [[0] * (D + 1) for _ in range(D + 1)]
    for n in range(D + 1):
        C[n][0] = 1
        C[n][n] = 1
        for k in range(1, n):
            C[n][k] = C[n - 1][k - 1] + C[n - 1][k]
    M_D = 1
    for r in range(D + 1):
        M_D = (M_D * C[D][r]) // gcd_int(M_D, C[D][r])
    B = []
    for j in range(D + 1):
        row = []
        for r in range(j + 1):
            row.append(C[j][r] * (M_D // C[D][r]))
        B.append(row)
    return M_D, B


def fact_table(D):
    f = [1] * (D + 1)
    for i in range(1, D + 1):
        f[i] = f[i - 1] * i
    return f


def bernstein_min_int(p_poly, D, B_mat):
    """Exact pure-integer minimum of M_D * c_j over 0 <= j <= D."""
    min_c = None
    for j in range(D + 1):
        row = B_mat[j]
        cj = 0
        for r in range(j + 1):
            cj += p_poly[r] * row[r]
        if min_c is None or cj < min_c:
            min_c = cj
    return min_c


def check_block_A_int(a, b, R_up, u_lo_list, w_lo_list, a_hi_fp, d_A, B_mat, F_tab):
    """Pure-integer 160-bit Taylor-Bernstein lower bound certifying A_k > 0 for ALL k in [a, b]."""
    L = b - a
    if L == 0:
        s_lo = 0
        for u_lo, w_lo, ahi in zip(u_lo_list, w_lo_list, a_hi_fp):
            if ahi == 0:
                s_lo += w_lo
            else:
                p_lo = fp_pow_dn(u_lo, a)
                s_lo += (w_lo * p_lo) >> F_BITS
        val = (a + 1) * s_lo - R_up
        return (val > 0), val

    D = d_A + 1
    q_poly = [0] * (d_A + 1)
    for u_lo, w_lo, ahi in zip(u_lo_list, w_lo_list, a_hi_fp):
        if ahi == 0:
            q_poly[0] += w_lo
            continue
        z = ahi * L
        if z > F_SCALE:
            continue
        p_lo = fp_pow_dn(u_lo, a)
        if p_lo == 0:
            continue
        base_lo = (w_lo * p_lo) >> F_BITS
        if base_lo == 0:
            continue
        q_poly[0] += base_lo
        z_dn = F_SCALE
        z_up = F_SCALE
        for r in range(1, d_A + 1):
            z_dn = (z_dn * z) >> F_BITS
            z_up = ((z_up * z) + F_MASK) >> F_BITS
            if (r & 1) == 0:
                q_poly[r] += ((base_lo * z_dn) >> F_BITS) // F_tab[r]
            else:
                num_u = ((base_lo * z_up) + F_MASK) >> F_BITS
                q_poly[r] -= (num_u + F_tab[r] - 1) // F_tab[r]

    p_poly = [0] * (D + 1)
    a1 = a + 1
    for r in range(d_A + 1):
        qr = q_poly[r]
        if qr != 0:
            p_poly[r] += a1 * qr
            p_poly[r + 1] += L * qr
    p_poly[0] -= R_up
    min_c = bernstein_min_int(p_poly, D, B_mat)
    return (min_c > 0), min_c


def check_block_B_int(a, b, R_lo, invR_lo, gR_lo_fp, gR_R_up, gR_R_1mR_up, rho_lo_fp,
                      u_hi_list, wb_hi_fp, a_lo_fp, nu_scaled_cut_hi_fp, u_cap_list,
                      d_B, B_mat, F_tab):
    """Pure-integer 160-bit Taylor-Bernstein lower bound certifying B_k > 0 for ALL k in [a, b]."""
    L = b - a
    if L == 0:
        Rinv_lo = fp_pow_dn(invR_lo, a)
        lhs = ((gR_lo_fp * Rinv_lo) >> F_BITS) - gR_R_up - (a + 1) * gR_R_1mR_up + (a + 2) * R_lo
        s_hi = nu_scaled_cut_hi_fp
        for u_hi, wb_hi, alo, (a_cap, p_cap_hi) in zip(u_hi_list, wb_hi_fp, a_lo_fp, u_cap_list):
            if alo == 0:
                s_hi += wb_hi
            elif a_cap is not None and a >= a_cap:
                s_hi += ((wb_hi * p_cap_hi) + F_MASK) >> F_BITS
            else:
                p_hi = fp_pow_up(u_hi, a)
                s_hi += ((wb_hi * p_hi) + F_MASK) >> F_BITS
        val = lhs - ((a + 1) * (a + 2)) * s_hi
        return (val > 0), val

    D = d_B + 2
    Rinv_lo = fp_pow_dn(invR_lo, a)
    p_poly = [0] * (D + 1)

    zR = rho_lo_fp * L
    coeff1 = (gR_lo_fp * Rinv_lo) >> F_BITS
    p_poly[0] += coeff1
    zR_pow = F_SCALE
    for r in range(1, D + 1):
        zR_pow = (zR_pow * zR) >> F_BITS
        p_poly[r] += ((coeff1 * zR_pow) >> F_BITS) // F_tab[r]

    p_poly[0] += (a + 2) * R_lo - gR_R_up - (a + 1) * gR_R_1mR_up
    p_poly[1] += L * R_lo - L * gR_R_1mR_up

    u_poly = [0] * (d_B + 1)
    u_poly[0] = nu_scaled_cut_hi_fp
    for u_hi, wb_hi, alo, (a_cap, p_cap_hi) in zip(u_hi_list, wb_hi_fp, a_lo_fp, u_cap_list):
        if alo == 0:
            u_poly[0] += wb_hi
            continue
        if a_cap is not None and a >= a_cap:
            u_poly[0] += ((wb_hi * p_cap_hi) + F_MASK) >> F_BITS
            continue
        p_hi = fp_pow_up(u_hi, a)
        base_hi = ((wb_hi * p_hi) + F_MASK) >> F_BITS
        z = alo * L
        if z > F_SCALE:
            u_poly[0] += base_hi
            continue
        u_poly[0] += base_hi
        z_dn = F_SCALE
        z_up = F_SCALE
        for r in range(1, d_B + 1):
            z_dn = (z_dn * z) >> F_BITS
            z_up = ((z_up * z) + F_MASK) >> F_BITS
            if (r & 1) == 0:
                num_u = ((base_hi * z_up) + F_MASK) >> F_BITS
                u_poly[r] += (num_u + F_tab[r] - 1) // F_tab[r]
            else:
                u_poly[r] -= ((base_hi * z_dn) >> F_BITS) // F_tab[r]

    q0 = (a + 1) * (a + 2)
    q1 = (2 * a + 3) * L
    q2 = L * L
    for r in range(d_B + 1):
        ur = u_poly[r]
        if ur != 0:
            p_poly[r] -= q0 * ur
            p_poly[r + 1] -= q1 * ur
            p_poly[r + 2] -= q2 * ur

    min_c = bernstein_min_int(p_poly, D, B_mat)
    return (min_c > 0), min_c


def sweep_bernstein_A(k_start, k_end, R, radial_atoms, alphas, d_A=7):
    """Adaptive zero-gap pure-integer Bernstein block sweep certifying A_k > 0 on [k_start, k_end]."""
    R_up = fp_up(R)
    u_lo_list = [fp_dn(t_i / R) for t_i, _ in radial_atoms]
    w_lo_list = [fp_dn(w_i) for _, w_i in radial_atoms]
    a_hi_fp = [0 if a_hi == 0 else fp_up(a_hi) for _, a_hi in alphas]
    _, B_mat = build_bernstein_matrix(d_A + 1)
    F_tab = fact_table(d_A + 1)

    cur = k_start
    blocks = 0
    step = max(1, cur // 20)
    while cur <= k_end:
        L = min(step, k_end - cur)
        ok, _ = check_block_A_int(cur, cur + L, R_up, u_lo_list, w_lo_list, a_hi_fp, d_A, B_mat, F_tab)
        while not ok:
            if L == 0:
                return {"pass": False, "fail_k": cur, "blocks": blocks}
            L = L // 2
            ok, _ = check_block_A_int(cur, cur + L, R_up, u_lo_list, w_lo_list, a_hi_fp, d_A, B_mat, F_tab)
        blocks += 1
        cur = cur + L + 1
        if L == step:
            step = min(max(step + step // 2, step + 1), max(1, cur // 5))
        else:
            step = max(1, L * 2)
    return {"pass": True, "blocks": blocks, "covered": k_end - k_start + 1}


def sweep_bernstein_B(k_start, k_end, q, R, radial_atoms, betas, alphas, gR_lo, rho_lo, C_nu_dyad, d_B=6):
    """Adaptive zero-gap pure-integer Bernstein block sweep certifying B_k > 0 on [k_start, k_end]."""
    one_m_R = Fraction(1) - R
    R_lo = fp_dn(R)
    invR_lo = fp_dn(Fraction(1) / R)
    gR_lo_fp = fp_dn(gR_lo)
    gR_R_up = fp_up(gR_lo * R)
    gR_R_1mR_up = fp_up(gR_lo * R * one_m_R)
    rho_lo_fp = fp_dn(rho_lo)

    u_hi_list = [fp_up(t_i / R) for t_i, _ in radial_atoms]
    wb_hi_fp = [fp_up(w_i * b_hi) for (_, w_i), (_, b_hi) in zip(radial_atoms, betas)]
    a_lo_fp = [0 if a_lo == 0 else fp_dn(a_lo) for a_lo, _ in alphas]
    _, B_mat = build_bernstein_matrix(d_B + 2)
    F_tab = fact_table(d_B + 2)

    q_over_R_d = dyad_from_frac(q / R)
    nu_scaled_cut_d = dyad_mul(C_nu_dyad, dyad_pow(q_over_R_d, k_start))
    nu_scaled_cut_hi_fp = dyad_to_fp_up(nu_scaled_cut_d)

    u_cap_list = []
    for u_hi, (a_lo, _) in zip(u_hi_list, alphas):
        if a_lo == 0:
            u_cap_list.append((None, None))
        else:
            a_cap = int(Fraction(110) / a_lo) + 1
            if a_cap <= k_end:
                u_cap_list.append((a_cap, fp_pow_up(u_hi, a_cap)))
            else:
                u_cap_list.append((None, None))

    cur = k_start
    blocks = 0
    max_rho_step = max(1, int(Fraction(35, 100) / rho_lo))
    step = min(max(1, cur // 20), max_rho_step)
    while cur <= k_end:
        L = min(step, k_end - cur, max_rho_step)
        ok, _ = check_block_B_int(cur, cur + L, R_lo, invR_lo, gR_lo_fp, gR_R_up, gR_R_1mR_up,
                                  rho_lo_fp, u_hi_list, wb_hi_fp, a_lo_fp, nu_scaled_cut_hi_fp,
                                  u_cap_list, d_B, B_mat, F_tab)
        while not ok:
            if L == 0:
                return {"pass": False, "fail_k": cur, "blocks": blocks}
            L = L // 2
            ok, _ = check_block_B_int(cur, cur + L, R_lo, invR_lo, gR_lo_fp, gR_R_up, gR_R_1mR_up,
                                      rho_lo_fp, u_hi_list, wb_hi_fp, a_lo_fp, nu_scaled_cut_hi_fp,
                                      u_cap_list, d_B, B_mat, F_tab)
        blocks += 1
        cur = cur + L + 1
        if L == step:
            step = min(max(step + step // 2, step + 1), max(1, cur // 5), max_rho_step)
        else:
            step = min(max(1, L * 2), max_rho_step)
    return {"pass": True, "blocks": blocks, "covered": k_end - k_start + 1}


def eval_exact_single_260(k, q, R, radial_atoms, betas, gR_lo, C_nu_dyad, k_cut, bits=260):
    """Independent 260-bit pure-rational Fraction spot check for high degree k >= k_cut."""
    Rkp1_lo, Rkp1_hi = iv_pow_pos((R, R), k + 1, bits)
    tau_lo = sig_down(Rkp1_lo / Fraction(k + 1), bits)
    tau_hi = sig_up(Rkp1_hi / Fraction(k + 1), bits)
    # Monotone exact upper bound: C_nu * q^k <= C_nu * q^{k_cut}
    nu_cut_d = dyad_mul(C_nu_dyad, dyad_pow(dyad_from_frac(q), k_cut))
    nu_hi = dyad_to_frac_hi(nu_cut_d)
    sum_w_lo = Fraction(0)
    sum_wb_hi = Fraction(0)
    for (t_i, w_i), (_, b_hi) in zip(radial_atoms, betas):
        if t_i < Fraction(99, 100):
            ek = min(k, 8000)
            tk_lo = Fraction(0)
            tk_hi = iv_pow_pos((t_i, t_i), ek, bits)[1]
        else:
            tk_lo, tk_hi = iv_pow_pos((t_i, t_i), k, bits)
        sum_w_lo += sig_down(w_i * tk_lo, bits)
        sum_wb_hi += sig_up(w_i * b_hi * tk_hi, bits)
    A_lo = sum_w_lo - tau_hi
    one_m_R = Fraction(1) - R
    num_J_lo = Fraction(1) - sig_up(Rkp1_hi * (Fraction(1) + Fraction(k + 1) * one_m_R), bits)
    J_lo = sig_down((gR_lo * num_J_lo) / Fraction((k + 1) * (k + 2)), bits) if num_J_lo > 0 else Fraction(0)
    B_lo = J_lo + tau_lo - sum_wb_hi - nu_hi
    return A_lo, B_lo, tau_hi


def verify_full(c, R, radial_atoms, kernel_dyads, k_cut, kB_tail, r1=None, r2=None,
                run_low=True, run_high=True, gR_scale=None, fixed_kA_tail=None,
                geom_cache=None, ker_cache=None):
    if geom_cache is not None:
        q, kappa, betas, gR_iv, alphas, rho_iv = geom_cache
    else:
        q, kappa, betas, gR_iv, alphas, rho_iv = compute_geometry(c, R, radial_atoms)
    if gR_scale is not None:
        gR_iv = (sig_down(gR_iv[0] * gR_scale, 260), sig_up(gR_iv[1] * gR_scale, 260))

    if ker_cache is not None:
        k_dyad, pref_w_lo, pref_w_hi, suff_C_dyad, C_nu_dyad, s_min_dyad = ker_cache
    else:
        k_dyad, pref_w_lo, pref_w_hi, suff_C_dyad, C_nu_dyad, s_min_dyad = prepare_kernel_tables(kernel_dyads)

    q_dyad = dyad_from_frac(q)
    nu_cut_dyad = dyad_mul(C_nu_dyad, dyad_pow(q_dyad, k_cut))
    nu_cut_hi = dyad_to_frac_hi(nu_cut_dyad)
    one_minus_R = Fraction(1) - R

    minA_low_e12 = 10 ** 18
    minA_low_k = -1
    minB_low_e12 = 10 ** 18
    minB_low_k = -1

    if run_low:
        n_rad = len(radial_atoms)
        n_ker = len(k_dyad)
        t_lo_fp = [fp_dn(t_i) for t_i, _ in radial_atoms]
        t_hi_fp = [fp_up(t_i) for t_i, _ in radial_atoms]
        w_lo_fp = [fp_dn(w_i) for _, w_i in radial_atoms]
        wb_hi_fp = [fp_up(w_i * b_hi) for (_, w_i), (_, b_hi) in zip(radial_atoms, betas)]
        R_lo_fp = fp_dn(R)
        R_hi_fp = fp_up(R)
        one_m_R_up_fp = fp_up(one_minus_R)
        gR_lo_fp = fp_dn(gR_iv[0])

        j_lo_ptr = n_ker
        j_hi_ptr = n_ker
        WIN_BITS = 136
        PREF_SHIFT = 132

        t_pow_lo = [F_SCALE] * n_rad
        t_pow_hi = [F_SCALE] * n_rad
        Rk_lo = F_SCALE
        Rk_hi = F_SCALE
        q_cur = DYAD_1
        SCALE_1E12 = 10 ** 12

        for k in range(k_cut):
            if k > 0 and (k & 127) == 0:
                q_cur = dyad_pow(q_dyad, k)
                Rk_lo = fp_pow_dn(R_lo_fp, k)
                Rk_hi = fp_pow_up(R_hi_fp, k)
                for idx in range(n_rad):
                    t_pow_lo[idx] = fp_pow_dn(t_lo_fp[idx], k)
                    t_pow_hi[idx] = fp_pow_up(t_hi_fp[idx], k)

            qlo, qhi, qe = q_cur
            while j_lo_ptr > 0 and (qe - k_dyad[j_lo_ptr - 1][2]) < WIN_BITS:
                j_lo_ptr -= 1
            while j_hi_ptr > 0 and (qe - k_dyad[j_hi_ptr - 1][2]) <= -WIN_BITS:
                j_hi_ptr -= 1
            if j_lo_ptr > j_hi_ptr:
                j_lo_ptr = j_hi_ptr

            acc_lo = (pref_w_lo[j_lo_ptr] * ((1 << PREF_SHIFT) - 1)) >> PREF_SHIFT
            acc_hi = pref_w_hi[j_lo_ptr]

            for idx_k in range(j_lo_ptr, j_hi_ptr):
                slo, shi, se, wlo, whi, we = k_dyad[idx_k]
                d = qe - se
                if d >= 0:
                    ql_a = qlo << d
                    sh_a = shi
                    qh_a = qhi << d
                    sl_a = slo
                else:
                    nd = -d
                    ql_a = qlo
                    sh_a = shi << nd
                    qh_a = qhi
                    sl_a = slo << nd

                den_l = ql_a + sh_a
                sh_w = we + F_BITS
                num_l = wlo * ql_a
                if sh_w >= 0:
                    acc_lo += (num_l << sh_w) // den_l
                else:
                    acc_lo += num_l // (den_l << (-sh_w))

                den_h = qh_a + sl_a
                num_h = whi * qh_a
                if sh_w >= 0:
                    num_h <<= sh_w
                    acc_hi += (num_h + den_h - 1) // den_h
                else:
                    den_h <<= (-sh_w)
                    acc_hi += (num_h + den_h - 1) // den_h

            if j_hi_ptr < n_ker:
                chi, ce = suff_C_dyad[j_hi_ptr]
                sh_s = qe + ce + F_BITS
                prod_s = qhi * chi
                if sh_s >= 0:
                    acc_hi += prod_s << sh_s
                else:
                    ns = -sh_s
                    if prod_s.bit_length() <= ns:
                        acc_hi += 1
                    else:
                        acc_hi += (prod_s + (1 << ns) - 1) >> ns

            Rkp1_lo = (Rk_lo * R_lo_fp) >> F_BITS
            Rkp1_hi = ((Rk_hi * R_hi_fp) + F_MASK) >> F_BITS
            kp1 = k + 1
            tau_lo = Rkp1_lo // kp1
            tau_hi = (Rkp1_hi + kp1 - 1) // kp1

            sum_w_lo = 0
            sum_wb_hi = 0
            for idx in range(n_rad):
                sum_w_lo += (w_lo_fp[idx] * t_pow_lo[idx]) >> F_BITS
                sum_wb_hi += ((wb_hi_fp[idx] * t_pow_hi[idx]) + F_MASK) >> F_BITS

            A_lo = sum_w_lo + acc_lo - tau_hi
            if A_lo <= 0:
                return {"pass": False, "reason": f"A_{k} <= 0 in exact low-degree check"}
            relA = (A_lo * SCALE_1E12) // tau_hi
            if relA < minA_low_e12:
                minA_low_e12 = relA
                minA_low_k = k

            fac_J_up = F_SCALE + kp1 * one_m_R_up_fp
            sub_J_up = ((Rkp1_hi * fac_J_up) + F_MASK) >> F_BITS
            num_J_lo = F_SCALE - sub_J_up
            J_lo = (gR_lo_fp * num_J_lo) // (F_SCALE * kp1 * (k + 2)) if num_J_lo > 0 else 0
            B_lo = J_lo + tau_lo - sum_wb_hi - acc_hi
            if B_lo <= 0:
                return {"pass": False, "reason": f"B_{k} <= 0 in exact low-degree check"}
            relB = (B_lo * SCALE_1E12) // tau_hi
            if relB < minB_low_e12:
                minB_low_e12 = relB
                minB_low_k = k

            q_cur = dyad_mul(q_cur, q_dyad)
            Rk_lo = Rkp1_lo
            Rk_hi = Rkp1_hi
            for idx in range(n_rad):
                t_pow_lo[idx] = (t_pow_lo[idx] * t_lo_fp[idx]) >> F_BITS
                t_pow_hi[idx] = ((t_pow_hi[idx] * t_hi_fp[idx]) + F_MASK) >> F_BITS

    # Analytic Tail A: exact w_R * (k_A + 1) > R
    t_R, w_R = radial_atoms[-1]
    require(t_R == R, "last radial atom must equal R")
    if fixed_kA_tail is not None:
        kA_tail = fixed_kA_tail
        if not (w_R * Fraction(kA_tail + 1) > R):
            return {"pass": False, "reason": f"Tail A inequality failed at kA_tail={kA_tail}"}
    else:
        kA_tail = (R.numerator * w_R.denominator) // (R.denominator * w_R.numerator)
        while not (w_R * Fraction(kA_tail + 1) > R):
            kA_tail += 1
        require(w_R * Fraction(kA_tail + 1) > R, "Tail A inequality failed")

    # Enforce strict positive domain on k_cut and kB_tail
    require(isinstance(k_cut, int) and not isinstance(k_cut, bool) and k_cut >= 1, "k_cut must be positive int")
    require(isinstance(kB_tail, int) and not isinstance(kB_tail, bool) and kB_tail >= k_cut, "kB_tail >= k_cut required")
    require(q < R, "Tail B domain precondition q < R failed")
    if r1 is None:
        r1 = R + Fraction(4, 5) * one_minus_R
    if r2 is None:
        r2 = R + Fraction(9, 10) * one_minus_R
    require(R < r1 < r2 < Fraction(1), "Tail B radii invalid")
    # Monotone upper bound q^(kB_tail+1) <= q^exp_q (using cap k_cut+500 to avoid multi-million-bit
    # exponentiation while remaining >300 orders of magnitude below s_min) checked against EVERY s_j
    exp_q = min(kB_tail + 1, k_cut + 500)
    require(exp_q <= kB_tail + 1, "Tail B exponent cap invariant violated")
    lhs_ratio_d = dyad_mul(dyad_pow(q_dyad, exp_q), dyad_from_frac(one_minus_R))
    R_minus_q_d = dyad_from_frac(R - q)
    for slo, shi, se, _, _, _ in k_dyad:
        rhs_ratio_d = dyad_mul((slo, shi, se), R_minus_q_d)
        if not dyad_lt_strict(lhs_ratio_d[1], lhs_ratio_d[2], rhs_ratio_d[0], rhs_ratio_d[2]):
            return {"pass": False, "reason": "Tail B kernel ratio condition failed"}

    r1_kB_lo = iv_pow_pos((r1, r1), kB_tail, 260)[0]
    tailB_lhs_lo = sig_down(gR_iv[0] * (Fraction(1) - r2) * (r2 - r1) * r1_kB_lo, 260)
    tailB_rhs_hi = nu_cut_hi
    for t_i, w_i in radial_atoms:
        if t_i < Fraction(99, 100):
            exp_cap = min(kB_tail, 8000)
        elif t_i < Fraction(999, 1000):
            exp_cap = min(kB_tail, 80000)
        else:
            exp_cap = kB_tail
        tailB_rhs_hi += sig_up(w_i * iv_pow_pos((t_i, t_i), exp_cap, 260)[1], 260)
    if not (tailB_lhs_lo > tailB_rhs_hi):
        return {"pass": False, "reason": "Tail B dominant comparison failed at k_B"}

    swA = None
    swB = None
    if run_high:
        swA = sweep_bernstein_A(k_cut, kA_tail - 1, R, radial_atoms, alphas, d_A=7)
        if not swA["pass"]:
            return {"pass": False, "reason": f"Bernstein A sweep failed at k={swA['fail_k']}"}
        swB = sweep_bernstein_B(k_cut, kB_tail - 1, q, R, radial_atoms, betas, alphas,
                                gR_iv[0], rho_iv[0], C_nu_dyad, d_B=6)
        if not swB["pass"]:
            return {"pass": False, "reason": f"Bernstein B sweep failed at k={swB['fail_k']}"}

    return {
        "pass": True,
        "gR_iv": gR_iv,
        "nu_cut_hi": nu_cut_hi,
        "kA_tail": kA_tail,
        "kB_tail": kB_tail,
        "tailB_lhs_lo": tailB_lhs_lo,
        "tailB_rhs_hi": tailB_rhs_hi,
        "minA_low_e12": minA_low_e12,
        "minA_low_k": minA_low_k,
        "minB_low_e12": minB_low_e12,
        "minB_low_k": minB_low_k,
        "swA": swA,
        "swB": swB,
        "q": q,
        "kappa": kappa,
        "betas": betas,
        "alphas": alphas,
        "rho_iv": rho_iv,
        "C_nu_dyad": C_nu_dyad,
        "ker_cache": (k_dyad, pref_w_lo, pref_w_hi, suff_C_dyad, C_nu_dyad, s_min_dyad),
    }


def run_negative_controls(c, R, radial_atoms, kernel_dyads, k_cut, kB_tail, res_primary):
    """Run 12 surgical planted-error negative controls exercising every proof stage and verifying stage match."""
    geom_ok = (res_primary["q"], res_primary["kappa"], res_primary["betas"],
               res_primary["gR_iv"], res_primary["alphas"], res_primary["rho_iv"])
    ker_ok = res_primary["ker_cache"]
    kA_ok = res_primary["kA_tail"]
    mid_idx = len(radial_atoms) - 5

    def shift_c(delta):
        c2 = c + delta
        q2 = c2 * c2
        rad2 = [(q2, radial_atoms[0][1])] + radial_atoms[1:]
        return verify_full(c2, R, rad2, kernel_dyads, k_cut=k_cut, kB_tail=kB_tail,
                           run_low=True, run_high=False, ker_cache=ker_ok)

    controls = [
        ("NC01_larger_c_+1e-5", "exact low-degree check", lambda: shift_c(Fraction(1, 100000))),
        ("NC02_tighter_c_+1e-7", "exact low-degree check", lambda: shift_c(Fraction(1, 10000000))),
        ("NC03_radial_down_1e-7", "exact low-degree check", lambda: verify_full(
            c, R, [(t, w * (Fraction(1) - Fraction(1, 10 ** 7))) for t, w in radial_atoms],
            kernel_dyads, k_cut=k_cut, kB_tail=kB_tail, run_low=True, run_high=False,
            geom_cache=geom_ok, ker_cache=ker_ok)),
        ("NC04_radial_up_1e-7", "exact low-degree check", lambda: verify_full(
            c, R, [(t, w * (Fraction(1) + Fraction(1, 10 ** 7))) for t, w in radial_atoms],
            kernel_dyads, k_cut=k_cut, kB_tail=kB_tail, run_low=True, run_high=False,
            geom_cache=geom_ok, ker_cache=ker_ok)),
        ("NC05_drop_first_kernel", "exact low-degree check", lambda: verify_full(
            c, R, radial_atoms, kernel_dyads[1:], k_cut=k_cut, kB_tail=kB_tail,
            run_low=True, run_high=False, geom_cache=geom_ok)),
        ("NC06_drop_tail_kernels", "exact low-degree check", lambda: verify_full(
            c, R, radial_atoms, kernel_dyads[:-500], k_cut=k_cut, kB_tail=kB_tail,
            run_low=True, run_high=False, geom_cache=geom_ok)),
        ("NC07_degrade_gammaR_-10pct", "Tail B dominant comparison failed", lambda: verify_full(
            c, R, radial_atoms, kernel_dyads, k_cut=k_cut, kB_tail=kB_tail,
            run_low=False, run_high=True, gR_scale=Fraction(9, 10),
            geom_cache=geom_ok, ker_cache=ker_ok)),
        ("NC08_undersized_kB_tail", "Tail B dominant comparison failed", lambda: verify_full(
            c, R, radial_atoms, kernel_dyads, k_cut=k_cut, kB_tail=kB_tail // 2,
            run_low=False, run_high=False, geom_cache=geom_ok, ker_cache=ker_ok)),
        ("NC09_weak_wR_tailA", "Tail A inequality failed", lambda: verify_full(
            c, R, radial_atoms[:-1] + [(radial_atoms[-1][0], radial_atoms[-1][1] * Fraction(1, 2))],
            kernel_dyads, k_cut=k_cut, kB_tail=kB_tail, run_low=False, run_high=False,
            fixed_kA_tail=kA_ok, geom_cache=geom_ok, ker_cache=ker_ok)),
        ("NC10_corrupt_radial_bernA", "Bernstein A sweep failed", lambda: verify_full(
            c, R, radial_atoms[:mid_idx] +
            [(radial_atoms[mid_idx][0], radial_atoms[mid_idx][1] * Fraction(1, 2))] +
            radial_atoms[mid_idx + 1:],
            kernel_dyads, k_cut=k_cut, kB_tail=kB_tail, run_low=False, run_high=True,
            geom_cache=geom_ok, ker_cache=ker_ok)),
        ("NC11_boost_radial_bernB", "Bernstein B sweep failed", lambda: verify_full(
            c, R, radial_atoms[:mid_idx] +
            [(radial_atoms[mid_idx][0], radial_atoms[mid_idx][1] * Fraction(101, 100))] +
            radial_atoms[mid_idx + 1:],
            kernel_dyads, k_cut=k_cut, kB_tail=kB_tail, run_low=False, run_high=True,
            geom_cache=geom_ok, ker_cache=ker_ok)),
        ("NC12_tiny_s_tailB_ratio", "Tail B kernel ratio condition failed", lambda: verify_full(
            c, R, radial_atoms,
            kernel_dyads + [(parse_pos_decimal_to_dyad("1e-20000"), parse_pos_decimal_to_dyad("1e-30"))],
            k_cut=k_cut, kB_tail=kB_tail, run_low=False, run_high=False, geom_cache=geom_ok)),
    ]

    out = []
    for name, expected_stage, fn in controls:
        r = fn()
        require(not r["pass"], f"Negative control {name} UNEXPECTEDLY PASSED!")
        require(expected_stage in r["reason"], f"Negative control {name} failed at wrong stage: {r['reason']}")
        out.append({"name": name, "rejected": True, "expected_stage": expected_stage, "reason": r["reason"]})
    return out


def ast_zero_float_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    flits = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, (float, complex))]
    bcalls = [
        n.lineno for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("float", "complex", "round", "N")
    ]
    bimps = []
    for n in ast.walk(tree):
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            nms = [a.name for a in n.names] if isinstance(n, ast.Import) else [n.module]
            for nm in nms:
                if nm in ("numpy", "scipy", "mpmath", "flint", "decimal", "math", "cmath", "statistics", "random"):
                    bimps.append((n.lineno, nm))
    asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    return {
        "float_literals": len(flits),
        "banned_calls": len(bcalls),
        "banned_imports": len(bimps),
        "assert_statements": len(asserts),
        "clean": not (flits or bcalls or bimps or asserts),
    }


def main():
    t0 = time.monotonic_ns()
    audit = ast_zero_float_audit(__file__)
    require(audit["clean"], f"AST zero-float / zero-assert audit failed: {audit}")
    print(f"[AST AUDIT] PASS: {audit}", flush=True)

    cert_path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_CERT_PATH
    with open(cert_path, "rb") as fh:
        raw = fh.read()
    sha = hashlib.sha256(raw).hexdigest()
    is_default = (os.path.realpath(cert_path) == os.path.realpath(DEFAULT_CERT_PATH))
    if is_default:
        require(sha == EXPECTED_SHA256, f"SHA mismatch: {sha} != {EXPECTED_SHA256}")
    print(f"[SHA-256] {os.path.basename(cert_path)} = {sha}", flush=True)

    data = json.loads(raw.decode("utf-8"), parse_float=reject_json_float, parse_constant=reject_json_float)
    c = parse_exact_decimal(data["c"])
    R = parse_exact_decimal(data["R"])
    k_cut_raw = data["k_cut"]
    kB_tail_raw = data["kB_tail"]
    require(isinstance(k_cut_raw, int) and not isinstance(k_cut_raw, bool) and k_cut_raw >= 1, "k_cut invalid")
    require(isinstance(kB_tail_raw, int) and not isinstance(kB_tail_raw, bool) and kB_tail_raw >= k_cut_raw, "kB_tail invalid")
    k_cut = k_cut_raw
    kB_tail = kB_tail_raw
    if is_default:
        require(c == EXPECTED_C, f"Unexpected c={c} != {EXPECTED_C}")
        require(R == EXPECTED_R, f"Unexpected R={R} != {EXPECTED_R}")
        require(k_cut == 16080 and kB_tail == 25000000, "Unexpected k_cut or kB_tail on default cert")
    radial_atoms = [(parse_exact_decimal(a["t"]), parse_exact_decimal(a["weight"])) for a in data["radial_atoms"]]
    kernel_dyads = [(parse_pos_decimal_to_dyad(a["s"]), parse_pos_decimal_to_dyad(a["weight"])) for a in data["kernel_atoms"]]

    q_chk = c * c
    require(radial_atoms[0][0] == q_chk and radial_atoms[-1][0] == R, "Endpoint radial atoms mismatch")
    for idx_r in range(1, len(radial_atoms)):
        require(radial_atoms[idx_r - 1][0] < radial_atoms[idx_r][0], "Radial atoms must be strictly increasing")
    for t_i, w_i in radial_atoms:
        require(q_chk <= t_i <= R and w_i > 0, "Invalid radial atom")
    require(len(kernel_dyads) > 0, "Empty kernel atoms")

    t_v = time.monotonic_ns()
    res = verify_full(c, R, radial_atoms, kernel_dyads, k_cut=k_cut, kB_tail=kB_tail,
                      run_low=True, run_high=True)
    dt_ms = (time.monotonic_ns() - t_v) // 1000000
    require(res["pass"], f"Primary certification failed: {res.get('reason')}")

    # Independent 260-bit exact Fraction spot checks across high-degree regime
    spot_ks = [k_cut, (k_cut + res["kB_tail"]) // 2, res["kB_tail"] - 1, res["kA_tail"] - 1]
    spot_results = []
    for sk in spot_ks:
        A_lo, B_lo, tau_hi = eval_exact_single_260(
            sk, res["q"], R, radial_atoms, res["betas"], res["gR_iv"][0], res["C_nu_dyad"], k_cut
        )
        require(A_lo > 0 and B_lo > 0, f"260-bit spot check failed at k={sk}")
        relA = (A_lo * Fraction(10 ** 12)) // tau_hi
        relB = (B_lo * Fraction(10 ** 12)) // tau_hi
        spot_results.append({"k": sk, "A_over_tau_e12": int(relA), "B_over_tau_e12": int(relB)})

    gR_lo_e12 = int((res["gR_iv"][0] * Fraction(10 ** 12)) // Fraction(1))
    gR_hi_e12 = int(((res["gR_iv"][1] * Fraction(10 ** 12)) + Fraction(1)) // Fraction(1))
    print(
        f"[PRIMARY PASS] c={data['c']} ({c.numerator}/{c.denominator}) R={data['R']} ({dt_ms} ms)\n"
        f"  Atoms: {len(radial_atoms)} radial, {len(kernel_dyads)} kernel\n"
        f"  gamma_R in [{gR_lo_e12}e-12, {gR_hi_e12}e-12]\n"
        f"  Low deg 0..{k_cut-1}: minA_rel={res['minA_low_e12']}e-12@k={res['minA_low_k']}, "
        f"minB_rel={res['minB_low_e12']}e-12@k={res['minB_low_k']}\n"
        f"  Bernstein A [{k_cut}..{res['kA_tail']-1}]: {res['swA']['blocks']} blocks covering {res['swA']['covered']} degs\n"
        f"  Bernstein B [{k_cut}..{res['kB_tail']-1}]: {res['swB']['blocks']} blocks covering {res['swB']['covered']} degs\n"
        f"  Tail A >= {res['kA_tail']}, Tail B >= {res['kB_tail']}\n"
        f"  260-bit spot checks: {spot_results}",
        flush=True,
    )

    t_nc = time.monotonic_ns()
    ncs = run_negative_controls(c, R, radial_atoms, kernel_dyads, k_cut, kB_tail, res)
    nc_ms = (time.monotonic_ns() - t_nc) // 1000000
    print(f"[NEGATIVE CONTROLS] {len(ncs)}/{len(ncs)} strictly rejected ({nc_ms} ms):", flush=True)
    for item in ncs:
        print(f"  REJECTED {item['name']}: {item['reason']}", flush=True)

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    if is_default:
        receipt = {
            "constant": "C_68a",
            "bound_decimal": data["c"],
            "bound_rational": f"{c.numerator}/{c.denominator}",
            "R": data["R"],
            "certificate_sha256": sha,
            "n_radial_atoms": len(radial_atoms),
            "n_kernel_atoms": len(kernel_dyads),
            "k_cut": k_cut,
            "kA_tail": res["kA_tail"],
            "kB_tail": res["kB_tail"],
            "minA_low_e12": int(res["minA_low_e12"]),
            "minA_low_k": int(res["minA_low_k"]),
            "minB_low_e12": int(res["minB_low_e12"]),
            "minB_low_k": int(res["minB_low_k"]),
            "bernstein_A_blocks": res["swA"]["blocks"],
            "bernstein_A_degrees": res["swA"]["covered"],
            "bernstein_B_blocks": res["swB"]["blocks"],
            "bernstein_B_degrees": res["swB"]["covered"],
            "spot_checks_260bit": spot_results,
            "negative_controls_rejected": len(ncs),
            "negative_controls": ncs,
            "ast_audit": audit,
            "primary_ms": int(dt_ms),
            "negative_controls_ms": int(nc_ms),
            "total_ms": int(elapsed_ms),
        }
        with open(RECEIPT_PATH, "w", encoding="utf-8") as fh:
            json.dump(receipt, fh, indent=2)
    print(f"[ALL PASS] Korenblum C_68a >= {data['c']} certified in {elapsed_ms} ms (0 floats, 0 asserts)", flush=True)


if __name__ == "__main__":
    main()
