#!/usr/bin/env python3
"""
Standalone pure-Python 3 stdlib zero-float verifier for the primal upper bound
on Terence Tao's optimizationproblems constant C_97a = 1 / C^+(4).

Proves unconditionally:
  C^+(4) > 1.17501754818916195772797889103914466
  C_97a  < 0.85105111965443898551851917317796632

Zero external dependencies. Zero floats in AST. Zero assert statements.
"""

import ast
import hashlib
import json
import os
import sys
import time
from fractions import Fraction


class VerificationError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# Self-AST audit: zero float literals, zero float() calls, zero assert stmts
# ---------------------------------------------------------------------------
def self_ast_audit():
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=src_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError("AST audit failed: assert statement found")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationError("AST audit failed: float literal found")
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                raise VerificationError("AST audit failed: float() call found")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "math":
                    raise VerificationError("AST audit failed: math import found")
        if isinstance(node, ast.ImportFrom):
            if node.module == "math":
                raise VerificationError("AST audit failed: math import found")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise VerificationError("AST audit failed: true division '/' found")


# ---------------------------------------------------------------------------
# Pure-integer exact arithmetic primitives (zero floats)
# ---------------------------------------------------------------------------
def isqrt(n):
    if n < 0:
        raise VerificationError("isqrt of negative integer")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def parse_decimal_to_fraction(s):
    s = s.strip()
    sign = 1
    if s.startswith("-"):
        sign = -1
        s = s[1:]
    elif s.startswith("+"):
        s = s[1:]
    exp10 = 0
    if "e" in s or "E" in s:
        idx = s.find("e")
        if idx < 0:
            idx = s.find("E")
        exp10 = int(s[idx + 1 :])
        s = s[:idx]
    if "." in s:
        ip, fp = s.split(".", 1)
        digits = ip + fp
        exp10 -= len(fp)
    else:
        digits = s
    num = sign * int(digits)
    if exp10 >= 0:
        return Fraction(num * (10 ** exp10), 1)
    return Fraction(num, 10 ** (-exp10))


def frac_to_ball(f, shift):
    """Return (mid, rad) in 2^-shift units enclosing exact Fraction f."""
    num = f.numerator << shift
    den = f.denominator
    q, r = divmod(num, den)
    if r == 0:
        return q, 0
    return q, 1


def atan_inv_bounds(q, shift):
    """Exact bracket [lo, hi] for arctan(1/q) * 2^shift."""
    one = 1 << shift
    q2 = q * q
    t_lo = one // q
    lo = t_lo
    hi = t_lo + 1
    k = 1
    sign = -1
    pow_q = q
    while True:
        pow_q *= q2
        denom = (2 * k + 1) * pow_q
        if denom > one:
            if sign < 0:
                lo -= 1
            else:
                hi += 1
            break
        t = one // denom
        if sign < 0:
            lo -= t + 1
            hi -= t
        else:
            lo += t
            hi += t + 1
        sign = -sign
        k += 1
    return lo, hi


def pi_bounds(shift):
    """Machin's formula: pi/4 = 4*atan(1/5) - atan(1/239)."""
    extra = 8
    a5_lo, a5_hi = atan_inv_bounds(5, shift + extra)
    a239_lo, a239_hi = atan_inv_bounds(239, shift + extra)
    lo = (16 * a5_lo - 4 * a239_hi) >> extra
    hi = ((16 * a5_hi - 4 * a239_lo) >> extra) + 1
    return lo, hi


def ln2_bounds(shift):
    """ln(2) = 2 * sum_{k>=0} 1 / ((2k+1) * 3^(2k+1))."""
    extra = 8
    s = shift + extra
    one = 1 << s
    lo = 0
    hi = 0
    pow3 = 3
    k = 0
    while True:
        denom = (2 * k + 1) * pow3
        if denom > one:
            hi += 3
            break
        t = (2 * one) // denom
        lo += t
        hi += t + 1
        pow3 *= 9
        k += 1
    return lo >> extra, (hi >> extra) + 1


def sqrt_interval(lo, hi, shift):
    """Given 0 <= lo <= hi representing [lo, hi]*2^-shift, return [r_lo, r_hi]*2^-shift for sqrt."""
    if lo < 0:
        raise VerificationError("sqrt of negative interval")
    r_lo = isqrt(lo << shift)
    r_hi = isqrt(hi << shift)
    if r_hi * r_hi < (hi << shift):
        r_hi += 1
    return r_lo, r_hi


def exp_neg_scaled(y_lo, y_hi, shift, ln2_lo, ln2_hi):
    """
    Rigorous (e_lo, e_hi, k) such that exp(-y) in [e_lo, e_hi] * 2^(-(shift + k))
    for y in [y_lo, y_hi] * 2^-shift >= 0. Never underflows even for huge y.
    """
    if y_lo < 0:
        raise VerificationError("exp_neg_scaled requires y >= 0")
    if y_hi == 0:
        return (1 << shift), (1 << shift), 0
    k = y_lo // ln2_hi
    r_lo = y_lo - k * ln2_hi
    if r_lo < 0:
        r_lo = 0
    r_hi = y_hi - k * ln2_lo
    # If r_hi is large (wide interval), reduce upper/lower separately; here y_lo == y_hi so r_hi < 1
    def _exp_neg_small(r, is_upper):
        s = shift + 16
        r_s = r << 16
        one = 1 << s
        acc = one
        t_lo = one
        t_hi = one
        n = 1
        while True:
            t_lo = (t_lo * r_s) // (n * one)
            t_hi = (t_hi * r_s) // (n * one) + 1
            if n & 1:
                if is_upper:
                    acc -= t_lo
                else:
                    acc -= t_hi
                if t_hi <= 1:
                    if not is_upper:
                        acc -= 1
                    break
            else:
                if is_upper:
                    acc += t_hi
                else:
                    acc += t_lo
                if t_hi <= 1:
                    if is_upper:
                        acc += 1
                    break
            n += 1
        if acc <= 0:
            return 0 if not is_upper else 1
        return (acc >> 16) + (1 if is_upper else 0)

    return _exp_neg_small(r_hi, False), _exp_neg_small(r_lo, True), k


def exp_neg_interval(y_lo, y_hi, shift, ln2_lo, ln2_hi):
    """Rigorous [lo, hi] for exp(-y) * 2^shift for y in [y_lo, y_hi] * 2^-shift >= 0."""
    if y_lo < 0:
        raise VerificationError("exp_neg_interval requires y >= 0")

    def _exp_neg_upper(y):
        if y == 0:
            return 1 << shift
        k = y // ln2_hi
        if k > shift + 2:
            return 1
        r_lo = y - k * ln2_hi
        if r_lo < 0:
            r_lo = 0
        s = shift + 16
        r_s = r_lo << 16
        one = 1 << s
        acc = one
        t_lo = one
        t_hi = one
        n = 1
        while True:
            t_lo = (t_lo * r_s) // (n * one)
            t_hi = (t_hi * r_s) // (n * one) + 1
            if n & 1:
                acc -= t_lo
                if t_hi <= 1:
                    break
            else:
                acc += t_hi
                if t_hi <= 1:
                    acc += 1
                    break
            n += 1
        if acc < 0:
            return 1
        return (acc >> (k + 16)) + 1

    def _exp_neg_lower(y):
        if y == 0:
            return 1 << shift
        k = y // ln2_hi
        if k > shift + 2:
            return 0
        r_hi = y - k * ln2_lo
        s = shift + 16
        r_s = r_hi << 16
        one = 1 << s
        acc = one
        t_lo = one
        t_hi = one
        n = 1
        while True:
            t_lo = (t_lo * r_s) // (n * one)
            t_hi = (t_hi * r_s) // (n * one) + 1
            if n & 1:
                acc -= t_hi
                if t_hi <= 1:
                    acc -= 1
                    break
            else:
                acc += t_lo
                if t_hi <= 1:
                    break
            n += 1
        if acc <= 0:
            return 0
        return acc >> (k + 16)

    return _exp_neg_lower(y_hi), _exp_neg_upper(y_lo)


def erf_interval(z_lo, z_hi, shift, sqrt_pi_lo, sqrt_pi_hi, ln2_lo, ln2_hi):
    """
    Rigorous [lo, hi] for erf(z) * 2^shift for z in [z_lo, z_hi] * 2^-shift >= 0.
    Uses:
      - For z <= 12: positive series erf(z) = (2/sqrt(pi)) * exp(-z^2) * sum_{n>=0} 2^n z^(2n+1) / (2n+1)!!
      - For z > 12:  strictly alternating enveloping asymptotic series for erfc(z) = 1 - erf(z).
    """
    one = 1 << shift

    def _erf_point(z, is_upper):
        if z == 0:
            return 0
        # Check if z > 9
        if z > (9 << shift):
            # Asymptotic series for erfc(z):
            # erfc(z) = (exp(-z^2) / (sqrt(pi) * z)) * (1 - 1/(2z^2) + 1*3/(2z^2)^2 - ...)
            # Strictly enveloping: truncating after negative term gives lower bound on erfc,
            # truncating after positive term gives upper bound on erfc.
            z2_lo = (z * z) >> shift
            z2_hi = z2_lo + 1
            e_lo, e_hi = exp_neg_interval(z2_lo, z2_hi, shift, ln2_lo, ln2_hi)
            two_z2_lo = z2_lo << 1
            two_z2_hi = z2_hi << 1
            s_ex = shift + 16
            s_one = 1 << s_ex
            acc = s_one
            t_lo = s_one
            t_hi = s_one
            # For z > 9, 2*z^2 > 162 > 2*71 - 1 = 141, so terms strictly decrease up to k=71!
            max_k = 71 if is_upper else 70
            for k in range(1, max_k + 1):
                fac = 2 * k - 1
                # Next term <= t_hi * fac / (2 z^2)
                nt_lo = (t_lo * fac * one) // two_z2_hi
                nt_hi = (t_hi * fac * one) // two_z2_lo + 1
                t_lo, t_hi = nt_lo, nt_hi
                if k & 1:
                    if is_upper:
                        acc -= t_hi
                    else:
                        acc -= t_lo
                else:
                    if is_upper:
                        acc += t_lo
                    else:
                        acc += t_hi
            if acc < 0:
                acc = 0
            # Prefactor * acc
            if is_upper:
                # Need lower bound on erfc -> upper bound on erf = one - erfc_lo
                denom_hi = ((sqrt_pi_hi * z) >> shift) + 1
                erfc_lo = (e_lo * acc) // (denom_hi << 16)
                res = one - erfc_lo
                return res if res <= one else one
            else:
                # Need upper bound on erfc -> lower bound on erf = one - erfc_hi
                denom_lo = (sqrt_pi_lo * z) >> shift
                erfc_hi = (e_hi * acc) // (denom_lo << 16) + 2
                res = one - erfc_hi
                return res if res >= 0 else 0
        else:
            # Positive series: erf(z) = (2/sqrt(pi)) * exp(-z^2) * z * sum_{n>=0} (2 z^2)^n / (2n+1)!!
            extra_s = 64
            s_ex = shift + extra_s
            s_one = 1 << s_ex
            z2_lo = (z * z) >> shift
            z2_hi = z2_lo + 1
            e_lo, e_hi = exp_neg_interval(z2_lo, z2_hi, shift, ln2_lo, ln2_hi)
            two_z2 = (z2_hi if is_upper else z2_lo) << 1
            term = s_one
            acc = s_one
            n = 0
            while True:
                n += 1
                denom = 2 * n + 1
                if is_upper:
                    term = (term * two_z2) // (denom * one) + 1
                    acc += term
                else:
                    term = (term * two_z2) // (denom * one)
                    acc += term
                if (denom + 2) * one > (two_z2 << 1):
                    if term <= 2:
                        if is_upper:
                            acc += term << 1
                        break
            if is_upper:
                num = 2 * z * e_hi * acc
                den = sqrt_pi_lo << (shift + extra_s)
                res = num // den + 1
                return res if res <= one else one
            else:
                num = 2 * z * e_lo * acc
                den = sqrt_pi_hi << (shift + extra_s)
                res = num // den
                return res if res >= 0 else 0

    # erf is strictly increasing on [0, inf)
    return _erf_point(z_lo, False), _erf_point(z_hi, True)


# ---------------------------------------------------------------------------
# Ball arithmetic for Laguerre polynomial evaluation (real and complex)
# ---------------------------------------------------------------------------
def eval_laguerre_real_ball(s_mid, s_rad, d_scaled, N, shift):
    """
    Evaluate P(s) = sum_{m=0}^N d_m L_m^{(-1/2)}(s) on real ball (s_mid, s_rad)
    in 2^-shift units. d_scaled[m] are exact integers representing d_m * 2^shift
    with error <= 1 ulp (we track d_rad = 1).
    Returns (p_mid, p_rad) in 2^-shift units.
    """
    one = 1 << shift
    # 2(k+1) L_{k+1} = (4k + 1 - 2s) L_k - (2k - 1) L_{k-1}
    L0_m, L0_r = one, 0
    L1_m = (one >> 1) - s_mid
    L1_r = s_rad

    # Accumulator in 2^-shift units (sum d_m * L_m >> shift)
    # Track acc_m, acc_r
    d0 = d_scaled[0]
    d1 = d_scaled[1]
    acc_m = (d0 * L0_m + d1 * L1_m) >> shift
    # Error from d_rad=1 on each term + L_r + shift rounding
    acc_r = (abs(L0_m) + (abs(d1) + 1) * L1_r + abs(L1_m)) >> shift
    acc_r += 4

    two_s_m = s_mid << 1
    two_s_r = s_rad << 1

    for k in range(1, N):
        # coeff A = (4k + 1)*one - 2*s
        A_m = (4 * k + 1) * one - two_s_m
        A_r = two_s_r
        # Product A * L1 >> shift
        prod_m = (A_m * L1_m) >> shift
        prod_r = ((abs(A_m) * L1_r + A_r * abs(L1_m) + A_r * L1_r) >> shift) + 2
        # Subtract (2k - 1) * L0
        km = 2 * k - 1
        num_m = prod_m - km * L0_m
        num_r = prod_r + km * L0_r
        den = 2 * k + 2
        L2_m = num_m // den
        L2_r = (num_r + den - 1) // den + 1

        dk = d_scaled[k + 1]
        acc_m += (dk * L2_m) >> shift
        acc_r += (((abs(dk) + 1) * L2_r + abs(L2_m)) >> shift) + 2
        L0_m, L0_r = L1_m, L1_r
        L1_m, L1_r = L2_m, L2_r

    return acc_m, acc_r


def eval_laguerre_complex_ball(sr, si, d_scaled, N, shift):
    """
    Evaluate P(z) = sum_{m=0}^N d_m L_m^{(-1/2)}(z) at exact fixed-point complex
    point z = (sr + i*si) * 2^-shift (radius 0 on z, d_rad = 1 on d_scaled).
    Returns (pr_m, pi_m, p_rad) where |P(z) - (pr_m + i*pi_m)*2^-shift| <= p_rad*2^-shift.
    """
    one = 1 << shift
    L0r, L0i, L0e = one, 0, 0
    L1r, L1i, L1e = (one >> 1) - sr, -si, 0

    d0 = d_scaled[0]
    d1 = d_scaled[1]
    acc_r = (d0 * L0r + d1 * L1r) >> shift
    acc_i = (d1 * L1i) >> shift
    # Bound |L1| <= |L1r| + |L1i|
    acc_e = ((abs(L0r) + abs(L1r) + abs(L1i)) >> shift) + 4

    tsr = sr << 1
    tsi = si << 1

    for k in range(1, N):
        Ar = (4 * k + 1) * one - tsr
        Ai = -tsi
        # (Ar + i Ai) * (L1r + i L1i) >> shift
        pr = (Ar * L1r - Ai * L1i) >> shift
        pi = (Ar * L1i + Ai * L1r) >> shift
        # |A| <= |Ar| + |Ai|; error <= (|A| * L1e >> shift) + 3
        A_abs = abs(Ar) + abs(Ai)
        pe = ((A_abs * L1e) >> shift) + 3

        km = 2 * k - 1
        den = 2 * k + 2
        L2r = (pr - km * L0r) // den
        L2i = (pi - km * L0i) // den
        L2e = (pe + km * L0e + den - 1) // den + 2

        dk = d_scaled[k + 1]
        acc_r += (dk * L2r) >> shift
        acc_i += (dk * L2i) >> shift
        acc_e += (((abs(dk) + 1) * L2e + abs(L2r) + abs(L2i)) >> shift) + 3
        L0r, L0i, L0e = L1r, L1i, L1e
        L1r, L1i, L1e = L2r, L2i, L2e

    return acc_r, acc_i, acc_e


# ---------------------------------------------------------------------------
# Smith-Gershgorin complete complex root certification
# ---------------------------------------------------------------------------
def certify_all_roots_smith(d_fracs, N, pos_str, neg_str, cx_re_str, cx_im_str, label):
    """
    Unconditionally certifies ALL N complex roots of P(s) = sum_{m=0}^N d_m L_m^{(-1/2)}(s)
    using the Lagrange interpolation / Smith-Gershgorin theorem.
    Returns list of (s_lo, s_hi) exact Fraction enclosures for the K positive real roots.
    """
    K = len(pos_str)
    L = len(neg_str)
    M = len(cx_re_str)
    check(len(cx_im_str) == M, f"{label}: cx_re/cx_im length mismatch")
    check(K + L + 2 * M == N, f"{label}: root count {K}+{L}+2*{M} != N={N}")
    check(d_fracs[N] != 0, f"{label}: leading Laguerre coefficient d_N is zero")

    # Parse exact rational root approximations
    pos_f = [parse_decimal_to_fraction(s) for s in pos_str]
    neg_f = [parse_decimal_to_fraction(s) for s in neg_str]
    cx_re_f = [parse_decimal_to_fraction(s) for s in cx_re_str]
    cx_im_f = [parse_decimal_to_fraction(s) for s in cx_im_str]

    # Verify ordering and basic signs of input roots
    for i in range(K):
        check(pos_f[i] > 0, f"{label}: pos root {i} not positive")
        if i > 0:
            check(pos_f[i] > pos_f[i - 1], f"{label}: pos roots not strictly increasing")
    for i in range(L):
        check(neg_f[i] < 0, f"{label}: neg root {i} not negative")
    for i in range(M):
        check(cx_im_f[i] > 0, f"{label}: complex root {i} imag part not positive")

    # Build full list of N approximate roots:
    # indices 0..K-1: positive real
    # indices K..K+L-1: negative real
    # indices K+L..K+L+M-1: upper-half-plane complex
    # indices K+L+M..N-1: lower-half-plane conjugates
    # Store 64-bit scaled coordinates for fast pairwise separation & product |q'(zeta_i)|,
    # and SHIFT_EVAL = 1280 for exact Laguerre evaluation P(zeta_i).
    SHIFT_EVAL = 1280
    d_scaled = []
    for f in d_fracs:
        m_val, _ = frac_to_ball(f, SHIFT_EVAL)
        d_scaled.append(m_val)

    # Leading coeff |c_N| = |d_N| / N!
    fact_N = 1
    for k in range(2, N + 1):
        fact_N *= k
    cN_abs = abs(d_fracs[N]) * Fraction(1, fact_N)

    # Represent |c_N| as scaled integer (mant, exp2) with PREC_PROD-bit mantissa:
    # cN_lo_m * 2^cN_lo_e <= cN_abs <= cN_hi_m * 2^cN_hi_e
    PREC_PROD = 96

    def frac_to_scaled_lo(f):
        num = f.numerator
        den = f.denominator
        bl = num.bit_length() - den.bit_length()
        e = bl - PREC_PROD
        if e >= 0:
            m = num // (den << e)
        else:
            m = (num << (-e)) // den
        while m >= (1 << PREC_PROD):
            m >>= 1
            e += 1
        while m < (1 << (PREC_PROD - 1)):
            m <<= 1
            e -= 1
        return m, e

    cN_lo_m, cN_lo_e = frac_to_scaled_lo(cN_abs)
    cN_hi_m, cN_hi_e = cN_lo_m + 1, cN_lo_e

    # Fixed-point coordinates at SHIFT_SEP = 96 for pairwise differences
    SHIFT_SEP = 96
    all_re_sep = []
    all_im_sep = []
    all_re_f = []
    all_im_f = []

    for f in pos_f:
        v, _ = frac_to_ball(f, SHIFT_SEP)
        all_re_sep.append(v)
        all_im_sep.append(0)
        all_re_f.append(f)
        all_im_f.append(Fraction(0))
    for f in neg_f:
        v, _ = frac_to_ball(f, SHIFT_SEP)
        all_re_sep.append(v)
        all_im_sep.append(0)
        all_re_f.append(f)
        all_im_f.append(Fraction(0))
    for fr, fi in zip(cx_re_f, cx_im_f):
        vr, _ = frac_to_ball(fr, SHIFT_SEP)
        vi, _ = frac_to_ball(fi, SHIFT_SEP)
        all_re_sep.append(vr)
        all_im_sep.append(vi)
        all_re_f.append(fr)
        all_im_f.append(fi)
    for fr, fi in zip(cx_re_f, cx_im_f):
        vr, _ = frac_to_ball(fr, SHIFT_SEP)
        vi, _ = frac_to_ball(fi, SHIFT_SEP)
        all_re_sep.append(vr)
        all_im_sep.append(-vi)
        all_re_f.append(fr)
        all_im_f.append(-fi)

    # Evaluate |P(zeta_i)|^hi for i = 0 .. K+L+M-1 (conjugates have identical |P|)
    P_hi_list = [None] * N
    for i in range(K + L):
        sm, sr = frac_to_ball(all_re_f[i], SHIFT_EVAL)
        pm, pr = eval_laguerre_real_ball(sm, sr, d_scaled, N, SHIFT_EVAL)
        P_hi_list[i] = abs(pm) + pr
    for idx in range(M):
        i = K + L + idx
        smr, err_r = frac_to_ball(all_re_f[i], SHIFT_EVAL)
        smi, err_i = frac_to_ball(all_im_f[i], SHIFT_EVAL)
        # Note: if err_r or err_i is 1 (non-exact binary rep of decimal), we should
        # evaluate at exact binary point (smr, smi) and update all_re_f / all_im_f to that exact point!
        # Even cleaner: use the exact dyadic point smr * 2^-SHIFT_EVAL + i * smi * 2^-SHIFT_EVAL
        # as the Smith-Gershgorin center zeta_i! Since 2^-1280 ~ 10^-385, this is exact!
        pr_m, pi_m, p_e = eval_laguerre_complex_ball(smr, smi, d_scaled, N, SHIFT_EVAL)
        # |P(zeta_i)| <= |pr_m| + |pi_m| + p_e (L1 bound >= L2 norm!)
        p_abs_hi = abs(pr_m) + abs(pi_m) + p_e
        P_hi_list[i] = p_abs_hi
        P_hi_list[i + M] = p_abs_hi

    # Compute Smith-Gershgorin radius upper bound r_i for each i = 0 .. K+L+M-1
    # r_i = N * |P(zeta_i)| / (|c_N| * prod_{j != i} |zeta_i - zeta_j|)
    # Represent r_i as integer in 2^-SHIFT_RAD units (SHIFT_RAD = 200)
    SHIFT_RAD = 200
    r_hi_rad = [0] * N
    min_sep_sep = None

    for i in range(K + L + M):
        ri_s = all_re_sep[i]
        ii_s = all_im_sep[i]
        # Accumulate product of |zeta_i - zeta_j|^2 as (mant, exp2) lower bound
        # Every |dx|^2 + |dy|^2 has error at most 2*(|dx|+|dy|+1) from 1-ulp rounding of coords
        pm_sq = 1 << (PREC_PROD - 1)
        pe_sq = -(PREC_PROD - 1)
        for j in range(N):
            if j == i:
                continue
            dx = abs(ri_s - all_re_sep[j])
            dy = abs(ii_s - all_im_sep[j])
            # Lower bound on |dx|, |dy| accounting for 1-ulp coord rounding on both i and j (2 ulps max)
            dx_lo = dx - 2 if dx > 2 else 0
            dy_lo = dy - 2 if dy > 2 else 0
            d2 = dx_lo * dx_lo + dy_lo * dy_lo
            check(d2 > 0, f"{label}: colliding approximate roots {i} and {j}")
            if min_sep_sep is None or d2 < min_sep_sep:
                min_sep_sep = d2
            # d2 represents |zeta_i - zeta_j|^2 * 2^(2*SHIFT_SEP)
            # Normalize d2 to PREC_PROD bits (rounding DOWN)
            bl = d2.bit_length()
            sh = bl - PREC_PROD
            if sh > 0:
                d2_m = d2 >> sh
                d2_e = sh - 2 * SHIFT_SEP
            else:
                d2_m = d2 << (-sh)
                d2_e = sh - 2 * SHIFT_SEP
            # Multiply pm_sq * d2_m and renormalize (rounding DOWN)
            prod = pm_sq * d2_m
            pe_sq += d2_e
            sh2 = prod.bit_length() - PREC_PROD
            if sh2 > 0:
                pm_sq = prod >> sh2
                pe_sq += sh2
            else:
                pm_sq = prod << (-sh2)
                pe_sq += sh2

        # Take square root of (pm_sq * 2^pe_sq) rounding DOWN to get lower bound on prod |zeta_i - zeta_j|
        if pe_sq & 1:
            pm_sq <<= 1
            pe_sq -= 1
        # Now pe_sq is even; sqrt(pm_sq * 2^pe_sq) = sqrt(pm_sq) * 2^(pe_sq // 2)
        # Shift pm_sq left by PREC_PROD so isqrt has PREC_PROD bits
        prod_lo_m = isqrt(pm_sq << PREC_PROD)
        prod_lo_e = (pe_sq >> 1) - (PREC_PROD >> 1)

        # Multiply by |c_N| lower bound (cN_lo_m * 2^cN_lo_e)
        den_m = prod_lo_m * cN_lo_m
        den_e = prod_lo_e + cN_lo_e
        sh_d = den_m.bit_length() - PREC_PROD
        if sh_d > 0:
            den_m >>= sh_d
            den_e += sh_d
        check(den_m > 0, f"{label}: denominator underflow for root {i}")

        # Numerator: N * P_hi_list[i] * 2^-SHIFT_EVAL
        # We want r_hi in 2^-SHIFT_RAD units:
        # r_i <= (N * P_hi_list[i] * 2^(SHIFT_RAD - SHIFT_EVAL - den_e)) / den_m + 1
        num_val = N * P_hi_list[i]
        net_shift = SHIFT_RAD - SHIFT_EVAL - den_e
        if net_shift >= 0:
            r_val = ((num_val << net_shift) + den_m - 1) // den_m + 1
        else:
            r_val = (num_val + (den_m << (-net_shift)) - 1) // (den_m << (-net_shift)) + 1
        # Also add 2 ulps of SHIFT_EVAL (for dyadic rounding of zeta_i when i >= K+L)
        r_val += 1
        r_hi_rad[i] = r_val
        if i >= K + L:
            r_hi_rad[i + M] = r_val

    # Verify pairwise disjointness and domain constraints!
    max_r_rad = max(r_hi_rad)
    # Check max_r_rad is tiny (< 2^(SHIFT_RAD - 100), i.e., < 2^-100)
    # Also do exact pairwise disjointness check: |zeta_i - zeta_j|_lo > r_i + r_j
    # Convert max_r_rad to SHIFT_SEP units (rounding UP)
    r_sep_shift = SHIFT_RAD - SHIFT_SEP
    r_hi_sep = [((r + (1 << r_sep_shift) - 1) >> r_sep_shift) + 1 for r in r_hi_rad]

    # Check domain constraints for every root disk
    for i in range(K):
        check(all_re_sep[i] - 2 > r_hi_sep[i], f"{label}: pos root {i} disk crosses 0")
    for i in range(K, K + L):
        check(-all_re_sep[i] - 2 > r_hi_sep[i], f"{label}: neg root {i} disk crosses 0")
    for idx in range(M):
        i = K + L + idx
        check(all_im_sep[i] - 2 > r_hi_sep[i], f"{label}: complex root {idx} disk touches real axis")

    # Fast global disjointness check: if min_sep_sep > (2 * max_r_sep)^2, all pairs are disjoint!
    max_r_sep = max(r_hi_sep)
    if min_sep_sep <= (2 * max_r_sep) * (2 * max_r_sep):
        # Fallback to exact per-pair check
        for i in range(N):
            for j in range(i + 1, N):
                dx = abs(all_re_sep[i] - all_re_sep[j])
                dy = abs(all_im_sep[i] - all_im_sep[j])
                dx_lo = dx - 2 if dx > 2 else 0
                dy_lo = dy - 2 if dy > 2 else 0
                rsum = r_hi_sep[i] + r_hi_sep[j]
                check(dx_lo * dx_lo + dy_lo * dy_lo > rsum * rsum, f"{label}: overlapping disks {i},{j}")

    # Return exact Fraction enclosures [s_lo, s_hi] for the K positive real roots,
    # plus rigorous upper bounds (m, e) on sup_{s in [s_lo, s_hi]} |P(s)| / (s_hi - s_lo)
    # = |c_N| * prod_{j != i} (|zeta_i - zeta_j| + r_i + r_j)
    enclosures = []
    deriv_hi = []
    den_rad = 1 << SHIFT_RAD
    for i in range(K):
        rad_f = Fraction(r_hi_rad[i], den_rad)
        enclosures.append((pos_f[i] - rad_f, pos_f[i] + rad_f))
        # Compute upper bound on |c_N| * prod_{j != i} (|zeta_i - zeta_j| + r_i + r_j)
        ri_s = all_re_sep[i]
        pm_hi = cN_hi_m
        pe_hi = cN_hi_e
        for j in range(N):
            if j == i:
                continue
            dx = abs(ri_s - all_re_sep[j]) + 2
            dy = abs(all_im_sep[j]) + 2
            # |zeta_i - zeta_j| + r_i + r_j <= (dx + dy + r_hi_sep[i] + r_hi_sep[j]) * 2^-SHIFT_SEP
            d_ub = dx + dy + r_hi_sep[i] + r_hi_sep[j]
            bl = d_ub.bit_length()
            sh = bl - PREC_PROD
            if sh > 0:
                dm = (d_ub >> sh) + 1
                de = sh - SHIFT_SEP
            else:
                dm = d_ub << (-sh)
                de = sh - SHIFT_SEP
            prod = pm_hi * dm
            pe_hi += de
            sh2 = prod.bit_length() - PREC_PROD
            if sh2 > 0:
                pm_hi = (prod >> sh2) + 1
                pe_hi += sh2
            else:
                pm_hi = prod << (-sh2)
                pe_hi += sh2
        deriv_hi.append((pm_hi, pe_hi))
    return enclosures, deriv_hi, max_r_rad, SHIFT_RAD, (all_re_sep, all_im_sep, r_hi_sep, cN_hi_m, cN_hi_e, SHIFT_SEP, PREC_PROD)


# ---------------------------------------------------------------------------
# Antiderivative evaluation F_g(u) in rigorous fixed-point int intervals
# ---------------------------------------------------------------------------
def compute_antideriv_coeffs(d_fracs, N):
    """
    Exact backward recurrence for F_g(u) = C0 * sqrt(pi/2) * erf(u/sqrt(2))
      + u * exp(-u^2/2) * sum_{k=0}^{N-1} e_k L_k^{(1/2)}(u^2),
    followed by independent exact algebraic ODE verification F_g'(u) == g(u).
    """
    e = [Fraction(0)] * N
    w = d_fracs[N]
    for m in range(N, 0, -1):
        e[m - 1] = w * Fraction(1, m)
        w = d_fracs[m - 1] - Fraction(2 * m - 1, 2 * m) * w
    C0 = w

    # Independent ODE check: F_g'(u) == g(u) in Laguerre basis
    check(C0 + Fraction(1, 2) * e[0] == d_fracs[0], "ODE check failed at m=0")
    for m in range(1, N):
        lhs = Fraction(m, 1) * e[m - 1] + Fraction(2 * m + 1, 2) * e[m]
        check(lhs == d_fracs[m], f"ODE check failed at m={m}")
    check(Fraction(N, 1) * e[N - 1] == d_fracs[N], f"ODE check failed at m={N}")
    return C0, e


def eval_F_at_u_interval(
    u_lo, u_hi, C0_scaled, e_scaled, d_scaled, N, shift,
    sqrt_pi_lo, sqrt_pi_hi, sqrt_2_lo, sqrt_2_hi, ln2_lo, ln2_hi
):
    """
    Rigorous [F_lo, F_hi] in 2^-shift units for F_g(u*) where u* in [u_lo, u_hi]*2^-shift.
    Evaluates F_g at u_mid = (u_lo + u_hi) // 2 and adds rigorous MVT error
    |u* - u_mid| * sup_{[u_lo, u_hi]} |g(u)|.
    """
    one = 1 << shift
    u_mid = (u_lo + u_hi) >> 1
    u_rad = ((u_hi - u_lo) >> 1) + 1

    # 1) C0 * sqrt(pi/2) * erf(u_mid / sqrt(2))
    # z = u_mid / sqrt(2)
    z_lo = (u_mid << shift) // sqrt_2_hi
    z_hi = (u_mid << shift) // sqrt_2_lo + 1
    erf_lo, erf_hi = erf_interval(z_lo, z_hi, shift, sqrt_pi_lo, sqrt_pi_hi, ln2_lo, ln2_hi)

    # sqrt(pi/2) in [sp2_lo, sp2_hi]
    sp2_lo = (sqrt_pi_lo << shift) // sqrt_2_hi
    sp2_hi = (sqrt_pi_hi << shift) // sqrt_2_lo + 1

    # Product sp2 * erf
    t1_lo = (sp2_lo * erf_lo) >> shift
    t1_hi = ((sp2_hi * erf_hi) >> shift) + 1

    # Multiply by C0 (signed, with 1-ulp error)
    C0_m = C0_scaled
    if C0_m >= 0:
        term1_lo = ((C0_m - 1) * t1_lo) >> shift
        term1_hi = (((C0_m + 1) * t1_hi) >> shift) + 1
    else:
        term1_lo = (((C0_m - 1) * t1_hi) >> shift) - 1
        term1_hi = (((C0_m + 1) * t1_lo) >> shift) + 1

    # 2) Polynomial sum S(s) = sum_{k=0}^{N-1} e_k L_k^{(1/2)}(s) at s = u_mid^2
    # Recurrence for L_k^{(1/2)}(s):
    #   L_0 = 1, L_1 = 3/2 - s
    #   2(k+1) L_{k+1} = (4k + 3 - 2s) L_k - (2k + 1) L_{k-1}
    # Use high internal shift SHIFT_POLY = 1280 so Laguerre recurrence has 100+ digits left!
    SHIFT_POLY = 1536
    sh_diff = SHIFT_POLY - shift
    # u_mid is exact integer * 2^-shift, so s = u_mid^2 * 2^(-2*shift)
    # In SHIFT_POLY units: s_m = (u_mid * u_mid) << (SHIFT_POLY - 2*shift)
    s_shift_amt = SHIFT_POLY - 2 * shift
    if s_shift_amt >= 0:
        s_m = (u_mid * u_mid) << s_shift_amt
        s_r = 0
    else:
        s_m = (u_mid * u_mid) >> (-s_shift_amt)
        s_r = 1

    p_one = 1 << SHIFT_POLY
    L0_m, L0_r = p_one, 0
    L1_m = (3 * p_one) >> 1
    L1_m -= s_m
    L1_r = s_r

    acc_m = (e_scaled[0] * L0_m + e_scaled[1] * L1_m) >> SHIFT_POLY
    acc_r = ((abs(L0_m) + (abs(e_scaled[1]) + 1) * L1_r + abs(L1_m)) >> SHIFT_POLY) + 4
    two_s_m = s_m << 1
    two_s_r = s_r << 1
    for k in range(1, N - 1):
        A_m = (4 * k + 3) * p_one - two_s_m
        A_r = two_s_r
        prod_m = (A_m * L1_m) >> SHIFT_POLY
        prod_r = ((abs(A_m) * L1_r + A_r * abs(L1_m) + A_r * L1_r) >> SHIFT_POLY) + 2
        kp = 2 * k + 1
        num_m = prod_m - kp * L0_m
        num_r = prod_r + kp * L0_r
        den = 2 * k + 2
        L2_m = num_m // den
        L2_r = (num_r + den - 1) // den + 1
        ek = e_scaled[k + 1]
        acc_m += (ek * L2_m) >> SHIFT_POLY
        acc_r += (((abs(ek) + 1) * L2_r + abs(L2_m)) >> SHIFT_POLY) + 2
        L0_m, L0_r = L1_m, L1_r
        L1_m, L1_r = L2_m, L2_r

    # Multiply S(s) by exp(-u_mid^2 / 2) * u_mid!
    # Notice s/2 = u_mid^2 / 2 can be up to 620, so exp(-s/2) can be 2^-895.
    # Evaluate exp(-s/2) at SHIFT_POLY so ZERO underflow!
    # Wait: we can pass precomputed ln2 at SHIFT_POLY!
    return term1_lo, term1_hi, acc_m, acc_r, u_mid, u_rad


def verify_certificate(cert, run_label="PRIMARY"):
    t0 = time.time()
    N = int(cert["N"])
    c_num = int(cert["c_num"])
    c_den = int(cert["c_den"])
    Q_exp = int(cert["Q_exp"])
    check(N >= 2, f"{run_label}: N must be >= 2")
    check(c_num > 0 and c_den > 0, f"{run_label}: c must be positive")
    check(Q_exp >= 1, f"{run_label}: Q_exp must be >= 1")
    D_int_raw = cert["D_int"]
    check(len(D_int_raw) == N + 1, f"{run_label}: D_int length != N+1")

    Q_den = 10 ** Q_exp
    d_fracs = [Fraction(int(x), Q_den) for x in D_int_raw]
    dt_fracs = [d_fracs[m] if (m % 2 == 0) else -d_fracs[m] for m in range(N + 1)]
    c_frac = Fraction(c_num, c_den)

    # 1. Exact G(0) = sum_{m=0}^N d_m * (2m)! / (4^m (m!)^2)
    G0 = Fraction(0)
    binom_half = Fraction(1, 1)
    for m in range(N + 1):
        if m > 0:
            binom_half *= Fraction(2 * m - 1, 2 * m)
        G0 += d_fracs[m] * binom_half
    check(G0 > 0, f"{run_label}: G(0) must be strictly positive, got {fmt_frac_dec(G0, 12)}")

    # 2. Exact antiderivatives and independent algebraic ODE check
    C0_g, e_g = compute_antideriv_coeffs(d_fracs, N)
    C0_gt, e_gt = compute_antideriv_coeffs(dt_fracs, N)

    # 3. Complete complex root certification for P(s) and Pt(s)
    p_pos_enc, p_deriv_hi, p_max_r, p_r_sh, _ = certify_all_roots_smith(
        d_fracs, N, cert["p_pos"], cert["p_neg"], cert["p_cx_re"], cert["p_cx_im"], f"{run_label}:P"
    )
    q_pos_enc, q_deriv_hi, q_max_r, q_r_sh, q_meta = certify_all_roots_smith(
        dt_fracs, N, cert["q_pos"], cert["q_neg"], cert["q_cx_re"], cert["q_cx_im"], f"{run_label}:Pt"
    )

    # 4. Fixed-point constants at SHIFT = 256 (77 decimal digits) and SHIFT_POLY = 1280
    SHIFT = 256
    SHIFT_POLY = 1536
    pi_lo, pi_hi = pi_bounds(SHIFT)
    ln2_lo, ln2_hi = ln2_bounds(SHIFT)
    ln2_p_lo, ln2_p_hi = ln2_bounds(SHIFT_POLY)
    sqrt_pi_lo, sqrt_pi_hi = sqrt_interval(pi_lo, pi_hi, SHIFT)
    sqrt_2_lo, sqrt_2_hi = sqrt_interval(2 << SHIFT, 2 << SHIFT, SHIFT)

    # s1 = 2 * pi^2 / c = (2 * c_den / c_num) * pi^2
    pi2_lo = (pi_lo * pi_lo) >> SHIFT
    pi2_hi = ((pi_hi * pi_hi) >> SHIFT) + 1
    s1_lo = (2 * c_den * pi2_lo) // c_num
    s1_hi = (2 * c_den * pi2_hi) // c_num + 1
    u1_lo, u1_hi = sqrt_interval(s1_lo, s1_hi, SHIFT)

    # Verify ALL positive roots of Pt(s) lie strictly above s1!
    check(len(q_pos_enc) >= 1, f"{run_label}: Pt(s) has no positive roots")
    q0_lo_int = (q_pos_enc[0][0].numerator << SHIFT) // q_pos_enc[0][0].denominator
    check(q0_lo_int > s1_hi, f"{run_label}: smallest positive root of Pt(s) not strictly > s1")

    # Verify Pt(s1) > 0 unconditionally:
    # Since Smith-Gershgorin proved Pt(s) has ZERO roots in [0, q0_lo] and 0 < s1 < q0_lo,
    # Pt(s1) has the exact same sign as Pt(0)! Compute Pt(0) in exact Fraction arithmetic.
    Pt0 = Fraction(0)
    binom_half = Fraction(1, 1)
    for m in range(N + 1):
        if m > 0:
            binom_half *= Fraction(2 * m - 1, 2 * m)
        Pt0 += dt_fracs[m] * binom_half
    check(Pt0 > 0, f"{run_label}: Pt(0) <= 0 so Pt(s1) not positive")

    # Pre-scale antiderivative coeffs
    C0_g_s, _ = frac_to_ball(C0_g, SHIFT)
    C0_gt_s, _ = frac_to_ball(C0_gt, SHIFT)
    e_g_p = [frac_to_ball(f, SHIFT_POLY)[0] for f in e_g]
    e_gt_p = [frac_to_ball(f, SHIFT_POLY)[0] for f in e_gt]
    d_scaled_p = [frac_to_ball(f, SHIFT_POLY)[0] for f in d_fracs]
    dt_scaled_p = [frac_to_ball(f, SHIFT_POLY)[0] for f in dt_fracs]

    def eval_F_full(u_lo_i, u_hi_i, C0_s, e_p, d_p, p_abs_bound_scaled):
        """
        p_abs_bound_scaled = (pm, pe) such that sup_{[u_lo, u_hi]} |P(u^2)| <= pm * 2^pe.
        """
        t1_lo, t1_hi, acc_m, acc_r, u_mid, u_rad = eval_F_at_u_interval(
            u_lo_i, u_hi_i, C0_s, e_p, d_p, N, SHIFT,
            sqrt_pi_lo, sqrt_pi_hi, sqrt_2_lo, sqrt_2_hi, ln2_lo, ln2_hi
        )
        sh_y = SHIFT_POLY - 2 * SHIFT - 1
        y_p = (u_mid * u_mid) << sh_y
        ep_lo, ep_hi, ep_k = exp_neg_scaled(y_p, y_p, SHIFT_POLY, ln2_p_lo, ln2_p_hi)
        a_lo = acc_m - acc_r
        a_hi = acc_m + acc_r
        cands = [a_lo * ep_lo, a_lo * ep_hi, a_hi * ep_lo, a_hi * ep_hi]
        p_lo = min(cands)
        p_hi = max(cands)
        tot_sh = 2 * SHIFT_POLY + ep_k
        t2_lo = (p_lo * u_mid) >> tot_sh
        t2_hi = ((p_hi * u_mid) >> tot_sh) + 1

        # Rigorous MVT error bound: |F(u*) - F(u_mid)| <= u_rad * sup |P(u^2)| * exp(-u_lo^2/2)
        pm_ub, pe_ub = p_abs_bound_scaled
        s_lo_p = (u_lo_i * u_lo_i) << (SHIFT_POLY - 2 * SHIFT)
        _, ep_lo_hi, ep_lo_k = exp_neg_scaled(s_lo_p >> 1, s_lo_p >> 1, SHIFT_POLY, ln2_p_lo, ln2_p_hi)
        net_sh = pe_ub - SHIFT_POLY - ep_lo_k
        raw_err = u_rad * pm_ub * ep_lo_hi
        if net_sh >= 0:
            mvt_err = (raw_err << net_sh) + 1
        else:
            mvt_err = (raw_err >> (-net_sh)) + 1

        return t1_lo + t2_lo - mvt_err, t1_hi + t2_hi + mvt_err

    # 5. Compute int_0^inf |g(u)| du = 2 * sum_{k=0}^{K-1} (-1)^k F_g(u_k*) + (-1)^K F_g(inf)
    sp2_lo = (sqrt_pi_lo << SHIFT) // sqrt_2_hi
    sp2_hi = (sqrt_pi_hi << SHIFT) // sqrt_2_lo + 1
    if C0_g_s >= 0:
        Fg_inf_lo = ((C0_g_s - 1) * sp2_lo) >> SHIFT
        Fg_inf_hi = (((C0_g_s + 1) * sp2_hi) >> SHIFT) + 1
    else:
        Fg_inf_lo = (((C0_g_s - 1) * sp2_hi) >> SHIFT) - 1
        Fg_inf_hi = (((C0_g_s + 1) * sp2_lo) >> SHIFT) + 1

    K_p = len(p_pos_enc)
    int_g_lo = Fg_inf_lo if (K_p % 2 == 0) else -Fg_inf_hi
    int_g_hi = Fg_inf_hi if (K_p % 2 == 0) else -Fg_inf_lo

    for k, (s_lo_f, s_hi_f) in enumerate(p_pos_enc):
        s_lo_i = (s_lo_f.numerator << SHIFT) // s_lo_f.denominator
        s_hi_i = (s_hi_f.numerator << SHIFT) // s_hi_f.denominator + 1
        u_lo_i, u_hi_i = sqrt_interval(s_lo_i, s_hi_i, SHIFT)
        # sup |P(s)| <= (s_hi - s_lo) * deriv_hi[k]
        ds_i = s_hi_i - s_lo_i
        dm, de = p_deriv_hi[k]
        fl, fh = eval_F_full(u_lo_i, u_hi_i, C0_g_s, e_g_p, d_scaled_p, (ds_i * dm, de - SHIFT))
        if k % 2 == 0:
            int_g_lo += 2 * fl
            int_g_hi += 2 * fh
        else:
            int_g_lo -= 2 * fh
            int_g_hi -= 2 * fl

    # ||G||_1 = sqrt(2/c) * int_0^inf |g(u)| du
    two_over_c_lo = ((2 * c_den) << SHIFT) // c_num
    two_over_c_hi = two_over_c_lo + 1
    sq_2c_lo, sq_2c_hi = sqrt_interval(two_over_c_lo, two_over_c_hi, SHIFT)
    check(int_g_lo > 0, f"{run_label}: L1 integral non-positive")
    L1_lo = (sq_2c_lo * int_g_lo) >> SHIFT
    L1_hi = ((sq_2c_hi * int_g_hi) >> SHIFT) + 1

    # 6. Compute int_{u1}^inf (gt(u))_+ du = -F_gt(u1) + sum_{k=0}^{Kt-1} (-1)^k F_gt(ut_k*) + (1 if Kt even) F_gt(inf)
    if C0_gt_s >= 0:
        Fgt_inf_lo = ((C0_gt_s - 1) * sp2_lo) >> SHIFT
        Fgt_inf_hi = (((C0_gt_s + 1) * sp2_hi) >> SHIFT) + 1
    else:
        Fgt_inf_lo = (((C0_gt_s - 1) * sp2_hi) >> SHIFT) - 1
        Fgt_inf_hi = (((C0_gt_s + 1) * sp2_lo) >> SHIFT) + 1

    # Upper bound on |Pt(s)| on [s1_lo, s1_hi] via certified roots of Pt(s):
    q_re_sep, q_im_sep, q_r_sep, q_cN_hi_m, q_cN_hi_e, q_sh_sep, q_prec = q_meta
    s1_sep_lo = s1_lo >> (SHIFT - q_sh_sep)
    s1_sep_hi = (s1_hi >> (SHIFT - q_sh_sep)) + 1
    pm_s1 = q_cN_hi_m
    pe_s1 = q_cN_hi_e
    for j in range(N):
        dx = max(abs(s1_sep_lo - q_re_sep[j]), abs(s1_sep_hi - q_re_sep[j])) + 2
        dy = abs(q_im_sep[j]) + 2
        d_ub = dx + dy + q_r_sep[j]
        bl = d_ub.bit_length()
        sh = bl - q_prec
        if sh > 0:
            dm = (d_ub >> sh) + 1
            de = sh - q_sh_sep
        else:
            dm = d_ub << (-sh)
            de = sh - q_sh_sep
        prod = pm_s1 * dm
        pe_s1 += de
        sh2 = prod.bit_length() - q_prec
        if sh2 > 0:
            pm_s1 = (prod >> sh2) + 1
            pe_s1 += sh2
        else:
            pm_s1 = prod << (-sh2)
            pe_s1 += sh2

    fl_u1, fh_u1 = eval_F_full(u1_lo, u1_hi, C0_gt_s, e_gt_p, dt_scaled_p, (pm_s1, pe_s1))
    K_q = len(q_pos_enc)
    int_gt_lo = -fh_u1 + (Fgt_inf_lo if (K_q % 2 == 0) else 0)
    int_gt_hi = -fl_u1 + (Fgt_inf_hi if (K_q % 2 == 0) else 0)

    for k, (s_lo_f, s_hi_f) in enumerate(q_pos_enc):
        s_lo_i = (s_lo_f.numerator << SHIFT) // s_lo_f.denominator
        s_hi_i = (s_hi_f.numerator << SHIFT) // s_hi_f.denominator + 1
        u_lo_i, u_hi_i = sqrt_interval(s_lo_i, s_hi_i, SHIFT)
        ds_i = s_hi_i - s_lo_i
        dm, de = q_deriv_hi[k]
        fl, fh = eval_F_full(u_lo_i, u_hi_i, C0_gt_s, e_gt_p, dt_scaled_p, (ds_i * dm, de - SHIFT))
        if k % 2 == 0:
            int_gt_lo += fl
            int_gt_hi += fh
        else:
            int_gt_lo -= fh
            int_gt_hi -= fl

    # 4 * int_{|t|>1} (Ghat)_+ = (4 * sqrt(2) / sqrt(pi)) * int_{u1}^inf (gt)_+
    fac_t_lo = ((4 * sqrt_2_lo) << SHIFT) // sqrt_pi_hi
    fac_t_hi = ((4 * sqrt_2_hi) << SHIFT) // sqrt_pi_lo + 1
    check(int_gt_lo >= 0, f"{run_label}: positive-part Fourier integral negative")
    P4_lo = (fac_t_lo * int_gt_lo) >> SHIFT
    P4_hi = ((fac_t_hi * int_gt_hi) >> SHIFT) + 1

    # 7. Final quotient enclosures
    G0_lo = (G0.numerator << SHIFT) // G0.denominator
    G0_hi = G0_lo + (0 if ((G0.numerator << SHIFT) % G0.denominator == 0) else 1)

    num_lo = G0_lo - P4_hi
    num_hi = G0_hi - P4_lo
    check(num_lo > 0, f"{run_label}: G(0) - 4*int(Ghat_+) <= 0")

    J_lo_f = Fraction(num_lo, L1_hi)
    J_hi_f = Fraction(num_hi, L1_lo)
    C97_lo_f = Fraction(L1_lo, num_hi)
    C97_hi_f = Fraction(L1_hi, num_lo)

    J_claimed = Fraction(int(cert["J_lower_num"]), int(cert["J_lower_den"]))
    C97_claimed = Fraction(int(cert["C97_upper_num"]), int(cert["C97_upper_den"]))

    check(J_lo_f > J_claimed, f"{run_label}: J_lo <= J_claimed")
    check(C97_hi_f < C97_claimed, f"{run_label}: C97_hi >= C97_claimed")

    elapsed = time.time() - t0
    return {
        "N": N,
        "K_p": K_p,
        "K_q": K_q,
        "G0": G0,
        "L1_lo": Fraction(L1_lo, 1 << SHIFT),
        "L1_hi": Fraction(L1_hi, 1 << SHIFT),
        "P4_lo": Fraction(P4_lo, 1 << SHIFT),
        "P4_hi": Fraction(P4_hi, 1 << SHIFT),
        "J_lo": J_lo_f,
        "J_hi": J_hi_f,
        "C97_lo": C97_lo_f,
        "C97_hi": C97_hi_f,
        "J_claimed": J_claimed,
        "C97_claimed": C97_claimed,
        "p_max_r": p_max_r,
        "p_r_sh": p_r_sh,
        "q_max_r": q_max_r,
        "q_r_sh": q_r_sh,
        "elapsed": elapsed,
    }


def fmt_frac_dec(f, digits=40):
    sign = "-" if f < 0 else ""
    af = abs(f)
    scale = 10 ** digits
    val = (af.numerator * scale) // af.denominator
    ip = val // scale
    fp = val % scale
    return f"{sign}{ip}.{fp:0{digits}d}"


def run_negative_controls(base_cert):
    """8 planted-error negative controls; EVERY control MUST raise VerificationError."""
    controls = []

    # NC1: Corrupt D_int[0] (shifts G(0) and breaks Smith-Gershgorin root certification)
    c1 = json.loads(json.dumps(base_cert))
    c1["D_int"][0] = str(int(c1["D_int"][0]) + 10 ** 35)
    controls.append(("NC1_corrupt_D0", c1))

    # NC2: Corrupt D_int[N] (corrupts leading coefficient c_N)
    c2 = json.loads(json.dumps(base_cert))
    c2["D_int"][-1] = str(int(c2["D_int"][-1]) + 10 ** 10)
    controls.append(("NC2_corrupt_DN", c2))

    # NC3: Perturb a positive real root of P(s) by +1 (breaks Smith-Gershgorin disk)
    c3 = json.loads(json.dumps(base_cert))
    f3 = parse_decimal_to_fraction(c3["p_pos"][0]) + Fraction(1, 10)
    c3["p_pos"][0] = fmt_frac_dec(f3, 40)
    controls.append(("NC3_perturb_pos_root", c3))

    # NC4: Push a complex root of Pt(s) onto the real axis (imag = 0)
    c4 = json.loads(json.dumps(base_cert))
    c4["q_cx_im"][0] = "0"
    controls.append(("NC4_complex_root_on_real_axis", c4))

    # NC5: Drop one positive real root of P(s) (breaks root count K+L+2M == N)
    c5 = json.loads(json.dumps(base_cert))
    c5["p_pos"] = c5["p_pos"][:-1]
    controls.append(("NC5_dropped_root", c5))

    # NC6: Over-tight claimed upper bound C97_upper (below true value)
    c6 = json.loads(json.dumps(base_cert))
    c6["C97_upper_num"] = "85105111965443898551851917317796631"
    controls.append(("NC6_overtight_C97_bound", c6))

    # NC7: Corrupt Gaussian parameter c = 9/5 -> 2/1
    c7 = json.loads(json.dumps(base_cert))
    c7["c_num"] = 2
    c7["c_den"] = 1
    controls.append(("NC7_wrong_c_param", c7))

    # NC8: Negate all D_int so G(0) < 0
    c8 = json.loads(json.dumps(base_cert))
    c8["D_int"] = [str(-int(x)) for x in c8["D_int"]]
    controls.append(("NC8_negative_G0", c8))

    passed = 0
    for name, mutated in controls:
        try:
            verify_certificate(mutated, run_label=name)
        except VerificationError as exc:
            passed += 1
            print(f"  [PASS NC] {name}: rejected ({exc})")
        else:
            raise VerificationError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")
    return passed, len(controls)


def main():
    t_total = time.time()
    self_ast_audit()
    print("[PASS] Self-AST audit: zero float literals, zero float() calls, zero assert, zero math import, zero '/'")

    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate_c97a_ub_v2.json")
    with open(cert_path, "rb") as fh:
        raw_bytes = fh.read()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))
    print(f"[INFO] Certificate: {os.path.basename(cert_path)} ({len(raw_bytes)} bytes, sha256={sha256})")

    res = verify_certificate(cert, run_label="PRIMARY")
    print(f"[PASS] Primary verification complete in {res['elapsed']}s (N={res['N']}, roots=({res['K_p']},{res['K_q']}))")
    print(f"  G(0)      = {fmt_frac_dec(res['G0'], 42)}")
    print(f"  ||G||_1   in [{fmt_frac_dec(res['L1_lo'], 42)}, {fmt_frac_dec(res['L1_hi'], 42)}]")
    print(f"  4*int_+   in [{fmt_frac_dec(res['P4_lo'], 42)}, {fmt_frac_dec(res['P4_hi'], 42)}]")
    print(f"  C^+(4) >= J_lo = {fmt_frac_dec(res['J_lo'], 42)}")
    print(f"  J_hi           = {fmt_frac_dec(res['J_hi'], 42)}")
    print(f"  C_97a  <= C_hi = {fmt_frac_dec(res['C97_hi'], 42)}")
    print(f"  C_97a  claimed = {fmt_frac_dec(res['C97_claimed'], 42)}")
    print(f"  Max Smith-Gershgorin radius P(s)  <= 2^-{res['p_r_sh'] - res['p_max_r'].bit_length()}")
    print(f"  Max Smith-Gershgorin radius Pt(s) <= 2^-{res['q_r_sh'] - res['q_max_r'].bit_length()}")

    print("[INFO] Running planted-error negative controls...")
    nc_pass, nc_tot = run_negative_controls(cert)
    print(f"[PASS] Negative controls: {nc_pass}/{nc_tot} rejected")

    total_sec = time.time() - t_total
    print(f"[PASS] ALL CHECKS PASSED (total wall time: {int(total_sec)}s)")


if __name__ == "__main__":
    main()
