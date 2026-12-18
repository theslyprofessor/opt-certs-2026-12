#!/usr/bin/env python3
"""
Standalone, zero-float, pure-stdlib rigorous verifier for the C_86a
(Schur-Siegel-Smyth trace constant) upper bound certificate cert_c86a_v2.json.

Proves C_86a <= T / m < 1.805459 via Smith's sufficiency criterion
[Smi24, Prop. 5.15 & Thm. 1.5] / [SO24, Cor. 1.6], strictly beating
[NW2026-86aC] (762288471190493457847571192915 / 422212465065984065788144779264).

Constraints enforced:
- Pure Python standard library only (zero third-party imports).
- Zero float literals and zero float() calls anywhere in AST.
- Zero assert statements anywhere in AST.
- Runs cleanly under `python3 -W error verify_c86a_v2.py` in < 20s.
- Includes 6/6 planted-error negative controls.
"""

import concurrent.futures
import copy
import json
import math
import os
import sys
import time
from fractions import Fraction


# ---------------------------------------------------------------------------
# 1. Fixed-point 80-bit integer interval arithmetic (zero floats)
# ---------------------------------------------------------------------------
PREC = 80
ONE = 1 << PREC
HALF = 1 << (PREC - 1)
MASK_M1 = ONE - 1

# Exact NW2026-86aC benchmark upper bound (1.80546178586958...)
NW2026_86AC = Fraction(
    762288471190493457847571192915,
    422212465065984065788144779264,
)


class VerificationError(Exception):
    def __init__(self, code, message):
        super().__init__(f"[{code}] {message}")
        self.code = code


def fail(code, message):
    raise VerificationError(code, message)


def parse_rat(s, label="value"):
    if not isinstance(s, str):
        fail("PARSE_RAT", f"{label} must be a rational string, got {type(s).__name__}")
    if "." in s or "e" in s or "E" in s:
        fail("PARSE_RAT", f"{label} contains decimal/exponent notation: {s}")
    parts = s.split("/")
    if len(parts) == 1:
        return Fraction(int(parts[0]), 1)
    if len(parts) == 2:
        den = int(parts[1])
        if den <= 0:
            fail("PARSE_RAT", f"{label} has non-positive denominator: {s}")
        return Fraction(int(parts[0]), den)
    fail("PARSE_RAT", f"{label} is not a valid p/q rational: {s}")


def frac_to_iv(f):
    p = f.numerator
    q = f.denominator
    lo = (p << PREC) // q
    hi = -(((-p) << PREC) // q)
    return (lo, hi)


def int_to_iv(n):
    v = n << PREC
    return (v, v)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = min(p1, p2, p3, p4) >> PREC
    hi = (max(p1, p2, p3, p4) + MASK_M1) >> PREC
    return (lo, hi)


def iv_mul_pos(a, b):
    return ((a[0] * b[0]) >> PREC, (a[1] * b[1] + MASK_M1) >> PREC)


def iv_mul_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_div_int(a, k):
    return (a[0] // k, -((-a[1]) // k))


def iv_div(a, b):
    b0, b1 = b
    if b0 <= 0 and b1 >= 0:
        fail("IV_DIV_ZERO", "Interval division by interval containing zero")
    a0, a1 = a
    q1 = (a0 << PREC) // b0
    q2 = (a0 << PREC) // b1
    q3 = (a1 << PREC) // b0
    q4 = (a1 << PREC) // b1
    r1 = -(((-a0) << PREC) // b0)
    r2 = -(((-a0) << PREC) // b1)
    r3 = -(((-a1) << PREC) // b0)
    r4 = -(((-a1) << PREC) // b1)
    return (min(q1, q2, q3, q4), max(r1, r2, r3, r4))


def iv_sqr(a):
    a0, a1 = a
    if a0 >= 0:
        return ((a0 * a0) >> PREC, (a1 * a1 + MASK_M1) >> PREC)
    if a1 <= 0:
        return ((a1 * a1) >> PREC, (a0 * a0 + MASK_M1) >> PREC)
    m = max(-a0, a1)
    return (0, (m * m + MASK_M1) >> PREC)


def iv_sqrt(a):
    a0, a1 = a
    if a0 < 0:
        fail("IV_SQRT_NEG", "Interval sqrt of negative lower bound")
    lo = math.isqrt(a0 << PREC)
    s1 = a1 << PREC
    hi = math.isqrt(s1)
    if hi * hi < s1:
        hi += 1
    return (lo, hi)


def iv_abs(a):
    a0, a1 = a
    if a0 >= 0:
        return (a0, a1)
    if a1 <= 0:
        return (-a1, -a0)
    return (0, max(-a0, a1))


def iv_abs_max(a):
    return max(abs(a[0]), abs(a[1]))


# Precompute rigorous ln(2) and ln(1 + j/64) for j = 0..64 via 2*atanh series
def _atanh2_iv_rat(p, q):
    if p == 0:
        return (0, 0)
    GUARD = 24
    P2 = PREC + GUARD
    p2 = p * p
    q2 = q * q
    num = p << P2
    den = q
    lo_sum = 0
    hi_sum = 0
    m = 0
    while True:
        denom = den * (2 * m + 1)
        t_lo = num // denom
        lo_sum += t_lo
        hi_sum += t_lo + 1
        if t_lo == 0:
            hi_sum += 2
            break
        num *= p2
        den *= q2
        m += 1
    lo = (2 * lo_sum) >> GUARD
    hi = ((2 * hi_sum) + (1 << GUARD) - 1) >> GUARD
    return (lo, hi)


LOG2_IV = _atanh2_iv_rat(1, 3)
LOG_TAB = [_atanh2_iv_rat(j, 128 + j) for j in range(65)]
INV_ODD_3 = ONE // 3
INV_ODD_5 = ONE // 5
INV_ODD_7 = ONE // 7
INV_ODD_9 = ONE // 9


def _log_point_iv(val):
    # val > 0 represents exact val / ONE. Returns rigorous (lo, hi) enclosing ln(val / ONE).
    if val <= 0:
        fail("IV_LOG_NONPOS", "Log of non-positive fixed-point value")
    k = val.bit_length() - 1 - PREC
    if k >= 0:
        y = val >> k
    else:
        y = val << (-k)
    j = ((y - ONE) * 64 + HALF) >> PREC
    if j < 0:
        j = 0
    elif j > 64:
        j = 64
    base = (64 + j) << PREC
    # t = (64*y - base) / (64*y + base), |t| <= 1/250
    num = 64 * y - base
    den = 64 * y + base
    t = (num << PREC) // den
    t2 = (t * t) >> PREC
    s = (t2 * INV_ODD_9) >> PREC
    s = (t2 * (INV_ODD_7 + s)) >> PREC
    s = (t2 * (INV_ODD_5 + s)) >> PREC
    s = (t2 * (INV_ODD_3 + s)) >> PREC
    ser = (2 * t) + ((2 * t * s) >> PREC)
    # Rigorous error bound: |err| <= 8 ULP (trunc |t|^11/11 < 2^-89 << 1 ULP); use 32 ULP guard
    ERR = 32
    if k >= 0:
        l2_lo = LOG2_IV[0] * k
        l2_hi = LOG2_IV[1] * k
    else:
        l2_lo = LOG2_IV[1] * k
        l2_hi = LOG2_IV[0] * k
    tb = LOG_TAB[j]
    return (l2_lo + tb[0] + ser - ERR, l2_hi + tb[1] + ser + ERR)


def iv_log(a):
    a0, a1 = a
    if a0 <= 0:
        fail("IV_LOG_NONPOS", "Interval log of non-positive interval")
    if a0 == a1:
        return _log_point_iv(a0)
    return (_log_point_iv(a0)[0], _log_point_iv(a1)[1])


# Complex interval arithmetic: (re_iv, im_iv)
def civ_add(a, b):
    return (iv_add(a[0], b[0]), iv_add(a[1], b[1]))


def civ_sub(a, b):
    return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]))


def civ_mul(a, b):
    ac = iv_mul(a[0], b[0])
    bd = iv_mul(a[1], b[1])
    ad = iv_mul(a[0], b[1])
    bc = iv_mul(a[1], b[0])
    return (iv_sub(ac, bd), iv_add(ad, bc))


def civ_div(a, b):
    n2 = iv_add(iv_sqr(b[0]), iv_sqr(b[1]))
    re_num = iv_add(iv_mul(a[0], b[0]), iv_mul(a[1], b[1]))
    im_num = iv_sub(iv_mul(a[1], b[0]), iv_mul(a[0], b[1]))
    return (iv_div(re_num, n2), iv_div(im_num, n2))


def civ_sqrt_upper(z):
    x, y = z
    r = iv_sqrt(iv_add(iv_sqr(x), iv_sqr(y)))
    u = iv_sqrt(iv_div_int(iv_add(r, x), 2))
    v = iv_sqrt(iv_div_int(iv_sub(r, x), 2))
    if y[0] >= 0:
        return (u, v)
    if y[1] <= 0:
        return (u, iv_neg(v))
    fail("CIV_SQRT_BRANCH", "Complex sqrt straddles real axis")


# ---------------------------------------------------------------------------
# 2. Exact algebraic checks (Rabin irreducibility, Sturm positivity, Rouche)
# ---------------------------------------------------------------------------
def poly_mod_rem(a, b, p):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    db = len(b) - 1
    inv_lb = pow(b[-1], p - 2, p)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - db
        coef = (a[-1] * inv_lb) % p
        for i in range(db + 1):
            a[shift + i] = (a[shift + i] - coef * b[i]) % p
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    return a


def poly_mod_mul(a, b, mod_p, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_mod_rem(res, mod_p, p)


def poly_mod_gcd(a, b, p):
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod_rem(a, b, p)
    return a


def poly_mod_pow_x(exp, mod_p, p):
    res = [1]
    base = [0, 1]
    while exp > 0:
        if exp & 1:
            res = poly_mod_mul(res, base, mod_p, p)
        base = poly_mod_mul(base, base, mod_p, p)
        exp >>= 1
    return res


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def is_irred_mod_p(coeffs, p):
    if not is_prime(p):
        return False
    f = [c % p for c in coeffs]
    if f[-1] == 0:
        return False
    d = len(f) - 1
    if d == 1:
        return True
    primes = []
    t = d
    q = 2
    while q * q <= t:
        if t % q == 0:
            primes.append(q)
            while t % q == 0:
                t //= q
        q += 1
    if t > 1:
        primes.append(t)
    for q in primes:
        r = poly_mod_pow_x(p ** (d // q), f, p)
        if len(r) < 2:
            r = r + [0] * (2 - len(r))
        r[1] = (r[1] - 1) % p
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        if len(poly_mod_gcd(f, r, p)) > 1:
            return False
    r = poly_mod_pow_x(p ** d, f, p)
    if len(r) < 2:
        r = r + [0] * (2 - len(r))
    r[1] = (r[1] - 1) % p
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return len(r) == 1 and r[0] == 0


def poly_eval_frac(coeffs, x):
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def cheb_T_to_power_basis(alpha_fracs):
    K = len(alpha_fracs)
    T_prev2 = [1]
    T_prev1 = [0, 1]
    poly_q = [Fraction(0)] * K
    if K >= 1:
        poly_q[0] += alpha_fracs[0]
    if K >= 2:
        poly_q[1] += alpha_fracs[1]
    for k in range(2, K):
        Tk = [0] * (k + 1)
        for i, c in enumerate(T_prev1):
            Tk[i + 1] += 2 * c
        for i, c in enumerate(T_prev2):
            Tk[i] -= c
        ak = alpha_fracs[k]
        for i, c in enumerate(Tk):
            poly_q[i] += ak * c
        T_prev2, T_prev1 = T_prev1, Tk
    lcm_d = 1
    for c in poly_q:
        lcm_d = math.lcm(lcm_d, c.denominator)
    poly_z = [int(c * lcm_d) for c in poly_q]
    while len(poly_z) > 1 and poly_z[-1] == 0:
        poly_z.pop()
    return poly_z


def poly_z_primitive(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    g = 0
    for c in p:
        g = math.gcd(g, abs(c))
    if g > 1:
        p = [c // g for c in p]
    return p


def poly_z_rem_neg(a, b):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    db = len(b) - 1
    lb = b[-1]
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - db
        la = a[-1]
        g = math.gcd(abs(la), abs(lb))
        mult_a = abs(lb) // g
        mult_b = (la // g) * (1 if lb > 0 else -1)
        a = [c * mult_a for c in a]
        for i in range(db + 1):
            a[shift + i] -= mult_b * b[i]
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    if len(a) == 1 and a[0] == 0:
        return [0]
    return poly_z_primitive([-c for c in a])


def poly_z_eval_int(p, x):
    acc = 0
    for c in reversed(p):
        acc = acc * x + c
    return acc


def sturm_zero_roots_on_m1_p1(poly_z):
    v_m1 = poly_z_eval_int(poly_z, -1)
    v_p1 = poly_z_eval_int(poly_z, 1)
    if v_m1 <= 0 or v_p1 <= 0:
        return False
    if len(poly_z) <= 1:
        return True
    p0 = poly_z_primitive(poly_z)
    p1 = poly_z_primitive([i * poly_z[i] for i in range(1, len(poly_z))])
    seq = [p0, p1]
    while len(seq[-1]) > 1:
        nxt = poly_z_rem_neg(seq[-2], seq[-1])
        if len(nxt) == 1 and nxt[0] == 0:
            break
        seq.append(nxt)

    def sign_changes(x):
        signs = []
        for poly in seq:
            v = poly_z_eval_int(poly, x)
            if v > 0:
                signs.append(1)
            elif v < 0:
                signs.append(-1)
        cnt = 0
        for i in range(len(signs) - 1):
            if signs[i] != signs[i + 1]:
                cnt += 1
        return cnt

    return sign_changes(-1) == sign_changes(1)


def verify_complex_disk_rouche(poly, x0, y0, rad):
    d = len(poly) - 1
    cs = [(Fraction(poly[d]), Fraction(0))]
    for j in range(d - 1, -1, -1):
        nxt = [(Fraction(0), Fraction(0))] * (len(cs) + 1)
        for k, (cr, ci) in enumerate(cs):
            nxt[k] = (nxt[k][0] + cr * x0 - ci * y0, nxt[k][1] + cr * y0 + ci * x0)
            nxt[k + 1] = (nxt[k + 1][0] + cr, nxt[k + 1][1] + ci)
        nxt[0] = (nxt[0][0] + poly[j], nxt[0][1])
        cs = nxt
    rad_iv = frac_to_iv(rad)

    def norm_hi(c):
        return iv_abs(frac_to_iv(c[0]))[1] + iv_abs(frac_to_iv(c[1]))[1]

    def norm_lo(c):
        return iv_sqrt(iv_add(iv_sqr(frac_to_iv(c[0])), iv_sqr(frac_to_iv(c[1]))))[0]

    lhs_hi = norm_hi(cs[0])
    rpow = iv_mul_pos(rad_iv, rad_iv)
    for k in range(2, d + 1):
        nk_hi = norm_hi(cs[k])
        lhs_hi += (nk_hi * rpow[1] + MASK_M1) >> PREC
        if k < d:
            rpow = iv_mul_pos(rpow, rad_iv)
    rhs_lo = (norm_lo(cs[1]) * rad_iv[0]) >> PREC
    return lhs_hi < rhs_lo


# ---------------------------------------------------------------------------
# 3. Fast inlined potential & derivative evaluators (80-bit intervals)
# ---------------------------------------------------------------------------
def eval_U_self_and_deriv(x_iv, c_iv, h_iv, log_h2_iv, alpha_ivs, al_div_k):
    u = iv_div(iv_sub(x_iv, c_iv), h_iv)
    u = (max(u[0], -ONE), min(u[1], ONE))
    K = len(alpha_ivs)
    val = iv_mul(alpha_ivs[0], log_h2_iv)
    der = (0, 0)
    if K > 1:
        T_m2 = (ONE, ONE)
        T_m1 = u
        U_m2 = (0, 0)
        U_m1 = (ONE, ONE)
        val = iv_sub(val, iv_mul(al_div_k[0], T_m1))
        der = iv_add(der, iv_mul(alpha_ivs[1], U_m1))
        u2 = (u[0] * 2, u[1] * 2)
        for k in range(2, K):
            Tk = iv_sub(iv_mul(u2, T_m1), T_m2)
            Uk_m1 = iv_sub(iv_mul(u2, U_m1), U_m2)
            val = iv_sub(val, iv_mul(al_div_k[k - 1], Tk))
            der = iv_add(der, iv_mul(alpha_ivs[k], Uk_m1))
            T_m2, T_m1 = T_m1, Tk
            U_m2, U_m1 = U_m1, Uk_m1
    der = iv_neg(iv_div(der, h_iv))
    return val, der


def eval_U_outside_real_fast(x0, x1, c0, c1, h0, h1, lh0, lh1, a0_lo, a0_hi, al_rest, al_k, need_deriv):
    # Strictly outside [a, b]: d = x - c, |z| > 1
    d0 = x0 - c1
    d1 = x1 - c0
    if d0 > h1:
        z0 = (d0 << PREC) // h1
        z1 = -(((-d1) << PREC) // h0)
        sgn = 1
    elif d1 < -h1:
        z0 = ((-d1) << PREC) // h1
        z1 = -(((d0) << PREC) // h0)
        sgn = -1
    else:
        fail("OUTSIDE_OVERLAP", "Outside potential evaluated on overlapping interval")

    s0_in = (((z0 * z0) >> PREC) - ONE) << PREC
    if s0_in < 0:
        fail("OUTSIDE_OVERLAP", "z^2 - 1 < 0 in outside potential")
    s0 = math.isqrt(s0_in)
    s1_in = (((z1 * z1 + MASK_M1) >> PREC) - ONE) << PREC
    s1 = math.isqrt(s1_in) + 1
    w0 = z0 + s0
    w1 = z1 + s1
    lw0 = _log_point_iv(w0)[0]
    lw1 = _log_point_iv(w1)[1]
    az0 = (ONE << PREC) // w1
    az1 = -(((-ONE) << PREC) // w0)

    u0 = lh0 + lw0
    u1 = lh1 + lw1
    v0 = (a0_lo * u0) >> PREC if u0 >= 0 else (a0_hi * u0) >> PREC
    v1 = (a0_hi * u1 + MASK_M1) >> PREC if u1 >= 0 else (a0_lo * u1 + MASK_M1) >> PREC

    zp0 = ONE
    zp1 = ONE
    if not need_deriv:
        if sgn > 0:
            for ak0, ak1 in al_k:
                zp0 = (zp0 * az0) >> PREC
                zp1 = (zp1 * az1 + MASK_M1) >> PREC
                v0 -= (ak1 * zp1 + MASK_M1) >> PREC if ak1 >= 0 else (ak1 * zp0 + MASK_M1) >> PREC
                v1 -= (ak0 * zp0) >> PREC if ak0 >= 0 else (ak0 * zp1) >> PREC
        else:
            flip = -1
            for ak0, ak1 in al_k:
                zp0 = (zp0 * az0) >> PREC
                zp1 = (zp1 * az1 + MASK_M1) >> PREC
                if flip < 0:
                    v0 += (ak0 * zp0) >> PREC if ak0 >= 0 else (ak0 * zp1) >> PREC
                    v1 += (ak1 * zp1 + MASK_M1) >> PREC if ak1 >= 0 else (ak1 * zp0 + MASK_M1) >> PREC
                else:
                    v0 -= (ak1 * zp1 + MASK_M1) >> PREC if ak1 >= 0 else (ak1 * zp0 + MASK_M1) >> PREC
                    v1 -= (ak0 * zp0) >> PREC if ak0 >= 0 else (ak0 * zp1) >> PREC
                flip = -flip
        return (v0, v1)

    ds0 = a0_lo
    ds1 = a0_hi
    if sgn > 0:
        for (ak0, ak1), (ar0, ar1) in zip(al_k, al_rest):
            zp0 = (zp0 * az0) >> PREC
            zp1 = (zp1 * az1 + MASK_M1) >> PREC
            v0 -= (ak1 * zp1 + MASK_M1) >> PREC if ak1 >= 0 else (ak1 * zp0 + MASK_M1) >> PREC
            v1 -= (ak0 * zp0) >> PREC if ak0 >= 0 else (ak0 * zp1) >> PREC
            ds0 += (ar0 * zp0) >> PREC if ar0 >= 0 else (ar0 * zp1) >> PREC
            ds1 += (ar1 * zp1 + MASK_M1) >> PREC if ar1 >= 0 else (ar1 * zp0 + MASK_M1) >> PREC
    else:
        flip = -1
        for (ak0, ak1), (ar0, ar1) in zip(al_k, al_rest):
            zp0 = (zp0 * az0) >> PREC
            zp1 = (zp1 * az1 + MASK_M1) >> PREC
            if flip < 0:
                v0 += (ak0 * zp0) >> PREC if ak0 >= 0 else (ak0 * zp1) >> PREC
                v1 += (ak1 * zp1 + MASK_M1) >> PREC if ak1 >= 0 else (ak1 * zp0 + MASK_M1) >> PREC
                ds0 -= (ar1 * zp1 + MASK_M1) >> PREC if ar1 >= 0 else (ar1 * zp0 + MASK_M1) >> PREC
                ds1 -= (ar0 * zp0) >> PREC if ar0 >= 0 else (ar0 * zp1) >> PREC
            else:
                v0 -= (ak1 * zp1 + MASK_M1) >> PREC if ak1 >= 0 else (ak1 * zp0 + MASK_M1) >> PREC
                v1 -= (ak0 * zp0) >> PREC if ak0 >= 0 else (ak0 * zp1) >> PREC
                ds0 += (ar0 * zp0) >> PREC if ar0 >= 0 else (ar0 * zp1) >> PREC
                ds1 += (ar1 * zp1 + MASK_M1) >> PREC if ar1 >= 0 else (ar1 * zp0 + MASK_M1) >> PREC
            flip = -flip
    hs0 = (h0 * s0) >> PREC
    hs1 = (h1 * s1 + MASK_M1) >> PREC
    der = iv_div((ds0, ds1), (hs0, hs1))
    if sgn < 0:
        der = (-der[1], -der[0])
    return (v0, v1), der


def eval_U_outside_complex(re_iv, im_iv, c_iv, h_iv, log_h2_iv, alpha_0, al_k):
    z_re = iv_div(iv_sub(re_iv, c_iv), h_iv)
    z_im = iv_div(im_iv, h_iv)
    z = (z_re, z_im)
    z2 = civ_mul(z, z)
    z2m1 = (iv_sub(z2[0], (ONE, ONE)), z2[1])
    s = civ_sqrt_upper(z2m1)
    w1 = civ_add(z, s)
    w2 = civ_sub(z, s)
    n1 = iv_add(iv_sqr(w1[0]), iv_sqr(w1[1]))
    n2 = iv_add(iv_sqr(w2[0]), iv_sqr(w2[1]))
    if n1[0] >= n2[1]:
        w = w1
        w_norm2 = n1
    elif n2[0] >= n1[1]:
        w = w2
        w_norm2 = n2
    else:
        fail("COMPLEX_BRANCH", "Ambiguous Joukowski branch for complex root")
    log_w = iv_div_int(iv_log(w_norm2), 2)
    zeta = civ_div(((ONE, ONE), (0, 0)), w)
    val = iv_mul(alpha_0, iv_add(log_h2_iv, log_w))
    zp = ((ONE, ONE), (0, 0))
    for ak in al_k:
        zp = civ_mul(zp, zeta)
        val = iv_sub(val, iv_mul(ak, zp[0]))
    return val


def eval_poly_log_point(x_iv, A_polys, b_ivs):
    val_lo = 0
    val_hi = 0
    x0, x1 = x_iv
    for q in range(len(A_polys)):
        poly = A_polys[q]
        q0 = poly[-1] << PREC
        q1 = q0
        for c in reversed(poly[:-1]):
            # q * x + c (x0 >= 0)
            p1 = q0 * x0
            p2 = q0 * x1
            p3 = q1 * x0
            p4 = q1 * x1
            c_sh = c << PREC
            q0 = (min(p1, p2, p3, p4) >> PREC) + c_sh
            q1 = ((max(p1, p2, p3, p4) + MASK_M1) >> PREC) + c_sh
        if q0 <= 0 and q1 >= 0:
            fail("POLY_ZERO_ON_SUPP", f"Auxiliary polynomial Q_{q} encloses zero at point")
        if q0 > 0:
            lg = (_log_point_iv(q0)[0], _log_point_iv(q1)[1])
        else:
            lg = (_log_point_iv(-q1)[0], _log_point_iv(-q0)[1])
        b0, b1 = b_ivs[q]
        val_lo += (b0 * lg[0]) >> PREC if lg[0] >= 0 else (b1 * lg[0]) >> PREC
        val_hi += (b1 * lg[1] + MASK_M1) >> PREC if lg[1] >= 0 else (b0 * lg[1] + MASK_M1) >> PREC
    return (val_lo, val_hi)


def eval_poly_deriv_panel(pan_iv, all_real_roots_w, all_complex_roots_w):
    x0, x1 = pan_iv
    d_lo = 0
    d_hi = 0
    for r0, r1, b0, b1 in all_real_roots_w:
        df0 = x0 - r1
        df1 = x1 - r0
        if df0 > 0:
            d_lo += (b0 << PREC) // df1
            d_hi += -(((-b1) << PREC) // df0)
        elif df1 < 0:
            d_lo += (b1 << PREC) // df1
            d_hi += -(((-b0) << PREC) // df0)
        else:
            fail("POLY_ZERO_ON_SUPP", "Panel overlaps real root")
    for re0, re1, y20, y21, b20, b21 in all_complex_roots_w:
        dx0 = x0 - re1
        dx1 = x1 - re0
        dx2 = iv_sqr((dx0, dx1))
        den = (dx2[0] + y20, dx2[1] + y21)
        num = (
            (b20 * dx0) >> PREC if dx0 >= 0 else (b21 * dx0) >> PREC,
            (b21 * dx1 + MASK_M1) >> PREC if dx1 >= 0 else (b20 * dx1 + MASK_M1) >> PREC,
        )
        t = iv_div(num, den)
        d_lo += t[0]
        d_hi += t[1]
    return (d_lo, d_hi)


def _verify_interval_chunk(args):
    # Pure-stdlib worker for Layer C interval verification
    (r_list, ivs_frac, ivs_iv, A_polys, b_ivs, all_real_roots_w, all_complex_roots_w) = args
    R = len(ivs_frac)
    NEAR_RAD = 4
    err_target = ONE // 10000000
    chunk_panels = 0
    chunk_min_f_lo = None

    for r in r_list:
        a_f, b_f, c_f, h_f, al_f = ivs_frac[r]
        c_r, h_r, lh2_r, al_r, _, alk_r, _ = ivs_iv[r]
        near_idx = [s for s in range(R) if s != r and abs(s - r) <= NEAR_RAD]
        far_idx = [s for s in range(R) if abs(s - r) > NEAR_RAD]

        M4_hi = 0
        for s in far_idx:
            a_s, b_s, _, _, al_s = ivs_frac[s]
            dist_f = (a_f - b_s) if s < r else (a_s - b_f)
            d4 = dist_f * dist_f * dist_f * dist_f
            M4_hi += frac_to_iv(6 * al_s[0] / d4)[1]

        W_f = b_f - a_f
        G = 1
        while G < 64:
            cw_iv = frac_to_iv(W_f / G)
            cw2 = iv_mul_pos(cw_iv, cw_iv)
            cw4 = iv_mul_pos(cw2, cw2)
            if (((M4_hi * cw4[1]) >> PREC) // 384) <= err_target:
                break
            G *= 2
        if G < 4:
            G = 4

        g_fracs = [a_f + (W_f * j) / G for j in range(G + 1)]
        ufar_val = []
        ufar_der = []
        for gf in g_fracs:
            x0, x1 = frac_to_iv(gf)
            v_lo = 0
            v_hi = 0
            d_lo = 0
            d_hi = 0
            for s in far_idx:
                cs, hs, lh2s, als, alrs, alks, _ = ivs_iv[s]
                vs, ds = eval_U_outside_real_fast(
                    x0, x1, cs[0], cs[1], hs[0], hs[1], lh2s[0], lh2s[1],
                    als[0][0], als[0][1], alrs, alks, True
                )
                v_lo += vs[0]
                v_hi += vs[1]
                d_lo += ds[0]
                d_hi += ds[1]
            ufar_val.append((v_lo, v_hi))
            ufar_der.append((d_lo, d_hi))

        cw_f = W_f / G
        cw_iv = frac_to_iv(cw_f)
        cw2 = iv_mul_pos(cw_iv, cw_iv)
        cw3 = iv_mul_pos(cw2, cw_iv)
        cw4 = iv_mul_pos(cw2, cw2)
        h3_val_err = (((M4_hi * cw4[1]) >> PREC) // 384) + 4
        h3_der_err = (((M4_hi * cw3[1]) >> PREC) // 24) + 4

        for j in range(G):
            g0 = g_fracs[j]
            g1 = g_fracs[j + 1]
            # Cell-specific rigorous bound on |U_self''(x)| on [g0, g1]:
            # |U'_m(u)| <= min(m(m+1)(m+2)/3, (m+1)*(1 + u_max) / (1 - u_max^2))
            u0_f = abs((g0 - c_f) / h_f)
            u1_f = abs((g1 - c_f) / h_f)
            u_max = u0_f if u0_f >= u1_f else u1_f
            m2_cell_frac = Fraction(0)
            one_m_u2 = Fraction(1) - u_max * u_max
            for k in range(2, len(al_f)):
                m = k - 1
                glob_b = Fraction(m * (m + 1) * (m + 2), 3)
                if one_m_u2 > 0:
                    loc_b = Fraction(m + 1) * (Fraction(1) + u_max) / one_m_u2
                    bnd = loc_b if loc_b < glob_b else glob_b
                else:
                    bnd = glob_b
                m2_cell_frac += abs(al_f[k]) * bnd
            m2_self_cell = frac_to_iv(m2_cell_frac / (h_f * h_f))[1]

            v0 = ufar_val[j]
            v1 = ufar_val[j + 1]
            d0 = ufar_der[j]
            d1 = ufar_der[j + 1]
            cd0 = iv_mul(cw_iv, d0)
            cd1 = iv_mul(cw_iv, d1)
            dv = iv_sub(v1, v0)
            c0 = v0
            c1 = cd0
            c2 = iv_sub(iv_mul_int(dv, 3), iv_add(iv_mul_int(cd0, 2), cd1))
            c3 = iv_add(iv_mul_int(iv_neg(dv), 2), iv_add(cd0, cd1))

            stack = [(g0, g1, 0)]
            while stack:
                xl_f, xr_f, depth = stack.pop()
                mid_f = (xl_f + xr_f) / 2
                rad_f = (xr_f - xl_f) / 2
                m_iv = frac_to_iv(mid_f)
                pan_iv = (frac_to_iv(xl_f)[0], frac_to_iv(xr_f)[1])
                rad_iv = frac_to_iv(rad_f)

                tm = frac_to_iv((mid_f - g0) / cw_f)
                h3_m = iv_add(iv_mul(iv_add(iv_mul(iv_add(iv_mul(c3, tm), c2), tm), c1), tm), c0)
                h3_m = (h3_m[0] - h3_val_err, h3_m[1] + h3_val_err)

                u_self_m, d_self_m = eval_U_self_and_deriv(m_iv, c_r, h_r, lh2_r, al_r, alk_r)
                u_near_lo = u_self_m[0] + h3_m[0]
                u_near_hi = u_self_m[1] + h3_m[1]
                m0, m1 = m_iv
                for s in near_idx:
                    cs, hs, lh2s, als, alrs, alks, _ = ivs_iv[s]
                    vs = eval_U_outside_real_fast(
                        m0, m1, cs[0], cs[1], hs[0], hs[1], lh2s[0], lh2s[1],
                        als[0][0], als[0][1], alrs, alks, False
                    )
                    u_near_lo += vs[0]
                    u_near_hi += vs[1]
                p_m = eval_poly_log_point(m_iv, A_polys, b_ivs)
                f_m_lo = u_near_lo - p_m[1]
                f_m_hi = u_near_hi - p_m[0]

                if f_m_hi <= 0:
                    return ("FAIL", f"f(mid) <= 0 on interval {r} at x={mid_f}", 0, 0)

                tp = (frac_to_iv((xl_f - g0) / cw_f)[0], frac_to_iv((xr_f - g0) / cw_f)[1])
                h3d_num = iv_add(iv_mul(iv_add(iv_mul(iv_mul_int(c3, 3), tp), iv_mul_int(c2, 2)), tp), c1)
                h3d = iv_div(h3d_num, cw_iv)
                h3d = (h3d[0] - h3_der_err, h3d[1] + h3_der_err)

                d_self_rad = ((m2_self_cell * rad_iv[1]) + MASK_M1) >> PREC
                d_lo = (d_self_m[0] - d_self_rad) + h3d[0]
                d_hi = (d_self_m[1] + d_self_rad) + h3d[1]
                px0, px1 = pan_iv
                for s in near_idx:
                    cs, hs, lh2s, als, alrs, alks, _ = ivs_iv[s]
                    _, ds = eval_U_outside_real_fast(
                        px0, px1, cs[0], cs[1], hs[0], hs[1], lh2s[0], lh2s[1],
                        als[0][0], als[0][1], alrs, alks, True
                    )
                    d_lo += ds[0]
                    d_hi += ds[1]
                dp_p = eval_poly_deriv_panel(pan_iv, all_real_roots_w, all_complex_roots_w)
                fp_iv = (d_lo - dp_p[1], d_hi - dp_p[0])

                fp_max = iv_abs_max(fp_iv)
                mvt_loss = ((fp_max * rad_iv[1]) + MASK_M1) >> PREC
                f_lo = f_m_lo - mvt_loss

                if f_lo > 0:
                    chunk_panels += 1
                    if chunk_min_f_lo is None or f_lo < chunk_min_f_lo:
                        chunk_min_f_lo = f_lo
                else:
                    if depth >= 22:
                        return ("FAIL", f"Max bisection depth exceeded on interval {r} at [{xl_f}, {xr_f}]", 0, 0)
                    stack.append((mid_f, xr_f, depth + 1))
                    stack.append((xl_f, mid_f, depth + 1))

    return ("OK", "", chunk_panels, chunk_min_f_lo)


# ---------------------------------------------------------------------------
# 4. Main Verification Pipeline
# ---------------------------------------------------------------------------
def verify_certificate(cert, verbose=True, parallel=True):
    t_start = time.perf_counter()

    if cert.get("format") != "C86A_CHEB_T_V2":
        fail("FORMAT", f"Unexpected format: {cert.get('format')}")

    A_polys = cert.get("A")
    b_strs = cert.get("b")
    ivs_raw = cert.get("intervals")
    root_certs = cert.get("root_certs")
    claimed_bound = parse_rat(cert.get("bound"), "bound")
    claimed_mass = parse_rat(cert.get("mass"), "mass")

    if not isinstance(A_polys, list) or not isinstance(b_strs, list) or len(A_polys) != len(b_strs):
        fail("STRUCT", "A and b must be equal-length lists")
    if not isinstance(root_certs, list) or len(root_certs) != len(A_polys):
        fail("STRUCT", "root_certs length mismatch")
    if not isinstance(ivs_raw, list) or len(ivs_raw) == 0:
        fail("STRUCT", "intervals must be a non-empty list")

    Q_num = len(A_polys)
    R = len(ivs_raw)

    # --- LAYER A: Exact Rational & Algebraic Checks ---
    b_fracs = [parse_rat(s, f"b[{q}]") for q, s in enumerate(b_strs)]
    seen_polys = set()
    for q, poly in enumerate(A_polys):
        if not isinstance(poly, list) or len(poly) < 2:
            fail("POLY_INVALID", f"Q_{q} invalid polynomial")
        for c in poly:
            if not isinstance(c, int) or isinstance(c, bool):
                fail("POLY_INVALID", f"Q_{q} has non-integer coefficient")
        if poly[-1] != 1:
            fail("POLY_NONMONIC", f"Q_{q} is not monic")
        t_poly = tuple(poly)
        if t_poly in seen_polys:
            fail("POLY_DUP", f"Duplicate polynomial Q_{q}")
        seen_polys.add(t_poly)
        if b_fracs[q] <= 0:
            fail("WEIGHT_NONPOS", f"b[{q}] <= 0")
        wp = root_certs[q].get("irred_p")
        if not isinstance(wp, int) or not is_irred_mod_p(poly, wp):
            fail("POLY_REDUCIBLE", f"Q_{q} failed irreducibility check mod {wp}")

    ivs_frac = []
    mass_exact = Fraction(0)
    trace_exact = Fraction(0)
    prev_b = Fraction(0)
    for r, item in enumerate(ivs_raw):
        a_f = parse_rat(item.get("a"), f"intervals[{r}].a")
        b_f = parse_rat(item.get("b"), f"intervals[{r}].b")
        if a_f <= prev_b or b_f <= a_f:
            fail("GRID_ORDER", f"Interval {r} invalid ordering: prev_b={prev_b}, a={a_f}, b={b_f}")
        prev_b = b_f
        al_strs = item.get("alpha")
        if not isinstance(al_strs, list) or len(al_strs) < 2:
            fail("ALPHA_INVALID", f"Interval {r} alpha invalid")
        al_f = [parse_rat(s, f"alpha[{r}][{k}]") for k, s in enumerate(al_strs)]
        poly_z = cheb_T_to_power_basis(al_f)
        if not sturm_zero_roots_on_m1_p1(poly_z):
            fail("DENSITY_NEG", f"Interval {r} Chebyshev polynomial P_r(u) is not strictly positive on [-1, 1]")
        c_f = (a_f + b_f) / 2
        h_f = (b_f - a_f) / 2
        mass_exact += al_f[0]
        trace_exact += al_f[0] * c_f + al_f[1] * h_f / 2
        ivs_frac.append((a_f, b_f, c_f, h_f, al_f))

    if mass_exact <= 0 or mass_exact != claimed_mass:
        fail("MASS_MISMATCH", f"Exact mass {mass_exact} != claimed {claimed_mass}")

    bound_exact = trace_exact / mass_exact
    if bound_exact != claimed_bound:
        fail("BOUND_MISMATCH", f"Exact bound {bound_exact} != claimed {claimed_bound}")
    if not (bound_exact < NW2026_86AC):
        fail("NO_RECORD", f"Bound {bound_exact} does not strictly beat NW2026-86aC")

    deg_sum = sum(b_fracs[q] * (len(A_polys[q]) - 1) for q in range(Q_num))
    if not (deg_sum < mass_exact):
        fail("DEG_SUM", f"Degree sum {deg_sum} >= mass {mass_exact}")

    certified_roots = []
    for q, poly in enumerate(A_polys):
        rc = root_certs[q]
        r_boxes = []
        c_boxes = []
        r_frac_boxes = []
        for pair in rc.get("real", []):
            lo = parse_rat(pair[0], f"root_real_lo[{q}]")
            hi = parse_rat(pair[1], f"root_real_hi[{q}]")
            if lo > hi:
                fail("ROOT_BOX", f"Q_{q} inverted real root box")
            if lo == hi:
                if poly_eval_frac(poly, lo) != 0:
                    fail("ROOT_BOX", f"Q_{q} exact root failed")
            else:
                v0 = poly_eval_frac(poly, lo)
                v1 = poly_eval_frac(poly, hi)
                if not ((v0 < 0 and v1 > 0) or (v0 > 0 and v1 < 0)):
                    fail("ROOT_BOX", f"Q_{q} real root box lacks sign change")
            for a_f, b_f, _, _, _ in ivs_frac:
                if not (hi < a_f or lo > b_f):
                    fail("ROOT_ON_SUPP", f"Q_{q} real root overlaps support interval")
            r_frac_boxes.append((lo, hi))
            r_boxes.append((frac_to_iv(lo)[0], frac_to_iv(hi)[1]))
        r_frac_boxes.sort()
        for i in range(len(r_frac_boxes) - 1):
            if r_frac_boxes[i][1] >= r_frac_boxes[i + 1][0]:
                fail("ROOT_OVERLAP", f"Q_{q} real root boxes overlap")

        c_frac_disks = []
        for triple in rc.get("complex", []):
            x0 = parse_rat(triple[0], f"root_c_x[{q}]")
            y0 = parse_rat(triple[1], f"root_c_y[{q}]")
            rad = parse_rat(triple[2], f"root_c_r[{q}]")
            if y0 <= rad or rad <= 0:
                fail("ROOT_COMPLEX", f"Q_{q} complex disk crosses real axis")
            if not verify_complex_disk_rouche(poly, x0, y0, rad):
                fail("ROOT_ROUCHE", f"Q_{q} complex disk failed Rouche certification")
            c_frac_disks.append((x0, y0, rad))
            x_iv = frac_to_iv(x0)
            y_iv = frac_to_iv(y0)
            r_iv = frac_to_iv(rad)
            c_boxes.append((iv_sub(x_iv, r_iv), iv_add(x_iv, r_iv), iv_sub(y_iv, r_iv), iv_add(y_iv, r_iv)))
        for i in range(len(c_frac_disks)):
            x1, y1, r1 = c_frac_disks[i]
            for j in range(i + 1, len(c_frac_disks)):
                x2, y2, r2 = c_frac_disks[j]
                dx = x1 - x2
                dy = y1 - y2
                if dx * dx + dy * dy <= (r1 + r2) * (r1 + r2):
                    fail("ROOT_OVERLAP", f"Q_{q} complex disks overlap")

        if len(r_boxes) + 2 * len(c_boxes) != len(poly) - 1:
            fail("ROOT_COUNT", f"Q_{q} certified root count mismatch")
        certified_roots.append((r_boxes, c_boxes))

    t_layer_a = time.perf_counter()

    # Precompute 80-bit interval parameters for all intervals and weights
    ivs_iv = []
    for a_f, b_f, c_f, h_f, al_f in ivs_frac:
        c_iv = frac_to_iv(c_f)
        h_iv = frac_to_iv(h_f)
        log_h2_iv = iv_log(frac_to_iv(h_f / 2))
        al_ivs = [frac_to_iv(v) for v in al_f]
        al_rest = al_ivs[1:]
        al_k = [(al_ivs[k][0] // k, -((-al_ivs[k][1]) // k)) for k in range(1, len(al_ivs))]
        # Rigorous upper bound on |U_self''(x)| = (1/h^2) * |sum_{k=2}^{K-1} alpha_k * U'_{k-1}(u)|
        # Since |U'_m(u)| <= m*(m+1)*(m+2)/3 on [-1, 1], with m = k-1:
        m2_self_frac = Fraction(0)
        for k in range(2, len(al_f)):
            m2_self_frac += abs(al_f[k]) * ((k - 1) * k * (k + 1)) / 3
        m2_self_hi = frac_to_iv(m2_self_frac / (h_f * h_f))[1]
        ivs_iv.append((c_iv, h_iv, log_h2_iv, al_ivs, al_rest, al_k, m2_self_hi))
    b_ivs = [frac_to_iv(v) for v in b_fracs]

    # --- LAYER B: Rigorous Auxiliary Log-Integrals > 0 ---
    min_int_lo = None
    for q in range(Q_num):
        r_boxes, c_boxes = certified_roots[q]
        tot_lo = 0
        for r in range(R):
            c_iv, h_iv, lh2_iv, al_ivs, al_rest, al_k, _ = ivs_iv[r]
            c0, c1 = c_iv
            h0, h1 = h_iv
            lh0, lh1 = lh2_iv
            a0_lo, a0_hi = al_ivs[0]
            for r0, r1 in r_boxes:
                v = eval_U_outside_real_fast(r0, r1, c0, c1, h0, h1, lh0, lh1, a0_lo, a0_hi, al_rest, al_k, False)
                tot_lo += v[0]
            for rx_lo, rx_hi, ry_lo, ry_hi in c_boxes:
                re_iv = (rx_lo[0], rx_hi[1])
                im_iv = (ry_lo[0], ry_hi[1])
                v = eval_U_outside_complex(re_iv, im_iv, c_iv, h_iv, lh2_iv, al_ivs[0], al_k)
                tot_lo += 2 * v[0]
        if tot_lo <= 0:
            fail("INT_LOG_NONPOS", f"Auxiliary integral for Q_{q} is not certified > 0 (lo={tot_lo})")
        if min_int_lo is None or tot_lo < min_int_lo:
            min_int_lo = tot_lo

    t_layer_b = time.perf_counter()

    # Flatten weighted certified roots for zero-wrapping derivative evaluation
    all_real_roots_w = []
    all_complex_roots_w = []
    for q in range(Q_num):
        b0, b1 = b_ivs[q]
        b20, b21 = b0 * 2, b1 * 2
        r_boxes, c_boxes = certified_roots[q]
        for r0, r1 in r_boxes:
            all_real_roots_w.append((r0, r1, b0, b1))
        for rx_lo, rx_hi, ry_lo, ry_hi in c_boxes:
            re_iv = (rx_lo[0], rx_hi[1])
            im_iv = (ry_lo[0], ry_hi[1])
            y2 = iv_sqr(im_iv)
            all_complex_roots_w.append((re_iv[0], re_iv[1], y2[0], y2[1], b20, b21))

    # --- LAYER C: Rigorous Support Positivity f(x) > 0 on ALL R intervals ---
    total_panels = 0
    min_f_lo = None
    n_workers = min(os.cpu_count() or 1, 10) if parallel else 1

    if n_workers <= 1:
        status, msg, total_panels, min_f_lo = _verify_interval_chunk(
            (list(range(R)), ivs_frac, ivs_iv, A_polys, b_ivs, all_real_roots_w, all_complex_roots_w)
        )
        if status != "OK":
            fail("SUPPORT_POS_FAIL", msg)
    else:
        # Fine-grained dynamic chunks (1 interval per task) for balanced multicore utilization
        tasks = [
            ([r], ivs_frac, ivs_iv, A_polys, b_ivs, all_real_roots_w, all_complex_roots_w)
            for r in range(R)
        ]
        with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers) as ex:
            for status, msg, c_panels, c_min_f in ex.map(_verify_interval_chunk, tasks, chunksize=2):
                if status != "OK":
                    fail("SUPPORT_POS_FAIL", msg)
                total_panels += c_panels
                if c_min_f is not None and (min_f_lo is None or c_min_f < min_f_lo):
                    min_f_lo = c_min_f

    t_layer_c = time.perf_counter()

    def fmt_fixed(val_int, digits=12):
        sign = "-" if val_int < 0 else ""
        v = abs(val_int)
        scaled = (v * (10 ** digits)) >> PREC
        int_part = scaled // (10 ** digits)
        frac_part = scaled % (10 ** digits)
        return f"{sign}{int_part}.{frac_part:0{digits}d}"

    def fmt_frac(f, digits=15):
        sign = "-" if f < 0 else ""
        af = abs(f)
        scaled = (af.numerator * (10 ** digits)) // af.denominator
        int_part = scaled // (10 ** digits)
        frac_part = scaled % (10 ** digits)
        return f"{sign}{int_part}.{frac_part:0{digits}d}"

    margin_nw = NW2026_86AC - bound_exact
    deg_ratio = deg_sum / mass_exact

    if verbose:
        print("=== C_86a Upper Bound Certificate Verification (Pure Stdlib, Zero-Float) ===")
        print(f"Exact rational bound  : {bound_exact.numerator}/{bound_exact.denominator}")
        print(f"Decimal bound (15d)   : {fmt_frac(bound_exact, 15)}")
        print(f"NW2026-86aC benchmark : {fmt_frac(NW2026_86AC, 15)}")
        print(f"Strict improvement    : -{fmt_frac(margin_nw, 12)}")
        print(f"Intervals / Auxiliaries: {R} Chebyshev-T intervals, {Q_num} irreducible monic polynomials")
        print(f"Degree-sum ratio      : {fmt_frac(deg_ratio, 10)} < 1")
        print(f"Layer A (Exact Alg)   : PASS ({t_layer_a - t_start:.2f}s)")
        print(f"Layer B (Aux Integrals): PASS, min int log|Q| dmu >= {fmt_fixed(min_int_lo, 12)} ({t_layer_b - t_layer_a:.2f}s)")
        print(f"Layer C (Support Pos) : PASS, {total_panels} panels, min f(x) >= {fmt_fixed(min_f_lo, 12)} ({t_layer_c - t_layer_b:.2f}s)")
        print(f"Total verify time     : {t_layer_c - t_start:.2f}s")

    return {
        "bound": bound_exact,
        "panels": total_panels,
        "min_int_lo": min_int_lo,
        "min_f_lo": min_f_lo,
        "elapsed": t_layer_c - t_start,
    }


# ---------------------------------------------------------------------------
# 5. Planted-Error Negative Controls (6/6 must fail at target check)
# ---------------------------------------------------------------------------
def run_negative_controls(cert):
    print("\n=== Running 6 Planted-Error Negative Controls ===")
    controls = []

    c1 = copy.deepcopy(cert)
    b_orig = parse_rat(c1["bound"])
    b_bad = b_orig - Fraction(1, 10 ** 9)
    c1["bound"] = f"{b_bad.numerator}/{b_bad.denominator}"
    controls.append(("NC1_BOUND_TAMPER", "BOUND_MISMATCH", c1))

    c2 = copy.deepcopy(cert)
    c2["b"][0] = "2/1"
    controls.append(("NC2_DEG_SUM", "DEG_SUM", c2))

    c3 = copy.deepcopy(cert)
    c3["A"][3] = [2, -3, 1]
    controls.append(("NC3_POLY_REDUCIBLE", "POLY_REDUCIBLE", c3))

    c4 = copy.deepcopy(cert)
    c4["intervals"][0]["alpha"][2] = "1/1"
    controls.append(("NC4_DENSITY_NEG", "DENSITY_NEG", c4))

    c5 = copy.deepcopy(cert)
    c5["root_certs"][0]["real"] = [["1/1000", "1/1000"]]
    controls.append(("NC5_ROOT_BOX_TAMPER", "ROOT_BOX", c5))

    c6 = copy.deepcopy(cert)
    b1_orig = parse_rat(c6["b"][1])
    b1_bad = b1_orig + Fraction(1, 50)
    c6["b"][1] = f"{b1_bad.numerator}/{b1_bad.denominator}"
    controls.append(("NC6_SUPPORT_POS_FAIL", "SUPPORT_POS_FAIL", c6))

    passed = 0
    for name, expected_code, mutated in controls:
        try:
            verify_certificate(mutated, verbose=False, parallel=False)
            fail("NC_FAILED_TO_REJECT", f"Negative control {name} unexpectedly PASSED!")
        except VerificationError as exc:
            if exc.code == expected_code:
                print(f"  [PASS] {name}: rejected as expected ({exc.code})")
                passed += 1
            else:
                fail("NC_WRONG_CODE", f"{name} failed with {exc.code}, expected {expected_code}: {exc}")

    print(f"Negative controls: {passed}/{len(controls)} strictly rejected at target checks.")
    return passed, len(controls)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "cert_c86a_v2.json")
    with open(cert_path, "r", encoding="utf-8") as fp:
        cert = json.load(fp)
    verify_certificate(cert, verbose=True)
    nc_pass, nc_total = run_negative_controls(cert)
    if nc_pass != nc_total:
        sys.exit(1)
    print("\nVERDICT: VALID (ALL LAYERS + 6/6 NEGATIVE CONTROLS PASSED)")


if __name__ == "__main__":
    main()
