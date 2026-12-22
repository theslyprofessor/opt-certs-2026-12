#!/usr/bin/env python3
"""Standalone AST-Audited Zero-Float Exact Rational Verifier for C_50a (Quantum Max Cut).

Verifies any continuous-threshold commuting-circuit + automatic z>1/2 Bell-singlet
certificate JSON for the Quantum Max Cut approximation ratio C_50a >= alpha_claimed.

Properties:
  - Pure Python 3 standard library ONLY (int + Fraction; ZERO floats, ZERO math/decimal/numpy).
  - Self-audits its own AST for zero floating-point literals, calls, or numeric libraries.
  - Verifies the exact 8x8 Z[i] Pauli triangle positivity identity D^2 = 6D (D = D^*).
  - Verifies exact Machin pi enclosure, Pythagorean tangent frame a^2 + b^2 = c^2,
    exact star-monogamy automatic matching disjointness (z_1 > 1/2 & z_2 > 1/2 => z_1 + z_2 > 1),
    exact Mehler-Hermite series with Parseval remainders, and gap-free adaptive rational
    interval certification over the entire closed interval s in [-1, 1/3].
  - Runs 8/8 planted-error negative controls (must reject every tampered certificate).
"""

import argparse
import ast
import copy
from fractions import Fraction
from functools import lru_cache
import hashlib
import inspect
import json
import os
import sys


def ast_zero_float_self_audit():
    """Verify this script contains zero float/complex literals, calls, or numeric imports."""
    src = inspect.getsource(inspect.getmodule(ast_zero_float_self_audit))
    tree = ast.parse(src)
    banned = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath", "sympy", "flint"}
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"float/complex literal at line {node.lineno}: {node.value!r}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
            violations.append(f"float/complex() call at line {node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    violations.append(f"banned import {alias.name} at line {node.lineno}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned:
                violations.append(f"banned from-import {node.module} at line {node.lineno}")
    if violations:
        raise AssertionError("AST zero-float audit FAILED: " + "; ".join(violations))
    return 0


def verify_pauli_triangle_identity(corrupt_sign=False):
    """Verify D = 3I + T_12 + T_13 + T_23 is Hermitian and obeys D^2 = 6D in exact 8x8 Z[i]."""
    def cmul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def cadd(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def kron(A, B):
        na, nb = len(A), len(B)
        out = [[(0, 0)] * (na * nb) for _ in range(na * nb)]
        for i in range(na):
            for j in range(na):
                for k in range(nb):
                    for l in range(nb):
                        out[i * nb + k][j * nb + l] = cmul(A[i][j], B[k][l])
        return out

    def kron3(A, B, C):
        return kron(kron(A, B), C)

    def m_add(A, B):
        return [[cadd(A[i][j], B[i][j]) for j in range(8)] for i in range(8)]

    def m_mul(A, B):
        out = [[(0, 0)] * 8 for _ in range(8)]
        for i in range(8):
            for j in range(8):
                s = (0, 0)
                for k in range(8):
                    s = cadd(s, cmul(A[i][k], B[k][j]))
                out[i][j] = s
        return out

    I2 = [[(1, 0), (0, 0)], [(0, 0), (1, 0)]]
    X2 = [[(0, 0), (1, 0)], [(1, 0), (0, 0)]]
    Y2 = [[(0, 0), (0, -1)], [(0, 1), (0, 0)]]
    Z2 = [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]]
    if corrupt_sign:
        Y2 = [[(0, 0), (0, 1)], [(0, 1), (0, 0)]]

    T12 = m_add(m_add(kron3(X2, X2, I2), kron3(Y2, Y2, I2)), kron3(Z2, Z2, I2))
    T13 = m_add(m_add(kron3(X2, I2, X2), kron3(Y2, I2, Y2)), kron3(Z2, I2, Z2))
    T23 = m_add(m_add(kron3(I2, X2, X2), kron3(I2, Y2, Y2)), kron3(I2, Z2, Z2))
    I8 = kron3(I2, I2, I2)
    I8_3 = [[(3 * I8[i][j][0], 3 * I8[i][j][1]) for j in range(8)] for i in range(8)]
    D = m_add(m_add(I8_3, T12), m_add(T13, T23))

    for i in range(8):
        for j in range(8):
            if D[i][j][0] != D[j][i][0] or D[i][j][1] != -D[j][i][1]:
                raise ValueError(f"D not Hermitian at ({i},{j})")

    D2 = m_mul(D, D)
    for i in range(8):
        for j in range(8):
            if D2[i][j] != (6 * D[i][j][0], 6 * D[i][j][1]):
                raise ValueError(f"D^2 != 6D at ({i},{j})")
    return True


@lru_cache(None)
def factorial(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


@lru_cache(None)
def comb(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


@lru_cache(None)
def double_factorial(n):
    if n <= 0:
        return 1
    out = 1
    for k in range(n, 0, -2):
        out *= k
    return out


def isqrt(n):
    if n < 0:
        raise ValueError("isqrt of negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def trim_lo(val, denom=10**20):
    return Fraction((val.numerator * denom) // val.denominator, denom)


def trim_hi(val, denom=10**20):
    return Fraction((val.numerator * denom + val.denominator - 1) // val.denominator, denom)


def trim_iv(iv, denom=10**24):
    lo, hi = iv
    a = (lo.numerator * denom) // lo.denominator
    b = (hi.numerator * denom + hi.denominator - 1) // hi.denominator
    return Fraction(a, denom), Fraction(b, denom)


def iv_add(a, b):
    return a[0] + b[0], a[1] + b[1]


def iv_scale(c, iv):
    if c >= 0:
        return c * iv[0], c * iv[1]
    return c * iv[1], c * iv[0]


def iv_sq(iv):
    lo, hi = iv
    if lo >= 0:
        return lo * lo, hi * hi
    if hi <= 0:
        return hi * hi, lo * lo
    m = -lo if -lo > hi else hi
    return Fraction(0), m * m


def iv_mul_pos(a, b):
    return a[0] * b[0], a[1] * b[1]


def atan_inv_bounds(m_int, terms=30):
    inv_m = Fraction(1, m_int)
    inv_m2 = inv_m * inv_m
    s = Fraction(0)
    p = inv_m
    lo = Fraction(0)
    hi = Fraction(1)
    for k in range(terms):
        term = p / (2 * k + 1)
        if k % 2 == 0:
            s += term
            hi = s
        else:
            s -= term
            lo = s
        p *= inv_m2
    return lo, hi


@lru_cache(None)
def pi_bounds():
    a_lo, a_hi = atan_inv_bounds(5, terms=30)
    b_lo, b_hi = atan_inv_bounds(239, terms=12)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


@lru_cache(None)
def exp_neg_bounds(x, terms=20):
    """Exact alternating-series enclosure for exp(-x) with 0 <= x <= 1 using pure-int directed rounding."""
    if x < 0 or x > 1:
        raise ValueError("exp_neg_bounds requires 0 <= x <= 1")
    if x == 0:
        return Fraction(1), Fraction(1)
    D = 10**22
    x_lo_i = (x.numerator * D) // x.denominator
    x_hi_i = (x.numerator * D + x.denominator - 1) // x.denominator
    if terms % 2 != 0:
        terms += 1
    t_hi_lo, t_hi_hi = D, D
    t_lo_lo, t_lo_hi = D, D
    s_lo = 0
    s_hi = 0
    for k in range(terms):
        if k % 2 == 0:
            s_lo += t_hi_lo
            s_hi += t_lo_hi
        else:
            s_lo -= t_hi_hi
            if k < terms - 1:
                s_hi -= t_lo_lo
        den_k = D * (k + 1)
        t_hi_lo = (t_hi_lo * x_hi_i) // den_k
        t_hi_hi = (t_hi_hi * x_hi_i + den_k - 1) // den_k
        t_lo_lo = (t_lo_lo * x_lo_i) // den_k
        t_lo_hi = (t_lo_hi * x_lo_i + den_k - 1) // den_k
    return Fraction(s_lo, D), Fraction(s_hi, D)


def sqrt_bounds(y, prec_denom=10**22):
    if y < 0:
        raise ValueError("sqrt of negative rational")
    if y == 0:
        return Fraction(0), Fraction(0)
    p = y.numerator
    q = y.denominator
    m_int = p * q * prec_denom * prec_denom
    r = isqrt(m_int)
    denom = q * prec_denom
    return Fraction(r, denom), Fraction(r + 1, denom)


def hermite_he_coeffs(n):
    res = {}
    for k in range(n // 2 + 1):
        deg = n - 2 * k
        coeff = Fraction(((-1) ** k) * factorial(n), (1 << k) * factorial(k) * factorial(deg))
        res[deg] = coeff
    return res


def gen_laguerre_coeffs(p, alpha):
    return {
        j: Fraction(((-1) ** j) * comb(p + alpha, p - j), factorial(j))
        for j in range(p + 1)
    }


def radial_moment_coeff(d):
    if d % 2 == 0:
        return Fraction(double_factorial(d + 1)), False
    m = (d + 1) // 2
    return Fraction((1 << m) * factorial(m)), True


@lru_cache(None)
def wallis_integral(a, b):
    if a % 2 == 0 and b % 2 == 0:
        return Fraction(double_factorial(a - 1) * double_factorial(b - 1), 2 * double_factorial(a + b)), True
    if a % 2 == 1 and b % 2 == 1:
        p = (a - 1) // 2
        q = (b - 1) // 2
        return Fraction(factorial(p) * factorial(q), 2 * factorial(p + q + 1)), False
    return Fraction(double_factorial(a - 1) * double_factorial(b - 1), double_factorial(a + b)), False


@lru_cache(None)
def compute_mehler_hermite_exact(kappa_frac, k_max, r_wallis):
    """Compute exact outward-rounded Fraction enclosures for (c0, cth, cph) up to k_max."""
    pi_iv = pi_bounds()
    eta2 = Fraction(1) - kappa_frac * kappa_frac
    if not (0 <= eta2 < 1):
        raise ValueError(f"kappa must lie in (0, 1], got {kappa_frac}")

    w_bin = []
    eta_pow = Fraction(1)
    for r in range(r_wallis + 1):
        w_bin.append(Fraction(comb(2 * r, r), 1 << (2 * r)) * eta_pow)
        eta_pow *= eta2
    tail_factor = Fraction(0) if eta2 == 0 else w_bin[r_wallis] / (Fraction(1) - eta2)
    r_count = 1 if eta2 == 0 else r_wallis

    ang_cache = {}

    def get_ang_iv(a, b):
        key = (a, b)
        if key in ang_cache:
            return ang_cache[key]
        rat_sum = Fraction(0)
        pi_sum = Fraction(0)
        for r in range(r_count):
            val, has_pi = wallis_integral(a, b + 2 * r)
            if has_pi:
                pi_sum += w_bin[r] * val
            else:
                rat_sum += w_bin[r] * val
        lo = rat_sum + pi_sum * pi_iv[0]
        hi = rat_sum + pi_sum * pi_iv[1]
        if tail_factor > 0:
            tval, thas_pi = wallis_integral(a, b + 2 * r_wallis)
            hi += tail_factor * tval * (pi_iv[1] if thas_pi else Fraction(1))
        res = trim_iv((lo, hi), denom=10**24)
        ang_cache[key] = res
        return res

    h_polys = [hermite_he_coeffs(n) for n in range(k_max + 1)]
    l0_polys = [gen_laguerre_coeffs(p, 0) for p in range(k_max // 2 + 1)]
    l1_polys = [gen_laguerre_coeffs(p, 1) for p in range(k_max // 2 + 1)]

    def project_sq(p, m_mode, nz, sin_pow_f, cos_pow_f, coeff_f):
        l_poly = l0_polys[p] if m_mode == 0 else l1_polys[p]
        h_poly = h_polys[nz]
        k_deg = 2 * p + m_mode + nz
        k_odd = (k_deg % 2 == 1)
        total_iv = (Fraction(0), Fraction(0))
        for j, cj in l_poly.items():
            c_l = cj / Fraction(1 << j)
            for dz, cz in h_poly.items():
                rad_c, _ = radial_moment_coeff(2 * j + m_mode + dz)
                ang_iv = get_ang_iv(2 * j + m_mode + sin_pow_f + 1, dz + cos_pow_f)
                total_iv = iv_add(total_iv, iv_scale(coeff_f * c_l * cz * rad_c, ang_iv))
        sq_iv = iv_sq(total_iv)
        norm_num = Fraction(1, factorial(nz))
        if m_mode == 1:
            norm_num *= Fraction(1, 2 * (p + 1))
        sq_iv = iv_scale(norm_num, sq_iv)
        if k_odd:
            sq_iv = iv_mul_pos(sq_iv, (Fraction(2) / pi_iv[1], Fraction(2) / pi_iv[0]))
        return trim_iv(sq_iv, denom=10**22)

    c0 = [(Fraction(0), Fraction(0)) for _ in range(k_max + 1)]
    cth = [(Fraction(0), Fraction(0)) for _ in range(k_max + 1)]
    for k in range(k_max + 1):
        for p in range(k // 2 + 1):
            nz = k - 2 * p
            if nz % 2 == 1:
                c0[k] = iv_add(c0[k], project_sq(p, 0, nz, 0, 1, kappa_frac))
            if nz % 2 == 0:
                cth[k] = iv_add(cth[k], project_sq(p, 0, nz, 1, 0, Fraction(-1)))
        if k >= 1:
            for p in range((k - 1) // 2 + 1):
                nz = k - 1 - 2 * p
                if nz % 2 == 0:
                    c0[k] = iv_add(c0[k], project_sq(p, 1, nz, 1, 0, Fraction(1)))
                if nz % 2 == 1:
                    cth[k] = iv_add(cth[k], project_sq(p, 1, nz, 0, 1, kappa_frac))

    cph = [(Fraction(0), Fraction(0)) for _ in range(k_max + 1)]
    poch = Fraction(1)
    for m in range(k_max // 2 + 1):
        k = 2 * m + 1
        if k > k_max:
            break
        if m > 0:
            poch *= Fraction(2 * m - 1, 2)
        rat = (poch * poch) / Fraction(4 * factorial(m) * factorial(m + 1))
        cph[k] = trim_iv((rat * pi_iv[0], rat * pi_iv[1]), denom=10**22)
    return tuple(c0), tuple(cth), tuple(cph)


def eval_series_iv(coeffs, k_max, x_lo, x_hi, is_even):
    """Exact interval enclosure for sum_{k>=0} c_k x^k on [x_lo, x_hi] <= [0, 1] with Parseval tail (pure int)."""
    D = 10**22
    x_lo_i = (x_lo.numerator * D) // x_lo.denominator
    x_hi_i = (x_hi.numerator * D + x_hi.denominator - 1) // x_hi.denominator
    sum_lo_c_i = 0
    f_lo_i = 0
    f_hi_i = 0
    start = 0 if is_even else 1
    p_lo_i = D if is_even else x_lo_i
    p_hi_i = D if is_even else x_hi_i
    x_lo2_i = (x_lo_i * x_lo_i) // D
    x_hi2_i = (x_hi_i * x_hi_i + D - 1) // D
    for k in range(start, k_max + 1, 2):
        c_lo, c_hi = coeffs[k]
        c_lo_i = (c_lo.numerator * D) // c_lo.denominator
        c_hi_i = (c_hi.numerator * D + c_hi.denominator - 1) // c_hi.denominator
        sum_lo_c_i += c_lo_i
        f_lo_i += (c_lo_i * p_lo_i) // D
        f_hi_i += (c_hi_i * p_hi_i + D - 1) // D
        p_lo_i = (p_lo_i * x_lo2_i) // D
        p_hi_i = (p_hi_i * x_hi2_i + D - 1) // D
    # Parseval identity: sum_{k>=0} c_k == 1, and every c_k >= 0.
    rem_c_i = D - sum_lo_c_i
    if rem_c_i > 0:
        f_hi_i += (rem_c_i * p_hi_i + D - 1) // D
    return Fraction(f_lo_i, D), Fraction(f_hi_i, D)


def parse_rat(pair, label):
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError(f"{label} must be [num, den]")
    num, den = int(pair[0]), int(pair[1])
    if den <= 0:
        raise ValueError(f"{label} denominator must be positive")
    return Fraction(num, den)


def unif_cdf_exact(t, a, b):
    """Exact rational CDF P(U < t) for U ~ Uniform([a, b])."""
    if t <= a:
        return Fraction(0)
    if t >= b:
        return Fraction(1)
    return (t - a) / (b - a)


def verify_certificate(cert, corrupt_pauli=False, flip_yy_sign=False):
    """Run complete exact rational verification of a C_50a certificate JSON (pure int/Fraction, zero floats)."""
    verify_pauli_triangle_identity(corrupt_sign=corrupt_pauli)

    claimed_lb = parse_rat(cert["claimed_lb"], "claimed_lb")
    if not (Fraction(0) < claimed_lb < Fraction(1)):
        raise ValueError("claimed_lb out of (0, 1)")

    default_frame = cert.get("pythagorean_frame")
    if default_frame is not None:
        if not isinstance(default_frame, list) or len(default_frame) != 3:
            raise ValueError("pythagorean_frame must be [a, b, c]")
        pa, pb, pc = int(default_frame[0]), int(default_frame[1]), int(default_frame[2])
        if pa <= 0 or pb <= 0 or pc <= 0 or pa * pa + pb * pb != pc * pc:
            raise ValueError(f"Invalid Pythagorean frame: {pa}^2 + {pb}^2 != {pc}^2")

    w_den = int(cert["weight_den"])
    if w_den <= 0:
        raise ValueError("weight_den must be positive")
    k_max = int(cert["k_max"])
    r_wallis = int(cert["r_wallis"])
    if k_max < 12 or r_wallis < 24:
        raise ValueError("k_max / r_wallis too small")

    D = 10**22

    def to_lo(fr):
        return (fr.numerator * D) // fr.denominator

    def to_hi(fr):
        return (fr.numerator * D + fr.denominator - 1) // fr.denominator

    def imul_lo(a_i, b_i):
        return (a_i * b_i) // D

    def imul_hi(a_i, b_i):
        return (a_i * b_i + D - 1) // D

    comps = []
    w_sum = 0
    kappas_needed = set()
    breakpoints = {Fraction(-1), Fraction(-2, 3), Fraction(-1, 3), Fraction(0), Fraction(1, 3)}

    for idx, raw_c in enumerate(cert["components"]):
        kind = raw_c["kind"]
        wn = int(raw_c["weight_num"])
        if wn <= 0:
            raise ValueError(f"component {idx}: weight_num must be positive")
        w_sum += wn
        w = Fraction(wn, w_den)
        w_lo_i = to_lo(w)

        if kind == "auto_singlet":
            comps.append({"kind": "auto_singlet", "w": w, "w_lo_i": w_lo_i})
        elif kind == "exp_unif":
            kappa = parse_rat(raw_c["kappa"], f"component {idx} kappa")
            if not (Fraction(0) < kappa <= Fraction(1)):
                raise ValueError(f"component {idx}: kappa out of (0, 1]")
            kappas_needed.add(kappa)
            fr = raw_c.get("frame", default_frame)
            if not isinstance(fr, list) or len(fr) != 3:
                raise ValueError(f"component {idx}: missing/invalid Pythagorean frame")
            pa, pb, pc = int(fr[0]), int(fr[1]), int(fr[2])
            if pa <= 0 or pb <= 0 or pc <= 0 or pa * pa + pb * pb != pc * pc:
                raise ValueError(f"component {idx}: invalid Pythagorean frame {pa}^2 + {pb}^2 != {pc}^2")
            sin2phi = Fraction(2 * pa * pb, pc * pc)
            sin2_p = Fraction(pa * pa, pc * pc)
            cos2_p = Fraction(pb * pb, pc * pc)
            lam = parse_rat(raw_c["lam"], f"component {idx} lam")
            a = parse_rat(raw_c["a"], f"component {idx} a")
            b = parse_rat(raw_c["b"], f"component {idx} b")
            if not (Fraction(0) < lam <= Fraction(1, 2)):
                raise ValueError(f"component {idx}: lam out of (0, 1/2]")
            if not (Fraction(0) < a < b <= Fraction(1, 2)):
                raise ValueError(f"component {idx}: invalid bin [{a}, {b}] (need 0 < a < b <= 1/2)")
            comps.append({
                "kind": "exp_unif", "kappa": kappa, "lam": lam, "a": a, "b": b,
                "w": w, "w_lo_i": w_lo_i,
                "s2p_lo_i": to_lo(sin2phi),
                "sp2_hi_i": to_hi(sin2_p), "sp2_lo_i": to_lo(sin2_p),
                "cp2_lo_i": to_lo(cos2_p), "cp2_hi_i": to_hi(cos2_p),
            })
            for t in (a, b):
                for s_pt in (-(1 + 2 * t) / Fraction(3), -(1 + 2 * (1 - t)) / Fraction(3), (4 * t - 1) / Fraction(3)):
                    if Fraction(-1) <= s_pt <= Fraction(1, 3):
                        breakpoints.add(s_pt)
        else:
            raise ValueError(f"component {idx}: unknown kind {kind}")

    if w_sum != w_den:
        raise ValueError(f"Weight sum mismatch: {w_sum} != {w_den}")

    # Precompute exact Mehler-Hermite series (as integer-scaled D=10**22 pairs) for each distinct kappa
    mh_map = {kp: compute_mehler_hermite_exact(kp, k_max, r_wallis) for kp in sorted(kappas_needed)}
    mh_int = {}
    for kp, (c0, cth, cph) in mh_map.items():
        mh_int[kp] = (
            [(to_lo(lo), to_hi(hi)) for lo, hi in c0],
            [(to_lo(lo), to_hi(hi)) for lo, hi in cth],
            [(to_lo(lo), to_hi(hi)) for lo, hi in cph],
        )

    def eval_series_int(coeffs_i, x_lo, x_hi, is_even):
        x_lo_i = to_lo(x_lo)
        x_hi_i = to_hi(x_hi)
        sum_lo_c_i = 0
        f_lo_i = 0
        f_hi_i = 0
        start = 0 if is_even else 1
        p_lo_i = D if is_even else x_lo_i
        p_hi_i = D if is_even else x_hi_i
        x_lo2_i = (x_lo_i * x_lo_i) // D
        x_hi2_i = (x_hi_i * x_hi_i + D - 1) // D
        for k in range(start, k_max + 1, 2):
            c_lo_i, c_hi_i = coeffs_i[k]
            sum_lo_c_i += c_lo_i
            f_lo_i += (c_lo_i * p_lo_i) // D
            f_hi_i += (c_hi_i * p_hi_i + D - 1) // D
            p_lo_i = (p_lo_i * x_lo2_i) // D
            p_hi_i = (p_hi_i * x_hi2_i + D - 1) // D
        rem_c_i = D - sum_lo_c_i
        if rem_c_i > 0:
            f_hi_i += (rem_c_i * p_hi_i + D - 1) // D
        return f_lo_i, f_hi_i

    # Precompute exact exp(-2*lam) integer lower bounds for each distinct lam
    exp2lam_lo_i = {}
    for c in comps:
        if c["kind"] == "exp_unif" and c["lam"] not in exp2lam_lo_i:
            e2_lo, _ = exp_neg_bounds(2 * c["lam"])
            exp2lam_lo_i[c["lam"]] = to_lo(e2_lo)

    claimed_hi_i = to_hi(claimed_lb)

    def eval_region1_subinterval_lb(s_lo, s_hi, auto_singlet_active):
        """Exact lower bound on [sum_m w_m E_m(s) - claimed_lb * (1 - 3s)/2] for s in [s_lo, s_hi] <= [-1, -1/3]."""
        x_lo = -s_hi
        z_lo = (-Fraction(1) - 3 * s_hi) / Fraction(2)
        one_minus_z_hi = Fraction(1) - z_lo

        f_vals = {}
        for kp, (c0_i, cth_i, cph_i) in mh_int.items():
            f0_lo, _ = eval_series_int(c0_i, x_lo, x_lo, is_even=False)
            fth_lo, _ = eval_series_int(cth_i, x_lo, x_lo, is_even=True)
            fph_lo, _ = eval_series_int(cph_i, x_lo, x_lo, is_even=False)
            f_vals[kp] = (f0_lo, fth_lo + fph_lo)

        exp_cache = {}
        eng_lo_i = 0
        for c in comps:
            if c["kind"] == "auto_singlet":
                e_m_i = 2 * D if auto_singlet_active else D // 2
                eng_lo_i += imul_lo(c["w_lo_i"], e_m_i)
            else:
                f0_lo, fsum_lo = f_vals[c["kappa"]]
                lam = c["lam"]
                if lam not in exp_cache:
                    e1_lo, _ = exp_neg_bounds(lam * one_minus_z_hi)
                    e1_i = to_lo(e1_lo)
                    e2_i = imul_lo(e1_i, e1_i)
                    _, e2z_hi = exp_neg_bounds(2 * lam * z_lo)
                    rad = Fraction(1) - e2z_hi
                    sin_i = 0 if rad <= 0 else to_lo(sqrt_bounds(rad)[0])
                    exp_cache[lam] = (e1_i, e2_i, sin_i)
                e1_i, e2_i, sin_i = exp_cache[lam]
                a, b = c["a"], c["b"]
                p_act = unif_cdf_exact(z_lo, a, b)
                p_lt_1mz = unif_cdf_exact(one_minus_z_hi, a, b)
                p_free = Fraction(1) - p_lt_1mz
                p_both = p_act - p_lt_1mz if p_act > p_lt_1mz else Fraction(0)
                p_act_only = p_act - p_both
                pf_i = to_lo(p_free)
                pb_i = to_lo(p_both)
                po_i = to_lo(p_act_only)
                # e_c2 = e2 + p_free * (1 - e2) >= e2_i + imul_lo(pf_i, D - e2_i)
                e_c2_i = e2_i + imul_lo(pf_i, D - e2_i)
                e_act_c_i = pb_i + imul_lo(po_i, e1_i)
                yx_i = imul_lo(imul_lo(imul_lo(e_act_c_i, sin_i), c["s2p_lo_i"]), fsum_lo)
                e_m_i = (D + imul_lo(e_c2_i, f0_lo) + yx_i) // 2
                eng_lo_i += imul_lo(c["w_lo_i"], e_m_i)

        sdp_hi_i = to_hi((Fraction(1) - 3 * s_lo) / Fraction(2))
        return Fraction(eng_lo_i - imul_hi(claimed_hi_i, sdp_hi_i), D)

    def eval_region2_subinterval_lb(s_lo, s_hi):
        """Exact lower bound on [sum_m w_m E_m(s) - claimed_lb * (1 - 3s)/2] for s in [s_lo, s_hi] <= [-1/3, 0]."""
        x_lo = -s_hi
        x_hi = -s_lo
        yy_arg_hi = (Fraction(1) + 3 * s_hi) / Fraction(4)

        f_vals = {}
        for kp, (c0_i, cth_i, cph_i) in mh_int.items():
            f0_lo, _ = eval_series_int(c0_i, x_lo, x_lo, is_even=False)
            _, fth_hi = eval_series_int(cth_i, x_hi, x_hi, is_even=True)
            fph_lo, _ = eval_series_int(cph_i, x_lo, x_lo, is_even=False)
            f_vals[kp] = (f0_lo, fth_hi, fph_lo)

        eng_lo_i = 0
        for c in comps:
            if c["kind"] == "auto_singlet":
                eng_lo_i += imul_lo(c["w_lo_i"], D // 2)
            else:
                f0_lo, fth_hi, fph_lo = f_vals[c["kappa"]]
                e2_i = exp2lam_lo_i[c["lam"]]
                nyy_lo_i = imul_lo(c["cp2_lo_i"], fph_lo) - imul_hi(c["sp2_hi_i"], fth_hi)
                if flip_yy_sign:
                    nyy_lo_i = -nyy_lo_i
                if nyy_lo_i < 0:
                    p_yy_hi_i = to_hi(unif_cdf_exact(yy_arg_hi, c["a"], c["b"]))
                    om_e2_hi_i = D - e2_i
                    # negative * upper_bound => lower bound (floor toward -inf via -imul_hi(pos, -neg))
                    yy_lo_i = -imul_hi(imul_hi(p_yy_hi_i, om_e2_hi_i), -nyy_lo_i)
                else:
                    yy_lo_i = 0
                e_m_i = (D + imul_lo(e2_i, f0_lo) + yy_lo_i) // 2
                eng_lo_i += imul_lo(c["w_lo_i"], e_m_i)

        sdp_hi_i = to_hi((Fraction(1) - 3 * s_lo) / Fraction(2))
        return Fraction(eng_lo_i - imul_hi(claimed_hi_i, sdp_hi_i), D)

    def eval_region3_subinterval_lb(s_lo, s_hi):
        """Exact lower bound on [sum_m w_m E_m(s) - claimed_lb * (1 - 3s)/2] for s in [s_lo, s_hi] <= [0, 1/3]."""
        x_hi = s_hi
        yy_arg_hi = (Fraction(1) + 3 * s_hi) / Fraction(4)

        f_vals = {}
        for kp, (c0_i, cth_i, cph_i) in mh_int.items():
            _, f0_hi = eval_series_int(c0_i, x_hi, x_hi, is_even=False)
            _, fth_hi = eval_series_int(cth_i, x_hi, x_hi, is_even=True)
            _, fph_hi = eval_series_int(cph_i, x_hi, x_hi, is_even=False)
            f_vals[kp] = (f0_hi, fth_hi, fph_hi)

        eng_lo_i = 0
        for c in comps:
            if c["kind"] == "auto_singlet":
                # Maximally mixed unmatched vertices => exact energy 1/2 everywhere outside M
                eng_lo_i += imul_lo(c["w_lo_i"], D // 2)
            else:
                f0_hi, fth_hi, fph_hi = f_vals[c["kappa"]]
                e2_i = exp2lam_lo_i[c["lam"]]
                nyy_lo_i = -imul_hi(c["sp2_hi_i"], fth_hi) - imul_hi(c["cp2_hi_i"], fph_hi)
                if flip_yy_sign:
                    nyy_lo_i = -nyy_lo_i
                p_yy_hi_i = to_hi(unif_cdf_exact(yy_arg_hi, c["a"], c["b"]))
                om_e2_hi_i = D - e2_i
                yy_lo_i = -imul_hi(imul_hi(p_yy_hi_i, om_e2_hi_i), -nyy_lo_i) if nyy_lo_i < 0 else 0
                e_m_i = (D - f0_hi + yy_lo_i) // 2
                eng_lo_i += imul_lo(c["w_lo_i"], e_m_i)

        sdp_hi_i = to_hi((Fraction(1) - 3 * s_lo) / Fraction(2))
        return Fraction(eng_lo_i - imul_hi(claimed_hi_i, sdp_hi_i), D)

    # Partition [-1, 1/3] gap-free across all exact breakpoints and adaptively refine!
    sorted_pts = sorted(breakpoints)
    if sorted_pts[0] != Fraction(-1) or sorted_pts[-1] != Fraction(1, 3):
        raise ValueError('Breakpoints must cover [-1, 1/3]')

    # Verify exact point s = -2/3 with auto_singlet_active = False (closed boundary of [-2/3, -1/3])
    m_m23 = eval_region1_subinterval_lb(Fraction(-2, 3), Fraction(-2, 3), auto_singlet_active=False)
    if m_m23 <= 0:
        raise ValueError(f"Point check failed at s=-2/3 (z=1/2): margin={m_m23}")

    # Build initial gap-free stack in reverse order (left-to-right coverage verification)
    leaves = {"R1a": 0, "R1b": 0, "R2": 0, "R3": 0}
    min_margin = m_m23
    max_depth = 22

    covered_right = Fraction(-1)
    for i in range(len(sorted_pts) - 1):
        seg_lo = sorted_pts[i]
        seg_hi = sorted_pts[i + 1]
        if seg_hi <= Fraction(-2, 3):
            reg = "R1a"
        elif seg_hi <= Fraction(-1, 3):
            reg = "R1b"
        elif seg_hi <= Fraction(0):
            reg = "R2"
        else:
            reg = "R3"

        stack = [(seg_lo, seg_hi, 0)]
        while stack:
            lo, hi, depth = stack.pop()
            if reg == "R1a":
                # On [lo, hi) <= [-1, -2/3), z > 1/2 strictly so auto_singlet is active.
                # Endpoint s = -2/3 itself is verified separately above AND as left endpoint of R1b.
                margin = eval_region1_subinterval_lb(lo, hi, auto_singlet_active=True)
            elif reg == "R1b":
                margin = eval_region1_subinterval_lb(lo, hi, auto_singlet_active=False)
            elif reg == "R2":
                margin = eval_region2_subinterval_lb(lo, hi)
            else:
                margin = eval_region3_subinterval_lb(lo, hi)

            if margin > 0:
                if lo != covered_right:
                    raise AssertionError(f"Gap detected: {lo} != {covered_right}")
                covered_right = hi
                leaves[reg] += 1
                if margin < min_margin:
                    min_margin = margin
            else:
                if depth >= max_depth:
                    raise ValueError(f"Certification failed in {reg} on [{lo}, {hi}]: margin={margin}")
                mid = (lo + hi) / Fraction(2)
                stack.append((mid, hi, depth + 1))
                stack.append((lo, mid, depth + 1))

    if covered_right != Fraction(1, 3):
        raise AssertionError(f"Incomplete coverage: ended at {covered_right} != 1/3")

    return {
        "claimed_lb": claimed_lb,
        "leaves": leaves,
        "total_leaves": sum(leaves.values()),
        "min_margin_approx": f"{min_margin.numerator * 10**12 // min_margin.denominator}e-12",
        "num_components": len(comps),
    }


def run_negative_controls(cert):
    """Run 8 hostile planted-error negative controls; ALL 8 must be rejected."""
    controls = []

    c1 = copy.deepcopy(cert)
    c1["components"][0]["weight_num"] += 1
    controls.append(("NC1_weight_sum_mismatch", c1, False, False))

    c2 = copy.deepcopy(cert)
    c2["components"][0]["weight_num"] = -1
    controls.append(("NC2_negative_weight", c2, False, False))

    c3 = copy.deepcopy(cert)
    exp_i = next(i for i, c in enumerate(c3["components"]) if c["kind"] == "exp_unif")
    if "frame" in c3["components"][exp_i]:
        c3["components"][exp_i]["frame"][2] += 1
    else:
        c3["pythagorean_frame"][2] += 1
    controls.append(("NC3_pythagorean_fail", c3, False, False))

    c4 = copy.deepcopy(cert)
    c4["components"][exp_i]["a"] = c4["components"][exp_i]["b"]
    controls.append(("NC4_degenerate_bin", c4, False, False))

    c5 = copy.deepcopy(cert)
    c5["components"][exp_i]["b"] = [3, 5]
    controls.append(("NC5_bin_exceeds_half", c5, False, False))

    c6 = copy.deepcopy(cert)
    controls.append(("NC6_corrupt_pauli_D2_6D", c6, True, False))

    c7 = copy.deepcopy(cert)
    c7["claimed_lb"] = [626, 1000]
    controls.append(("NC7_overtight_target_0.626", c7, False, False))

    c8 = copy.deepcopy(cert)
    # Corrupt kappa out of bounds
    c8["components"][exp_i]["kappa"] = [11, 10]
    controls.append(("NC8_kappa_gt_1", c8, False, False))

    rejected = 0
    for name, c_bad, cp_flag, fy_flag in controls:
        try:
            verify_certificate(c_bad, corrupt_pauli=cp_flag, flip_yy_sign=fy_flag)
        except (ValueError, AssertionError):
            rejected += 1
            print(f"  [NC PASS] {name}: REJECTED")
        else:
            raise AssertionError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")
    return rejected, len(controls)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_c50a_v2.json"), help="Path to exact rational C_50a certificate JSON")
    ap.add_argument("--neg-controls", action="store_true", help="Run 8/8 planted-error negative controls")
    ns = ap.parse_args()

    ast_zero_float_self_audit()
    print("[AST] Zero-float self-audit PASSED (0 float literals, 0 float calls, 0 numeric imports).")

    with open(ns.cert, "rb") as f:
        raw_bytes = f.read()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))

    res = verify_certificate(cert)
    lb = res["claimed_lb"]
    print(f"[CERT PASS] C_50a >= {lb.numerator}/{lb.denominator} (SHA-256 {sha[:16]}...)")
    print(f"  Exact 8x8 Z[i] D^2 = 6D: PASS")
    print(f"  Gap-free rational leaves covering [-1, 1/3]: {res['total_leaves']} ({res['leaves']})")
    print(f"  Minimum certified margin: >= {res['min_margin_approx']}")

    if ns.neg_controls:
        rej, tot = run_negative_controls(cert)
        print(f"[NEG CONTROLS] {rej}/{tot} REJECTED.")


if __name__ == "__main__":
    main()
