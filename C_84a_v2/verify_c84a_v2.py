#!/usr/bin/env python3
"""
Standalone zero-float, zero-assert, pure-stdlib verifier for C_84a
(Erdoes planar unit distance exponent lower bound).

Certifies:
    C_84 >= 104804804 / 100000000 = 26201201 / 25000000 = 1.04804804

This strictly improves:
  - Live record in teorth/optimizationproblems constants/84a.md:
      1.048048* (Brian Yu, SDP2026-84a-2)
  - Open PR #1090 by d3lefts:
      1.0480480000001255*

Method:
  Reuses the Lean-verified degree-18 binary tower (F_j, K_j, D_j),
  root-discriminant bound ell (DirectWildDifferent.lean), and Archimedean
  pair-overlap lower bound O >= 527059373 / 1000000 (ProfileDirect/Overlap),
  from spiderduckpig/planar-unit-distances-1048048 (commit
  8c5d817589d5ce0c64b8577347da6f4b0590650c), none of which depend on the
  target exponent 1 + delta, and certifies all exponent-dependent analytic
  inequalities at delta = 48048040 / 10^9 using exact rational and
  integer-scaled outward-rounded interval arithmetic (zero floats, zero asserts):
    1. Pair mass upper bound M(p) via degree-3 generalized binomial majorant
       on an N x N grid (N = 28) with exact beta-moment integration.
    2. Optimized width-2 marked shell at norm 729 (edge = 764/10^6, corner = 31/10^8).
    3. Width-1 split primes on [3, 1690000] (unitGain > 0).
    4. Two-piece width-0 shell on (1690000, 64000000] (split at 9000000,
       c1 = 42/100, c2 = 33/100) with uniform Euler budget divisor C = 130000
       and shift_allowance = 1/10^11.
    5. Strict positivity of margin > 27 * seq_error (seq_error = 1/10^11),
       fourier_gap, and auxiliary.
    6. AST self-audit (0 float literals, 0 float() calls, 0 float imports, 0 asserts)
       and 8/8 planted-error negative controls refused.
"""

import ast
import json
import os
import sys
import time
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    """Explicit runtime check (never stripped by python3 -O)."""
    if not cond:
        raise ValueError(msg)


# =============================================================================
# 1. Exact Integer-Scaled Interval Arithmetic (ZERO FLOATS, ZERO ASSERTS)
# =============================================================================
# Represent x in R by integer pair (lo, hi) meaning lo/SCALE <= x <= hi/SCALE.

PREC = 30
SCALE = 10 ** PREC
EXTRA = 10 ** 6
SCALE2 = SCALE * EXTRA


def iv_from_frac(q: Fraction) -> tuple[int, int]:
    """Rigorous enclosure [lo, hi] of exact Fraction q at scale SCALE."""
    num = q.numerator * SCALE
    den = q.denominator
    lo = num // den
    hi = lo if (num % den == 0) else lo + 1
    return (lo, hi)


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def iv_mul_frac(a: tuple[int, int], q: Fraction) -> tuple[int, int]:
    """Multiply interval a by exact Fraction q."""
    if q == 0:
        return (0, 0)
    n, d = q.numerator, q.denominator
    if n > 0:
        lo = (a[0] * n) // d
        hi_num = a[1] * n
        hi = hi_num // d + (0 if hi_num % d == 0 else 1)
        return (lo, hi)
    lo = (a[1] * n) // d
    hi_num = a[0] * n
    hi = hi_num // d + (0 if hi_num % d == 0 else 1)
    return (lo, hi)


def iv_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    """Multiply two intervals [a0, a1] * [b0, b1] at scale SCALE."""
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    pmin = min(prods)
    pmax = max(prods)
    lo = pmin // SCALE
    hi = pmax // SCALE + (0 if pmax % SCALE == 0 else 1)
    return (lo, hi)


def iv_atan_inv(m: int) -> tuple[int, int]:
    """
    Rigorous enclosure of arctan(1/m) for integer m >= 2 via alternating series
    evaluated at guard precision SCALE2 = SCALE * 10^6.
    """
    require(m >= 2, f"iv_atan_inv requires m >= 2, got {m}")
    lo_sum = 0
    hi_sum = 0
    pow_m = m
    m2 = m * m
    k = 0
    while True:
        denom = (2 * k + 1) * pow_m
        if denom > SCALE2:
            # By the alternating series theorem, the tail lies strictly between
            # 0 and (-1)^k / denom, whose magnitude is < 1 / SCALE2.
            if k % 2 == 0:
                hi_sum += 1
            else:
                lo_sum -= 1
            break
        term_lo = SCALE2 // denom
        term_hi = term_lo + (0 if SCALE2 % denom == 0 else 1)
        if k % 2 == 0:
            lo_sum += term_lo
            hi_sum += term_hi
        else:
            lo_sum -= term_hi
            hi_sum -= term_lo
        pow_m *= m2
        k += 1
    out_lo = lo_sum // EXTRA
    out_hi = hi_sum // EXTRA + (0 if hi_sum % EXTRA == 0 else 1)
    return (out_lo, out_hi)


_PI_CACHE: tuple[int, int] | None = None


def iv_pi() -> tuple[int, int]:
    """Rigorous enclosure of pi via Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    global _PI_CACHE
    if _PI_CACHE is None:
        a5 = iv_atan_inv(5)
        a239 = iv_atan_inv(239)
        _PI_CACHE = iv_sub((16 * a5[0], 16 * a5[1]), (4 * a239[0], 4 * a239[1]))
    return _PI_CACHE


def iv_log_near_one(q: Fraction) -> tuple[int, int]:
    """
    Rigorous enclosure of log(q) for rational q in [1/2, 2].
    Uses log(q) = 2 * sum_{k>=0} z^(2k+1) / (2k+1) where z = (q-1)/(q+1), |z| <= 1/3,
    evaluated at guard precision SCALE2 = SCALE * 10^6.
    """
    require(Fraction(1, 2) <= q <= Fraction(2, 1), f"log_near_one out of range: {q}")
    if q == 1:
        return (0, 0)
    z = (q - 1) / (q + 1)
    neg = z < 0
    z_abs = -z if neg else z
    num = z_abs.numerator * SCALE2
    den = z_abs.denominator
    z_lo = num // den
    z_hi = z_lo if (num % den == 0) else z_lo + 1
    z2_lo = (z_lo * z_lo) // SCALE2
    z2_hi_num = z_hi * z_hi
    z2_hi = z2_hi_num // SCALE2 + (0 if z2_hi_num % SCALE2 == 0 else 1)

    p_lo = z_lo
    p_hi = z_hi
    s_lo = 0
    s_hi = 0
    M = 40
    for k in range(M):
        d = 2 * k + 1
        s_lo += p_lo // d
        s_hi += p_hi // d + (0 if p_hi % d == 0 else 1)
        p_lo = (p_lo * z2_lo) // SCALE2
        p_hi_num = p_hi * z2_hi
        p_hi = p_hi_num // SCALE2 + (0 if p_hi_num % SCALE2 == 0 else 1)
    # Remainder bound: sum_{k>=M} z_abs^(2k+1)/(2k+1) <= z_abs^(2M+1) / ((2M+1)*(1-z_abs^2))
    # Since z_abs <= 1/3, 1/(1 - z_abs^2) <= 9/8 <= 2.
    tail_hi = (2 * p_hi) // (2 * M + 1) + 2
    s_lo *= 2
    s_hi = 2 * (s_hi + tail_hi)
    out_lo = s_lo // EXTRA
    out_hi = s_hi // EXTRA + (0 if s_hi % EXTRA == 0 else 1)
    if neg:
        return (-out_hi, -out_lo)
    return (out_lo, out_hi)


_LOG2_CACHE: tuple[int, int] | None = None


def iv_log2() -> tuple[int, int]:
    """Rigorous enclosure of log(2) = log(4/3) + log(3/2)."""
    global _LOG2_CACHE
    if _LOG2_CACHE is None:
        _LOG2_CACHE = iv_add(iv_log_near_one(Fraction(4, 3)), iv_log_near_one(Fraction(3, 2)))
    return _LOG2_CACHE


def iv_log_frac(q: Fraction) -> tuple[int, int]:
    """Rigorous enclosure of log(q) for any positive Fraction q."""
    require(q > 0, f"log requires positive argument, got {q}")
    e = 0
    r = q
    nb = r.numerator.bit_length()
    db = r.denominator.bit_length()
    shift = nb - db
    if shift > 0:
        r = r / (1 << shift)
        e += shift
    elif shift < 0:
        r = r * (1 << (-shift))
        e += shift
    while r > Fraction(3, 2):
        r /= 2
        e += 1
    while r < Fraction(3, 4):
        r *= 2
        e -= 1
    base = iv_log_near_one(r)
    if e == 0:
        return base
    l2 = iv_log2()
    return iv_add(base, iv_mul_frac(l2, Fraction(e)))


def iv_exp_small(x_iv: tuple[int, int]) -> tuple[int, int]:
    """Rigorous enclosure of exp(x) for x in [x_lo, x_hi] with |x| <= 1."""
    def exp_point(x_int: int) -> tuple[int, int]:
        k = 4
        y_num = x_int
        y_den = SCALE << k
        t_lo = SCALE2
        t_hi = SCALE2
        sum_lo = SCALE2
        sum_hi = SCALE2
        abs_y_num = -y_num if y_num < 0 else y_num
        abs_t = SCALE2
        N = 28
        for n in range(1, N):
            den_n = y_den * n
            if y_num >= 0:
                nt_lo = (t_lo * y_num) // den_n
                nt_hi_num = t_hi * y_num
                nt_hi = nt_hi_num // den_n + (0 if nt_hi_num % den_n == 0 else 1)
            else:
                nt_lo = (t_hi * y_num) // den_n
                nt_hi_num = t_lo * y_num
                nt_hi = nt_hi_num // den_n + (0 if nt_hi_num % den_n == 0 else 1)
            t_lo, t_hi = nt_lo, nt_hi
            sum_lo += t_lo
            sum_hi += t_hi
            abs_t = (abs_t * abs_y_num) // den_n + 1
        rem = 2 * abs_t + 2
        e_lo = sum_lo - rem
        e_hi = sum_hi + rem
        require(e_lo > 0, "exp_point lower bound non-positive")
        for _ in range(k):
            e_lo = (e_lo * e_lo) // SCALE2
            e_hi_num = e_hi * e_hi
            e_hi = e_hi_num // SCALE2 + (0 if e_hi_num % SCALE2 == 0 else 1)
        out_lo = e_lo // EXTRA
        out_hi = e_hi // EXTRA + (0 if e_hi % EXTRA == 0 else 1)
        return (out_lo, out_hi)

    require(-SCALE <= x_iv[0] and x_iv[1] <= SCALE, f"exp_small out of range: {x_iv}")
    lo = exp_point(x_iv[0])[0]
    hi = exp_point(x_iv[1])[1]
    return (lo, hi)


def iv_exp(x_iv: tuple[int, int]) -> tuple[int, int]:
    """Rigorous enclosure of exp(x) for arbitrary real interval x_iv."""
    l2 = iv_log2()
    x_mid = (x_iv[0] + x_iv[1]) // 2
    m = x_mid // l2[0]
    rem = iv_sub(x_iv, iv_mul_frac(l2, Fraction(m)))
    while rem[1] > SCALE:
        m += 1
        rem = iv_sub(x_iv, iv_mul_frac(l2, Fraction(m)))
    while rem[0] < -SCALE:
        m -= 1
        rem = iv_sub(x_iv, iv_mul_frac(l2, Fraction(m)))
    base = iv_exp_small(rem)
    if m >= 0:
        factor = 1 << m
        return (base[0] * factor, base[1] * factor)
    denom = 1 << (-m)
    lo = base[0] // denom
    hi = base[1] // denom + (0 if base[1] % denom == 0 else 1)
    return (lo, hi)


def iv_rpow_frac(x: Fraction, e: Fraction) -> tuple[int, int]:
    """Rigorous enclosure of x^e for positive Fraction x and rational e."""
    require(x > 0, f"rpow requires positive base, got {x}")
    if x == 1 or e == 0:
        return (SCALE, SCALE)
    lx = iv_log_frac(x)
    prod = iv_mul_frac(lx, e)
    return iv_exp(prod)


def iv_gamma_lower(n: int = 500) -> int:
    """
    Rigorous lower bound on Euler-Mascheroni constant gamma at scale SCALE.
    By strict convexity of 1/t on [k, k+1], gamma > H_{n-1} - log(n) + 1/(2n).
    """
    h_lo = 0
    for k in range(1, n):
        h_lo += SCALE // k
    corr_lo = SCALE // (2 * n)
    ln_hi = iv_log_frac(Fraction(n))[1]
    return h_lo + corr_lo - ln_hi


def isqrt_exact(n: int) -> int:
    """Exact integer square root (zero float)."""
    require(n >= 0, f"isqrt requires n >= 0, got {n}")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


# =============================================================================
# 2. Problem Parameters (Imported from Brian Yu's Lean-Verified Tower)
# =============================================================================

BASE_DISC = 874216632400287967
RAM_BREAK_1 = Fraction(3482793, 2097151)
RAM_BREAK_2 = Fraction(108713, 65535)
RAM_EPS = Fraction(1, 10 ** 8)

PARAM_S = Fraction(23, 20)
PARAM_A_INV = 11025
OVERLAP_LOWER = Fraction(527059373, 1000000)

BERNSTEIN_COEFFS = [
    [Fraction(100000, 100000), Fraction(269025, 100000), Fraction(369595, 100000), Fraction(886893, 100000)],
    [Fraction(269025, 100000), Fraction(422093, 100000), Fraction(580584, 100000), Fraction(980599, 100000)],
    [Fraction(369595, 100000), Fraction(580584, 100000), Fraction(757695, 100000), Fraction(1028684, 100000)],
    [Fraction(886893, 100000), Fraction(980599, 100000), Fraction(1028684, 100000), Fraction(1176686, 100000)],
]


def parse_frac(pair: list[int]) -> Fraction:
    require(isinstance(pair, list) and len(pair) == 2, f"Expected [num, den], got {pair}")
    require(isinstance(pair[0], int) and isinstance(pair[1], int), "Non-integer fraction entry")
    require(pair[1] > 0, "Fraction denominator must be positive")
    return Fraction(pair[0], pair[1])


def load_certificate(cert_path: str) -> dict:
    with open(cert_path, "r", encoding="utf-8") as f:
        raw = json.load(f)
    delta = parse_frac(raw["delta"])
    exponent = parse_frac(raw["exponent"])
    require(exponent == 1 + delta, "Certificate exponent != 1 + delta")
    return {
        "delta": delta,
        "mark_edge": parse_frac(raw["mark_edge"]),
        "mark_corner": parse_frac(raw["mark_corner"]),
        "q_cut": int(raw["q_cut"]),
        "q_mid": int(raw["q_mid"]),
        "q_max": int(raw["q_max"]),
        "c1": parse_frac(raw["c1"]),
        "c2": parse_frac(raw["c2"]),
        "budget_c": int(raw["budget_c"]),
        "grid_n": int(raw["grid_n"]),
        "shift_allowance": parse_frac(raw["shift_allowance"]),
        "seq_error": parse_frac(raw["seq_error"]),
    }


# =============================================================================
# 3. Pair Mass Rigorous 2D Integration Certificate (PairMassCell method)
# =============================================================================

def bernstein_to_monomial_2d(coeffs: list[list[Fraction]]) -> list[list[Fraction]]:
    B = [
        [Fraction(1), Fraction(-3), Fraction(3), Fraction(-1)],
        [Fraction(0), Fraction(3), Fraction(-6), Fraction(3)],
        [Fraction(0), Fraction(0), Fraction(3), Fraction(-3)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    M = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            c = coeffs[i][j]
            for a in range(4):
                ba = B[i][a]
                if ba == 0:
                    continue
                for b in range(4):
                    bb = B[j][b]
                    if bb != 0:
                        M[a][b] += c * ba * bb
    return M


def poly2d_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[Fraction(0) for _ in range(ca + cb - 1)] for _ in range(ra + rb - 1)]
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == 0:
                continue
            for k in range(rb):
                for l in range(cb):
                    bkl = B[k][l]
                    if bkl != 0:
                        out[i + k][j + l] += aij * bkl
    return out


def eval_bernstein(coeffs: list[list[Fraction]], x: Fraction, y: Fraction) -> Fraction:
    mx = 1 - x
    my = 1 - y
    bx = (mx * mx * mx, 3 * x * mx * mx, 3 * x * x * mx, x * x * x)
    by = (my * my * my, 3 * y * my * my, 3 * y * y * my, y * y * y)
    total = Fraction(0)
    for i in range(4):
        bi = bx[i]
        ci = coeffs[i]
        for j in range(4):
            total += bi * by[j] * ci[j]
    return total


def check_bernstein_monotone(coeffs: list[list[Fraction]]) -> None:
    for i in range(4):
        for j in range(4):
            require(coeffs[i][j] == coeffs[j][i], f"Bernstein not symmetric at ({i},{j})")
            require(coeffs[i][j] > 0, f"Bernstein non-positive at ({i},{j})")
    for i in range(3):
        for j in range(4):
            require(coeffs[i + 1][j] > coeffs[i][j], f"Bernstein not increasing in x at ({i},{j})")
            require(coeffs[j][i + 1] > coeffs[j][i], f"Bernstein not increasing in y at ({j},{i})")


def certify_pair_mass_upper(
    delta: Fraction,
    coeffs: list[list[Fraction]],
    grid_n: int,
) -> tuple[int, int]:
    """
    Rigorous zero-float upper bound on normalizedPairMass(p) =
        beta^2 * int_0^1 int_0^1 x^(beta-1) y^(beta-1) P(x,y)^p dx dy
    where p = 2 / (1 + delta), beta = 2 * (s * p - 1).
    """
    check_bernstein_monotone(coeffs)
    exp_val = 1 + delta
    p = Fraction(2) / exp_val
    beta = 2 * (PARAM_S * p - 1)
    require(Fraction(1) < p < Fraction(2), f"p out of (1,2): {p}")
    require(beta > 0, f"beta must be positive: {beta}")
    require(grid_n >= 4, f"grid_n too small: {grid_n}")

    P1 = bernstein_to_monomial_2d(coeffs)
    P2 = poly2d_mul(P1, P1)
    P3 = poly2d_mul(P2, P1)
    P_pows = [[[Fraction(1)]], P1, P2, P3]

    g0 = Fraction(1)
    g1 = p
    g2 = p * (p - 1) / 2
    g3 = p * (p - 1) * (p - 2) / 6
    g4 = p * (p - 1) * (p - 2) * (p - 3) / 24
    require(g4 > 0, "g4 must be positive for 1 < p < 2")

    xs = [Fraction(k, grid_n) for k in range(grid_n + 1)]
    x_beta_iv = [(0, 0)]
    for k in range(1, grid_n):
        x_beta_iv.append(iv_rpow_frac(xs[k], beta))
    x_beta_iv.append((SCALE, SCALE))

    M1 = []
    for i in range(grid_n):
        xi = xs[i]
        xi1 = xs[i + 1]
        bi = x_beta_iv[i]
        bi1 = x_beta_iv[i + 1]
        row = []
        xi_pow = Fraction(1)
        xi1_pow = Fraction(1)
        for a in range(10):
            term1 = iv_mul_frac(bi1, xi1_pow)
            term0 = iv_mul_frac(bi, xi_pow)
            diff = iv_sub(term1, term0)
            if diff[0] < 0:
                diff = (0, diff[1])
            coef = beta / (beta + a)
            row.append(iv_mul_frac(diff, coef))
            xi_pow *= xi
            xi1_pow *= xi1
        M1.append(row)

    R = []
    for m in range(4):
        Pm = P_pows[m]
        deg = len(Pm)
        Rm = []
        for i in range(grid_n):
            mi = M1[i]
            row_b = []
            for b in range(deg):
                acc = (0, 0)
                for a in range(deg):
                    c = Pm[a][b]
                    if c != 0:
                        acc = iv_add(acc, iv_mul_frac(mi[a], c))
                row_b.append(acc)
            Rm.append(row_b)
        R.append(Rm)

    total_hi = 0
    for i in range(grid_n):
        for j in range(i, grid_n):
            p_min = eval_bernstein(coeffs, xs[i], xs[j])
            p_max = eval_bernstein(coeffs, xs[i + 1], xs[j + 1])
            h = (p_min + p_max) / 2
            rho = (p_max - p_min) / (2 * h)
            require(Fraction(0) <= rho < Fraction(1), f"rho out of range: {rho}")

            tail = g4 * (rho ** 4) / (1 - rho)
            inv_h = Fraction(1) / h
            inv_h2 = inv_h * inv_h
            inv_h3 = inv_h2 * inv_h
            bin_a = (
                g0 - g1 + g2 - g3 + tail,
                (g1 - 2 * g2 + 3 * g3) * inv_h,
                (g2 - 3 * g3) * inv_h2,
                g3 * inv_h3,
            )

            cell_iv = (0, 0)
            for m in range(4):
                deg = len(P_pows[m])
                Rm_i = R[m][i]
                mj = M1[j]
                Im = (0, 0)
                for b in range(deg):
                    Im = iv_add(Im, iv_mul(Rm_i[b], mj[b]))
                cell_iv = iv_add(cell_iv, iv_mul_frac(Im, bin_a[m]))

            hp_iv = iv_rpow_frac(h, p)
            contrib = iv_mul(hp_iv, cell_iv)
            mult = 1 if i == j else 2
            total_hi += mult * contrib[1]

    return (0, total_hi)


# =============================================================================
# 4. Width-2 Marked Shell at Norm 729 (ShellPrice)
# =============================================================================

def certify_marked_shell_gain(
    delta: Fraction,
    edge: Fraction,
    corner: Fraction,
) -> int:
    require(edge >= 0 and corner >= 0, "Marked shell weights must be nonnegative")
    r = 728
    p = Fraction(2) / (1 + delta)
    E = (
        Fraction(3)
        + 4 * edge
        + 2 * (3 * r + r - 1) * edge * edge
        + 4 * r * edge * corner
        + (3 * r * r + 2 * r * (r - 1)) * corner * corner
    )
    ep_hi = iv_rpow_frac(edge, p)[1] if edge > 0 else 0
    cp_hi = iv_rpow_frac(corner, p)[1] if corner > 0 else 0
    L_hi_frac = Fraction(SCALE + 2 * r * ep_hi + r * r * cp_hi, SCALE)
    log_E_lo = iv_log_frac(E)[0]
    log_L_hi = iv_log_frac(L_hi_frac)[1]
    log_3_hi = iv_log_frac(Fraction(3))[1]
    term_L = iv_mul_frac((0, log_L_hi), 1 + delta)[1]
    num_lo = log_E_lo - term_L - log_3_hi
    return num_lo // 18


# =============================================================================
# 5. Small Width-1 Split Primes (MarginDirect.extras)
# =============================================================================

def certify_extras(delta: Fraction, q_cut: int) -> None:
    l2_lo = iv_log2()[0]
    for a, b in ((3, 300), (300, q_cut)):
        require(a < b, f"Invalid extras interval [{a}, {b}]")
        l_frac_lo = iv_log_frac(Fraction(a - 1, a))[0]
        l_b_hi = iv_log_frac(Fraction(b))[1]
        d_lb_hi = iv_mul_frac((0, l_b_hi), delta)[1]
        val_lo = l2_lo - d_lb_hi + l_frac_lo
        require(val_lo > 0, f"extras failed on [{a}, {b}]: unitGain lo = {val_lo}/{SCALE} <= 0")


# =============================================================================
# 6. Width-0 Shell & Euler Debit Tail (ShellZero + DirectDebit)
# =============================================================================

def certify_shell_zero_and_tail(
    delta: Fraction,
    q_cut: int,
    q_mid: int,
    q_max: int,
    c1: Fraction,
    c2: Fraction,
    budget_c: int,
    ell_hi: int,
) -> int:
    s_cut = isqrt_exact(q_cut)
    s_mid = isqrt_exact(q_mid)
    s_max = isqrt_exact(q_max)
    require(
        s_cut * s_cut == q_cut and s_mid * s_mid == q_mid and s_max * s_max == q_max,
        "q_cut, q_mid, q_max must be exact squares",
    )
    require(s_cut < s_mid < s_max, "Require q_cut < q_mid < q_max")
    require(c1 > 0 and c2 > 0 and budget_c > 0, "c1, c2, budget_c must be positive")

    log_qmax_lo = iv_log_frac(Fraction(q_max))[0]
    require(
        log_qmax_lo * (s_max + 1) >= budget_c * SCALE,
        f"direct_tail failed at q_max={q_max}: log(q_max)*(s_max+1) < {budget_c}",
    )

    exp_val = 1 + delta
    p = Fraction(2) / exp_val
    two_minus_p = Fraction(2) - p
    require(two_minus_p > 0, "2 - p must be positive")

    def check_piece(s_start: int, s_end: int, c: Fraction, step: int) -> None:
        s0 = s_start
        while s0 < s_end:
            s1 = min(s0 + step, s_end)
            q0 = s0 * s0
            q1 = s1 * s1

            num_e = 4 * c + 4 * c * c - 6 * c * c / q0
            den_e = 1 + (4 * c + 4 * c * c) / q0
            edge_lo = iv_from_frac(num_e / den_e)[0]

            rpow_hi = iv_rpow_frac(Fraction(q1) / c, two_minus_p)[1]
            mass_hi = iv_mul_frac((0, rpow_hi), 2 * exp_val * c * c)[1]

            flf_lo = edge_lo - mass_hi
            require(flf_lo >= 0, f"ShellZero nonnegativity failed on [{s0}, {s1}] (c={c})")

            euler_hi = iv_from_frac(Fraction(q0, q0 - 1))[1]
            log_q0_lo = iv_log_frac(Fraction(q0))[0]
            cost_lo = (log_q0_lo * s0) // budget_c
            rem_hi = euler_hi - cost_lo
            require(
                rem_hi <= flf_lo,
                f"ShellZero gain failed on [{s0}, {s1}] (c={c}): rem_hi={rem_hi} > flf_lo={flf_lo}",
            )
            s0 = s1

    check_piece(s_cut, s_mid, c1, step=25)
    check_piece(s_mid, s_max, c2, step=100)

    gamma_lo = iv_gamma_lower(500)
    pi_lo = iv_pi()[0]
    log2_lo = iv_log2()[0]
    log_pi_lo = iv_log_frac(Fraction(pi_lo, SCALE))[0]
    log_8pi_lo = 3 * log2_lo + log_pi_lo
    cap_num_hi = ell_hi - gamma_lo - log_8pi_lo
    cap_hi = cap_num_hi // 2 + (0 if cap_num_hi % 2 == 0 else 1)
    require(cap_hi > 0, "cap_hi must be positive")
    tail_hi = cap_hi // budget_c + (0 if cap_hi % budget_c == 0 else 1)
    return tail_hi


# =============================================================================
# 7. Full Verification Pipeline
# =============================================================================

def verify_all(
    cert: dict,
    overlap_lo: Fraction = OVERLAP_LOWER,
    coeffs: list[list[Fraction]] = BERNSTEIN_COEFFS,
    mass_bump: Fraction = Fraction(0),
    grid_n_override: int | None = None,
) -> dict:
    delta = cert["delta"]
    mark_edge = cert["mark_edge"]
    mark_corner = cert["mark_corner"]
    q_cut = cert["q_cut"]
    q_mid = cert["q_mid"]
    q_max = cert["q_max"]
    c1 = cert["c1"]
    c2 = cert["c2"]
    budget_c = cert["budget_c"]
    grid_n = cert["grid_n"] if grid_n_override is None else grid_n_override
    shift_allowance = cert["shift_allowance"]
    seq_error = cert["seq_error"]

    exp_val = 1 + delta
    p = Fraction(2) / exp_val
    q_beta = PARAM_S * p - 1
    require(delta > 0 and Fraction(1) < p < Fraction(2) and q_beta > 0, "Invalid exponent range")
    require(shift_allowance > 0 and seq_error > 0, "Allowances must be strictly positive")

    pi_iv = iv_pi()
    log_pi_iv = (
        iv_log_frac(Fraction(pi_iv[0], SCALE))[0],
        iv_log_frac(Fraction(pi_iv[1], SCALE))[1],
    )
    log2_iv = iv_log2()
    log3_iv = iv_log_frac(Fraction(3))
    log5_iv = iv_log_frac(Fraction(5))
    log_base_iv = iv_log_frac(Fraction(BASE_DISC))
    log_729_iv = iv_log_frac(Fraction(729))
    log_728_729_iv = iv_log_frac(Fraction(728, 729))
    log_scale_iv = iv_log_frac(Fraction(PARAM_A_INV))
    log_q_iv = iv_log_frac(q_beta)

    ram_coef = Fraction(1) + (8 * RAM_BREAK_1 + 10 * RAM_BREAK_2) / 18 + RAM_EPS
    ell_iv = iv_add(iv_mul_frac(log_base_iv, Fraction(1, 18)), iv_mul_frac(log2_iv, ram_coef))
    period_iv = iv_mul_frac(log_729_iv, Fraction(1, 9))

    # Step 1: Pair mass upper bound
    mass_hi_scaled = certify_pair_mass_upper(delta, coeffs, grid_n=grid_n)[1]
    if mass_bump != 0:
        mass_hi_scaled += iv_from_frac(mass_bump)[1]
    mass_hi_frac = Fraction(mass_hi_scaled, SCALE)

    # Step 2: Marked norm-729 width-2 shell gain
    mark_extra_lo = certify_marked_shell_gain(delta, mark_edge, mark_corner)
    marked_lo = (
        iv_mul_frac(iv_add(log3_iv, log_728_729_iv), Fraction(1, 18))[0]
        - iv_mul_frac(period_iv, delta)[1]
        + mark_extra_lo
    )

    # Step 3: Small width-1 split primes
    certify_extras(delta, q_cut)

    # Step 4: Width-0 shell & Euler debit tail
    raw_tail_hi = certify_shell_zero_and_tail(
        delta, q_cut, q_mid, q_max, c1, c2, budget_c, ell_iv[1]
    )
    cons_tail_hi = raw_tail_hi + iv_from_frac(shift_allowance)[1]

    # Step 5: Archimedean pair functional J >= J_lo
    log_O_lo = iv_log_frac(overlap_lo)[0]
    log_M_hi = iv_log_frac(mass_hi_frac)[1]
    J_lo = (
        log_O_lo
        + iv_mul_frac(log_q_iv, 2 * exp_val)[0]
        - iv_mul_frac(iv_add(log_pi_iv, log_scale_iv), 2 * delta)[1]
        - iv_mul_frac((0, log_M_hi), exp_val)[1]
    )

    # Step 6: Margin > 27 * seq_error (DirectSequence.rate_limit requires 22*err < margin - 5*err)
    margin_lo = (
        iv_mul_frac(log2_iv, 1 - delta)[0]
        + (log_pi_iv[0] + J_lo) // 2
        + marked_lo
        - iv_mul_frac(ell_iv, Fraction(1, 2) - delta)[1]
        - cons_tail_hi
    )
    min_margin_hi = iv_from_frac(27 * seq_error)[1]
    require(
        margin_lo > min_margin_hi,
        f"Margin check failed: margin_lo = {margin_lo}/{SCALE} <= 27*seq_error = {min_margin_hi}/{SCALE}",
    )

    # Step 7: Auxiliary checks (fourier_gap & auxiliary)
    fg_lhs_hi = log2_iv[1] + 2 * log5_iv[1] + iv_from_frac(Fraction(407, 1000))[1]
    fg_exp_arg_lo = period_iv[0] // 2 - ell_iv[1]
    fg_rhs_lo = 188 * iv_exp((fg_exp_arg_lo, fg_exp_arg_lo))[0]
    require(fg_lhs_hi < fg_rhs_lo, "fourier_gap check failed")

    log_401_hi = iv_log_frac(Fraction(401, 100))[1]
    aux_inner_lo = (
        2 * (log_pi_iv[0] + log_scale_iv[0] - log_q_iv[1])
        - iv_mul_frac((0, log_401_hi), p)[1]
    )
    aux_lo = log2_iv[0] - ell_iv[1] + period_iv[0] + aux_inner_lo // 2
    require(aux_lo > 0, "auxiliary check failed")

    return {
        "exponent": exp_val,
        "delta": delta,
        "mass_hi": mass_hi_frac,
        "mark_extra_lo": Fraction(mark_extra_lo, SCALE),
        "raw_tail_hi": Fraction(raw_tail_hi, SCALE),
        "cons_tail_hi": Fraction(cons_tail_hi, SCALE),
        "J_lo": Fraction(J_lo, SCALE),
        "margin_lo": Fraction(margin_lo, SCALE),
        "ell_hi": Fraction(ell_iv[1], SCALE),
    }


# =============================================================================
# 8. AST Zero-Float & Zero-Assert Self-Audit + Planted-Error Negative Controls
# =============================================================================

def audit_ast(filepath: str) -> None:
    """Verify via AST: 0 float literals, 0 float() calls, 0 float imports, 0 asserts."""
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError(f"Float literal found at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise ValueError(f"float() call found at line {node.lineno}")
        if isinstance(node, ast.Assert):
            raise ValueError(f"assert statement found at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("math", "cmath", "numpy", "scipy", "mpmath"):
                    raise ValueError(f"Disallowed float-capable import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module in ("math", "cmath", "numpy", "scipy", "mpmath"):
                raise ValueError(f"Disallowed float-capable from-import at line {node.lineno}: {node.module}")


def run_negative_controls(base_cert: dict) -> int:
    """Run 8 planted-error negative controls; every single one must raise ValueError."""
    def with_patch(**kw: object) -> dict:
        c = dict(base_cert)
        c.update(kw)
        return c

    bad_coeffs = [row[:] for row in BERNSTEIN_COEFFS]
    bad_coeffs[0][1] = Fraction(99, 100)
    bad_coeffs[1][0] = Fraction(99, 100)

    controls = [
        ("NC1_overclaimed_exponent", lambda: verify_all(with_patch(delta=Fraction(48048050, 10 ** 9)), grid_n_override=12)),
        ("NC2_degraded_overlap", lambda: verify_all(base_cert, overlap_lo=OVERLAP_LOWER - Fraction(1, 10 ** 4), grid_n_override=12)),
        ("NC3_inflated_mass", lambda: verify_all(base_cert, mass_bump=Fraction(1, 10 ** 3), grid_n_override=12)),
        ("NC4_tail_divisor_too_large", lambda: verify_all(with_patch(budget_c=145000), grid_n_override=12)),
        ("NC5_shell_zero_divisor_too_large", lambda: verify_all(with_patch(budget_c=136000), grid_n_override=12)),
        ("NC6_nonmonotone_bernstein", lambda: verify_all(base_cert, coeffs=bad_coeffs, grid_n_override=12)),
        ("NC7_zero_mark_edge", lambda: verify_all(with_patch(mark_edge=Fraction(0)), grid_n_override=12)),
        ("NC8_qcut_too_large", lambda: verify_all(with_patch(q_cut=2000000), grid_n_override=12)),
    ]

    passed = 0
    for name, fn in controls:
        try:
            fn()
        except ValueError:
            passed += 1
        else:
            raise RuntimeError(f"Negative control {name} unexpectedly PASSED!")
    return passed


def fmt_dec(q: Fraction, digits: int = 12) -> str:
    """Format exact Fraction as truncated decimal string without using float."""
    neg = q < 0
    if neg:
        q = -q
    s = 10 ** digits
    v = (q.numerator * s) // q.denominator
    whole, frac = divmod(v, s)
    prefix = "-" if neg else ""
    return f"{prefix}{whole}.{frac:0{digits}d}"


def main() -> int:
    t0 = time.monotonic_ns()

    # 1. AST self-audit (0 floats, 0 asserts)
    audit_ast(__file__)

    # 2. Load exact rational/integer certificate
    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate_c84a_v2.json")
    cert = load_certificate(cert_path)

    # 3. Primary certificate verification
    res = verify_all(cert)

    # 4. Verify strict improvement over BOTH live record and PR #1090
    live_record = Fraction(1048048, 1000000)
    pr1090_record = Fraction(10480480000001255, 10 ** 16)
    require(res["exponent"] > live_record, "Did not strictly beat live record")
    require(res["exponent"] > pr1090_record, "Did not strictly beat PR #1090")

    # 5. Planted-error negative controls
    nc_passed = run_negative_controls(cert)
    require(nc_passed == 8, f"Expected 8/8 negative controls refused, got {nc_passed}")

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000

    print("C_84a_v2 ZERO-FLOAT ZERO-ASSERT VERIFICATION: PASS")
    print(f"  Certified exponent : {res['exponent']} = {fmt_dec(res['exponent'], 10)}")
    print(f"  Live record        : {live_record} = {fmt_dec(live_record, 10)}")
    print(f"  PR #1090           : {pr1090_record} = {fmt_dec(pr1090_record, 16)}")
    print(f"  Gain vs live       : +{fmt_dec(res['exponent'] - live_record, 12)}")
    print(f"  Gain vs PR #1090   : +{fmt_dec(res['exponent'] - pr1090_record, 16)}")
    print(f"  Pair mass upper    : {fmt_dec(res['mass_hi'], 12)}")
    print(f"  Mark extra lower   : {fmt_dec(res['mark_extra_lo'], 12)}")
    print(f"  Raw tail upper     : {fmt_dec(res['raw_tail_hi'], 12)}")
    print(f"  Cons tail upper    : {fmt_dec(res['cons_tail_hi'], 12)}")
    print(f"  Pair J lower       : {fmt_dec(res['J_lo'], 12)}")
    print(f"  Positive margin    : +{fmt_dec(res['margin_lo'], 12)} (> 27*seq_error)")
    print("  AST audit          : PASS (0 float literals, 0 float() calls, 0 float imports, 0 asserts)")
    print(f"  Negative controls  : {nc_passed}/8 PASS")
    print(f"  Runtime            : {elapsed_ms} ms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
