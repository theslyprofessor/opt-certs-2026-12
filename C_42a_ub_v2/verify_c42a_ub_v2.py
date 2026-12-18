#!/usr/bin/env python3
"""
Standalone pure-stdlib zero-float verifier for C_42a upper bound:
  C_42a <= 6863607421 / 10^10 = 0.6863607421
strictly improving [NW2026-42a] (0.68636074237*).

Uses Bakeas's Theorem A ([Bak26], [PR #305]) with an exact continuous
piecewise-polynomial power-sum profile s(t) = gamma - d(t) on N = 8192
uniform cells, certified |s(t)| <= T and |d(t)| <= T < 1 via exact
Bernstein polynomial positivity, exact integer Kronecker convolutions
for the Volterra residual (zero d-approximation error!), forward-induction
comparison majorant, and exact degree-4 unit-modulus polynomial lower-bound
weights for the denominator.

Zero floats, zero external libraries, zero asserts.
"""

import ast
import concurrent.futures
import copy
import gzip
import hashlib
import json
import os
import sys
import time

# Fixed-point scales (all exact powers of 10, pure integers)
S_EF = 10**22
S_CONV = 10**14
S_RES = 10**18


def fail(msg):
    sys.stderr.write("VERIFICATION FAILED: " + msg + "\n")
    sys.exit(1)


def ceildiv(a, b):
    if b <= 0:
        fail("ceildiv requires positive denominator")
    return -((-a) // b)


def isqrt_floor(n):
    if n < 0:
        fail("isqrt of negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    if x * x > n or (x + 1) * (x + 1) <= n:
        fail("isqrt postcondition failed")
    return x


def isqrt_ceil(n):
    s = isqrt_floor(n)
    return s if s * s == n else s + 1


# ============================================================================
# Rigorous integer interval arithmetic at arbitrary scale S
# ============================================================================

def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b, S):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    return (min(p0, p1, p2, p3) // S, ceildiv(max(p0, p1, p2, p3), S))


def iv_mul_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_div_int(a, k):
    if k <= 0:
        fail("iv_div_int requires k > 0")
    return (a[0] // k, ceildiv(a[1], k))


def iv_div(a, b, S):
    if b[0] <= 0 and b[1] >= 0:
        fail("iv_div across zero")
    vals_lo = []
    vals_hi = []
    for num in (a[0] * S, a[1] * S):
        for den in (b[0], b[1]):
            if den > 0:
                vals_lo.append(num // den)
                vals_hi.append(ceildiv(num, den))
            else:
                vals_lo.append((-num) // (-den))
                vals_hi.append(ceildiv(-num, -den))
    return (min(vals_lo), max(vals_hi))


def iv_abs_max(a):
    return max(abs(a[0]), abs(a[1]))


def iv_rescale(a, S_from, S_to):
    if S_from == S_to:
        return a
    return ((a[0] * S_to) // S_from, ceildiv(a[1] * S_to, S_from))


def civ_add(z, w):
    return (iv_add(z[0], w[0]), iv_add(z[1], w[1]))


def civ_sub(z, w):
    return (iv_sub(z[0], w[0]), iv_sub(z[1], w[1]))


def civ_mul(z, w, S):
    ac = iv_mul(z[0], w[0], S)
    bd = iv_mul(z[1], w[1], S)
    ad = iv_mul(z[0], w[1], S)
    bc = iv_mul(z[1], w[0], S)
    return (iv_sub(ac, bd), iv_add(ad, bc))


def civ_div(z, w, S):
    n2 = iv_add(iv_mul(w[0], w[0], S), iv_mul(w[1], w[1], S))
    if n2[0] <= 0:
        fail("civ_div by zero")
    num = civ_mul(z, (w[0], iv_neg(w[1])), S)
    return (iv_div(num[0], n2, S), iv_div(num[1], n2, S))


# ============================================================================
# Rigorous elementary functions at scale S_EF = 10^22
# ============================================================================

def sin_cos_point_iv(x_int, S):
    if abs(x_int) > 2 * S:
        fail("sin_cos_point_iv domain exceeded")
    K_EXTRA = 10**4
    Si = S * K_EXTRA
    xi = x_int * K_EXTRA
    sin_lo = 0; sin_hi = 0; cos_lo = Si; cos_hi = Si
    t_lo = Si; t_hi = Si
    n_t = 29 if S <= S_EF else 65
    for k in range(1, n_t):
        p0 = t_lo * xi; p1 = t_hi * xi
        den = Si * k
        t_lo = min(p0, p1) // den
        t_hi = ceildiv(max(p0, p1), den)
        r = k & 3
        if r == 1:
            sin_lo += t_lo; sin_hi += t_hi
        elif r == 2:
            cos_lo -= t_hi; cos_hi -= t_lo
        elif r == 3:
            sin_lo -= t_hi; sin_hi -= t_lo
        else:
            cos_lo += t_lo; cos_hi += t_hi
    rem = 10
    return (((sin_lo - rem) // K_EXTRA, ceildiv(sin_hi + rem, K_EXTRA)),
            ((cos_lo - rem) // K_EXTRA, ceildiv(cos_hi + rem, K_EXTRA)))


def sin_cos_iv(x_iv, S):
    s0, c0 = sin_cos_point_iv(x_iv[0], S)
    if x_iv[0] == x_iv[1]:
        return (s0, c0)
    dx = x_iv[1] - x_iv[0]
    return ((s0[0] - dx, s0[1] + dx), (c0[0] - dx, c0[1] + dx))


def _compute_ln2_iv(S):
    K_EXTRA = 10**4
    Si = S * K_EXTRA
    lo = 0; hi = 0; pow3 = 3
    n_t = 34 if S <= S_EF else 65
    for k in range(n_t):
        den = (2 * k + 1) * pow3
        num = 2 * Si
        lo += num // den
        hi += ceildiv(num, den)
        pow3 *= 9
    hi += 10
    return (lo // K_EXTRA, ceildiv(hi, K_EXTRA))


S_LN2_HI = 10**48
LN2_HI = _compute_ln2_iv(S_LN2_HI)
LN2_EF = iv_rescale(LN2_HI, S_LN2_HI, S_EF)


def ln_rat_iv(num, den, S):
    if num <= 0 or den <= 0:
        fail("ln_rat_iv requires positive arguments")
    e = 0; n = num; d = den
    while 3 * n > 4 * d:
        d <<= 1; e += 1
    while 3 * n < 2 * d:
        n <<= 1; e -= 1
    K_EXTRA = 10**4
    Si = S * K_EXTRA
    yn = n - d; yd = n + d
    y_lo = (yn * Si) // yd; y_hi = ceildiv(yn * Si, yd)
    y2_iv = iv_mul((y_lo, y_hi), (y_lo, y_hi), Si)
    cur = (y_lo, y_hi)
    acc_lo = 0; acc_hi = 0
    n_t = 28 if S <= S_EF else 65
    for k in range(n_t):
        t = iv_div_int(iv_mul_int(cur, 2), 2 * k + 1)
        acc_lo += t[0]; acc_hi += t[1]
        cur = iv_mul(cur, y2_iv, Si)
    res = ((acc_lo - 10) // K_EXTRA, ceildiv(acc_hi + 10, K_EXTRA))
    if e != 0:
        ln2_s = LN2_EF if S == S_EF else iv_rescale(LN2_HI, S_LN2_HI, S)
        res = iv_add(res, iv_mul_int(ln2_s, e))
    return res


def exp_iv(x_iv, S):
    ln2_s = LN2_EF if S == S_EF else iv_rescale(LN2_HI, S_LN2_HI, S)
    x_mid = (x_iv[0] + x_iv[1]) // 2
    ln2_mid = (ln2_s[0] + ln2_s[1]) // 2
    m = (x_mid + ln2_mid // 2) // ln2_mid if x_mid >= 0 else -((-x_mid + ln2_mid // 2) // ln2_mid)
    r_iv = iv_sub(x_iv, iv_mul_int(ln2_s, m))
    K_EXTRA = 10**4
    Si = S * K_EXTRA
    ri = (r_iv[0] * K_EXTRA, r_iv[1] * K_EXTRA)

    n_t = 27 if S <= S_EF else 65
    def exp_pt(v):
        lo = Si; hi = Si; t_lo = Si; t_hi = Si
        for k in range(1, n_t):
            p0 = t_lo * v; p1 = t_hi * v; den = Si * k
            t_lo = min(p0, p1) // den
            t_hi = ceildiv(max(p0, p1), den)
            lo += t_lo; hi += t_hi
        return ((lo - 100) // K_EXTRA, ceildiv(hi + 100, K_EXTRA))

    e_lo = exp_pt(ri[0])[0]
    e_hi = exp_pt(ri[1])[1]
    if m > 0:
        return (e_lo << m, e_hi << m)
    if m < 0:
        sh = -m
        return (e_lo >> sh, ceildiv(e_hi, 1 << sh))
    return (e_lo, e_hi)


def pow_rat_real_iv(num, den, alpha_iv, S):
    return exp_iv(iv_mul(alpha_iv, ln_rat_iv(num, den, S), S), S)


def pow_rat_complex_iv(num, den, z_civ, S):
    ln_x = ln_rat_iv(num, den, S)
    mag = exp_iv(iv_mul(z_civ[0], ln_x, S), S)
    ang_s = iv_div_int(iv_mul(z_civ[1], ln_x, S), 8)
    s_iv, c_iv = sin_cos_iv(ang_s, S)
    for _ in range(3):
        c2 = iv_sub(iv_mul(c_iv, c_iv, S), iv_mul(s_iv, s_iv, S))
        s2 = iv_mul_int(iv_mul(s_iv, c_iv, S), 2)
        c_iv = (max(-S, c2[0]), min(S, c2[1]))
        s_iv = (max(-S, s2[0]), min(S, s2[1]))
    return (iv_mul(mag, c_iv, S), iv_mul(mag, s_iv, S))


# ============================================================================
# Fast exact signed Kronecker integer convolution
# ============================================================================

def pack_signed(arr, bits):
    n = len(arr)
    if n == 0:
        return 0
    nbytes = (bits + 7) // 8
    sh = 8 * nbytes
    mask = (1 << sh) - 1
    out = bytearray(n * nbytes)
    carry = 0
    pos = 0
    for x in arr:
        v = x + carry
        lo = v & mask
        carry = (v - lo) >> sh
        out[pos:pos + nbytes] = lo.to_bytes(nbytes, "little")
        pos += nbytes
    if carry != 0:
        out.extend(carry.to_bytes(4, "little", signed=True))
        return int.from_bytes(out, "little", signed=True)
    return int.from_bytes(out, "little", signed=False)


def unpack_signed(val, count, bits):
    if count == 0:
        return []
    nbytes = (bits + 7) // 8
    sh = 8 * nbytes
    need = count * nbytes + 8
    buf = val.to_bytes(need, "little", signed=True)
    half = 1 << (sh - 1)
    base = 1 << sh
    out = [0] * count
    carry = 0
    pos = 0
    for i in range(count):
        v = int.from_bytes(buf[pos:pos + nbytes], "little") + carry
        if v >= half:
            v -= base
            carry = 1
        elif v < -half:
            v += base
            carry = -1
        else:
            carry = 0
        out[i] = v
        pos += nbytes
    return out


def kronecker_poly_conv_real(A_cells, B_cells, P_a, P_b, bits):
    na = len(A_cells); nb = len(B_cells)
    S = P_a + P_b + 2
    arrA = [0] * (na * S)
    for j in range(na):
        row = A_cells[j]; base = j * S
        for a in range(len(row)):
            arrA[base + a] = row[a]
    arrB = [0] * (nb * S)
    for m in range(nb):
        row = B_cells[m]; base = m * S
        for b in range(len(row)):
            arrB[base + b] = row[b]
    pC = pack_signed(arrA, bits) * pack_signed(arrB, bits)
    n_out = na + nb - 1
    flat = unpack_signed(pC, n_out * S, bits)
    deg_out = P_a + P_b + 1
    return [flat[k * S:k * S + deg_out] for k in range(n_out)]


def kronecker_poly_conv_complex(Ar, Ai, Br, Bi, P_a, P_b, bits):
    na = len(Ar); nb = len(Br)
    As = [[Ar[j][a] + Ai[j][a] for a in range(len(Ar[j]))] for j in range(na)]
    Bs = [[Br[m][b] + Bi[m][b] for b in range(len(Br[m]))] for m in range(nb)]
    rr = kronecker_poly_conv_real(Ar, Br, P_a, P_b, bits)
    ii = kronecker_poly_conv_real(Ai, Bi, P_a, P_b, bits)
    ss = kronecker_poly_conv_real(As, Bs, P_a, P_b, bits)
    n_out = len(rr); deg = len(rr[0])
    return ([[rr[k][r] - ii[k][r] for r in range(deg)] for k in range(n_out)],
            [[ss[k][r] - rr[k][r] - ii[k][r] for r in range(deg)] for k in range(n_out)])


def _conv_task(args):
    Ar, Ai, Br, Bi, P_a, P_b, bits = args
    return kronecker_poly_conv_complex(Ar, Ai, Br, Bi, P_a, P_b, bits)


def _mul_unpack_slice(args):
    a, b, n_tot, bits, i0, i1 = args
    u = unpack_signed(a * b, n_tot, bits)
    return u[i0:i1]


# ============================================================================
# Exact polynomial algebra & Bernstein bounds
# ============================================================================

def build_fact(n):
    f = [1] * (n + 1)
    for i in range(1, n + 1):
        f[i] = f[i - 1] * i
    return f


FACT = build_fact(60)


def build_binom(n):
    C = [[0] * (n + 1) for _ in range(n + 1)]
    for i in range(n + 1):
        C[i][0] = 1
        for j in range(1, i + 1):
            C[i][j] = C[i - 1][j - 1] + C[i - 1][j]
    return C


BINOM = build_binom(60)


def poly_shift_1_minus_x(c):
    d = len(c) - 1
    out = [0] * (d + 1)
    for k in range(d + 1):
        ck = c[k]
        if ck == 0:
            continue
        for j in range(k + 1):
            term = ck * BINOM[k][j]
            if j & 1:
                out[j] -= term
            else:
                out[j] += term
    return out


def poly_sup_bound_bernstein(c, denom):
    """Exact Bernstein upper bound on sup_{xi in [0, 1]} |sum c[j] xi^j| / denom."""
    d = len(c) - 1
    while d > 0 and c[d] == 0:
        d -= 1
    if d == 0:
        return ceildiv(abs(c[0]), denom)
    max_b = 0
    for k in range(d + 1):
        lo = 0; hi = 0
        for j in range(k + 1):
            cj = c[j]
            if cj == 0:
                continue
            num = cj * BINOM[k][j]; cdj = BINOM[d][j]
            lo += num // cdj; hi += ceildiv(num, cdj)
        bk = max(abs(lo), abs(hi))
        if bk > max_b:
            max_b = bk
    return ceildiv(max_b, denom)


def poly_sup_bound_complex_bernstein(cr, ci, denom):
    br = poly_sup_bound_bernstein(cr, denom)
    bi = poly_sup_bound_bernstein(ci, denom)
    return isqrt_ceil(br * br + bi * bi)


def poly_sup_bound_complex_bernstein_subdiv(cr, ci, denom, depth=3):
    """Subdivide [0, 1] 2^depth times for tight exact Bernstein sup bound."""
    if depth <= 0:
        return poly_sup_bound_complex_bernstein(cr, ci, denom)
    dr = len(cr) - 1
    while dr > 0 and cr[dr] == 0: dr -= 1
    di = len(ci) - 1
    while di > 0 and ci[di] == 0: di -= 1
    d = max(dr, di)
    if d == 0:
        return ceildiv(isqrt_ceil(cr[0] * cr[0] + ci[0] * ci[0]), denom)
    cr_p = cr[:d + 1] + [0] * (d + 1 - min(len(cr), d + 1))
    ci_p = ci[:d + 1] + [0] * (d + 1 - min(len(ci), d + 1))
    cLr = [cr_p[j] << (d - j) for j in range(d + 1)]
    cLi = [ci_p[j] << (d - j) for j in range(d + 1)]
    cRr = [0] * (d + 1); cRi = [0] * (d + 1)
    for m in range(d + 1):
        rm = cr_p[m] << (d - m); im = ci_p[m] << (d - m)
        for j in range(m + 1):
            bmj = BINOM[m][j]
            cRr[j] += rm * bmj; cRi[j] += im * bmj
    den2 = denom << d
    return max(
        poly_sup_bound_complex_bernstein_subdiv(cLr, cLi, den2, depth - 1),
        poly_sup_bound_complex_bernstein_subdiv(cRr, cRi, den2, depth - 1),
    )


def poly_is_nonneg_bernstein(c, depth=0):
    """
    Certify sum_{j=0}^d c[j] xi^j >= 0 for ALL xi in [0, 1] via exact Bernstein basis.
    If any Bernstein coeff is slightly negative due to degree curvature, subdivide [0, 1]
    into [0, 1/2] and [1/2, 1] recursively up to depth 5!
    """
    d = len(c) - 1
    while d > 0 and c[d] == 0:
        d -= 1
    if d == 0:
        return c[0] >= 0
    # Compute exact Bernstein lower bounds: b_k >= 0 iff sum_{j=0}^k c[j] * C(k, j) / C(d, j) >= 0
    # Multiply by common denominator? Just check floor sum >= 0 (sufficient condition!).
    all_nonneg = True
    for k in range(d + 1):
        # Exact rational sum using common denom or integer floor? For degree <= 26,
        # use exact sum_j c[j] * (C(k, j) * FACT[d] // C(d, j))? FACT[26] is tiny (~4e26)!
        # Wait: C(d, j) divides FACT[d] ALWAYS! So (FACT[d] // C(d, j)) is an EXACT INTEGER!
        # Even smaller: C(k, j) / C(d, j) = (k! * (d - j)!) / (d! * (k - j)!), so multiply by C(d, d//2)?
        # Simplest exact integer: multiply by FACT[d] (exact, zero rounding!).
        s = 0
        fd = FACT[d]
        for j in range(k + 1):
            cj = c[j]
            if cj != 0:
                s += cj * BINOM[k][j] * (fd // BINOM[d][j])
        if s < 0:
            all_nonneg = False
            break
    if all_nonneg:
        return True
    if depth >= 5:
        return False
    # Subdivide: P_L(x) = 2^d * P(x / 2), P_R(x) = 2^d * P((1 + x) / 2)
    cL = [c[j] << (d - j) for j in range(d + 1)]
    cR = [0] * (d + 1)
    for m in range(d + 1):
        cm_sh = c[m] << (d - m)
        for j in range(m + 1):
            cR[j] += cm_sh * BINOM[m][j]
    return poly_is_nonneg_bernstein(cL, depth + 1) and poly_is_nonneg_bernstein(cR, depth + 1)


def poly_mul_exact(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i in range(len(a)):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(len(b)):
            bj = b[j]
            if bj != 0:
                out[i + j] += ai * bj
    return out


# ============================================================================
# Core Verifier
# ============================================================================

def verify_certificate(cert, verbose=True):
    t0 = time.monotonic()
    T_num = cert["T_num"]
    T_den = cert["T_den"]
    N = cert["N"]
    N2 = N // 2
    N_hi_d = cert["N_hi_d"]
    S_c = cert["S_conv"]
    B0 = cert["B0"]
    B1 = cert["B1"]
    gamma_int = cert["gamma"]
    d_poly_raw = cert["d_poly"]
    rho_raw = cert["rho"]
    u_weights = cert["u_weights"]

    if N != 8192 or N2 != 4096 or S_c != S_CONV:
        return (False, "Unexpected N or S_conv")
    if T_num <= 0 or T_den <= 0 or T_num >= T_den:
        return (False, "Invalid T")
    if len(d_poly_raw) != N2 or len(rho_raw) != N:
        return (False, "Array length mismatch")

    gr_conv, gi_conv = gamma_int[0], gamma_int[1]
    if gr_conv <= 0:
        return (False, f"Hypothesis a = Re(gamma) > 0 failed: gr={gr_conv}")
    # Check |gamma|^2 <= T^2 exactly: (gr^2 + gi^2) * T_den^2 <= T_num^2 * S_CONV^2
    if (gr_conv * gr_conv + gi_conv * gi_conv) * (T_den * T_den) > (T_num * T_num) * (S_CONV * S_CONV):
        return (False, "Hypothesis |gamma| <= T failed")

    # 1. Certify continuity of d(t), |s(t)| = |gamma - d(t)| <= T, and |d(t)| <= D_bound[k] < 1 on ALL 4096 cells!
    # Also partition d_poly into d_hi (0..15, deg 13) and d_bulk (16..4095, deg 3)!
    P_HI_D = 20
    d_bulk_r = [[0, 0, 0, 0] for _ in range(N2)]
    d_bulk_i = [[0, 0, 0, 0] for _ in range(N2)]
    d_hi_r = [[0] * (P_HI_D + 1) for _ in range(N_hi_d)]
    d_hi_i = [[0] * (P_HI_D + 1) for _ in range(N_hi_d)]
    D_bound = [0] * N
    T_res_hi = ceildiv(T_num * S_RES, T_den)
    T2_num = T_num * T_num * S_CONV * S_CONV
    T2_den = T_den * T_den

    for k in range(N2):
        row = d_poly_raw[k]
        L = len(row)
        dr = [row[j][0] for j in range(L)]
        di = [row[j][1] for j in range(L)]
        if k == 0:
            if dr[0] != 0 or di[0] != 0:
                return (False, "d(0) != 0")
        else:
            prev = d_poly_raw[k - 1]
            if dr[0] != sum(x[0] for x in prev) or di[0] != sum(x[1] for x in prev):
                return (False, f"Continuity of d(t) failed at cell boundary {k}")
        if k < N_hi_d:
            if L != P_HI_D + 1:
                return (False, f"d_poly[{k}] degree mismatch")
            d_hi_r[k] = dr; d_hi_i[k] = di
        else:
            if L != 4:
                return (False, f"d_poly[{k}] degree mismatch")
            d_bulk_r[k] = dr; d_bulk_i[k] = di

        # Certify |s_k(xi)|^2 <= T^2 everywhere on [0, 1]!
        # s_k(xi) = gamma - d_k(xi)
        sr = [gr_conv - dr[0]] + [-dr[j] for j in range(1, L)]
        si = [gi_conv - di[0]] + [-di[j] for j in range(1, L)]
        s2_r = poly_mul_exact(sr, sr)
        s2_i = poly_mul_exact(si, si)
        # Q(xi) = T^2 * T_den^2 * S_CONV^2 - T_den^2 * (sr^2 + si^2) >= 0!
        Q = [-T2_den * (s2_r[j] + s2_i[j]) for j in range(len(s2_r))]
        Q[0] += T2_num
        if not poly_is_nonneg_bernstein(Q):
            return (False, f"Hypothesis |s(t)| <= T failed on cell {k}")

        # Rigorous upper bound D_bound[k] >= sup_{I_k} |d_k(xi)| at scale S_RES
        dk_conv = poly_sup_bound_complex_bernstein(dr, di, 1)  # at scale S_CONV
        dk_res = dk_conv * (S_RES // S_CONV)
        if dk_res >= S_RES:
            return (False, f"Contraction |d(t)| < 1 failed on cell {k}: {dk_res}")
        D_bound[k] = dk_res

    for k in range(N2, N):
        D_bound[k] = T_res_hi

    # Exact gamma intervals at scale S_EF (point intervals — ZERO error!!)
    EF_PER_CONV = S_EF // S_CONV
    EF_PER_RES = S_EF // S_RES
    gamma_r = (gr_conv * EF_PER_CONV, gr_conv * EF_PER_CONV)
    gamma_i = (gi_conv * EF_PER_CONV, gi_conv * EF_PER_CONV)

    # Validate u_weights unit-modulus & phase bounds early (Stage 1b)
    S_U = 10**12
    cell_w = [[] for _ in range(N2)]
    for entry in u_weights:
        k, sub, nsub, ur, ui, ai, bi = entry
        if k < 0 or k >= N2 or sub < 0 or sub >= nsub:
            return (False, "Invalid u_weight index")
        if ur * ur + ui * ui > S_U * S_U:
            return (False, f"Unit-modulus check |u|^2 <= 1 failed at k={k}, sub={sub}")
        if 2 * abs(ai) + abs(bi) > 8 * S_U:
            return (False, f"Phase bound |theta| <= 2 < 2*sqrt(2) failed at k={k}, sub={sub}")
        cell_w[k].append((sub, nsub, ur, ui, ai, bi))
    for k in range(N2):
        ws = cell_w[k]
        if len(ws) == 0 or len(ws) != ws[0][1] or sorted(w[0] for w in ws) != list(range(ws[0][1])):
            return (False, f"Non-partitioning sub-cells for cell {k}")

    # Fast exact cell-0 residual check (self-contained on cell 0, catches corrupted rho[0] immediately)
    row0_chk = rho_raw[0]
    L0_chk = len(row0_chk)
    if L0_chk != 32:
        return (False, f"Unexpected rho[0] length: {L0_chk}")
    c0_r = [0] * (P_HI_D + L0_chk + 2); c0_i = [0] * (P_HI_D + L0_chk + 2)
    for a in range(P_HI_D + 1):
        da_r = d_hi_r[0][a]; da_i = d_hi_i[0][a]
        if da_r == 0 and da_i == 0: continue
        for b in range(L0_chk):
            rb_r = row0_chk[b][0]; rb_i = row0_chk[b][1]
            fac = FACT[a] * FACT[b]
            c0_r[a + b + 1] += (da_r * rb_r - da_i * rb_i) * fac
            c0_i[a + b + 1] += (da_r * rb_i + da_i * rb_r) * fac
    p0_r = [0] * (P_HI_D + L0_chk + 2); p0_i = [0] * (P_HI_D + L0_chk + 2)
    cdiv0 = S_CONV * S_CONV // S_RES
    for r in range(1, P_HI_D + L0_chk + 1):
        den = cdiv0 * FACT[r]
        p0_r[r] -= c0_r[r] // den; p0_i[r] -= c0_i[r] // den
    fac0 = (S_RES // S_CONV) * N
    for b in range(L0_chk):
        p0_r[b + 1] += row0_chk[b][0] * (S_RES // S_CONV)
        p0_i[b + 1] += row0_chk[b][1] * (S_RES // S_CONV)
    for a in range(P_HI_D + 1):
        p0_r[a] -= d_hi_r[0][a] * fac0; p0_i[a] -= d_hi_i[0][a] * fac0
    if p0_r[0] != 0 or p0_i[0] != 0:
        return (False, f"Cell 0 residual constant term nonzero: {p0_r[0]}, {p0_i[0]}")
    R0_fast = poly_sup_bound_complex_bernstein_subdiv(p0_r[1:], p0_i[1:], 1, 3) + 200
    if R0_fast >= S_RES:
        return (False, f"Cell 0 residual too large: R0_div={R0_fast}/10^18 >= 1")

    if verbose:
        print(f"[Stage 1] Exact poly d(t) certified: continuity OK, |s(t)|<=T OK on all 4096 cells, max|d|={max(D_bound)}/10^18 < 1 ({time.monotonic()-t0:.2f}s)")

    # 2. Exact Kronecker convolution (d_poly * rho) on all N = 8192 cells (ZERO d-approximation error!)
    t2 = time.monotonic()
    N_hi_r0 = 24
    rho_bulk_r = [[0, 0, 0, 0] for _ in range(N)]
    rho_bulk_i = [[0, 0, 0, 0] for _ in range(N)]
    rho_hi00_r = [[0] * 32]
    rho_hi00_i = [[0] * 32]
    rho_hi0a_r = [[0] * 24 for _ in range(N_hi_r0 - 1)]
    rho_hi0a_i = [[0] * 24 for _ in range(N_hi_r0 - 1)]
    rho_hi0b_r = [[0] * 24 for _ in range(N_hi_r0)]
    rho_hi0b_i = [[0] * 24 for _ in range(N_hi_r0)]
    B1_0 = B0 - N_hi_r0
    rho_hi1_r = [[0] * 9 for _ in range(B1_0)]
    rho_hi1_i = [[0] * 9 for _ in range(B1_0)]
    B2_0 = B1 - N_hi_r0
    rho_hi2_r = [[0] * 9 for _ in range(B2_0)]
    rho_hi2_i = [[0] * 9 for _ in range(B2_0)]
    M_rho = [0] * N

    for k in range(N):
        row = rho_raw[k]
        L = len(row)
        cr = [row[b][0] for b in range(L)]
        ci = [row[b][1] for b in range(L)]
        M_rho[k] = poly_sup_bound_complex_bernstein(cr, ci, 1)
        if k == 0:
            for b in range(L):
                rho_hi00_r[0][b] = cr[b]; rho_hi00_i[0][b] = ci[b]
        elif k < N_hi_r0:
            for b in range(L):
                rho_hi0a_r[k - 1][b] = cr[b]; rho_hi0a_i[k - 1][b] = ci[b]
        elif N2 <= k < N2 + N_hi_r0:
            for b in range(L):
                rho_hi0b_r[k - N2][b] = cr[b]; rho_hi0b_i[k - N2][b] = ci[b]
        else:
            for b in range(min(4, L)):
                rho_bulk_r[k][b] = cr[b]; rho_bulk_i[k][b] = ci[b]
            if k < B0:
                for b in range(4, L):
                    rho_hi1_r[k - N_hi_r0][b] = cr[b]; rho_hi1_i[k - N_hi_r0][b] = ci[b]
            elif N2 + N_hi_r0 <= k < N2 + B1:
                for b in range(4, L):
                    rho_hi2_r[k - N2 - N_hi_r0][b] = cr[b]; rho_hi2_i[k - N2 - N_hi_r0][b] = ci[b]

    def scale_fact(cells):
        return [[row[a] * FACT[a] for a in range(len(row))] for row in cells]

    def hat_and_scale(cells):
        out = []
        for row in cells:
            hrow = poly_shift_1_minus_x(row)
            out.append([hrow[a] * FACT[a] for a in range(len(hrow))])
        return out

    BITS_BULK = 122
    BITS_16 = 256
    BITS_HI = 308
    BITS_MID = 160
    BITS_HH = 400

    dB_r_L = scale_fact(d_bulk_r); dB_i_L = scale_fact(d_bulk_i)
    rB0_r_L = scale_fact(rho_bulk_r[:N2]); rB0_i_L = scale_fact(rho_bulk_i[:N2])
    rB1_r_L = scale_fact(rho_bulk_r[N2:]); rB1_i_L = scale_fact(rho_bulk_i[N2:])
    dB_r_U = hat_and_scale(d_bulk_r); dB_i_U = hat_and_scale(d_bulk_i)
    rB0_r_U = hat_and_scale(rho_bulk_r[:N2]); rB0_i_U = hat_and_scale(rho_bulk_i[:N2])
    rB1_r_U = hat_and_scale(rho_bulk_r[N2:]); rB1_i_U = hat_and_scale(rho_bulk_i[N2:])
    dH_r_L = scale_fact(d_hi_r); dH_i_L = scale_fact(d_hi_i)
    dH_r_U = hat_and_scale(d_hi_r); dH_i_U = hat_and_scale(d_hi_i)
    rH00_r_L = scale_fact(rho_hi00_r); rH00_i_L = scale_fact(rho_hi00_i)
    rH00_r_U = hat_and_scale(rho_hi00_r); rH00_i_U = hat_and_scale(rho_hi00_i)
    rH0a_r_L = scale_fact(rho_hi0a_r); rH0a_i_L = scale_fact(rho_hi0a_i)
    rH0a_r_U = hat_and_scale(rho_hi0a_r); rH0a_i_U = hat_and_scale(rho_hi0a_i)
    rH0b_r_L = scale_fact(rho_hi0b_r); rH0b_i_L = scale_fact(rho_hi0b_i)
    rH0b_r_U = hat_and_scale(rho_hi0b_r); rH0b_i_U = hat_and_scale(rho_hi0b_i)
    rH1_r_L = scale_fact(rho_hi1_r); rH1_i_L = scale_fact(rho_hi1_i)
    rH1_r_U = hat_and_scale(rho_hi1_r); rH1_i_U = hat_and_scale(rho_hi1_i)
    rH2_r_L = scale_fact(rho_hi2_r); rH2_i_L = scale_fact(rho_hi2_i)
    rH2_r_U = hat_and_scale(rho_hi2_r); rH2_i_U = hat_and_scale(rho_hi2_i)

    def conv_cells_by_one(Ar, Ai, br, bi, P_a, P_b):
        deg = P_a + P_b + 1
        na = len(Ar)
        or_ = [[0] * deg for _ in range(na)]
        oi_ = [[0] * deg for _ in range(na)]
        for k in range(na):
            ark = Ar[k]; aik = Ai[k]
            rk = or_[k]; ik = oi_[k]
            for a in range(len(ark)):
                ar = ark[a]; ai = aik[a]
                if ar == 0 and ai == 0: continue
                for b in range(len(br)):
                    rb = br[b]; ib = bi[b]
                    rk[a + b] += ar * rb - ai * ib
                    ik[a + b] += ar * ib + ai * rb
        return (or_, oi_)

    conv_jobs = [
        (dB_r_L, dB_i_L, rB0_r_L, rB0_i_L, 3, 3, BITS_BULK),
        (dB_r_L, dB_i_L, rB1_r_L, rB1_i_L, 3, 3, BITS_BULK),
        (dB_r_U, dB_i_U, rB0_r_U, rB0_i_U, 3, 3, BITS_BULK),
        (dB_r_U, dB_i_U, rB1_r_U, rB1_i_U, 3, 3, BITS_BULK),
        (dH_r_L, dH_i_L, rB0_r_L, rB0_i_L, 20, 3, BITS_16),
        (dH_r_L, dH_i_L, rB1_r_L, rB1_i_L, 20, 3, BITS_16),
        (dH_r_U, dH_i_U, rB0_r_U, rB0_i_U, 20, 3, BITS_16),
        (dH_r_U, dH_i_U, rB1_r_U, rB1_i_U, 20, 3, BITS_16),
        (dB_r_L, dB_i_L, rH0a_r_L, rH0a_i_L, 3, 23, BITS_HI),
        (dB_r_U, dB_i_U, rH0a_r_U, rH0a_i_U, 3, 23, BITS_HI),
        (dB_r_L, dB_i_L, rH0b_r_L, rH0b_i_L, 3, 23, BITS_HI),
        (dB_r_U, dB_i_U, rH0b_r_U, rH0b_i_U, 3, 23, BITS_HI),
        (dB_r_L, dB_i_L, rH1_r_L, rH1_i_L, 3, 8, BITS_MID),
        (dB_r_U, dB_i_U, rH1_r_U, rH1_i_U, 3, 8, BITS_MID),
        (dB_r_L, dB_i_L, rH2_r_L, rH2_i_L, 3, 8, BITS_MID),
        (dB_r_U, dB_i_U, rH2_r_U, rH2_i_U, 3, 8, BITS_MID),
    ]
    n_workers = min(8, os.cpu_count() or 4)
    pool = concurrent.futures.ProcessPoolExecutor(max_workers=n_workers)
    try:
        res_conv = list(pool.map(_conv_task, conv_jobs))
    except Exception:
        pool.shutdown(wait=False)
        raise
    (
        (cL0_r, cL0_i), (cL1_r, cL1_i), (cU0_r, cU0_i), (cU1_r, cU1_i),
        (spA0_Lr, spA0_Li), (spA1_Lr, spA1_Li), (spA0_Ur, spA0_Ui), (spA1_Ur, spA1_Ui),
        (spB0a_Lr, spB0a_Li), (spB0a_Ur, spB0a_Ui), (spB0b_Lr, spB0b_Li), (spB0b_Ur, spB0b_Ui),
        (spB1_Lr, spB1_Li), (spB1_Ur, spB1_Ui), (spB2_Lr, spB2_Li), (spB2_Ur, spB2_Ui),
    ) = res_conv

    spB00_Lr, spB00_Li = conv_cells_by_one(dB_r_L, dB_i_L, rH00_r_L[0], rH00_i_L[0], 3, 31)
    spB00_Ur, spB00_Ui = conv_cells_by_one(dB_r_U, dB_i_U, rH00_r_U[0], rH00_i_U[0], 3, 31)
    spD00_Lr, spD00_Li = conv_cells_by_one(dH_r_L, dH_i_L, rH00_r_L[0], rH00_i_L[0], 20, 31)
    spD00_Ur, spD00_Ui = conv_cells_by_one(dH_r_U, dH_i_U, rH00_r_U[0], rH00_i_U[0], 20, 31)
    spD0a_Lr, spD0a_Li = kronecker_poly_conv_complex(dH_r_L, dH_i_L, rH0a_r_L, rH0a_i_L, 20, 23, BITS_HH)
    spD0a_Ur, spD0a_Ui = kronecker_poly_conv_complex(dH_r_U, dH_i_U, rH0a_r_U, rH0a_i_U, 20, 23, BITS_HH)
    spD0b_Lr, spD0b_Li = kronecker_poly_conv_complex(dH_r_L, dH_i_L, rH0b_r_L, rH0b_i_L, 20, 23, BITS_HH)
    spD0b_Ur, spD0b_Ui = kronecker_poly_conv_complex(dH_r_U, dH_i_U, rH0b_r_U, rH0b_i_U, 20, 23, BITS_HH)
    spD1_Lr, spD1_Li = kronecker_poly_conv_complex(dH_r_L, dH_i_L, rH1_r_L, rH1_i_L, 20, 8, BITS_16)
    spD1_Ur, spD1_Ui = kronecker_poly_conv_complex(dH_r_U, dH_i_U, rH1_r_U, rH1_i_U, 20, 8, BITS_16)
    spD2_Lr, spD2_Li = kronecker_poly_conv_complex(dH_r_L, dH_i_L, rH2_r_L, rH2_i_L, 20, 8, BITS_16)
    spD2_Ur, spD2_Ui = kronecker_poly_conv_complex(dH_r_U, dH_i_U, rH2_r_U, rH2_i_U, 20, 8, BITS_16)

    if verbose:
        print(f"[Stage 2] Exact Kronecker convolutions done ({time.monotonic()-t2:.2f}s)")

    # 3. Exact residuals R_k (ZERO eps_d!) and comparison majorant E_k!
    t3 = time.monotonic()
    # Exact LCM of 1..38 = 5342931457063200!
    LCM_INT = 5342931457063200
    pref_r = [0] * (N2 + 1)
    pref_i = [0] * (N2 + 1)
    for m in range(N2):
        row = rho_raw[m]
        sr = 0; si = 0
        for b in range(len(row)):
            w = LCM_INT // (b + 1)
            sr += row[b][0] * w; si += row[b][1] * w
        pref_r[m + 1] = pref_r[m] + sr
        pref_i[m + 1] = pref_i[m] + si

    CONV_DIV = N * (S_CONV * S_CONV // S_RES)
    R_bound = [0] * N
    R0_div = 0

    for k in range(N):
        max_r = 7
        if k < N_hi_d + 1:
            max_r = 52
        elif k < N_hi_d + N_hi_r0:
            max_r = 44
        elif k < N2:
            max_r = 35
        elif k < N2 + N_hi_d + N_hi_r0:
            max_r = 44
        elif k < N2 + N_hi_d + B1 + 1:
            max_r = 29
        else:
            max_r = 27
        mult_k = N if k == 0 else 1
        cdiv_k = CONV_DIV // mult_k

        Lr = [0] * max_r; Li = [0] * max_r
        Ur = [0] * max_r; Ui = [0] * max_r

        if k < len(cL0_r):
            r0 = cL0_r[k]; i0 = cL0_i[k]
            for r in range(7): Lr[r] += r0[r]; Li[r] += i0[r]
        if k >= N2 and (k - N2) < len(cL1_r):
            r1 = cL1_r[k - N2]; i1 = cL1_i[k - N2]
            for r in range(7): Lr[r] += r1[r]; Li[r] += i1[r]
        if k >= 1:
            km = k - 1
            if km < len(cU0_r):
                r0 = cU0_r[km]; i0 = cU0_i[km]
                for r in range(7): Ur[r] += r0[r]; Ui[r] += i0[r]
            if km >= N2 and (km - N2) < len(cU1_r):
                r1 = cU1_r[km - N2]; i1 = cU1_i[km - N2]
                for r in range(7): Ur[r] += r1[r]; Ui[r] += i1[r]

        if k < len(spA0_Lr):
            rr = spA0_Lr[k]; ii = spA0_Li[k]
            for r in range(24): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= N2 and (k - N2) < len(spA1_Lr):
            rr = spA1_Lr[k - N2]; ii = spA1_Li[k - N2]
            for r in range(24): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= 1:
            km = k - 1
            if km < len(spA0_Ur):
                rr = spA0_Ur[km]; ii = spA0_Ui[km]
                for r in range(24): Ur[r] += rr[r]; Ui[r] += ii[r]
            if km >= N2 and (km - N2) < len(spA1_Ur):
                rr = spA1_Ur[km - N2]; ii = spA1_Ui[km - N2]
                for r in range(24): Ur[r] += rr[r]; Ui[r] += ii[r]

        if k < len(spB00_Lr):
            rr = spB00_Lr[k]; ii = spB00_Li[k]
            for r in range(35): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= 1 and (k - 1) < len(spB00_Ur):
            rr = spB00_Ur[k - 1]; ii = spB00_Ui[k - 1]
            for r in range(35): Ur[r] += rr[r]; Ui[r] += ii[r]

        if k >= 1 and (k - 1) < len(spB0a_Lr):
            rr = spB0a_Lr[k - 1]; ii = spB0a_Li[k - 1]
            for r in range(27): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= 2 and (k - 2) < len(spB0a_Ur):
            rr = spB0a_Ur[k - 2]; ii = spB0a_Ui[k - 2]
            for r in range(27): Ur[r] += rr[r]; Ui[r] += ii[r]

        if k >= N2 and (k - N2) < len(spB0b_Lr):
            rr = spB0b_Lr[k - N2]; ii = spB0b_Li[k - N2]
            for r in range(27): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= N2 + 1 and (k - 1 - N2) < len(spB0b_Ur):
            rr = spB0b_Ur[k - 1 - N2]; ii = spB0b_Ui[k - 1 - N2]
            for r in range(27): Ur[r] += rr[r]; Ui[r] += ii[r]

        if k >= N_hi_r0 and (k - N_hi_r0) < len(spB1_Lr):
            rr = spB1_Lr[k - N_hi_r0]; ii = spB1_Li[k - N_hi_r0]
            for r in range(12): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= N_hi_r0 + 1 and (k - 1 - N_hi_r0) < len(spB1_Ur):
            rr = spB1_Ur[k - 1 - N_hi_r0]; ii = spB1_Ui[k - 1 - N_hi_r0]
            for r in range(12): Ur[r] += rr[r]; Ui[r] += ii[r]

        if k >= N2 + N_hi_r0 and (k - N2 - N_hi_r0) < len(spB2_Lr):
            rr = spB2_Lr[k - N2 - N_hi_r0]; ii = spB2_Li[k - N2 - N_hi_r0]
            for r in range(12): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= N2 + N_hi_r0 + 1 and (k - 1 - N2 - N_hi_r0) < len(spB2_Ur):
            rr = spB2_Ur[k - 1 - N2 - N_hi_r0]; ii = spB2_Ui[k - 1 - N2 - N_hi_r0]
            for r in range(12): Ur[r] += rr[r]; Ui[r] += ii[r]

        if k < len(spD00_Lr):
            rr = spD00_Lr[k]; ii = spD00_Li[k]
            for r in range(52): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= 1 and (k - 1) < len(spD00_Ur):
            rr = spD00_Ur[k - 1]; ii = spD00_Ui[k - 1]
            for r in range(52): Ur[r] += rr[r]; Ui[r] += ii[r]

        if k >= 1 and (k - 1) < len(spD0a_Lr):
            rr = spD0a_Lr[k - 1]; ii = spD0a_Li[k - 1]
            for r in range(44): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= 2 and (k - 2) < len(spD0a_Ur):
            rr = spD0a_Ur[k - 2]; ii = spD0a_Ui[k - 2]
            for r in range(44): Ur[r] += rr[r]; Ui[r] += ii[r]

        if k >= N2 and (k - N2) < len(spD0b_Lr):
            rr = spD0b_Lr[k - N2]; ii = spD0b_Li[k - N2]
            for r in range(44): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= N2 + 1 and (k - 1 - N2) < len(spD0b_Ur):
            rr = spD0b_Ur[k - 1 - N2]; ii = spD0b_Ui[k - 1 - N2]
            for r in range(44): Ur[r] += rr[r]; Ui[r] += ii[r]

        if k >= N_hi_r0 and (k - N_hi_r0) < len(spD1_Lr):
            rr = spD1_Lr[k - N_hi_r0]; ii = spD1_Li[k - N_hi_r0]
            for r in range(29): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= N_hi_r0 + 1 and (k - 1 - N_hi_r0) < len(spD1_Ur):
            rr = spD1_Ur[k - 1 - N_hi_r0]; ii = spD1_Ui[k - 1 - N_hi_r0]
            for r in range(29): Ur[r] += rr[r]; Ui[r] += ii[r]

        if k >= N2 + N_hi_r0 and (k - N2 - N_hi_r0) < len(spD2_Lr):
            rr = spD2_Lr[k - N2 - N_hi_r0]; ii = spD2_Li[k - N2 - N_hi_r0]
            for r in range(29): Lr[r] += rr[r]; Li[r] += ii[r]
        if k >= N2 + N_hi_r0 + 1 and (k - 1 - N2 - N_hi_r0) < len(spD2_Ur):
            rr = spD2_Ur[k - 1 - N2 - N_hi_r0]; ii = spD2_Ui[k - 1 - N2 - N_hi_r0]
            for r in range(29): Ur[r] += rr[r]; Ui[r] += ii[r]

        deg_p = max_r + 1
        pr = [0] * (deg_p + 1); pi = [0] * (deg_p + 1)
        rnd_slack = 0

        for r in range(max_r):
            den = cdiv_k * FACT[r + 1]
            pr[r + 1] -= Lr[r] // den; pi[r + 1] -= Li[r] // den
            if Lr[r] % den != 0: rnd_slack += 1
            if Li[r] % den != 0: rnd_slack += 1

        if k >= 1:
            S_SHIFT = S_CONV * S_CONV // S_RES  # 10^10 exact
            uw_r = [0] * (max_r + 1); uw_i = [0] * (max_r + 1)
            for r in range(max_r):
                den_hi = N * FACT[r + 1]
                uw_r[r + 1] = Ur[r] // den_hi; uw_i[r + 1] = Ui[r] // den_hi
            ux_r = poly_shift_1_minus_x(uw_r); ux_i = poly_shift_1_minus_x(uw_i)
            for j in range(len(ux_r)):
                pr[j] -= ux_r[j] // S_SHIFT; pi[j] -= ux_i[j] // S_SHIFT
                rnd_slack += 2
            rnd_slack += 2

        row_r = rho_raw[k]
        fac_rho = (S_RES // S_CONV) * mult_k
        for b in range(len(row_r)):
            rr = row_r[b][0] * fac_rho; ri = row_r[b][1] * fac_rho
            pr[b] += (k * rr) // N; pi[b] += (k * ri) // N
            pr[b + 1] += rr // N; pi[b + 1] += ri // N
            rnd_slack += 4

        fac_d = (S_RES // S_CONV) * mult_k
        if k < N_hi_d:
            for j in range(P_HI_D + 1):
                pr[j] -= d_hi_r[k][j] * fac_d; pi[j] -= d_hi_i[k][j] * fac_d
        elif k < N2:
            for j in range(4):
                pr[j] -= d_bulk_r[k][j] * fac_d; pi[j] -= d_bulk_i[k][j] * fac_d
        else:
            pr[0] -= gr_conv * fac_d; pi[0] -= gi_conv * fac_d
            km = k - N2
            den_p = CONV_DIV * LCM_INT
            gpr = gr_conv * pref_r[km] - gi_conv * pref_i[km]
            gpi = gr_conv * pref_i[km] + gi_conv * pref_r[km]
            pr[0] -= gpr // den_p; pi[0] -= gpi // den_p
            rnd_slack += 2
            row_km = rho_raw[km]
            for b in range(len(row_km)):
                den_b = CONV_DIV * (b + 1)
                br = gr_conv * row_km[b][0] - gi_conv * row_km[b][1]
                bi = gr_conv * row_km[b][1] + gi_conv * row_km[b][0]
                pr[b + 1] -= br // den_b; pi[b + 1] -= bi // den_b
                rnd_slack += 2

        if k == 0:
            if pr[0] != 0 or pi[0] != 0:
                return (False, f"Cell 0 residual constant term nonzero: {pr[0]}, {pi[0]}")
            R0_div = poly_sup_bound_complex_bernstein_subdiv(pr[1:], pi[1:], 1, 3) + 2 * rnd_slack
            R_bound[0] = ceildiv(R0_div, N)
        else:
            rb = poly_sup_bound_complex_bernstein(pr, pi, 1) + 2 * rnd_slack
            thr = 10**6 if (k < 128 or (N2 <= k < N2 + 128)) else 10**7
            if rb > thr:
                rb = poly_sup_bound_complex_bernstein_subdiv(pr, pi, 1, 2) + 2 * rnd_slack
                if rb > thr:
                    rb = poly_sup_bound_complex_bernstein_subdiv(pr, pi, 1, 3) + 2 * rnd_slack
            R_bound[k] = rb

    if verbose:
        regs = [("1..15", 1, 16), ("16..511", 16, B0), ("512..4095", B0, N2), ("4096..4111", N2, N2+16), ("4112..4351", N2+16, N2+B1), ("4352..8191", N2+B1, N)]
        rstr = ", ".join(f"{nm}={max(R_bound[a:b])}" for nm, a, b in regs)
        top5 = sorted([(R_bound[i], i) for i in range(16, N2)], reverse=True)[:5]
        print(f"[Stage 3a] R0_div={R0_div}/10^18 | {rstr} | top5={top5} ({time.monotonic()-t3:.2f}s)")

    # Forward induction for comparison majorant E_k >= sup_{I_k} |rho(t) - rho_tilde(t)|
    t4 = time.monotonic()
    E_bound = [0] * N
    if D_bound[0] >= S_RES:
        return (False, "D_bound[0] >= 1")
    E_bound[0] = ceildiv(R0_div * S_RES, S_RES - D_bound[0])

    for k in range(1, 64):
        s_acc = 0
        for m in range(k):
            dm = max(D_bound[k - m], D_bound[k - 1 - m])
            s_acc += ceildiv(dm * E_bound[m], S_RES)
        E_bound[k] = ceildiv((N * R_bound[k] + s_acc) * S_RES, k * S_RES - D_bound[0])

    BLK = 16
    n_blk = N // BLK
    E_blk = [0] * n_blk
    for b in range(4):
        E_blk[b] = max(E_bound[b * BLK:(b + 1) * BLK])
    D_blk = [max(D_bound[b * BLK:(b + 1) * BLK]) for b in range(n_blk)]
    R_blk = [max(R_bound[b * BLK:(b + 1) * BLK]) for b in range(n_blk)]
    E0_sum = sum(E_bound[:64])

    for b in range(4, n_blk):
        s_acc = ceildiv(max(D_blk[b], D_blk[b - 1], D_blk[b - 2], D_blk[b - 3], D_blk[b - 4]) * E0_sum, S_RES)
        for mb in range(4, b):
            dm = max(D_blk[b - mb], D_blk[b - 1 - mb])
            s_acc += BLK * ceildiv(dm * E_blk[mb], S_RES)
        den = b * BLK * S_RES - BLK * D_blk[0]
        if den <= 0:
            return (False, f"Block {b} contraction denominator <= 0")
        E_blk[b] = ceildiv((N * R_blk[b] + s_acc) * S_RES, den)
        for k in range(b * BLK, (b + 1) * BLK):
            E_bound[k] = E_blk[b]

    one_m_a = iv_sub((S_EF, S_EF), gamma_r)
    delta_p1 = 0
    prev_pw = (S_EF, S_EF)
    for k in range(64):
        cur_pw = pow_rat_real_iv(N - (k + 1), N, one_m_a, S_EF)
        wt_hi = ceildiv((prev_pw[1] - cur_pw[0]) * S_EF, one_m_a[0])
        delta_p1 += ceildiv(E_bound[k] * wt_hi, S_EF)
        prev_pw = cur_pw
    for b in range(1, n_blk):
        cur_pw = (0, 0) if b == n_blk - 1 else pow_rat_real_iv(N - (b + 1) * BLK, N, one_m_a, S_EF)
        wt_hi = ceildiv((prev_pw[1] - cur_pw[0]) * S_EF, one_m_a[0])
        delta_p1 += ceildiv(E_blk[b] * wt_hi, S_EF)
        prev_pw = cur_pw

    half_pw = pow_rat_real_iv(1, 2, one_m_a, S_EF)
    fac_D_hi = ceildiv(2 * half_pw[1] * S_EF, one_m_a[0])
    delta_D = ceildiv(sum(E_bound[:N2]) * fac_D_hi, N * S_EF)

    if verbose:
        print(f"[Stage 3b] Majorant OK: E_0={E_bound[0]}/10^18, E_end={E_bound[-1]}/10^18, d|p1|={delta_p1}/10^18, dD={delta_D}/10^18 ({time.monotonic()-t4:.2f}s)")

    # 4. Rigorous upper bound on |p(1)|
    t5 = time.monotonic()
    one_m_g = (iv_sub((S_EF, S_EF), gamma_r), iv_neg(gamma_i))
    neg_g = (iv_neg(gamma_r), iv_neg(gamma_i))
    h1mg = pow_rat_complex_iv(1, N, one_m_g, S_EF)

    def eval_W_vec(m, max_b):
        if m <= 16:
            I_r = []
            for r in range(max_b + 1):
                exp_r = (iv_add(((r + 1) * S_EF, (r + 1) * S_EF), neg_g[0]), neg_g[1])
                p_hi = pow_rat_complex_iv(m, 1, exp_r, S_EF)
                p_lo = ((0, 0), (0, 0)) if m == 1 else pow_rat_complex_iv(m - 1, 1, exp_r, S_EF)
                I_r.append(civ_div(civ_sub(p_hi, p_lo), exp_r, S_EF))
            out = []
            for b in range(max_b + 1):
                ar = (0, 0); ai = (0, 0); mpow = 1
                for r in range(b, -1, -1):
                    c = BINOM[b][r] * mpow
                    if r & 1: c = -c
                    ar = iv_add(ar, iv_mul_int(I_r[r][0], c))
                    ai = iv_add(ai, iv_mul_int(I_r[r][1], c))
                    mpow *= m
                out.append((ar, ai))
            return out
        mg = pow_rat_complex_iv(m, 1, neg_g, S_EF)
        poch = [((S_EF, S_EF), (0, 0))]
        for r in range(1, 11):
            fac = (iv_add(gamma_r, ((r - 1) * S_EF, (r - 1) * S_EF)), gamma_i)
            nxt = civ_mul(poch[-1], fac, S_EF)
            poch.append((iv_div_int(nxt[0], r * m), iv_div_int(nxt[1], r * m)))
        t_mag = iv_abs_max(poch[10][0]) + iv_abs_max(poch[10][1])
        tail = ceildiv(2 * t_mag, m) + 10
        out = []
        for b in range(max_b + 1):
            sr = (0, 0); si = (0, 0)
            for r in range(11):
                d_br = b + r + 1
                sr = iv_add(sr, iv_div_int(poch[r][0], d_br))
                si = iv_add(si, iv_div_int(poch[r][1], d_br))
            out.append(civ_mul(mg, ((sr[0] - tail, sr[1] + tail), (si[0] - tail, si[1] + tail)), S_EF))
        return out

    p1_acc_r = (0, 0); p1_acc_i = (0, 0)
    for j in range(N):
        row = rho_raw[j]
        W_v = eval_W_vec(N - j, len(row) - 1)
        for b in range(len(row)):
            rr = row[b][0]; ri = row[b][1]; wr, wi = W_v[b]
            p1_acc_r = iv_add(p1_acc_r, iv_div_int(iv_sub(iv_mul_int(wr, rr), iv_mul_int(wi, ri)), S_CONV))
            p1_acc_i = iv_add(p1_acc_i, iv_div_int(iv_add(iv_mul_int(wr, ri), iv_mul_int(wi, rr)), S_CONV))
    p1_civ = civ_add(((S_EF, S_EF), (0, 0)), civ_mul(h1mg, (p1_acc_r, p1_acc_i), S_EF))
    p1_tilde_hi_ef = isqrt_ceil(iv_abs_max(p1_civ[0]) ** 2 + iv_abs_max(p1_civ[1]) ** 2)
    p1_upper_res = ceildiv(p1_tilde_hi_ef, EF_PER_RES) + delta_p1

    if verbose:
        print(f"[Stage 4] |p(1)|_upper = {p1_upper_res} / 10^18 ({time.monotonic()-t5:.2f}s)")

    # 5. Rigorous lower bound on D = int_0^{1/2} |p(t)| / (1 - t) dt (u_weights validated in Stage 1b)
    t6 = time.monotonic()

    def expand_U_in_d(ur, ui, ai, bi):
        al = ai * (S_EF // S_U); be = bi * (S_EF // S_U)
        def mul_poly_ef(p, q):
            out = [0] * (len(p) + len(q) - 1)
            for i in range(len(p)):
                if p[i] == 0: continue
                for j in range(len(q)):
                    if q[j] != 0: out[i + j] += (p[i] * q[j]) // S_EF
            return out
        th1 = [0, al, be]
        th2 = mul_poly_ef(th1, th1)
        th3 = mul_poly_ef(th2, th1)
        th4 = mul_poly_ef(th2, th2)
        vr = [0] * 9; vi = [0] * 9; vr[0] = S_EF
        for j in range(len(th1)): vi[j] += th1[j]
        for j in range(len(th2)): vr[j] -= th2[j] // 2
        for j in range(len(th3)): vi[j] -= th3[j] // 6
        for j in range(len(th4)): vr[j] += th4[j] // 24
        return ([(ur * vr[j] - ui * vi[j]) // S_U for j in range(9)],
                [(ur * vi[j] + ui * vr[j]) // S_U for j in range(9)])

    def shift_d_to_s(dr, di):
        sr = [0] * len(dr); si = [0] * len(di)
        for j in range(len(dr)):
            for r in range(j + 1):
                sh = j - r
                tr = (dr[j] * BINOM[j][r]) >> sh; ti = (di[j] * BINOM[j][r]) >> sh
                if sh & 1: sr[r] -= tr; si[r] -= ti
                else: sr[r] += tr; si[r] += ti
        return (sr, si)

    # 5a: Cell 0 (16 sub-cells)
    q0_r = [(S_EF, S_EF)]; q0_i = [(0, 0)]
    pden = ((S_EF, S_EF), (0, 0))
    row0 = rho_raw[0]
    for b in range(len(row0)):
        pden = civ_mul(pden, (iv_sub(((b + 1) * S_EF, (b + 1) * S_EF), gamma_r), iv_neg(gamma_i)), S_EF)
        num_r = (row0[b][0] * FACT[b] * (S_EF // S_CONV)) // N
        num_i = (row0[b][1] * FACT[b] * (S_EF // S_CONV)) // N
        c_civ = civ_div(((num_r - 1, num_r + 1), (num_i - 1, num_i + 1)), pden, S_EF)
        q0_r.append(c_civ[0]); q0_i.append(c_civ[1])

    h1ma = pow_rat_real_iv(1, N, one_m_a, S_EF)
    D_cell0_lo = 0
    for sub, nsub, ur, ui, ai, bi in cell_w[0]:
        dr, di = expand_U_in_d(ur, ui, ai, bi)
        sr, si = shift_d_to_s(dr, di)
        ux_r = [0] * 9; ux_i = [0] * 9
        for j in range(9):
            p_sub = 1
            for r in range(j, -1, -1):
                fac = BINOM[j][r] * (nsub ** r) * p_sub
                if (j - r) & 1: ux_r[r] -= sr[j] * fac; ux_i[r] -= si[j] * fac
                else: ux_r[r] += sr[j] * fac; ux_i[r] += si[j] * fac
                p_sub *= sub
        P_lo = [0] * (len(q0_r) + 8); P_hi = [0] * (len(q0_r) + 8)
        for j in range(9):
            ur_j = ux_r[j]; ui_j = ux_i[j]
            for m in range(len(q0_r)):
                d_iv = iv_sub(iv_div_int(iv_mul_int(q0_r[m], ur_j), S_EF),
                              iv_div_int(iv_mul_int(q0_i[m], ui_j), S_EF))
                P_lo[j + m] += d_iv[0]; P_hi[j + m] += d_iv[1]
        a0_pw = (0, 0) if sub == 0 else pow_rat_real_iv(sub, nsub, one_m_a, S_EF)
        b0_pw = pow_rat_real_iv(sub + 1, nsub, one_m_a, S_EF)
        Q_lo = [0] * (len(P_lo) + 2); Q_hi = [0] * (len(P_lo) + 2)
        for m in range(len(P_lo)):
            Q_lo[m] += P_lo[m]; Q_hi[m] += P_hi[m]
            Q_lo[m + 1] += P_lo[m] // N; Q_hi[m + 1] += ceildiv(P_hi[m], N)
            Q_lo[m + 2] += P_lo[m] // (N * N); Q_hi[m + 2] += ceildiv(P_hi[m], N * N)
        p_a = a0_pw; p_b = b0_pw; sub_lo = 0
        for m in range(len(Q_lo)):
            J_iv = iv_div(iv_sub(p_b, p_a), iv_add((m * S_EF, m * S_EF), one_m_a), S_EF)
            sub_lo += iv_mul((Q_lo[m], Q_hi[m]), J_iv, S_EF)[0]
            if sub > 0: p_a = iv_div_int(iv_mul_int(p_a, sub), nsub)
            p_b = iv_div_int(iv_mul_int(p_b, sub + 1), nsub)
        D_cell0_lo += iv_mul(h1ma, (sub_lo - 10**8, sub_lo - 10**8), S_EF)[0]

    def int_pow_g(na, da, nb, db, max_r, S_loc=S_EF):
        sc = S_loc // S_EF
        ng_loc = ((neg_g[0][0] * sc, neg_g[0][1] * sc), (neg_g[1][0] * sc, neg_g[1][1] * sc))
        out = []
        for r in range(max_r + 1):
            exp_r = (iv_add(((r + 1) * S_loc, (r + 1) * S_loc), ng_loc[0]), ng_loc[1])
            p_hi = pow_rat_complex_iv(nb, db, exp_r, S_loc)
            p_lo = ((0, 0), (0, 0)) if na == 0 else pow_rat_complex_iv(na, da, exp_r, S_loc)
            out.append(civ_div(civ_sub(p_hi, p_lo), exp_r, S_loc))
        return out

    C_ng = [((S_EF, S_EF), (0, 0))]
    for p in range(1, 46):
        fac = (iv_add(gamma_r, ((p - 1) * S_EF, (p - 1) * S_EF)), gamma_i)
        nxt = civ_mul(C_ng[-1], fac, S_EF)
        C_ng.append((iv_div_int(iv_neg(nxt[0]), p), iv_div_int(iv_neg(nxt[1]), p)))

    def exact_double_int_small_m(m, a0_n, b0_n, d_ab, max_p, max_b):
        S_loc = S_EF * S_EF
        sc = S_EF
        ng_loc = ((neg_g[0][0] * sc, neg_g[0][1] * sc), (neg_g[1][0] * sc, neg_g[1][1] * sc))
        max_j = max_p + max_b + 1
        J1 = int_pow_g(m * d_ab + a0_n, d_ab, m * d_ab + b0_n, d_ab, max_j, S_loc)
        J2 = int_pow_g((m - 1) * d_ab + a0_n, d_ab, (m - 1) * d_ab + b0_n, d_ab, max_j, S_loc)
        inv_rg = [civ_div(((S_loc, S_loc), (0, 0)), (iv_add(((r + 1) * S_loc, (r + 1) * S_loc), ng_loc[0]), ng_loc[1]), S_loc) for r in range(max_b + 1)]
        T1 = [[None] * (max_b + 1) for _ in range(max_p + 1)]
        for p in range(max_p + 1):
            for b in range(max_b + 1):
                ar = (0, 0); ai = (0, 0); mp = 1
                for c in range(p, -1, -1):
                    fac = BINOM[p][c] * mp
                    if (p - c) & 1: fac = -fac
                    ar = iv_add(ar, iv_mul_int(J1[b + 1 + c][0], fac))
                    ai = iv_add(ai, iv_mul_int(J1[b + 1 + c][1], fac))
                    mp *= m
                T1[p][b] = (ar, ai)
        out = [[None] * (max_b + 1) for _ in range(max_p + 1)]
        for p in range(max_p + 1):
            polyA = [0] * (p + 1); mp = 1
            for c in range(p, -1, -1):
                fac = BINOM[p][c] * mp
                if (p - c) & 1: fac = -fac
                polyA[c] = fac; mp *= (m - 1)
            for b in range(max_b + 1):
                acc_r = (0, 0); acc_i = (0, 0)
                for r in range(b + 1):
                    dB = b - r; pr = (0, 0); pi_iv = (0, 0)
                    for i in range(p + 1):
                        if polyA[i] == 0: continue
                        for j in range(dB + 1):
                            coeff = polyA[i] * BINOM[dB][j]
                            pr = iv_add(pr, iv_mul_int(J2[r + 1 + i + j][0], coeff))
                            pi_iv = iv_add(pi_iv, iv_mul_int(J2[r + 1 + i + j][1], coeff))
                    term_civ = civ_mul(civ_sub(T1[p][b], (pr, pi_iv)), inv_rg[r], S_loc)
                    fac_br = -BINOM[b][r] if (r & 1) else BINOM[b][r]
                    acc_r = iv_add(acc_r, iv_mul_int(term_civ[0], fac_br))
                    acc_i = iv_add(acc_i, iv_mul_int(term_civ[1], fac_br))
                out[p][b] = (iv_div_int(acc_r, sc), iv_div_int(acc_i, sc))
        return out

    def exact_self_int(a0_n, b0_n, d_ab, max_p, max_b):
        J = int_pow_g(a0_n, d_ab, b0_n, d_ab, max_p + max_b + 1)
        beta_b = []; pden = ((S_EF, S_EF), (0, 0))
        for b in range(max_b + 1):
            pden = civ_mul(pden, (iv_sub(((b + 1) * S_EF, (b + 1) * S_EF), gamma_r), iv_neg(gamma_i)), S_EF)
            beta_b.append(civ_div(((FACT[b] * S_EF, FACT[b] * S_EF), (0, 0)), pden, S_EF))
        return [[civ_mul(beta_b[b], J[p + b + 1], S_EF) for b in range(max_b + 1)] for p in range(max_p + 1)]

    # 5b: Cells 1..7 (28 sub-cells)
    D_1to7_r = (0, 0); D_1to7_i = (0, 0)
    K_sub_cache = {}
    for s in range(4):
        K_sub_cache[(0, s)] = exact_self_int(s, s + 1, 4, 10, 31)
        for m in range(1, 4):
            K_sub_cache[(m, s)] = exact_double_int_small_m(m, s, s + 1, 4, 10, 31)
        # Precompute A_sub[r][p][b] ONCE per sub-cell s (independent of m = 4..7!)
        I_xi = []; p4 = 4; ps0 = s; ps1 = s + 1
        for q in range(55):
            num = (ps1 - ps0) * S_EF; den = p4 * (q + 1)
            I_xi.append((num // den, ceildiv(num, den)))
            p4 *= 4; ps0 *= s; ps1 *= (s + 1)
        A_sub_lo = [[[0] * 32 for _ in range(11)] for _ in range(44)]
        A_sub_hi = [[[0] * 32 for _ in range(11)] for _ in range(44)]
        for r in range(44):
            for p in range(11):
                terms = []
                for c in range(r + 1):
                    bin_rc = BINOM[r][c]; i_lo, i_hi = I_xi[p + c]
                    terms.append((i_lo * bin_rc, i_hi * bin_rc, (r - c) & 1, r - c + 1))
                for b in range(32):
                    lo = 0; hi = 0
                    for n_lo, n_hi, odd, rc1 in terms:
                        den = b + rc1
                        if odd:
                            lo -= -((-n_hi) // den); hi -= n_lo // den
                        else:
                            lo += n_lo // den; hi += -((-n_hi) // den)
                    A_sub_lo[r][p][b] = lo; A_sub_hi[r][p][b] = hi
        for m in range(4, 8):
            mg = pow_rat_complex_iv(m, 1, neg_g, S_EF)
            V_mr = []; cur = mg
            for r in range(44):
                V_mr.append(civ_mul(C_ng[r], cur, S_EF))
                cur = (iv_div_int(cur[0], m), iv_div_int(cur[1], m))
            t_sl_hi = ceildiv(2 * (iv_abs_max(V_mr[43][0]) + iv_abs_max(V_mr[43][1])), m) + 10
            t_sl_lo = ceildiv(2 * (iv_abs_max(V_mr[27][0]) + iv_abs_max(V_mr[27][1])), m) + 10
            K_mat = [[((0, 0), (0, 0)) for _ in range(32)] for _ in range(11)]
            for p in range(11):
                for b in range(32):
                    r_lim = 44 if b >= 24 else 28
                    t_sl = t_sl_hi if b >= 24 else t_sl_lo
                    ar = (0, 0); ai_iv = (0, 0)
                    for r in range(r_lim):
                        a_iv = (A_sub_lo[r][p][b], A_sub_hi[r][p][b])
                        ar = iv_add(ar, iv_mul(V_mr[r][0], a_iv, S_EF))
                        ai_iv = iv_add(ai_iv, iv_mul(V_mr[r][1], a_iv, S_EF))
                    K_mat[p][b] = ((ar[0] - t_sl, ar[1] + t_sl), (ai_iv[0] - t_sl, ai_iv[1] + t_sl))
            K_sub_cache[(m, s)] = K_mat

    for k in range(1, 8):
        for sub, nsub, ur, ui, ai, bi in cell_w[k]:
            dr, di = expand_U_in_d(ur, ui, ai, bi)
            sr, si = shift_d_to_s(dr, di)
            ux_r = [0] * 9; ux_i = [0] * 9
            for j in range(9):
                p_sub = 1
                for r in range(j, -1, -1):
                    fac = BINOM[j][r] * (nsub ** r) * p_sub
                    if (j - r) & 1: ux_r[r] -= sr[j] * fac; ux_i[r] -= si[j] * fac
                    else: ux_r[r] += sr[j] * fac; ux_i[r] += si[j] * fac
                    p_sub *= sub
            denk = N - k
            f0 = (N * S_EF) // denk; f1 = (N * S_EF) // (denk * denk); f2 = (N * S_EF) // (denk * denk * denk)
            wx_r = [0] * 11; wx_i = [0] * 11
            for j in range(9):
                wx_r[j] += (ux_r[j] * f0) // S_EF; wx_i[j] += (ux_i[j] * f0) // S_EF
                wx_r[j + 1] += (ux_r[j] * f1) // S_EF; wx_i[j + 1] += (ux_i[j] * f1) // S_EF
                wx_r[j + 2] += (ux_r[j] * f2) // S_EF; wx_i[j + 2] += (ux_i[j] * f2) // S_EF
            Jk = int_pow_g(4 * k + sub, 4, 4 * k + sub + 1, 4, 10)
            for p in range(11):
                w_civ = ((wx_r[p] - 500, wx_r[p] + 500), (wx_i[p] - 500, wx_i[p] + 500))
                ar = (0, 0); ai_iv = (0, 0); kp = 1
                for c in range(p, -1, -1):
                    fac = BINOM[p][c] * kp
                    if (p - c) & 1: fac = -fac
                    ar = iv_add(ar, iv_mul_int(Jk[c][0], fac))
                    ai_iv = iv_add(ai_iv, iv_mul_int(Jk[c][1], fac))
                    kp *= k
                prod = civ_mul(w_civ, (ar, ai_iv), S_EF)
                D_1to7_r = iv_add(D_1to7_r, prod[0]); D_1to7_i = iv_add(D_1to7_i, prod[1])
            rho_sub_r = (0, 0); rho_sub_i = (0, 0)
            for j in range(k + 1):
                K_mat = K_sub_cache[(k - j, sub)]; row_j = rho_raw[j]
                for p in range(11):
                    w_civ = ((wx_r[p] - 500, wx_r[p] + 500), (wx_i[p] - 500, wx_i[p] + 500))
                    sr_iv = (0, 0); si_iv = (0, 0)
                    for b in range(len(row_j)):
                        rr = row_j[b][0]; ri = row_j[b][1]; kr, ki = K_mat[p][b]
                        sr_iv = iv_add(sr_iv, iv_div_int(iv_sub(iv_mul_int(kr, rr), iv_mul_int(ki, ri)), S_CONV))
                        si_iv = iv_add(si_iv, iv_div_int(iv_add(iv_mul_int(kr, ri), iv_mul_int(ki, rr)), S_CONV))
                    prod = civ_mul(w_civ, (sr_iv, si_iv), S_EF)
                    rho_sub_r = iv_add(rho_sub_r, prod[0]); rho_sub_i = iv_add(rho_sub_i, prod[1])
            D_1to7_r = iv_add(D_1to7_r, iv_div_int(rho_sub_r, N))
            D_1to7_i = iv_add(D_1to7_i, iv_div_int(rho_sub_i, N))

    D_1to7_lo = civ_mul(h1mg, (D_1to7_r, D_1to7_i), S_EF)[0][0] - 10**10

    # 5c: Cells 8..4095 (M_CUT = 64, R_EXP = 6)
    R_EXP = 6
    M_CUT = 64
    Wp_r = [[0] * N2 for _ in range(R_EXP + 1)]
    Wp_i = [[0] * N2 for _ in range(R_EXP + 1)]
    Wxi_r = [[0] * 5 for _ in range(N2)]
    Wxi_i = [[0] * 5 for _ in range(N2)]
    W_trunc_tail = 0

    t_base_r = (0, 0); t_base_i = (0, 0)
    for k in range(8, N2):
        sub, nsub, ur, ui, ai, bi = cell_w[k][0]
        dr, di = expand_U_in_d(ur, ui, ai, bi)
        den0 = 2 * N - 2 * k - 1
        f_inv = [(2 * N * (1 << m) * S_EF) // (den0 ** (m + 1)) for m in range(4)]
        wr = [0] * 12; wi = [0] * 12
        for j in range(9):
            for m in range(4):
                wr[j + m] += (dr[j] * f_inv[m]) // S_EF
                wi[j + m] += (di[j] * f_inv[m]) // S_EF
        for j in range(5, 12):
            W_trunc_tail += (abs(wr[j]) + abs(wi[j])) >> j
        sx_r = [0] * 5; sx_i = [0] * 5
        for j in range(5):
            for r in range(j + 1):
                sh = j - r
                tr = (wr[j] * BINOM[j][r]) >> sh; ti = (wi[j] * BINOM[j][r]) >> sh
                if sh & 1: sx_r[r] -= tr; sx_i[r] -= ti
                else: sx_r[r] += tr; sx_i[r] += ti
        for r in range(5):
            Wxi_r[k][r] = (sx_r[r] + (EF_PER_CONV // 2)) // EF_PER_CONV
            Wxi_i[k][r] = (sx_i[r] + (EF_PER_CONV // 2)) // EF_PER_CONV

        M_r = [0] * 11; M_i = [0] * 11
        for p in range(11):
            sr = 0; si = 0
            for j in range(12):
                n_pw = j + p
                if (n_pw & 1) == 0:
                    d_int = (n_pw + 1) << n_pw
                    sr += wr[j] // d_int; si += wi[j] // d_int
            M_r[p] = sr; M_i[p] = si
            if p <= R_EXP:
                Wp_r[p][k] = (sr + (EF_PER_CONV // 2)) // EF_PER_CONV
                Wp_i[p][k] = (si + (EF_PER_CONV // 2)) // EF_PER_CONV

        kp = pow_rat_complex_iv(2 * k + 1, 2, neg_g, S_EF)
        ar = (0, 0); ai_iv = (0, 0)
        d2k = 2 * k + 1; pow2 = 1; pow_d = 1
        max_p = 10 if k < 32 else 6
        for p in range(max_p + 1):
            m_civ = ((M_r[p] - 50, M_r[p] + 50), (M_i[p] - 50, M_i[p] + 50))
            t_civ = civ_mul(C_ng[p], m_civ, S_EF)
            ar = iv_add(ar, iv_div_int(iv_mul_int(t_civ[0], pow2), pow_d))
            ai_iv = iv_add(ai_iv, iv_div_int(iv_mul_int(t_civ[1], pow2), pow_d))
            pow2 <<= 1; pow_d *= d2k
        t_sl = ceildiv(4 * S_EF, d2k ** (max_p + 1)) + 100
        prod_civ = civ_mul(kp, ((ar[0] - t_sl, ar[1] + t_sl), (ai_iv[0] - t_sl, ai_iv[1] + t_sl)), S_EF)
        t_base_r = iv_add(t_base_r, prod_civ[0]); t_base_i = iv_add(t_base_i, prod_civ[1])

    Q_r = [[0] * N2 for _ in range(R_EXP + 1)]
    Q_i = [[0] * N2 for _ in range(R_EXP + 1)]
    for j in range(N2):
        row = rho_raw[j]; L = len(row)
        for q in range(R_EXP + 1):
            sr = 0; si = 0
            for b in range(L):
                w_num = 0
                for c in range(q + 1):
                    term = BINOM[q][c] * (1 << c) * (LCM_INT // (b + c + 1))
                    w_num = (w_num - term) if (c & 1) else (w_num + term)
                sr += row[b][0] * w_num; si += row[b][1] * w_num
            den_q = LCM_INT << q
            Q_r[q][j] = sr // den_q; Q_i[q][j] = si // den_q

    V_r_lo = [[0] * N2 for _ in range(R_EXP + 1)]; V_r_hi = [[0] * N2 for _ in range(R_EXP + 1)]
    V_i_lo = [[0] * N2 for _ in range(R_EXP + 1)]; V_i_hi = [[0] * N2 for _ in range(R_EXP + 1)]
    for m in range(M_CUT, N2):
        cur = pow_rat_complex_iv(m, 1, neg_g, S_EF)
        for r in range(R_EXP + 1):
            prod = civ_mul(C_ng[r], cur, S_EF)
            V_r_lo[r][m] = prod[0][0]; V_r_hi[r][m] = prod[0][1]
            V_i_lo[r][m] = prod[1][0]; V_i_hi[r][m] = prod[1][1]
            cur = (iv_div_int(cur[0], m), iv_div_int(cur[1], m))

    BITS_D = 148
    pW_r = [pack_signed(Wp_r[p], BITS_D) for p in range(R_EXP + 1)]
    pW_i = [pack_signed(Wp_i[p], BITS_D) for p in range(R_EXP + 1)]
    pW_s = [pack_signed([Wp_r[p][k] + Wp_i[p][k] for k in range(N2)], BITS_D) for p in range(R_EXP + 1)]
    pQ_r = [pack_signed(Q_r[q][::-1], BITS_D) for q in range(R_EXP + 1)]
    pQ_i = [pack_signed(Q_i[q][::-1], BITS_D) for q in range(R_EXP + 1)]
    pQ_s = [pack_signed([Q_r[q][N2 - 1 - j] + Q_i[q][N2 - 1 - j] for j in range(N2)], BITS_D) for q in range(R_EXP + 1)]

    S_C2 = S_CONV * S_CONV
    far_jobs = []
    for r in range(R_EXP + 1):
        for p in range(r + 1):
            q = r - p
            far_jobs.append((pW_r[p], pQ_r[q], 2 * N2 - 1, BITS_D, N2 - 1 + M_CUT, 2 * N2 - 1))
            far_jobs.append((pW_i[p], pQ_i[q], 2 * N2 - 1, BITS_D, N2 - 1 + M_CUT, 2 * N2 - 1))
            far_jobs.append((pW_s[p], pQ_s[q], 2 * N2 - 1, BITS_D, N2 - 1 + M_CUT, 2 * N2 - 1))
    far_res = list(pool.map(_mul_unpack_slice, far_jobs))
    far_r = (0, 0); far_i = (0, 0)
    fi = 0
    for r in range(R_EXP + 1):
        Xr_r = [0] * N2; Xr_i = [0] * N2
        for p in range(r + 1):
            c_rp = BINOM[r][p]
            rr = far_res[fi]; ii = far_res[fi + 1]; ss = far_res[fi + 2]; fi += 3
            for m in range(M_CUT, N2):
                dm = m - M_CUT
                Xr_r[m] += c_rp * (rr[dm] - ii[dm])
                Xr_i[m] += c_rp * (ss[dm] - rr[dm] - ii[dm])
        for m in range(M_CUT, N2):
            xr = Xr_r[m]; xi_v = Xr_i[m]
            vr_iv = (V_r_lo[r][m], V_r_hi[r][m]); vi_iv = (V_i_lo[r][m], V_i_hi[r][m])
            far_r = iv_add(far_r, iv_div_int(iv_sub(iv_mul_int(vr_iv, xr), iv_mul_int(vi_iv, xi_v)), S_C2))
            far_i = iv_add(far_i, iv_div_int(iv_add(iv_mul_int(vr_iv, xi_v), iv_mul_int(vi_iv, xr)), S_C2))

    c_tail_mag = iv_abs_max(C_ng[R_EXP + 1][0]) + iv_abs_max(C_ng[R_EXP + 1][1])
    far_tail_ef = ceildiv(ceildiv(4 * c_tail_mag * sum(M_rho[:N2]), R_EXP * ((M_CUT - 1) ** R_EXP) * S_CONV) * h1ma[1], S_EF)

    K_near = [None] * M_CUT
    K_near[0] = exact_self_int(0, 1, 1, 4, 31)
    for m in range(1, 4):
        K_near[m] = exact_double_int_small_m(m, 0, 1, 1, 4, 31)
    A_rect_lo = [[[0] * 32 for _ in range(5)] for _ in range(29)]
    A_rect_hi = [[[0] * 32 for _ in range(5)] for _ in range(29)]
    for r in range(29):
        for p in range(5):
            for b in range(32):
                lo = 0; hi = 0
                for c in range(r + 1):
                    den = (p + c + 1) * (b + r - c + 1); num = BINOM[r][c] * S_EF
                    if (r - c) & 1: lo -= ceildiv(num, den); hi -= num // den
                    else: lo += num // den; hi += ceildiv(num, den)
                A_rect_lo[r][p][b] = lo; A_rect_hi[r][p][b] = hi

    for m in range(4, M_CUT):
        Rm = 28 if m < 16 else (20 if m < 32 else 14)
        cur = pow_rat_complex_iv(m, 1, neg_g, S_EF)
        V_mr = []
        for r in range(Rm + 1):
            V_mr.append(civ_mul(C_ng[r], cur, S_EF))
            cur = (iv_div_int(cur[0], m), iv_div_int(cur[1], m))
        t_sl = ceildiv(2 * (iv_abs_max(V_mr[Rm][0]) + iv_abs_max(V_mr[Rm][1])), m) + 10
        K_mat = [[((0, 0), (0, 0)) for _ in range(32)] for _ in range(5)]
        for p in range(5):
            for b in range(32):
                ar = (0, 0); ai_iv = (0, 0)
                for r in range(Rm + 1):
                    a_iv = (A_rect_lo[r][p][b], A_rect_hi[r][p][b])
                    ar = iv_add(ar, iv_mul(V_mr[r][0], a_iv, S_EF))
                    ai_iv = iv_add(ai_iv, iv_mul(V_mr[r][1], a_iv, S_EF))
                K_mat[p][b] = ((ar[0] - t_sl, ar[1] + t_sl), (ai_iv[0] - t_sl, ai_iv[1] + t_sl))
        K_near[m] = K_mat

    pWx_r = [pack_signed([Wxi_r[k][p] for k in range(N2)], BITS_D) for p in range(5)]
    pWx_i = [pack_signed([Wxi_i[k][p] for k in range(N2)], BITS_D) for p in range(5)]
    pWx_s = [pack_signed([Wxi_r[k][p] + Wxi_i[k][p] for k in range(N2)], BITS_D) for p in range(5)]
    pRb_r = [pack_signed([rho_bulk_r[N2 - 1 - j][b] for j in range(N2)], BITS_D) for b in range(4)]
    pRb_i = [pack_signed([rho_bulk_i[N2 - 1 - j][b] for j in range(N2)], BITS_D) for b in range(4)]
    pRb_s = [pack_signed([rho_bulk_r[N2 - 1 - j][b] + rho_bulk_i[N2 - 1 - j][b] for j in range(N2)], BITS_D) for b in range(4)]

    near_jobs = []
    for p in range(5):
        for b in range(4):
            near_jobs.append((pWx_r[p], pRb_r[b], 2 * N2 - 1, BITS_D, N2 - 1, N2 - 1 + M_CUT))
            near_jobs.append((pWx_i[p], pRb_i[b], 2 * N2 - 1, BITS_D, N2 - 1, N2 - 1 + M_CUT))
            near_jobs.append((pWx_s[p], pRb_s[b], 2 * N2 - 1, BITS_D, N2 - 1, N2 - 1 + M_CUT))
    near_res = list(pool.map(_mul_unpack_slice, near_jobs))
    pool.shutdown(wait=True)

    near_r = (0, 0); near_i = (0, 0)
    ji = 0
    for p in range(5):
        for b in range(4):
            rr = near_res[ji]; ii = near_res[ji + 1]; ss = near_res[ji + 2]; ji += 3
            for m in range(M_CUT):
                xr = rr[m] - ii[m]; xi_v = ss[m] - rr[m] - ii[m]
                kr, ki = K_near[m][p][b]
                near_r = iv_add(near_r, iv_div_int(iv_sub(iv_mul_int(kr, xr), iv_mul_int(ki, xi_v)), S_C2))
                near_i = iv_add(near_i, iv_div_int(iv_add(iv_mul_int(kr, xi_v), iv_mul_int(ki, xr)), S_C2))

    for j in range(B0):
        b_start = 0 if j < N_hi_r0 else 4
        row_j = rho_raw[j]
        for k in range(max(8, j), min(N2, j + M_CUT)):
            K_mat = K_near[k - j]; wk_r = Wxi_r[k]; wk_i = Wxi_i[k]
            for p in range(5):
                wr_p = wk_r[p]; wi_p = wk_i[p]
                for b in range(b_start, len(row_j)):
                    rr = row_j[b][0]; ri = row_j[b][1]
                    xr = wr_p * rr - wi_p * ri; xi_v = wr_p * ri + wi_p * rr
                    kr, ki = K_mat[p][b]
                    near_r = iv_add(near_r, iv_div_int(iv_sub(iv_mul_int(kr, xr), iv_mul_int(ki, xi_v)), S_C2))
                    near_i = iv_add(near_i, iv_div_int(iv_add(iv_mul_int(kr, xi_v), iv_mul_int(ki, xr)), S_C2))

    rho_tot_r = iv_div_int(iv_add(near_r, far_r), N)
    rho_tot_i = iv_div_int(iv_add(near_i, far_i), N)
    tot_8_r = iv_add(t_base_r, rho_tot_r); tot_8_i = iv_add(t_base_i, rho_tot_i)
    w_trunc_ef = ceildiv(W_trunc_tail, N)
    D_8to4095_lo = civ_mul(h1mg, (tot_8_r, tot_8_i), S_EF)[0][0] - far_tail_ef - w_trunc_ef - 10**10

    D_tilde_lo_ef = D_cell0_lo + D_1to7_lo + D_8to4095_lo
    D_lower_res = (D_tilde_lo_ef // EF_PER_RES) - delta_D

    if verbose:
        print(f"[Stage 5] D_lower = {D_lower_res} / 10^18 (cell0={D_cell0_lo//EF_PER_RES}, 1..7={D_1to7_lo//EF_PER_RES}, 8..4095={D_8to4095_lo//EF_PER_RES}, far_tail={far_tail_ef//EF_PER_RES}, w_trunc={w_trunc_ef//EF_PER_RES}) ({time.monotonic()-t6:.2f}s)")

    if D_lower_res <= 0:
        return (False, f"Denominator lower bound not positive: {D_lower_res}")

    # 6. Exact integer cross-multiplication: |p(1)|_upper * T_den < T_num * D_lower
    lhs = p1_upper_res * T_den
    rhs = T_num * D_lower_res
    F_upper_15 = ceildiv(p1_upper_res * 10**15, D_lower_res)
    T_15 = (T_num * 10**15) // T_den
    margin_15 = T_15 - F_upper_15

    if verbose:
        print(f"[Stage 6] F_upper = 0.{F_upper_15:015d} vs T = 0.{T_15:015d} (margin = {margin_15} / 10^15, elapsed = {time.monotonic()-t0:.2f}s)")

    if lhs >= rhs:
        return (False, f"Inequality F_upper < T failed: F_upper=0.{F_upper_15:015d} >= T=0.{T_15:015d}")

    return (True, f"CERTIFIED C_42a <= {T_num}/{T_den} (F_upper <= 0.{F_upper_15:015d}, margin {margin_15}/10^15)")


# ============================================================================
# AST Zero-Float Audit + 6 Planted-Error Negative Controls
# ============================================================================

def ast_zero_float_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=filepath)
    float_lits = 0; float_calls = 0; assert_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Assert):
            assert_nodes += 1
    return (float_lits, float_calls, assert_nodes)


def run_negative_controls(cert):
    controls = []

    # 1. T lowered below F (T = 0.6863607400)
    c1 = copy.deepcopy(cert)
    c1["T_num"] = 6863607400; c1["T_den"] = 10000000000
    controls.append(("T below F", c1))

    # 2. Break continuity of d_poly at cell 1
    c2 = copy.deepcopy(cert)
    c2["d_poly"][1][0][0] += 1
    controls.append(("d_poly discontinuity", c2))

    # 3. Violate a = Re(gamma) > 0
    c3 = copy.deepcopy(cert)
    c3["gamma"][0] = -1000
    controls.append(("Re(gamma) <= 0", c3))

    # 4. Violate |s(t)| <= T on cell 100
    c4 = copy.deepcopy(cert)
    c4["d_poly"][100][1][0] -= 10**10
    c4["d_poly"][100][2][0] += 10**10
    controls.append(("|s(t)| > T on cell 100", c4))

    # 5. Violate unit-modulus |u_k|^2 <= 1
    c5 = copy.deepcopy(cert)
    c5["u_weights"][100][3] = 10**12 + 1; c5["u_weights"][100][4] = 0
    controls.append(("|u_k| > 1", c5))

    # 6. Corrupt rho trial density (inflates cell-0 residual)
    c6 = copy.deepcopy(cert)
    c6["rho"][0][0][0] += 10**16
    controls.append(("corrupted rho", c6))

    refused = 0
    for name, bad_cert in controls:
        ok, msg = verify_certificate(bad_cert, verbose=False)
        if not ok:
            refused += 1
            print(f"  [NEG CONTROL REFUSED] {name}: {msg}")
        else:
            print(f"  [NEG CONTROL FAILED TO REFUSE!] {name}: {msg}")
    return (refused, len(controls))


def main():
    t_all = time.monotonic()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "cert_c42a_ub_v2.json.gz")
    if not os.path.exists(cert_path):
        fail("Certificate file not found: " + cert_path)

    with open(cert_path, "rb") as fb:
        cert_sha = hashlib.sha256(fb.read()).hexdigest()
    print(f"Certificate: {os.path.basename(cert_path)}  SHA-256: {cert_sha}")

    fl, fc, an = ast_zero_float_audit(os.path.abspath(__file__))
    print(f"AST Audit: float_literals={fl}, float_calls={fc}, asserts={an}")
    if fl != 0 or fc != 0 or an != 0:
        fail("AST zero-float / zero-assert audit failed")

    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = json.load(f)

    ok, msg = verify_certificate(cert, verbose=True)
    if not ok:
        fail(msg)
    print("PASS:", msg)

    if "--skip-controls" not in sys.argv:
        print("\nRunning planted-error negative controls...")
        refused, total = run_negative_controls(cert)
        print(f"Negative controls refused: {refused}/{total}")
        if refused != total:
            fail(f"Only {refused}/{total} negative controls refused")

    print(f"\nALL CHECKS PASSED in {time.monotonic()-t_all:.2f}s")


if __name__ == "__main__":
    main()
