#!/usr/bin/env python3
"""
Standalone pure-stdlib zero-float verifier for Turan's pure power sum constant C_42a:
  C_42a <= T_num / T_den
strictly improving [Tir2026-42a-v3] (6863607423/10^10 = 0.6863607423*, F_upper <= 0.686360742141351)
and [Vat26] (0.686360751).

Uses Bakeas's Theorem A ([Bak26], Lipschitz/arbitrary-knot form in [PR #305]) with an exact
continuous piecewise-polynomial power-sum profile s(t) = gamma - d(t) on N = 8192 uniform cells:
  - Exact continuity of d(t), d(0) = 0, Re(gamma) > 0, |s(t)|^2 <= T^2 on [0, 1/2], and
    sup_{[0,1]} |d(t)| < 1 certified via exact integer arithmetic and recursive Bernstein positivity
    (zero piecewise-polynomial approximation error: eps_d == 0).
  - Two-pass exact integer 1D-Karatsuba Kronecker convolutions + parallel Stage 3a residual
    certification (S_CONV = 10^16, S_RES = 10^20, runtime bit-width overflow protection on every
    multiplication), keeping peak RSS strictly below 100 MB and wall time well below 40s.
  - Forward-induction comparison majorant E_k >= sup_{I_k} |rho(t) - rho_tilde(t)| with exact
    non-overlapping cell/block weights for delta_|p(1)| and delta_D.
  - Rigorous fixed-point interval arithmetic at S_EF = 10^24 (with extended 10^48..10^98 internal
    scales for exact 1-ULP monomial moments and small-lag singular integrals, eliminating monomial
    cancellation) and explicit dynamic Lagrange remainder bounds in sin, cos, ln, exp.
  - Certified denominator lower bound D_lower via degree-4 unit-modulus weights
    |u_k (1 + i*theta - theta^2/2 - i*theta^3/6 + theta^4/24)| <= 1 (|theta| <= 2 < 2*sqrt(2)),
    full degree-12 near weights on cells 8..15, 5-term 1/(1-t) expansion on cells 8..4095, and
    explicit certified bounds for all Taylor remainders, w_trunc * I_near_max, far_tail, far_rnd.
  - 13 planted-error negative controls (in-place mutate/restore, zero deepcopy overhead).

Zero floats, zero external libraries, zero asserts, zero math imports.
"""

import ast
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
import gc
import gzip
import hashlib
import json
import operator
import os
import sys
import time

# Exact integer fixed-point scales (powers of 10)
S_EF = 10**24
S_RES = 10**20
S_CONV = 10**16
S_U = 10**14
EF_PER_RES = S_EF // S_RES
EF_PER_CONV = S_EF // S_CONV
RES_PER_CONV = S_RES // S_CONV
EF_PER_U = S_EF // S_U
S_SHIFT = (S_CONV * S_CONV) // S_RES  # 10^12 exact
LCM_INT = 3099044504245996706400  # exact lcm(1..50)

_MUL = operator.mul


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


def fmt_ms(ns0):
    ms = (time.monotonic_ns() - ns0) // 10**6
    return f"{ms // 1000}.{ms % 1000:03d}s"


# ============================================================================
# Rigorous integer interval arithmetic at arbitrary integer scale S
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
# Rigorous elementary functions with explicit dynamic Lagrange remainders
# ============================================================================

S_MID1 = 10**60
S_MID2 = 10**80


def sin_cos_point_iv(x_int, S):
    if abs(x_int) > 2 * S:
        fail("sin_cos_point_iv domain exceeded")
    K_EXTRA = 10**4
    Si = S * K_EXTRA
    xi = x_int * K_EXTRA
    sin_lo = 0
    sin_hi = 0
    cos_lo = Si
    cos_hi = Si
    t_lo = Si
    t_hi = Si
    n_t = 37 if S <= S_EF else (90 if S <= S_MID1 else (120 if S <= S_MID2 else 155))
    if 2 * abs(xi) > n_t * Si:
        fail("sin_cos_point_iv tail contraction check failed")
    for k in range(1, n_t):
        p0 = t_lo * xi
        p1 = t_hi * xi
        den = Si * k
        t_lo = min(p0, p1) // den
        t_hi = ceildiv(max(p0, p1), den)
        r = k & 3
        if r == 1:
            sin_lo += t_lo
            sin_hi += t_hi
        elif r == 2:
            cos_lo -= t_hi
            cos_hi -= t_lo
        elif r == 3:
            sin_lo -= t_hi
            sin_hi -= t_lo
        else:
            cos_lo += t_lo
            cos_hi += t_hi
    t_mag = max(abs(t_lo), abs(t_hi))
    rem = 2 * ceildiv(t_mag * abs(xi), Si * n_t) + 10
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
    lo = 0
    hi = 0
    pow3 = 3
    n_t = 38 if S <= S_EF else (90 if S <= S_MID1 else 155)
    for k in range(n_t):
        den = (2 * k + 1) * pow3
        num = 2 * Si
        lo += num // den
        hi += ceildiv(num, den)
        pow3 *= 9
    rem = ceildiv(9 * Si, 4 * (2 * n_t + 1) * pow3) + 10
    hi += rem
    return (lo // K_EXTRA, ceildiv(hi, K_EXTRA))


S_LN2_HI = 10**106
LN2_HI = _compute_ln2_iv(S_LN2_HI)
LN2_EF = iv_rescale(LN2_HI, S_LN2_HI, S_EF)


def ln_rat_iv(num, den, S):
    if num <= 0 or den <= 0:
        fail("ln_rat_iv requires positive arguments")
    e = 0
    n = num
    d = den
    while 3 * n > 4 * d:
        d <<= 1
        e += 1
    while 3 * n < 2 * d:
        n <<= 1
        e -= 1
    yn = n - d
    yd = n + d
    if 5 * abs(yn) > yd:
        fail("ln_rat_iv reduction bound |y| <= 1/5 failed")
    K_EXTRA = 10**4
    Si = S * K_EXTRA
    y_lo = (yn * Si) // yd
    y_hi = ceildiv(yn * Si, yd)
    y2_iv = iv_mul((y_lo, y_hi), (y_lo, y_hi), Si)
    cur = (y_lo, y_hi)
    acc_lo = 0
    acc_hi = 0
    n_t = 33 if S <= S_EF else (90 if S <= S_MID1 else (120 if S <= S_MID2 else 155))
    for k in range(n_t):
        t = iv_div_int(iv_mul_int(cur, 2), 2 * k + 1)
        acc_lo += t[0]
        acc_hi += t[1]
        cur = iv_mul(cur, y2_iv, Si)
    rem = ceildiv(3 * iv_abs_max(cur), 2 * n_t + 1) + 10
    res = ((acc_lo - rem) // K_EXTRA, ceildiv(acc_hi + rem, K_EXTRA))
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
    if abs(ri[0]) > Si or abs(ri[1]) > Si:
        fail("exp_iv reduced argument |r| <= 1 failed")

    n_t = 32 if S <= S_EF else (90 if S <= S_MID1 else (120 if S <= S_MID2 else 155))

    def exp_pt(v):
        lo = Si
        hi = Si
        t_lo = Si
        t_hi = Si
        for k in range(1, n_t):
            p0 = t_lo * v
            p1 = t_hi * v
            den = Si * k
            t_lo = min(p0, p1) // den
            t_hi = ceildiv(max(p0, p1), den)
            lo += t_lo
            hi += t_hi
        rem = ceildiv(3 * max(abs(t_lo), abs(t_hi)) * abs(v), Si * n_t) + 10
        return ((lo - rem) // K_EXTRA, ceildiv(hi + rem, K_EXTRA))

    e_lo = max(0, exp_pt(ri[0])[0])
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
# Exact signed Kronecker 1D convolution with runtime overflow protection
# ============================================================================

def pack_signed(arr, nbytes):
    n = len(arr)
    if n == 0:
        return 0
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


def unpack_signed(val, count, nbytes):
    if count == 0:
        return []
    sh = 8 * nbytes
    need = count * nbytes + 8
    buf = memoryview(val.to_bytes(need, "little", signed=True))
    half = 1 << (sh - 1)
    base = 1 << sh
    out = [0] * count
    carry = 0
    pos = 0
    ifb = int.from_bytes
    for i in range(count):
        v = ifb(buf[pos:pos + nbytes], "little") + carry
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


def safe_nbytes_bound(max_out):
    if max_out <= 0:
        return 1
    bits_need = max_out.bit_length() + 2
    nbytes = (bits_need + 7) // 8
    if max_out >= (1 << (8 * nbytes - 1)) - 1:
        nbytes += 1
    return nbytes


def safe_nbytes_1d(max_a, max_b, min_len):
    return safe_nbytes_bound(min_len * max_a * max_b)


# ============================================================================
# Exact polynomial algebra & fast C-level Bernstein bounds
# ============================================================================

def build_fact(n):
    f = [1] * (n + 1)
    for i in range(1, n + 1):
        f[i] = f[i - 1] * i
    return f


FACT = build_fact(78)


def build_binom(n):
    C = [[0] * (n + 1) for _ in range(n + 1)]
    for i in range(n + 1):
        C[i][0] = 1
        for j in range(1, i + 1):
            C[i][j] = C[i - 1][j - 1] + C[i - 1][j]
    return C


BINOM = build_binom(78)
BINOM_TRIM = [BINOM[k][:k + 1] for k in range(79)]
BERN_WT = [[FACT[j] * FACT[d - j] for j in range(d + 1)] for d in range(79)]


def poly_shift_1_minus_x(c):
    d = len(c) - 1
    out = [0] * (d + 1)
    for k in range(d + 1):
        ck = c[k]
        if ck == 0:
            continue
        bk = BINOM[k]
        for j in range(k + 1):
            term = ck * bk[j]
            if j & 1:
                out[j] -= term
            else:
                out[j] += term
    return out


def scale_fact_row(row):
    return [row[a] * FACT[a] for a in range(len(row))]


def hat_and_scale_row(row):
    return scale_fact_row(poly_shift_1_minus_x(row))


def poly_sup_bound_bernstein(c, denom):
    """Exact Bernstein upper bound on sup_{xi in [0, 1]} |sum c[j] xi^j| / denom (zero per-term loss)."""
    d = len(c) - 1
    while d > 0 and c[d] == 0:
        d -= 1
    if d == 0:
        return ceildiv(abs(c[0]), denom)
    bw = BERN_WT[d]
    w = [c[j] * bw[j] for j in range(d + 1)]
    max_b = 0
    for k in range(d + 1):
        bk = abs(sum(map(_MUL, w, BINOM_TRIM[k])))
        if bk > max_b:
            max_b = bk
    return ceildiv(max_b, FACT[d] * denom)


def poly_sup_bound_complex_bernstein(cr, ci, denom):
    br = poly_sup_bound_bernstein(cr, denom)
    bi = poly_sup_bound_bernstein(ci, denom)
    return isqrt_ceil(br * br + bi * bi)


def poly_sup_bound_complex_bernstein_subdiv(cr, ci, denom, depth=3):
    if depth <= 0:
        return poly_sup_bound_complex_bernstein(cr, ci, denom)
    dr = len(cr) - 1
    while dr > 0 and cr[dr] == 0:
        dr -= 1
    di = len(ci) - 1
    while di > 0 and ci[di] == 0:
        di -= 1
    d = max(dr, di)
    if d == 0:
        return ceildiv(isqrt_ceil(cr[0] * cr[0] + ci[0] * ci[0]), denom)
    cr_p = cr[:d + 1] + [0] * (d + 1 - min(len(cr), d + 1))
    ci_p = ci[:d + 1] + [0] * (d + 1 - min(len(ci), d + 1))
    cLr = [cr_p[j] << (d - j) for j in range(d + 1)]
    cLi = [ci_p[j] << (d - j) for j in range(d + 1)]
    cRr = [0] * (d + 1)
    cRi = [0] * (d + 1)
    for m in range(d + 1):
        rm = cr_p[m] << (d - m)
        im = ci_p[m] << (d - m)
        bm = BINOM[m]
        for j in range(m + 1):
            bmj = bm[j]
            cRr[j] += rm * bmj
            cRi[j] += im * bmj
    den2 = denom << d
    return max(
        poly_sup_bound_complex_bernstein_subdiv(cLr, cLi, den2, depth - 1),
        poly_sup_bound_complex_bernstein_subdiv(cRr, cRi, den2, depth - 1),
    )


def poly_is_nonneg_bernstein(c, depth=0):
    """Exact integer Bernstein positivity test for sum c[j] xi^j >= 0 on [0, 1]."""
    d = len(c) - 1
    while d > 0 and c[d] == 0:
        d -= 1
    if d == 0:
        return c[0] >= 0
    bw = BERN_WT[d]
    w = [c[j] * bw[j] for j in range(d + 1)]
    all_nonneg = True
    for k in range(d + 1):
        if sum(map(_MUL, w, BINOM_TRIM[k])) < 0:
            all_nonneg = False
            break
    if all_nonneg:
        return True
    if depth >= 7:
        return False
    cL = [c[j] << (d - j) for j in range(d + 1)]
    cR = [0] * (d + 1)
    for m in range(d + 1):
        cm_sh = c[m] << (d - m)
        bm = BINOM[m]
        for j in range(m + 1):
            cR[j] += cm_sh * bm[j]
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


def poly_mul_complex_accum(ar, ai, br, bi, out_r, out_i):
    la = len(ar)
    lb = len(br)
    for a in range(la):
        ra = ar[a]
        ia = ai[a]
        if ra == 0 and ia == 0:
            continue
        for b in range(lb):
            rb = br[b]
            ib = bi[b]
            if rb == 0 and ib == 0:
                continue
            idx = a + b
            out_r[idx] += ra * rb - ia * ib
            out_i[idx] += ra * ib + ia * rb


def exact_poly_moments_ef(cr, ci, max_q):
    """Exact 1-ULP intervals at S_EF for M_q = int_0^1 eta^q * p(eta) d_eta."""
    S_M = S_EF * S_EF
    M_FAC = S_M // S_CONV
    L = len(cr)
    out = []
    for q in range(max_q + 1):
        r_lo = 0
        r_hi = 0
        i_lo = 0
        i_hi = 0
        for b in range(L):
            den = b + q + 1
            nr = cr[b] * M_FAC
            ni = ci[b] * M_FAC
            r_lo += nr // den
            r_hi += ceildiv(nr, den)
            i_lo += ni // den
            i_hi += ceildiv(ni, den)
        out.append(((r_lo // S_EF, ceildiv(r_hi, S_EF)), (i_lo // S_EF, ceildiv(i_hi, S_EF))))
    return out


def expand_U_in_d(ur, ui, ai, bi):
    al = ai * EF_PER_U
    be = bi * EF_PER_U

    def mul_poly_ef(p, q):
        out = [0] * (len(p) + len(q) - 1)
        for i in range(len(p)):
            if p[i] == 0:
                continue
            for j in range(len(q)):
                if q[j] != 0:
                    out[i + j] += (p[i] * q[j]) // S_EF
        return out

    th1 = [0, al, be]
    th2 = mul_poly_ef(th1, th1)
    th3 = mul_poly_ef(th2, th1)
    th4 = mul_poly_ef(th2, th2)
    vr = [0] * 9
    vi = [0] * 9
    vr[0] = S_EF
    for j in range(len(th1)):
        vi[j] += th1[j]
    for j in range(len(th2)):
        vr[j] -= th2[j] // 2
    for j in range(len(th3)):
        vi[j] -= th3[j] // 6
    for j in range(len(th4)):
        vr[j] += th4[j] // 24
    return ([(ur * vr[j] - ui * vi[j]) // S_U for j in range(9)],
            [(ur * vi[j] + ui * vr[j]) // S_U for j in range(9)])


def shift_d_to_s(dr, di):
    n = len(dr)
    sr = [0] * n
    si = [0] * n
    for j in range(n):
        bj = BINOM[j]
        drj = dr[j]
        dij = di[j]
        for r in range(j + 1):
            sh = j - r
            tr = (drj * bj[r]) >> sh
            ti = (dij * bj[r]) >> sh
            if sh & 1:
                sr[r] -= tr
                si[r] -= ti
            else:
                sr[r] += tr
                si[r] += ti
    return (sr, si)


# ============================================================================
# Top-level worker functions for ProcessPoolExecutor (zero-float stdlib only)
# ============================================================================

def pack_rows_compact(rows):
    """Pack a list of int rows directly into compact two's-complement bytes (zero bigint copy)."""
    lens = [len(r) for r in rows]
    tot = sum(lens)
    if tot == 0:
        return (lens, 1, b"")
    mx = 0
    for r in rows:
        for x in r:
            ax = abs(x)
            if ax > mx:
                mx = ax
    if mx == 0:
        return (lens, 1, b"")
    nbytes = safe_nbytes_bound(mx)
    out = bytearray(tot * nbytes)
    pos = 0
    for r in rows:
        for x in r:
            out[pos:pos + nbytes] = x.to_bytes(nbytes, "little", signed=True)
            pos += nbytes
    return (lens, nbytes, bytes(out))


def unpack_rows_compact(packed):
    lens, nbytes, raw = packed
    if not raw:
        return [[0] * ln for ln in lens]
    mv = memoryview(raw)
    ifb = int.from_bytes
    out = []
    pos = 0
    for ln in lens:
        row = [0] * ln
        for i in range(ln):
            row[i] = ifb(mv[pos:pos + nbytes], "little", signed=True)
            pos += nbytes
        out.append(row)
    return out


def _stage5_near_hi_worker(args):
    """Parallel Case 1a+1b near rho sum for a subset of high-degree cells j in 0..16."""
    j_list, N2, M_CUT, P_NEAR, rho_rows, M_rho_sub, Ms_sub, W_mom_unit, K_near_0_c0, K_near_123, Wxi_hi, Wxi_r_sl, Wxi_i_sl = args
    S_C2 = S_CONV * S_CONV
    nr = (0, 0)
    ni = (0, 0)
    for idx_j, j in enumerate(j_list):
        row_j = rho_rows[idx_j]
        Lj = len(row_j) // 2
        Ms_j = Ms_sub[idx_j]
        m_rho_j = M_rho_sub[idx_j]
        for k in range(max(8, j), min(N2, j + M_CUT)):
            m = k - j
            p_lim = 13 if k < 16 else (P_NEAR + 1)
            if m >= 4:
                W_mat, t_unit, Rm = W_mom_unit[m]
                t_sl = ceildiv(t_unit * m_rho_j, S_CONV) + 10
                for p in range(p_lim):
                    wp = W_mat[p]
                    ar = (0, 0)
                    ai_iv = (0, 0)
                    for q in range(Rm + 1):
                        prod = civ_mul(wp[q], Ms_j[q], S_EF)
                        ar = iv_add(ar, prod[0])
                        ai_iv = iv_add(ai_iv, prod[1])
                    vr = (ar[0] - t_sl, ar[1] + t_sl)
                    vi = (ai_iv[0] - t_sl, ai_iv[1] + t_sl)
                    wr_p = Wxi_hi[k][0][p] if k < 16 else Wxi_r_sl[p][k]
                    wi_p = Wxi_hi[k][1][p] if k < 16 else Wxi_i_sl[p][k]
                    nr = iv_add(nr, iv_div_int(iv_sub(iv_mul_int(vr, wr_p), iv_mul_int(vi, wi_p)), S_CONV))
                    ni = iv_add(ni, iv_div_int(iv_add(iv_mul_int(vr, wi_p), iv_mul_int(vi, wr_p)), S_CONV))
            elif m == 0:
                for p in range(p_lim):
                    wr_p = Wxi_hi[k][0][p] if k < 16 else Wxi_r_sl[p][k]
                    wi_p = Wxi_hi[k][1][p] if k < 16 else Wxi_i_sl[p][k]
                    sr_l = (0, 0)
                    si_l = (0, 0)
                    for b in range(Lj):
                        rr = row_j[2 * b]
                        ri = row_j[2 * b + 1]
                        kr, ki = K_near_0_c0[p][b]
                        sr_l = iv_add(sr_l, iv_div_int(iv_sub(iv_mul_int(kr, rr), iv_mul_int(ki, ri)), S_CONV))
                        si_l = iv_add(si_l, iv_div_int(iv_add(iv_mul_int(kr, ri), iv_mul_int(ki, rr)), S_CONV))
                    vr = iv_div_int(sr_l, S_EF)
                    vi = iv_div_int(si_l, S_EF)
                    nr = iv_add(nr, iv_div_int(iv_sub(iv_mul_int(vr, wr_p), iv_mul_int(vi, wi_p)), S_CONV))
                    ni = iv_add(ni, iv_div_int(iv_add(iv_mul_int(vr, wi_p), iv_mul_int(vi, wr_p)), S_CONV))
            else:
                K_mat = K_near_123[m]
                for p in range(p_lim):
                    wr_p = Wxi_hi[k][0][p] if k < 16 else Wxi_r_sl[p][k]
                    wi_p = Wxi_hi[k][1][p] if k < 16 else Wxi_i_sl[p][k]
                    for b in range(Lj):
                        rr = row_j[2 * b]
                        ri = row_j[2 * b + 1]
                        xr = wr_p * rr - wi_p * ri
                        xi_v = wr_p * ri + wi_p * rr
                        kr, ki = K_mat[p][b]
                        nr = iv_add(nr, iv_div_int(iv_sub(iv_mul_int(kr, xr), iv_mul_int(ki, xi_v)), S_C2))
                        ni = iv_add(ni, iv_div_int(iv_add(iv_mul_int(kr, xi_v), iv_mul_int(ki, xr)), S_C2))
    return (nr, ni)


def _mul_pair(ab):
    return ab[0] * ab[1]


def _unpack_job(args):
    return unpack_signed(args[0], args[1], args[2])


def _sparse_deg_worker(args):
    """Worker for accum_sparse_1d_complex: receives raw small-int columns ONCE, packs/muls/unpacks locally."""
    Ar_c, Ai_c, Br_c, Bi_c, r_list, nb_r, na, nb, n_out = args
    la = len(Ar_c)
    lb = len(Br_c)
    cnt = na + nb - 1
    pack_a = {}
    pack_b = {}
    out = []
    for r in r_list:
        nbytes = nb_r[r]
        if nbytes == 0:
            continue
        tr = 0
        ti = 0
        for a in range(la):
            b = r - a
            if 0 <= b < lb:
                ka = (a, nbytes)
                pa = pack_a.get(ka)
                if pa is None:
                    pr = pack_signed(Ar_c[a], nbytes)
                    pi = pack_signed(Ai_c[a], nbytes)
                    pa = (pr, pi, pr + pi)
                    pack_a[ka] = pa
                if pa[0] == 0 and pa[1] == 0:
                    continue
                kb = (b, nbytes)
                pb = pack_b.get(kb)
                if pb is None:
                    pr = pack_signed(Br_c[b], nbytes)
                    pi = pack_signed(Bi_c[b], nbytes)
                    pb = (pr, pi, pr + pi)
                    pack_b[kb] = pb
                if pb[0] == 0 and pb[1] == 0:
                    continue
                rr = pa[0] * pb[0]
                ii = pa[1] * pb[1]
                ss = pa[2] * pb[2]
                tr += rr - ii
                ti += ss - rr - ii
        vr = unpack_signed(tr, cnt, nbytes)[:n_out] if tr != 0 else None
        vi = unpack_signed(ti, cnt, nbytes)[:n_out] if ti != 0 else None
        out.append((r, vr, vi))
    return out


def _stage5_wmom_worker(args):
    """Precompute j-independent moment kernel W_mom[p][q] = sum_{r=q}^{Rm} C(r,q) I_xi[p+r-q] V_{m,r}."""
    jobs, neg_g, C_ng = args
    res = []
    for key, m, I_xi, len_num, len_den, max_p, Rm in jobs:
        cur = pow_rat_complex_iv(m, 1, neg_g, S_EF)
        V_mr = []
        for r in range(Rm + 1):
            V_mr.append(civ_mul(C_ng[r], cur, S_EF))
            cur = (iv_div_int(cur[0], m), iv_div_int(cur[1], m))
        t_unit = ceildiv(2 * (iv_abs_max(V_mr[Rm][0]) + iv_abs_max(V_mr[Rm][1])) * len_num, m * len_den)
        W = [[None] * (Rm + 1) for _ in range(max_p + 1)]
        for p in range(max_p + 1):
            for q in range(Rm + 1):
                ar = (0, 0)
                ai_iv = (0, 0)
                for r in range(q, Rm + 1):
                    w_iv = iv_mul_int(I_xi[p + r - q], BINOM[r][q])
                    vr, vi = V_mr[r]
                    ar = iv_add(ar, iv_mul(w_iv, vr, S_EF))
                    ai_iv = iv_add(ai_iv, iv_mul(w_iv, vi, S_EF))
                W[p][q] = (ar, ai_iv)
        res.append((key, W, t_unit, Rm))
    return res


def _stage3a_chunk_worker(args):
    """Parallel Stage 3a residual bound evaluator for a contiguous chunk [k_lo, k_hi)."""
    (is_pass2, k_lo, k_hi, N, N2, P_d0, P_d1, N_hi_d, L0, L4096,
     gr_conv, gi_conv, pr_pks, pi_pks, er_ch, ei_ch, ur_pks, ui_pks,
     rho_ch, prev_rho_flat, d_ch, prev_d_flat,
     d0_sf_r, d0_sf_i, d0_hsf_r, d0_hsf_i,
     r00_sf_r, r00_sf_i, r00_hsf_r, r00_hsf_i,
     r4096_sf_r, r4096_sf_i, r4096_hsf_r, r4096_hsf_i,
     rho_km_ch, pref_r_ch, pref_i_ch) = args

    n_ch = k_hi - k_lo
    pr_bands = [unpack_rows_compact(pk) for pk in pr_pks]
    pi_bands = [unpack_rows_compact(pk) for pk in pi_pks]
    ur_bands = [unpack_rows_compact(pk) for pk in ur_pks]
    ui_bands = [unpack_rows_compact(pk) for pk in ui_pks]
    pr_ch = []
    pi_ch = []
    ur_ch = []
    ui_ch = []
    for i in range(n_ch):
        pr_row = [0]
        pi_row = [0]
        ur_row = []
        ui_row = []
        for b_idx in range(len(pr_bands)):
            pr_row.extend(pr_bands[b_idx][i])
            pi_row.extend(pi_bands[b_idx][i])
            ur_row.extend(ur_bands[b_idx][i])
            ui_row.extend(ui_bands[b_idx][i])
        pr_ch.append(pr_row if len(pr_row) > 1 else [])
        pi_ch.append(pi_row if len(pi_row) > 1 else [])
        ur_ch.append(ur_row)
        ui_ch.append(ui_row)
    del pr_bands, pi_bands, ur_bands, ui_bands
    CONV_DIV = N * S_SHIFT
    R_out = [0] * (k_hi - k_lo)
    R0_div_out = None
    sub2_cnt = 0
    sub3_cnt = 0
    prev_rho_hsf_r = None
    prev_rho_hsf_i = None
    if prev_rho_flat is not None:
        prev_rho_hsf_r = hat_and_scale_row(prev_rho_flat[0::2])
        prev_rho_hsf_i = hat_and_scale_row(prev_rho_flat[1::2])
    prev_d_hsf_r = None
    prev_d_hsf_i = None
    if prev_d_flat is not None:
        prev_d_hsf_r = hat_and_scale_row(prev_d_flat[0::2])
        prev_d_hsf_i = hat_and_scale_row(prev_d_flat[1::2])

    for idx in range(k_hi - k_lo):
        k = k_lo + idx
        mult_k = N if k == 0 else 1
        cdiv_k = CONV_DIV // mult_k
        row_r_flat = rho_ch[idx]
        L_rk = len(row_r_flat) // 2
        rk_r = row_r_flat[0::2]
        rk_i = row_r_flat[1::2]

        # Current d row (Pass 1: d[k]; Pass 2: d[k - N2] when k > N2)
        cur_d_r = None
        cur_d_i = None
        if not is_pass2:
            cur_d_r = d_ch[idx][0::2]
            cur_d_i = d_ch[idx][1::2]
        elif k > N2:
            cur_d_r = d_ch[idx][0::2]
            cur_d_i = d_ch[idx][1::2]

        # On-the-fly L_extra: i == 0 or j in {0, N2}
        mr_ex_L = P_d0 + L_rk
        if (not is_pass2) and k >= 1:
            if len(cur_d_r) + L0 - 1 > mr_ex_L:
                mr_ex_L = len(cur_d_r) + L0 - 1
        elif is_pass2 and k >= N2 + 1:
            if len(cur_d_r) + L4096 - 1 > mr_ex_L:
                mr_ex_L = len(cur_d_r) + L4096 - 1
        lex_r = [0] * mr_ex_L
        lex_i = [0] * mr_ex_L
        poly_mul_complex_accum(d0_sf_r, d0_sf_i, scale_fact_row(rk_r), scale_fact_row(rk_i), lex_r, lex_i)
        if (not is_pass2) and k >= 1:
            poly_mul_complex_accum(scale_fact_row(cur_d_r), scale_fact_row(cur_d_i), r00_sf_r, r00_sf_i, lex_r, lex_i)
        elif is_pass2 and k >= N2 + 1:
            poly_mul_complex_accum(scale_fact_row(cur_d_r), scale_fact_row(cur_d_i), r4096_sf_r, r4096_sf_i, lex_r, lex_i)

        # On-the-fly U_extra: s = k - 1
        ur_k = ur_ch[idx]
        ui_k = ui_ch[idx]
        mr_U = len(ur_k)
        if k >= 1:
            u_need = P_d0 + len(prev_rho_hsf_r)
            if (not is_pass2) and k >= 2:
                if len(prev_d_hsf_r) + L0 - 1 > u_need:
                    u_need = len(prev_d_hsf_r) + L0 - 1
            elif is_pass2 and k == N2:
                if len(prev_d_hsf_r) + L0 - 1 > u_need:
                    u_need = len(prev_d_hsf_r) + L0 - 1
            elif is_pass2 and k >= N2 + 2:
                if len(prev_d_hsf_r) + L4096 - 1 > u_need:
                    u_need = len(prev_d_hsf_r) + L4096 - 1
            if u_need > mr_U:
                ur_k = ur_k + [0] * (u_need - mr_U)
                ui_k = ui_k + [0] * (u_need - mr_U)
                mr_U = u_need
            poly_mul_complex_accum(d0_hsf_r, d0_hsf_i, prev_rho_hsf_r, prev_rho_hsf_i, ur_k, ui_k)
            if (not is_pass2) and k >= 2:
                poly_mul_complex_accum(prev_d_hsf_r, prev_d_hsf_i, r00_hsf_r, r00_hsf_i, ur_k, ui_k)
            elif is_pass2 and k == N2:
                poly_mul_complex_accum(prev_d_hsf_r, prev_d_hsf_i, r00_hsf_r, r00_hsf_i, ur_k, ui_k)
            elif is_pass2 and k >= N2 + 2:
                poly_mul_complex_accum(prev_d_hsf_r, prev_d_hsf_i, r4096_hsf_r, r4096_hsf_i, ur_k, ui_k)

        prev_rho_hsf_r = hat_and_scale_row(rk_r)
        prev_rho_hsf_i = hat_and_scale_row(rk_i)
        if cur_d_r is not None:
            prev_d_hsf_r = hat_and_scale_row(cur_d_r)
            prev_d_hsf_i = hat_and_scale_row(cur_d_i)
        else:
            prev_d_hsf_r = None
            prev_d_hsf_i = None

        pr_base = pr_ch[idx]
        pi_base = pi_ch[idx]
        err_r = er_ch[idx]
        err_i = ei_ch[idx]

        p_len = max(len(pr_base), mr_ex_L + 1, mr_U + 1, L_rk + 1, (len(cur_d_r) if cur_d_r is not None else 1)) + 1
        pr = [0] * p_len
        pi = [0] * p_len
        for j in range(len(pr_base)):
            pr[j] = pr_base[j]
            pi[j] = pi_base[j]

        for r in range(mr_ex_L):
            den = cdiv_k * FACT[r + 1]
            v_r = lex_r[r]
            v_i = lex_i[r]
            pr[r + 1] -= v_r // den
            pi[r + 1] -= v_i // den
            if v_r % den != 0:
                err_r += 1
            if v_i % den != 0:
                err_i += 1

        if k >= 1:
            uw_r = [0] * (mr_U + 1)
            uw_i = [0] * (mr_U + 1)
            u_rem_r = 0
            u_rem_i = 0
            for r in range(mr_U):
                den_hi = N * FACT[r + 1]
                v_r = ur_k[r]
                v_i = ui_k[r]
                uw_r[r + 1] = v_r // den_hi
                uw_i[r + 1] = v_i // den_hi
                if v_r % den_hi != 0:
                    u_rem_r += 1
                if v_i % den_hi != 0:
                    u_rem_i += 1
            err_r += ceildiv(u_rem_r, S_SHIFT)
            err_i += ceildiv(u_rem_i, S_SHIFT)
            ux_r = poly_shift_1_minus_x(uw_r)
            ux_i = poly_shift_1_minus_x(uw_i)
            for j in range(len(ux_r)):
                pr[j] -= ux_r[j] // S_SHIFT
                pi[j] -= ux_i[j] // S_SHIFT
                if ux_r[j] % S_SHIFT != 0:
                    err_r += 1
                if ux_i[j] % S_SHIFT != 0:
                    err_i += 1

        fac_rho = RES_PER_CONV * mult_k
        for b in range(L_rk):
            rr = rk_r[b] * fac_rho
            ri = rk_i[b] * fac_rho
            pr[b] += (k * rr) // N
            pi[b] += (k * ri) // N
            if (k * rr) % N != 0:
                err_r += 1
            if (k * ri) % N != 0:
                err_i += 1
            pr[b + 1] += rr // N
            pi[b + 1] += ri // N
            if rr % N != 0:
                err_r += 1
            if ri % N != 0:
                err_i += 1

        fac_d = RES_PER_CONV * mult_k
        if not is_pass2:
            for j in range(len(cur_d_r)):
                pr[j] -= cur_d_r[j] * fac_d
                pi[j] -= cur_d_i[j] * fac_d
        else:
            pr[0] -= gr_conv * fac_d
            pi[0] -= gi_conv * fac_d
            den_p = CONV_DIV * LCM_INT
            gpr = gr_conv * pref_r_ch[idx] - gi_conv * pref_i_ch[idx]
            gpi = gr_conv * pref_i_ch[idx] + gi_conv * pref_r_ch[idx]
            pr[0] -= gpr // den_p
            pi[0] -= gpi // den_p
            if gpr % den_p != 0:
                err_r += 1
            if gpi % den_p != 0:
                err_i += 1
            row_km = rho_km_ch[idx]
            L_km = len(row_km) // 2
            for b in range(L_km):
                den_b = CONV_DIV * (b + 1)
                rkm_r = row_km[2 * b]
                rkm_i = row_km[2 * b + 1]
                br = gr_conv * rkm_r - gi_conv * rkm_i
                bi = gr_conv * rkm_i + gi_conv * rkm_r
                pr[b + 1] -= br // den_b
                pi[b + 1] -= bi // den_b
                if br % den_b != 0:
                    err_r += 1
                if bi % den_b != 0:
                    err_i += 1

        rnd_slack = isqrt_ceil(err_r * err_r + err_i * err_i)
        if k == 0:
            if pr[0] != 0 or pi[0] != 0:
                return (None, None, f"Cell 0 residual constant term nonzero: {pr[0]}, {pi[0]}")
            R0_div_out = poly_sup_bound_complex_bernstein_subdiv(pr[1:], pi[1:], 1, 3) + rnd_slack
            R_out[idx] = ceildiv(R0_div_out, N)
        else:
            rb = poly_sup_bound_complex_bernstein(pr, pi, 1) + rnd_slack
            thr = 5 * 10**7 if (k < 128 or (N2 <= k < N2 + 128)) else 2 * 10**8
            if rb > thr:
                sub2_cnt += 1
                rb = poly_sup_bound_complex_bernstein_subdiv(pr, pi, 1, 2) + rnd_slack
                if rb > thr:
                    sub3_cnt += 1
                    rb = poly_sup_bound_complex_bernstein_subdiv(pr, pi, 1, 3) + rnd_slack
            R_out[idx] = rb

    return (R_out, R0_div_out, None, sub2_cnt, sub3_cnt)


def _stage4_chunk_worker(args):
    N, j_lo, j_hi, rows_slice, gamma_r, gamma_i = args
    neg_g = (iv_neg(gamma_r), iv_neg(gamma_i))
    acc_r = (0, 0)
    acc_i = (0, 0)
    for idx, row in enumerate(rows_slice):
        j = j_lo + idx
        if row is None:
            continue
        L = len(row) // 2
        m = N - j
        if m <= 16:
            one_m_g_l = (iv_add((S_EF, S_EF), neg_g[0]), neg_g[1])
            p_hi = pow_rat_complex_iv(m, 1, one_m_g_l, S_EF)
            p_lo = ((0, 0), (0, 0)) if m == 1 else pow_rat_complex_iv(m - 1, 1, one_m_g_l, S_EF)
            I_r = []
            for r in range(L):
                exp_r = (iv_add(((r + 1) * S_EF, (r + 1) * S_EF), neg_g[0]), neg_g[1])
                I_r.append(civ_div(civ_sub(p_hi, p_lo), exp_r, S_EF))
                if r + 1 < L:
                    p_hi = (iv_mul_int(p_hi[0], m), iv_mul_int(p_hi[1], m))
                    if m > 1:
                        p_lo = (iv_mul_int(p_lo[0], m - 1), iv_mul_int(p_lo[1], m - 1))
            W_v = []
            for b in range(L):
                ar = (0, 0)
                ai = (0, 0)
                mpow = 1
                for r in range(b, -1, -1):
                    c = BINOM[b][r] * mpow
                    if r & 1:
                        c = -c
                    ar = iv_add(ar, iv_mul_int(I_r[r][0], c))
                    ai = iv_add(ai, iv_mul_int(I_r[r][1], c))
                    mpow *= m
                W_v.append((ar, ai))
        else:
            mg = pow_rat_complex_iv(m, 1, neg_g, S_EF)
            r_max = 12 if m < 64 else (9 if m < 512 else 7)
            poch = [((S_EF, S_EF), (0, 0))]
            for r in range(1, r_max + 1):
                fac = (iv_add(gamma_r, ((r - 1) * S_EF, (r - 1) * S_EF)), gamma_i)
                nxt = civ_mul(poch[-1], fac, S_EF)
                poch.append((iv_div_int(nxt[0], r * m), iv_div_int(nxt[1], r * m)))
            t_mag = iv_abs_max(poch[r_max][0]) + iv_abs_max(poch[r_max][1])
            tail = ceildiv(2 * t_mag, m) + 10
            W_v = []
            for b in range(L):
                sr = (0, 0)
                si = (0, 0)
                for r in range(r_max + 1):
                    d_br = b + r + 1
                    sr = iv_add(sr, iv_div_int(poch[r][0], d_br))
                    si = iv_add(si, iv_div_int(poch[r][1], d_br))
                W_v.append(civ_mul(mg, ((sr[0] - tail, sr[1] + tail), (si[0] - tail, si[1] + tail)), S_EF))
        for b in range(L):
            rr = row[2 * b]
            ri = row[2 * b + 1]
            wr, wi = W_v[b]
            acc_r = iv_add(acc_r, iv_div_int(iv_sub(iv_mul_int(wr, rr), iv_mul_int(wi, ri)), S_CONV))
            acc_i = iv_add(acc_i, iv_div_int(iv_add(iv_mul_int(wr, ri), iv_mul_int(wi, rr)), S_CONV))
    return (acc_r, acc_i)


def _exact_double_int_worker(args):
    """Exact small-lag double integral with precomputed polyC convolution."""
    m, a0_n, b0_n, d_ab, max_p, max_b, S_loc, gamma_r, gamma_i, rho_vec = args
    sc = S_loc // S_EF
    neg_g_loc = ((-gamma_r[1] * sc, -gamma_r[0] * sc), (-gamma_i[1] * sc, -gamma_i[0] * sc))
    max_j = max_p + max_b + 1

    def ipg(na, da, nb, db):
        # Exact recurrence: (x)^{r+1-g} = x^{1-g} * (n/d)^r -> 1 transcendental call instead of max_j+1 (55x faster!)
        one_m_g_loc = (iv_add((S_loc, S_loc), neg_g_loc[0]), neg_g_loc[1])
        p_hi = pow_rat_complex_iv(nb, db, one_m_g_loc, S_loc)
        p_lo = ((0, 0), (0, 0)) if na == 0 else pow_rat_complex_iv(na, da, one_m_g_loc, S_loc)
        out = []
        for r in range(max_j + 1):
            exp_r = (iv_add(((r + 1) * S_loc, (r + 1) * S_loc), neg_g_loc[0]), neg_g_loc[1])
            out.append(civ_div(civ_sub(p_hi, p_lo), exp_r, S_loc))
            if r < max_j:
                p_hi = (iv_div_int(iv_mul_int(p_hi[0], nb), db), iv_div_int(iv_mul_int(p_hi[1], nb), db))
                if na != 0:
                    p_lo = (iv_div_int(iv_mul_int(p_lo[0], na), da), iv_div_int(iv_mul_int(p_lo[1], na), da))
        return out

    J1 = ipg(m * d_ab + a0_n, d_ab, m * d_ab + b0_n, d_ab)
    J2 = ipg((m - 1) * d_ab + a0_n, d_ab, (m - 1) * d_ab + b0_n, d_ab)
    inv_rg = [civ_div(((S_loc, S_loc), (0, 0)),
                      (iv_add(((r + 1) * S_loc, (r + 1) * S_loc), neg_g_loc[0]), neg_g_loc[1]), S_loc)
              for r in range(max_b + 1)]

    polyC = [[None] * (max_b + 1) for _ in range(max_p + 1)]
    for p in range(max_p + 1):
        polyA = [0] * (p + 1)
        mp = 1
        for c in range(p, -1, -1):
            fac = BINOM[p][c] * mp
            if (p - c) & 1:
                fac = -fac
            polyA[c] = fac
            mp *= (m - 1)
        for dB in range(max_b + 1):
            polyC[p][dB] = poly_mul_exact(polyA, BINOM_TRIM[dB])

    T1 = [[None] * (max_b + 1) for _ in range(max_p + 1)]
    for p in range(max_p + 1):
        for b in range(max_b + 1):
            ar = (0, 0)
            ai = (0, 0)
            mp = 1
            for c in range(p, -1, -1):
                fac = BINOM[p][c] * mp
                if (p - c) & 1:
                    fac = -fac
                ar = iv_add(ar, iv_mul_int(J1[b + 1 + c][0], fac))
                ai = iv_add(ai, iv_mul_int(J1[b + 1 + c][1], fac))
                mp *= m
            T1[p][b] = (ar, ai)

    if rho_vec is None:
        out = [[None] * (max_b + 1) for _ in range(max_p + 1)]
        for p in range(max_p + 1):
            pc_p = polyC[p]
            for b in range(max_b + 1):
                acc_r = (0, 0)
                acc_i = (0, 0)
                t1_pb = T1[p][b]
                for r in range(b + 1):
                    cu = pc_p[b - r]
                    pr_iv = (0, 0)
                    pi_iv = (0, 0)
                    base = r + 1
                    for u in range(len(cu)):
                        coeff = cu[u]
                        if coeff != 0:
                            pr_iv = iv_add(pr_iv, iv_mul_int(J2[base + u][0], coeff))
                            pi_iv = iv_add(pi_iv, iv_mul_int(J2[base + u][1], coeff))
                    term_civ = civ_mul(civ_sub(t1_pb, (pr_iv, pi_iv)), inv_rg[r], S_loc)
                    fac_br = -BINOM[b][r] if (r & 1) else BINOM[b][r]
                    acc_r = iv_add(acc_r, iv_mul_int(term_civ[0], fac_br))
                    acc_i = iv_add(acc_i, iv_mul_int(term_civ[1], fac_br))
                out[p][b] = (iv_div_int(acc_r, sc), iv_div_int(acc_i, sc))
        return out

    cr, ci = rho_vec
    res = []
    for p in range(max_p + 1):
        pc_p = polyC[p]
        sr_loc = (0, 0)
        si_loc = (0, 0)
        for b in range(max_b + 1):
            rb_r = cr[b]
            rb_i = ci[b]
            if rb_r == 0 and rb_i == 0:
                continue
            acc_r = (0, 0)
            acc_i = (0, 0)
            t1_pb = T1[p][b]
            for r in range(b + 1):
                cu = pc_p[b - r]
                pr_iv = (0, 0)
                pi_iv = (0, 0)
                base = r + 1
                for u in range(len(cu)):
                    coeff = cu[u]
                    if coeff != 0:
                        pr_iv = iv_add(pr_iv, iv_mul_int(J2[base + u][0], coeff))
                        pi_iv = iv_add(pi_iv, iv_mul_int(J2[base + u][1], coeff))
                term_civ = civ_mul(civ_sub(t1_pb, (pr_iv, pi_iv)), inv_rg[r], S_loc)
                fac_br = -BINOM[b][r] if (r & 1) else BINOM[b][r]
                acc_r = iv_add(acc_r, iv_mul_int(term_civ[0], fac_br))
                acc_i = iv_add(acc_i, iv_mul_int(term_civ[1], fac_br))
            sr_loc = iv_add(sr_loc, iv_div_int(iv_sub(iv_mul_int(acc_r, rb_r), iv_mul_int(acc_i, rb_i)), S_CONV))
            si_loc = iv_add(si_loc, iv_div_int(iv_add(iv_mul_int(acc_r, rb_i), iv_mul_int(acc_i, rb_r)), S_CONV))
        res.append((iv_div_int(sr_loc, sc), iv_div_int(si_loc, sc)))
    return res


def _stage5_tbase_worker(args):
    """Parallel Stage 5c weight expansion (5-term 1/(1-t)) + t_base integral for k in [k_lo, k_hi)."""
    k_lo, k_hi, N, R_EXP, P_NEAR, M_CUT, w_slice, m_win_slice, near_ker_hi, neg_g, C_ng = args
    n_k = k_hi - k_lo
    Wp_r = [[0] * n_k for _ in range(R_EXP + 1)]
    Wp_i = [[0] * n_k for _ in range(R_EXP + 1)]
    Wxi_r = [[0] * n_k for _ in range(P_NEAR + 1)]
    Wxi_i = [[0] * n_k for _ in range(P_NEAR + 1)]
    Wxi_hi = {}
    w_trunc_num = 0
    tb_r = (0, 0)
    tb_i = (0, 0)

    for idx in range(n_k):
        k = k_lo + idx
        sub, nsub, ur, ui, ai, bi = w_slice[idx]
        dr, di = expand_U_in_d(ur, ui, ai, bi)
        den0 = 2 * N - 2 * k - 1
        f_inv = [(2 * N * (1 << m) * S_EF) // (den0 ** (m + 1)) for m in range(5)]
        wr = [0] * 13
        wi = [0] * 13
        for j in range(9):
            drj = dr[j]
            dij = di[j]
            for m in range(5):
                fm = f_inv[m]
                wr[j + m] += (drj * fm) // S_EF
                wi[j + m] += (dij * fm) // S_EF

        I_near_k_ef = ceildiv(m_win_slice[idx] * EF_PER_CONV * near_ker_hi, S_EF)
        if k < 16:
            sx_r, sx_i = shift_d_to_s(wr, wi)
            Wxi_hi[k] = (
                [(sx_r[r] + (EF_PER_CONV // 2)) // EF_PER_CONV for r in range(13)],
                [(sx_i[r] + (EF_PER_CONV // 2)) // EF_PER_CONV for r in range(13)],
            )
            tail_wk = 26 * EF_PER_CONV + 20000
            w_trunc_num += tail_wk * I_near_k_ef
        else:
            tail_wk = 0
            for j in range(P_NEAR + 1, 13):
                tail_wk += (abs(wr[j]) + abs(wi[j])) >> j
            sx_r, sx_i = shift_d_to_s(wr[:P_NEAR + 1], wi[:P_NEAR + 1])
            tail_wk += 2 * (P_NEAR + 1) * EF_PER_CONV + 2000
            for r in range(P_NEAR + 1):
                Wxi_r[r][idx] = (sx_r[r] + (EF_PER_CONV // 2)) // EF_PER_CONV
                Wxi_i[r][idx] = (sx_i[r] + (EF_PER_CONV // 2)) // EF_PER_CONV
            w_trunc_num += tail_wk * I_near_k_ef

        max_p = 14 if k < 16 else (10 if k < 32 else 6)
        M_r = [0] * (max_p + 1)
        M_i = [0] * (max_p + 1)
        for p in range(max_p + 1):
            sr = 0
            si = 0
            for j in range(13):
                n_pw = j + p
                if (n_pw & 1) == 0:
                    d_int = (n_pw + 1) << n_pw
                    sr += wr[j] // d_int
                    si += wi[j] // d_int
            M_r[p] = sr
            M_i[p] = si
            if k >= 16 and p <= R_EXP:
                Wp_r[p][idx] = (sr + (EF_PER_CONV // 2)) // EF_PER_CONV
                Wp_i[p][idx] = (si + (EF_PER_CONV // 2)) // EF_PER_CONV

        kp = pow_rat_complex_iv(2 * k + 1, 2, neg_g, S_EF)
        ar = (0, 0)
        ai_iv = (0, 0)
        d2k = 2 * k + 1
        pow2 = 1
        pow_d = 1
        for p in range(max_p + 1):
            m_civ = ((M_r[p] - 100, M_r[p] + 100), (M_i[p] - 100, M_i[p] + 100))
            t_civ = civ_mul(C_ng[p], m_civ, S_EF)
            ar = iv_add(ar, iv_div_int(iv_mul_int(t_civ[0], pow2), pow_d))
            ai_iv = iv_add(ai_iv, iv_div_int(iv_mul_int(t_civ[1], pow2), pow_d))
            pow2 <<= 1
            pow_d *= d2k
        t_sl = ceildiv(4 * S_EF, d2k ** (max_p + 1)) + 200
        prod_civ = civ_mul(kp, ((ar[0] - t_sl, ar[1] + t_sl), (ai_iv[0] - t_sl, ai_iv[1] + t_sl)), S_EF)
        tb_r = iv_add(tb_r, prod_civ[0])
        tb_i = iv_add(tb_i, prod_civ[1])

    return (k_lo, k_hi, Wp_r, Wp_i, Wxi_r, Wxi_i, Wxi_hi, w_trunc_num, tb_r, tb_i)


def _stage5_vr_worker(args):
    m_lo, m_hi, R_EXP, neg_g, C_ng = args
    n_m = m_hi - m_lo
    vr_lo = [[0] * n_m for _ in range(R_EXP + 1)]
    vr_hi = [[0] * n_m for _ in range(R_EXP + 1)]
    vi_lo = [[0] * n_m for _ in range(R_EXP + 1)]
    vi_hi = [[0] * n_m for _ in range(R_EXP + 1)]
    for idx in range(n_m):
        m = m_lo + idx
        cur = pow_rat_complex_iv(m, 1, neg_g, S_EF)
        for r in range(R_EXP + 1):
            prod = civ_mul(C_ng[r], cur, S_EF)
            vr_lo[r][idx] = prod[0][0]
            vr_hi[r][idx] = prod[0][1]
            vi_lo[r][idx] = prod[1][0]
            vi_hi[r][idx] = prod[1][1]
            cur = (iv_div_int(cur[0], m), iv_div_int(cur[1], m))
    return (m_lo, m_hi, vr_lo, vr_hi, vi_lo, vi_hi)


def _stage5_knear_worker(args):
    """Build K_near[m] (b = 0..23) for a batch of m values in [4, M_CUT)."""
    m_list, P_NEAR, neg_g, C_ng = args
    max_rm = max(35 if m < 8 else (28 if m < 16 else 20) for m in m_list)
    max_p = max(13 if m < 16 else (P_NEAR + 1) for m in m_list)
    A_lo = [[[0] * 24 for _ in range(max_p)] for _ in range(max_rm + 1)]
    A_hi = [[[0] * 24 for _ in range(max_p)] for _ in range(max_rm + 1)]
    for r in range(max_rm + 1):
        br = BINOM[r]
        for p in range(max_p):
            for b in range(24):
                lo = 0
                hi = 0
                for c in range(r + 1):
                    den = (p + c + 1) * (b + r - c + 1)
                    num = br[c] * S_EF
                    if (r - c) & 1:
                        lo -= ceildiv(num, den)
                        hi -= num // den
                    else:
                        lo += num // den
                        hi += ceildiv(num, den)
                A_lo[r][p][b] = lo
                A_hi[r][p][b] = hi
    out = []
    for m in m_list:
        Rm = 35 if m < 8 else (28 if m < 16 else 20)
        p_lim = 13 if m < 16 else (P_NEAR + 1)
        cur = pow_rat_complex_iv(m, 1, neg_g, S_EF)
        V_mr = []
        for r in range(Rm + 1):
            V_mr.append(civ_mul(C_ng[r], cur, S_EF))
            cur = (iv_div_int(cur[0], m), iv_div_int(cur[1], m))
        t_sl = ceildiv(2 * (iv_abs_max(V_mr[Rm][0]) + iv_abs_max(V_mr[Rm][1])), m) + 10
        K_mat = [[((0, 0), (0, 0)) for _ in range(24)] for _ in range(p_lim)]
        for p in range(p_lim):
            for b in range(24):
                ar = (0, 0)
                ai_iv = (0, 0)
                for r in range(Rm + 1):
                    a_iv = (A_lo[r][p][b], A_hi[r][p][b])
                    ar = iv_add(ar, iv_mul(V_mr[r][0], a_iv, S_EF))
                    ai_iv = iv_add(ai_iv, iv_mul(V_mr[r][1], a_iv, S_EF))
                K_mat[p][b] = ((ar[0] - t_sl, ar[1] + t_sl), (ai_iv[0] - t_sl, ai_iv[1] + t_sl))
        out.append((m, K_mat))
    return out


# ============================================================================
# Stage 2 Karatsuba & Sparse 1D Kronecker Helpers (with optional carryover)
# ============================================================================

def accum_deg3_complex(Ar_cols, Ai_cols, Br_cols, Bi_cols, acc_r, acc_i, k_off, k_lim, pool,
                       carry_r=None, carry_i=None, carry_base=0, carry_lim=0):
    na = len(Ar_cols[0])
    nb = len(Br_cols[0])
    tot_lim = carry_lim if carry_r is not None else k_lim
    n_out = min(na + nb - 1, tot_lim - k_off)
    if n_out <= 0:
        return
    As_cols = [[Ar_cols[a][j] + Ai_cols[a][j] for j in range(na)] for a in range(4)]
    Bs_cols = [[Br_cols[b][m] + Bi_cols[b][m] for m in range(nb)] for b in range(4)]

    max_a = max(max(max(abs(x) for x in col) for col in cset) for cset in (Ar_cols, Ai_cols, As_cols))
    max_b = max(max(max(abs(x) for x in col) for col in cset) for cset in (Br_cols, Bi_cols, Bs_cols))
    if max_a == 0 or max_b == 0:
        return
    nbytes = safe_nbytes_1d(12 * max_a, 4 * max_b, min(na, nb))

    all_pairs = []
    for Ac, Bc in ((Ar_cols, Br_cols), (Ai_cols, Bi_cols), (As_cols, Bs_cols)):
        pA0 = pack_signed(Ac[0], nbytes)
        pA1 = pack_signed(Ac[1], nbytes)
        pA2 = pack_signed(Ac[2], nbytes)
        pA3 = pack_signed(Ac[3], nbytes)
        pB0 = pack_signed(Bc[0], nbytes)
        pB1 = pack_signed(Bc[1], nbytes)
        pB2 = pack_signed(Bc[2], nbytes)
        pB3 = pack_signed(Bc[3], nbytes)
        pA02 = pA0 + pA2
        pB02 = pB0 + pB2
        pA13 = pA1 + pA3
        pB13 = pB1 + pB3
        all_pairs.extend([
            (pA0, pB0), (pA1, pB1), (pA0 + pA1, pB0 + pB1),
            (pA2, pB2), (pA3, pB3), (pA2 + pA3, pB2 + pB3),
            (pA02, pB02), (pA13, pB13), (pA02 + pA13, pB02 + pB13),
        ])

    prods = list(pool.map(_mul_pair, all_pairs))
    del all_pairs

    def combine7(idx0):
        m00, m11, p01, m22, m33, p23, q00, q11, pq01 = prods[idx0:idx0 + 9]
        m01 = p01 - m00 - m11
        m23 = p23 - m22 - m33
        q01 = pq01 - q00 - q11
        return [m00, m01, m11 + q00 - m00 - m22, q01 - m01 - m23, m22 + q11 - m11 - m33, m23, m33]

    rr7 = combine7(0)
    ii7 = combine7(9)
    ss7 = combine7(18)
    del prods

    cnt = na + nb - 1
    n_lo = min(n_out, max(0, k_lim - k_off))
    # Unpack in 2 batches of 7 to halve transient unpacked RAM (-7 MB!)
    for r_start in (0, 4):
        r_end = min(7, r_start + 4)
        u_jobs = []
        for r in range(r_start, r_end):
            u_jobs.append((rr7[r] - ii7[r], cnt, nbytes))
            u_jobs.append((ss7[r] - rr7[r] - ii7[r], cnt, nbytes))
        unpacked = list(pool.map(_unpack_job, u_jobs))
        for j_idx, r in enumerate(range(r_start, r_end)):
            vr = unpacked[2 * j_idx]
            vi = unpacked[2 * j_idx + 1]
            for idx in range(n_lo):
                acc_r[k_off + idx][r] += vr[idx]
                acc_i[k_off + idx][r] += vi[idx]
            if carry_r is not None and n_out > n_lo:
                for idx in range(n_lo, n_out):
                    ck = k_off + idx - carry_base
                    carry_r[ck][r] += vr[idx]
                    carry_i[ck][r] += vi[idx]
        del unpacked


def accum_sparse_cols_complex(Ar_c, Ai_c, Br_c, Bi_c, acc_r, acc_i, k_off, k_lim, pool,
                              carry_r=None, carry_i=None, carry_base=0, carry_lim=0,
                              r_lo=0, r_hi=None):
    """Exact complex polynomial convolution on degree band [r_lo, r_hi) (zero duplicate work)."""
    la = len(Ar_c)
    lb = len(Br_c)
    na = len(Ar_c[0])
    nb = len(Br_c[0])
    tot_lim = carry_lim if carry_r is not None else k_lim
    n_out = min(na + nb - 1, tot_lim - k_off)
    if n_out <= 0:
        return
    deg_out = la + lb - 1
    r_end = deg_out if r_hi is None else min(deg_out, r_hi)
    if r_lo >= r_end:
        return
    max_a = [max(max(abs(x) for x in Ar_c[a]), max(abs(x) for x in Ai_c[a])) for a in range(la)]
    max_b = [max(max(abs(x) for x in Br_c[b]), max(abs(x) for x in Bi_c[b])) for b in range(lb)]
    min_n = min(na, nb)

    nb_r = [0] * deg_out
    for r in range(r_lo, r_end):
        s_ab = 0
        for a in range(la):
            b = r - a
            if 0 <= b < lb:
                s_ab += max_a[a] * max_b[b]
        if s_ab > 0:
            nb_r[r] = safe_nbytes_bound(8 * min_n * s_ab)

    cnt = na + nb - 1
    n_lo = min(n_out, max(0, k_lim - k_off))
    active_r = [r for r in range(r_end - 1, r_lo - 1, -1) if nb_r[r] > 0]
    if not active_r:
        return

    def accum_one(r, vr, vi):
        ri_dst = r - r_lo
        if vr is not None:
            for idx in range(n_lo):
                acc_r[k_off + idx][ri_dst] += vr[idx]
            if carry_r is not None and n_out > n_lo:
                for idx in range(n_lo, n_out):
                    carry_r[k_off + idx - carry_base][r] += vr[idx]
        if vi is not None:
            for idx in range(n_lo):
                acc_i[k_off + idx][ri_dst] += vi[idx]
            if carry_i is not None and n_out > n_lo:
                for idx in range(n_lo, n_out):
                    carry_i[k_off + idx - carry_base][r] += vi[idx]

    if cnt >= 512 and len(active_r) >= 4:
        win = 6
        idx_next = 0
        pending = set()
        while idx_next < len(active_r) and len(pending) < win:
            r = active_r[idx_next]
            idx_next += 1
            pending.add(pool.submit(_sparse_deg_worker, (Ar_c, Ai_c, Br_c, Bi_c, [r], nb_r, na, nb, n_out)))
        while pending:
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for fut in done:
                for r, vr, vi in fut.result():
                    accum_one(r, vr, vi)
                del fut
            while idx_next < len(active_r) and len(pending) < win:
                r = active_r[idx_next]
                idx_next += 1
                pending.add(pool.submit(_sparse_deg_worker, (Ar_c, Ai_c, Br_c, Bi_c, [r], nb_r, na, nb, n_out)))
    else:
        for r, vr, vi in _sparse_deg_worker((Ar_c, Ai_c, Br_c, Bi_c, active_r, nb_r, na, nb, n_out)):
            accum_one(r, vr, vi)


def to_cols(cells):
    n = len(cells)
    la = len(cells[0])
    return [[cells[j][a] for j in range(n)] for a in range(la)]


# ============================================================================
# Core Zero-Float Verifier
# ============================================================================

def check_final_inequality(p1_upper_res, D_lower_res, T_num, T_den):
    if D_lower_res <= 0:
        return (False, f"Denominator lower bound not positive: {D_lower_res}")
    lhs = p1_upper_res * T_den
    rhs = T_num * D_lower_res
    F_upper_15 = ceildiv(p1_upper_res * 10**15, D_lower_res)
    T_15 = (T_num * 10**15) // T_den
    margin_15 = T_15 - F_upper_15
    if lhs >= rhs:
        return (False, f"Inequality F_upper < T failed: F_upper=0.{F_upper_15:015d} >= T=0.{T_15:015d}")
    return (True, f"CERTIFIED C_42a <= {T_num}/{T_den} (F_upper <= 0.{F_upper_15:015d}, margin {margin_15}/10^15)")


def verify_certificate(cert, verbose=True, consume=False):
    t0 = time.monotonic_ns()
    T_num = cert["T_num"]
    T_den = cert["T_den"]
    N = cert["N"]
    N2 = N // 2
    N_hi_d = cert["N_hi_d"]
    P_d0 = cert["P_d0"]
    P_d1 = cert["P_d1"]
    P_r0 = cert["P_r0"]
    P_r_hi1 = cert["P_r_hi1"]
    N_hi_r1 = cert["N_hi_r1"]
    P_r4096 = cert["P_r4096"]
    P_mid = cert["P_mid"]
    S_c = cert["S_conv"]
    S_u = cert["S_u"]
    B0 = cert["B0"]
    B1 = cert["B1"]
    gamma_int = cert["gamma"]
    d_poly_raw = cert["d_poly"]
    rho_raw = cert["rho"]
    u_weights = cert["u_weights"]

    if N != 8192 or N2 != 4096 or S_c != S_CONV or S_u != S_U:
        return (False, "Unexpected N, S_conv, or S_u")
    if N_hi_d != 16 or P_d0 != 28 or P_d1 != 12 or P_r0 != 43 or P_r_hi1 != 29 or N_hi_r1 != 17 or P_r4096 != 43 or P_mid != 10:
        return (False, "Unexpected degree parameters")
    if T_num <= 0 or T_den <= 0 or T_num >= T_den:
        return (False, "Invalid T")
    if len(d_poly_raw) != N2 or len(rho_raw) != N:
        return (False, "Array length mismatch")

    L0 = P_r0 + 1         # 44
    L_hi1 = P_r_hi1 + 1   # 30
    L4096 = P_r4096 + 1   # 44
    L_mid = P_mid + 1     # 11
    gr_conv, gi_conv = gamma_int[0], gamma_int[1]
    if gr_conv <= 0:
        return (False, f"Hypothesis a = Re(gamma) > 0 failed: gr={gr_conv}")
    if (gr_conv * gr_conv + gi_conv * gi_conv) * (T_den * T_den) > (T_num * T_num) * (S_CONV * S_CONV):
        return (False, "Hypothesis |gamma| <= T failed")

    # Stage 1: Certify continuity of d(t), d(0)=0, |s(t)|<=T, and sup |d(t)| < 1 on ALL 4096 cells
    d_c0_r = None
    d_c0_i = None
    d_hi1_r = [None] * (N_hi_d - 1)
    d_hi1_i = [None] * (N_hi_d - 1)
    D_bound = [0] * N
    T_res_hi = ceildiv(T_num * S_RES, T_den)
    T2_num = T_num * T_num * S_CONV * S_CONV
    T2_den = T_den * T_den
    prev_end_r = 0
    prev_end_i = 0

    for k in range(N2):
        row = d_poly_raw[k]
        exp_L = (P_d0 + 1) if k == 0 else ((P_d1 + 1) if k < N_hi_d else 4)
        if len(row) != 2 * exp_L:
            return (False, f"d_poly[{k}] degree mismatch: got {len(row)}, expected {2 * exp_L}")
        dr = row[0::2]
        di = row[1::2]
        if k == 0:
            if dr[0] != 0 or di[0] != 0:
                return (False, "d(0) != 0")
            d_c0_r = dr
            d_c0_i = di
        else:
            if dr[0] != prev_end_r or di[0] != prev_end_i:
                return (False, f"Continuity of d(t) failed at cell boundary {k}")
            if k < N_hi_d:
                d_hi1_r[k - 1] = dr
                d_hi1_i[k - 1] = di
        prev_end_r = sum(dr)
        prev_end_i = sum(di)

        sr = [gr_conv - dr[0]] + [-dr[j] for j in range(1, exp_L)]
        si = [gi_conv - di[0]] + [-di[j] for j in range(1, exp_L)]
        s2_r = poly_mul_exact(sr, sr)
        s2_i = poly_mul_exact(si, si)
        Q = [-T2_den * (s2_r[j] + s2_i[j]) for j in range(len(s2_r))]
        Q[0] += T2_num
        if not poly_is_nonneg_bernstein(Q):
            return (False, f"Hypothesis |s(t)| <= T failed on cell {k}")

        dk_conv = (poly_sup_bound_complex_bernstein_subdiv(dr, di, 1, 3) if k < N_hi_d
                   else poly_sup_bound_complex_bernstein(dr, di, 1))
        dk_res = dk_conv * RES_PER_CONV
        if dk_res >= S_RES:
            return (False, f"Contraction |d(t)| < 1 failed on cell {k}: {dk_res}")
        D_bound[k] = dk_res

    for k in range(N2, N):
        D_bound[k] = T_res_hi

    gamma_r = (gr_conv * EF_PER_CONV, gr_conv * EF_PER_CONV)
    gamma_i = (gi_conv * EF_PER_CONV, gi_conv * EF_PER_CONV)

    # Stage 1b: Validate u_weights unit-modulus (|u| <= 1 - 2e-14 covers expand_U rounding < 10^-21)
    # and phase bound |theta(d)| <= 2 < 2*sqrt(2)
    U_LIM = S_U - 2
    cell_w = [[] for _ in range(N2)]
    for entry in u_weights:
        k, sub, nsub, ur, ui, ai, bi = entry
        if k < 0 or k >= N2 or nsub <= 0 or sub < 0 or sub >= nsub:
            return (False, "Invalid u_weight index")
        if ur * ur + ui * ui > U_LIM * U_LIM:
            return (False, f"Unit-modulus check |u|^2 <= (1-2e-14)^2 failed at k={k}, sub={sub}")
        if 2 * abs(ai) + abs(bi) > 8 * S_U:
            return (False, f"Phase bound |theta| <= 2 < 2*sqrt(2) failed at k={k}, sub={sub}")
        cell_w[k].append((sub, nsub, ur, ui, ai, bi))
    for k in range(N2):
        ws = cell_w[k]
        if len(ws) == 0 or len(ws) != ws[0][1] or sorted(w[0] for w in ws) != list(range(ws[0][1])):
            return (False, f"Non-partitioning sub-cells for cell {k}")
        if k >= 8 and ws[0][1] != 1:
            return (False, f"Expected nsub=1 for cell {k}")
    if consume:
        cert["u_weights"] = None

    # Stage 1c: Self-contained exact cell-0 divided residual check
    row0_flat = rho_raw[0]
    if len(row0_flat) != 2 * L0:
        return (False, f"Unexpected rho[0] flat length: {len(row0_flat)}, expected {2 * L0}")
    rho_00_r = row0_flat[0::2]
    rho_00_i = row0_flat[1::2]
    c0_r = [0] * (P_d0 + L0 + 2)
    c0_i = [0] * (P_d0 + L0 + 2)
    for a in range(P_d0 + 1):
        da_r = d_c0_r[a]
        da_i = d_c0_i[a]
        if da_r == 0 and da_i == 0:
            continue
        fa = FACT[a]
        for b in range(L0):
            rb_r = rho_00_r[b]
            rb_i = rho_00_i[b]
            fac = fa * FACT[b]
            c0_r[a + b + 1] += (da_r * rb_r - da_i * rb_i) * fac
            c0_i[a + b + 1] += (da_r * rb_i + da_i * rb_r) * fac
    p0_r = [0] * (P_d0 + L0 + 2)
    p0_i = [0] * (P_d0 + L0 + 2)
    for r in range(1, P_d0 + L0 + 1):
        den = S_SHIFT * FACT[r]
        p0_r[r] -= c0_r[r] // den
        p0_i[r] -= c0_i[r] // den
    fac0 = RES_PER_CONV * N
    for b in range(L0):
        p0_r[b + 1] += rho_00_r[b] * RES_PER_CONV
        p0_i[b + 1] += rho_00_i[b] * RES_PER_CONV
    for a in range(P_d0 + 1):
        p0_r[a] -= d_c0_r[a] * fac0
        p0_i[a] -= d_c0_i[a] * fac0
    if p0_r[0] != 0 or p0_i[0] != 0:
        return (False, f"Cell 0 residual constant term nonzero: {p0_r[0]}, {p0_i[0]}")
    R0_fast = poly_sup_bound_complex_bernstein_subdiv(p0_r[1:], p0_i[1:], 1, 3) + 200
    if R0_fast >= S_RES:
        return (False, f"Cell 0 residual too large: R0_div={R0_fast}/10^20 >= 1")

    if verbose:
        print(f"[Stage 1] Exact poly d(t) certified: continuity OK, |s(t)|<=T OK on {N2} cells, max|d|={max(D_bound)}/10^20 < 1 ({fmt_ms(t0)})")

    # Stage 2 + Stage 3a (2-Pass: Pass 1 = [0..4095], Pass 2 = [4096..8191]) -> peak RSS < 85 MB!
    t2 = time.monotonic_ns()
    N_hi_r0 = 24
    if B0 <= N_hi_r0 or B0 > N2 or B1 <= N_hi_r0 or B1 > N2:
        return (False, "Invalid B0 or B1")

    n_b0 = N2 - N_hi_r0
    rho_0a1_r = [None] * (N_hi_r1 - 1)        # j = 1..16 (len 30)
    rho_0a1_i = [None] * (N_hi_r1 - 1)
    rho_0a2_r = [None] * (N_hi_r0 - N_hi_r1)  # j = 17..23 (len 24)
    rho_0a2_i = [None] * (N_hi_r0 - N_hi_r1)
    rho_4096_r = None
    rho_4096_i = None
    B1_0 = B0 - N_hi_r0
    rho_m1_r = [[0] * L_mid for _ in range(B1_0)]
    rho_m1_i = [[0] * L_mid for _ in range(B1_0)]
    B2_0 = B1 - N_hi_r0
    M_rho = [0] * N

    for k in range(N):
        row = rho_raw[k]
        if (len(row) & 1) != 0:
            return (False, f"rho[{k}] odd flat length")
        L = len(row) // 2
        cr = row[0::2]
        ci = row[1::2]
        if k < N_hi_r1 or k == N2:
            M_rho[k] = poly_sup_bound_complex_bernstein_subdiv(cr, ci, 1, 4)
        else:
            M_rho[k] = poly_sup_bound_complex_bernstein(cr, ci, 1)
        if k == 0:
            if L != L0:
                return (False, f"rho[0] len mismatch: {L}")
        elif k < N_hi_r1:
            if L != L_hi1:
                return (False, f"rho[{k}] len mismatch: {L}")
            rho_0a1_r[k - 1] = cr
            rho_0a1_i[k - 1] = ci
        elif k < N_hi_r0:
            if L != 24:
                return (False, f"rho[{k}] len mismatch: {L}")
            rho_0a2_r[k - N_hi_r1] = cr
            rho_0a2_i[k - N_hi_r1] = ci
        elif k == N2:
            if L != L4096:
                return (False, f"rho[4096] len mismatch: {L}")
            rho_4096_r = cr
            rho_4096_i = ci
        elif N2 < k < N2 + N_hi_r0:
            if L != 24:
                return (False, f"rho[{k}] len mismatch: {L}")
        else:
            exp_L = L_mid if (k < B0 or (N2 + N_hi_r0 <= k < N2 + B1)) else 4
            if L != exp_L:
                return (False, f"rho[{k}] len mismatch: got {L}, expected {exp_L}")
            if k < B0:
                idx = k - N_hi_r0
                for b in range(4, L):
                    rho_m1_r[idx][b] = cr[b]
                    rho_m1_i[idx][b] = ci[b]

    # Exact max output lengths for Pass 1 (0..4095), Carryover (4096..8191 from Pass 1), and Pass 2 (4096..8191)
    n_db = N2 - N_hi_d
    p1_specs = [
        (N_hi_d, n_db, N_hi_r0, n_b0, 7),
        (N_hi_d, n_db, 1, N_hi_r1 - 1, 3 + L_hi1),
        (N_hi_d, n_db, N_hi_r1, N_hi_r0 - N_hi_r1, 27),
        (N_hi_d, n_db, N_hi_r0, B1_0, 3 + L_mid),
        (1, N_hi_d - 1, N_hi_r0, n_b0, P_d1 + 4),
        (1, N_hi_d - 1, 1, N_hi_r1 - 1, P_d1 + L_hi1),
        (1, N_hi_d - 1, N_hi_r1, N_hi_r0 - N_hi_r1, P_d1 + 24),
        (1, N_hi_d - 1, N_hi_r0, B1_0, P_d1 + L_mid),
    ]
    p2_specs = [
        (N_hi_d, n_db, N_hi_r0, n_b0, 7),
        (N_hi_d, n_db, 1, N_hi_r0 - 1, 27),
        (N_hi_d, n_db, N_hi_r0, B2_0, 3 + L_mid),
        (1, N_hi_d - 1, N_hi_r0, n_b0, P_d1 + 4),
        (1, N_hi_d - 1, 1, N_hi_r0 - 1, P_d1 + 24),
        (1, N_hi_d - 1, N_hi_r0, B2_0, P_d1 + L_mid),
    ]
    max_r_p1 = [0] * N2
    max_r_carry = [0] * N2
    for oa, na, ob, nb, dout in p1_specs:
        k_lo = oa + ob
        k_hi = min(N, oa + ob + na + nb)
        for k in range(k_lo, min(N2, k_hi)):
            if dout > max_r_p1[k]:
                max_r_p1[k] = dout
        for k in range(max(N2, k_lo), k_hi):
            ck = k - N2
            if dout > max_r_carry[ck]:
                max_r_carry[ck] = dout

    max_r_p2 = list(max_r_carry)
    for oa, na, ob, nb, dout in p2_specs:
        k_lo = oa + ob
        k_hi = min(N2, oa + ob + na + nb)
        for k in range(k_lo, k_hi):
            if dout > max_r_p2[k]:
                max_r_p2[k] = dout

    def scale_fact(cells):
        return [scale_fact_row(row) for row in cells]

    def hat_and_scale(cells):
        return [hat_and_scale_row(row) for row in cells]

    def extract_deg3_cols(raw_rows, k_start, k_end, is_U):
        n = k_end - k_start
        rc0 = [0] * n
        rc1 = [0] * n
        rc2 = [0] * n
        rc3 = [0] * n
        ic0 = [0] * n
        ic1 = [0] * n
        ic2 = [0] * n
        ic3 = [0] * n
        if is_U:
            for j in range(n):
                row = raw_rows[k_start + j]
                a0, a1, a2, a3 = row[0], row[2], row[4], row[6]
                rc0[j] = a0 + a1 + a2 + a3
                rc1[j] = -(a1 + 2 * a2 + 3 * a3)
                rc2[j] = 2 * (a2 + 3 * a3)
                rc3[j] = -6 * a3
                b0, b1, b2, b3 = row[1], row[3], row[5], row[7]
                ic0[j] = b0 + b1 + b2 + b3
                ic1[j] = -(b1 + 2 * b2 + 3 * b3)
                ic2[j] = 2 * (b2 + 3 * b3)
                ic3[j] = -6 * b3
        else:
            for j in range(n):
                row = raw_rows[k_start + j]
                rc0[j] = row[0]
                rc1[j] = row[2]
                rc2[j] = 2 * row[4]
                rc3[j] = 6 * row[6]
                ic0[j] = row[1]
                ic1[j] = row[3]
                ic2[j] = 2 * row[5]
                ic3[j] = 6 * row[7]
        return ([rc0, rc1, rc2, rc3], [ic0, ic1, ic2, ic3])

    d0_sf_r = scale_fact_row(d_c0_r)
    d0_sf_i = scale_fact_row(d_c0_i)
    d0_hsf_r = hat_and_scale_row(d_c0_r)
    d0_hsf_i = hat_and_scale_row(d_c0_i)
    r00_sf_r = scale_fact_row(rho_00_r)
    r00_sf_i = scale_fact_row(rho_00_i)
    r00_hsf_r = hat_and_scale_row(rho_00_r)
    r00_hsf_i = hat_and_scale_row(rho_00_i)
    r4096_sf_r = scale_fact_row(rho_4096_r)
    r4096_sf_i = scale_fact_row(rho_4096_i)
    r4096_hsf_r = hat_and_scale_row(rho_4096_r)
    r4096_hsf_i = hat_and_scale_row(rho_4096_i)

    CONV_DIV = N * S_SHIFT
    R_bound = [0] * N
    R0_div = 0

    W_POOL = 8
    with ProcessPoolExecutor(max_workers=W_POOL) as pool:
        def run_pass1(is_U, acc_r, acc_i, car_r, car_i, r_lo, r_hi):
            sh = 1 if is_U else 0
            tf = hat_and_scale if is_U else scale_fact
            dB_rc, dB_ic = extract_deg3_cols(d_poly_raw, N_hi_d, N2, is_U)
            dh1_rc = to_cols(tf(d_hi1_r))
            dh1_ic = to_cols(tf(d_hi1_i))
            if r_lo < P_d1 + 4:
                rB0_rc, rB0_ic = extract_deg3_cols(rho_raw, N_hi_r0, N2, is_U)
                if r_lo == 0:
                    accum_deg3_complex(dB_rc, dB_ic, rB0_rc, rB0_ic,
                                       acc_r, acc_i, N_hi_d + N_hi_r0 + sh, N2, pool, car_r, car_i, N2, N)
                accum_sparse_cols_complex(dh1_rc, dh1_ic, rB0_rc, rB0_ic, acc_r, acc_i, 1 + N_hi_r0 + sh, N2, pool, car_r, car_i, N2, N, r_lo, r_hi)
                del rB0_rc, rB0_ic
            r0a1_rc = to_cols(tf(rho_0a1_r))
            r0a1_ic = to_cols(tf(rho_0a1_i))
            accum_sparse_cols_complex(dB_rc, dB_ic, r0a1_rc, r0a1_ic, acc_r, acc_i, N_hi_d + 1 + sh, N2, pool, car_r, car_i, N2, N, r_lo, r_hi)
            accum_sparse_cols_complex(dh1_rc, dh1_ic, r0a1_rc, r0a1_ic, acc_r, acc_i, 2 + sh, N2, pool, car_r, car_i, N2, N, r_lo, r_hi)
            del r0a1_rc, r0a1_ic
            r0a2_rc = to_cols(tf(rho_0a2_r))
            r0a2_ic = to_cols(tf(rho_0a2_i))
            accum_sparse_cols_complex(dB_rc, dB_ic, r0a2_rc, r0a2_ic, acc_r, acc_i, N_hi_d + N_hi_r1 + sh, N2, pool, car_r, car_i, N2, N, r_lo, r_hi)
            accum_sparse_cols_complex(dh1_rc, dh1_ic, r0a2_rc, r0a2_ic, acc_r, acc_i, 1 + N_hi_r1 + sh, N2, pool, car_r, car_i, N2, N, r_lo, r_hi)
            del r0a2_rc, r0a2_ic
            if r_lo < P_d1 + L_mid:
                rm1_rc = to_cols(tf(rho_m1_r))
                rm1_ic = to_cols(tf(rho_m1_i))
                accum_sparse_cols_complex(dB_rc, dB_ic, rm1_rc, rm1_ic, acc_r, acc_i, N_hi_d + N_hi_r0 + sh, N2, pool, car_r, car_i, N2, N, r_lo, r_hi)
                del dB_rc, dB_ic
                accum_sparse_cols_complex(dh1_rc, dh1_ic, rm1_rc, rm1_ic, acc_r, acc_i, 1 + N_hi_r0 + sh, N2, pool, car_r, car_i, N2, N, r_lo, r_hi)

        def run_pass2(is_U, acc_r, acc_i, r_lo, r_hi):
            sh = 1 if is_U else 0
            tf = hat_and_scale if is_U else scale_fact
            dB_rc, dB_ic = extract_deg3_cols(d_poly_raw, N_hi_d, N2, is_U)
            dh1_rc = to_cols(tf(d_hi1_r))
            dh1_ic = to_cols(tf(d_hi1_i))
            if r_lo < P_d1 + 4:
                rB1_rc, rB1_ic = extract_deg3_cols(rho_raw, N2 + N_hi_r0, N, is_U)
                if r_lo == 0:
                    accum_deg3_complex(dB_rc, dB_ic, rB1_rc, rB1_ic,
                                       acc_r, acc_i, N_hi_d + N_hi_r0 + sh, N2, pool)
                accum_sparse_cols_complex(dh1_rc, dh1_ic, rB1_rc, rB1_ic, acc_r, acc_i, 1 + N_hi_r0 + sh, N2, pool, r_lo=r_lo, r_hi=r_hi)
                del rB1_rc, rB1_ic
            r0b_rc = to_cols(tf(rho_0b_r))
            r0b_ic = to_cols(tf(rho_0b_i))
            accum_sparse_cols_complex(dB_rc, dB_ic, r0b_rc, r0b_ic, acc_r, acc_i, N_hi_d + 1 + sh, N2, pool, r_lo=r_lo, r_hi=r_hi)
            accum_sparse_cols_complex(dh1_rc, dh1_ic, r0b_rc, r0b_ic, acc_r, acc_i, 2 + sh, N2, pool, r_lo=r_lo, r_hi=r_hi)
            del r0b_rc, r0b_ic
            if r_lo < P_d1 + L_mid:
                rm2_rc = to_cols(tf(rho_m2_r))
                rm2_ic = to_cols(tf(rho_m2_i))
                accum_sparse_cols_complex(dB_rc, dB_ic, rm2_rc, rm2_ic, acc_r, acc_i, N_hi_d + N_hi_r0 + sh, N2, pool, r_lo=r_lo, r_hi=r_hi)
                del dB_rc, dB_ic
                accum_sparse_cols_complex(dh1_rc, dh1_ic, rm2_rc, rm2_ic, acc_r, acc_i, 1 + N_hi_r0 + sh, N2, pool, r_lo=r_lo, r_hi=r_hi)

        def convert_L_band_inplace(pr_arr, pi_arr, r_lo, er_arr, ei_arr):
            for k in range(len(pr_arr)):
                lr_k = pr_arr[k]
                mr = len(lr_k)
                if mr == 0:
                    continue
                li_k = pi_arr[k]
                er = 0
                ei = 0
                for j in range(mr):
                    den = CONV_DIV * FACT[r_lo + j + 1]
                    v_r = lr_k[j]
                    v_i = li_k[j]
                    lr_k[j] = -(v_r // den)
                    li_k[j] = -(v_i // den)
                    if v_r % den != 0:
                        er += 1
                    if v_i % den != 0:
                        ei += 1
                er_arr[k] += er
                ei_arr[k] += ei

        # ---- PASS 1: k = 0..4095 (3 disjoint degree bands -> -18 MB peak RSS, zero duplicate work!) ----
        step3 = N2 // 8
        P1_BANDS = [(0, 14), (14, 24), (24, 43)]
        carry_Lr = [[0] * max_r_carry[k] for k in range(N2)]
        carry_Li = [[0] * max_r_carry[k] for k in range(N2)]
        er_p1 = [0] * N2
        ei_p1 = [0] * N2
        pr_p1_pk = [[] for _ in range(8)]
        pi_p1_pk = [[] for _ in range(8)]
        for r_lo, r_hi in P1_BANDS:
            pr_b = [[0] * max(0, min(r_hi, max_r_p1[k]) - r_lo) for k in range(N2)]
            pi_b = [[0] * max(0, min(r_hi, max_r_p1[k]) - r_lo) for k in range(N2)]
            run_pass1(False, pr_b, pi_b, carry_Lr, carry_Li, r_lo, r_hi)
            convert_L_band_inplace(pr_b, pi_b, r_lo, er_p1, ei_p1)
            for ci in range(8):
                a = ci * step3
                b = (ci + 1) * step3
                pr_p1_pk[ci].append(pack_rows_compact(pr_b[a:b]))
                pi_p1_pk[ci].append(pack_rows_compact(pi_b[a:b]))
                pr_b[a:b] = [None] * step3
                pi_b[a:b] = [None] * step3
            del pr_b, pi_b
            gc.collect()
        carry_Lr_pk = pack_rows_compact(carry_Lr)
        carry_Li_pk = pack_rows_compact(carry_Li)
        del carry_Lr, carry_Li
        gc.collect()

        carry_Ur = [[0] * max_r_carry[k] for k in range(N2)]
        carry_Ui = [[0] * max_r_carry[k] for k in range(N2)]
        Ur_p1_pk = [[] for _ in range(8)]
        Ui_p1_pk = [[] for _ in range(8)]
        for r_lo, r_hi in P1_BANDS:
            Ur_b = [[0] * max(0, min(r_hi, max_r_p1[k]) - r_lo) for k in range(N2)]
            Ui_b = [[0] * max(0, min(r_hi, max_r_p1[k]) - r_lo) for k in range(N2)]
            run_pass1(True, Ur_b, Ui_b, carry_Ur, carry_Ui, r_lo, r_hi)
            for ci in range(8):
                a = ci * step3
                b = (ci + 1) * step3
                Ur_p1_pk[ci].append(pack_rows_compact(Ur_b[a:b]))
                Ui_p1_pk[ci].append(pack_rows_compact(Ui_b[a:b]))
                Ur_b[a:b] = [None] * step3
                Ui_b[a:b] = [None] * step3
            del Ur_b, Ui_b
            gc.collect()
        del rho_0a1_r, rho_0a1_i, rho_0a2_r, rho_0a2_i, rho_m1_r, rho_m1_i
        carry_Ur_pk = pack_rows_compact(carry_Ur)
        carry_Ui_pk = pack_rows_compact(carry_Ui)
        del carry_Ur, carry_Ui
        gc.collect()

        # Parallel Stage 3a on Pass 1 (8 streaming futures; workers unpack banded pr/pi and ur/ui directly!)
        t_s3a_1 = time.monotonic_ns()
        s3_futs1 = []
        for ci in range(8):
            a = ci * step3
            b = (ci + 1) * step3
            job = (
                False, a, b, N, N2, P_d0, P_d1, N_hi_d, L0, L4096,
                gr_conv, gi_conv,
                pr_p1_pk[ci], pi_p1_pk[ci], er_p1[a:b], ei_p1[a:b], Ur_p1_pk[ci], Ui_p1_pk[ci],
                rho_raw[a:b], (rho_raw[a - 1] if a > 0 else None),
                d_poly_raw[a:b], (d_poly_raw[a - 1] if a > 0 else None),
                d0_sf_r, d0_sf_i, d0_hsf_r, d0_hsf_i,
                r00_sf_r, r00_sf_i, r00_hsf_r, r00_hsf_i,
                None, None, None, None,
                None, None, None,
            )
            pr_p1_pk[ci] = None
            pi_p1_pk[ci] = None
            Ur_p1_pk[ci] = None
            Ui_p1_pk[ci] = None
            s3_futs1.append((a, pool.submit(_stage3a_chunk_worker, job)))
            del job
        del pr_p1_pk, pi_p1_pk, Ur_p1_pk, Ui_p1_pk, er_p1, ei_p1
        gc.collect()
        s2_tot = 0
        s3_tot = 0
        for a, fut in s3_futs1:
            r_ch, r0d, err_m, c2, c3 = fut.result()
            if err_m is not None:
                return (False, err_m)
            R_bound[a:a + step3] = r_ch
            if r0d is not None:
                R0_div = r0d
            s2_tot += c2
            s3_tot += c3
        del s3_futs1
        gc.collect()
        if verbose:
            print(f"  [Pass 1] total={fmt_ms(t2)}, s3a={fmt_ms(t_s3a_1)} (sub2={s2_tot}, sub3={s3_tot})")

        # ---- PASS 2: k = 4096..8191 (2 disjoint degree bands) ----
        t_p2 = time.monotonic_ns()
        rho_0b_r = [None] * (N_hi_r0 - 1)
        rho_0b_i = [None] * (N_hi_r0 - 1)
        rho_m2_r = [[0] * L_mid for _ in range(B2_0)]
        rho_m2_i = [[0] * L_mid for _ in range(B2_0)]
        for k in range(N2 + 1, N2 + B1):
            row = rho_raw[k]
            L = len(row) // 2
            cr = row[0::2]
            ci = row[1::2]
            if k < N2 + N_hi_r0:
                rho_0b_r[k - N2 - 1] = cr
                rho_0b_i[k - N2 - 1] = ci
            else:
                idx = k - N2 - N_hi_r0
                for b in range(4, L):
                    rho_m2_r[idx][b] = cr[b]
                    rho_m2_i[idx][b] = ci[b]

        pref_r = [0] * (N2 + 1)
        pref_i = [0] * (N2 + 1)
        for m in range(N2):
            row = rho_raw[m]
            L = len(row) // 2
            sr = 0
            si = 0
            for b in range(L):
                w = LCM_INT // (b + 1)
                sr += row[2 * b] * w
                si += row[2 * b + 1] * w
            pref_r[m + 1] = pref_r[m] + sr
            pref_i[m + 1] = pref_i[m] + si

        P2_BANDS = [(0, 14), (14, 37)]
        carry_Lr = unpack_rows_compact(carry_Lr_pk)
        carry_Li = unpack_rows_compact(carry_Li_pk)
        del carry_Lr_pk, carry_Li_pk
        er_p2 = [0] * N2
        ei_p2 = [0] * N2
        pr_p2_pk = [[] for _ in range(8)]
        pi_p2_pk = [[] for _ in range(8)]
        for r_lo, r_hi in P2_BANDS:
            pr_b = []
            pi_b = []
            for k in range(N2):
                ln = max(0, min(r_hi, max_r_p2[k]) - r_lo)
                cr_k = carry_Lr[k]
                ci_k = carry_Li[k]
                sl_r = cr_k[r_lo:min(r_hi, len(cr_k))]
                sl_i = ci_k[r_lo:min(r_hi, len(ci_k))]
                pr_b.append(sl_r + [0] * (ln - len(sl_r)))
                pi_b.append(sl_i + [0] * (ln - len(sl_i)))
            run_pass2(False, pr_b, pi_b, r_lo, r_hi)
            convert_L_band_inplace(pr_b, pi_b, r_lo, er_p2, ei_p2)
            for ci in range(8):
                a = ci * step3
                b = (ci + 1) * step3
                pr_p2_pk[ci].append(pack_rows_compact(pr_b[a:b]))
                pi_p2_pk[ci].append(pack_rows_compact(pi_b[a:b]))
                pr_b[a:b] = [None] * step3
                pi_b[a:b] = [None] * step3
            del pr_b, pi_b
            gc.collect()
        del carry_Lr, carry_Li
        gc.collect()

        carry_Ur = unpack_rows_compact(carry_Ur_pk)
        carry_Ui = unpack_rows_compact(carry_Ui_pk)
        del carry_Ur_pk, carry_Ui_pk
        Ur_p2_pk = [[] for _ in range(8)]
        Ui_p2_pk = [[] for _ in range(8)]
        for r_lo, r_hi in P2_BANDS:
            Ur_b = []
            Ui_b = []
            for k in range(N2):
                ln = max(0, min(r_hi, max_r_p2[k]) - r_lo)
                cr_k = carry_Ur[k]
                ci_k = carry_Ui[k]
                sl_r = cr_k[r_lo:min(r_hi, len(cr_k))]
                sl_i = ci_k[r_lo:min(r_hi, len(ci_k))]
                Ur_b.append(sl_r + [0] * (ln - len(sl_r)))
                Ui_b.append(sl_i + [0] * (ln - len(sl_i)))
            run_pass2(True, Ur_b, Ui_b, r_lo, r_hi)
            for ci in range(8):
                a = ci * step3
                b = (ci + 1) * step3
                Ur_p2_pk[ci].append(pack_rows_compact(Ur_b[a:b]))
                Ui_p2_pk[ci].append(pack_rows_compact(Ui_b[a:b]))
                Ur_b[a:b] = [None] * step3
                Ui_b[a:b] = [None] * step3
            del Ur_b, Ui_b
            gc.collect()
        del carry_Ur, carry_Ui, rho_0b_r, rho_0b_i, rho_m2_r, rho_m2_i, d_hi1_r, d_hi1_i, d_c0_r, d_c0_i
        gc.collect()

        # Parallel Stage 3a on Pass 2 (8 streaming futures; workers unpack pr/pi and ur/ui directly!)
        t_s3a_2 = time.monotonic_ns()
        s3_futs2 = []
        for ci in range(8):
            a = ci * step3
            b = (ci + 1) * step3
            k_a = N2 + a
            k_b = N2 + b
            prev_d_f = d_poly_raw[N2 - 1] if a == 0 else d_poly_raw[a - 1]
            job = (
                True, k_a, k_b, N, N2, P_d0, P_d1, N_hi_d, L0, L4096,
                gr_conv, gi_conv,
                pr_p2_pk[ci], pi_p2_pk[ci], er_p2[a:b], ei_p2[a:b], Ur_p2_pk[ci], Ui_p2_pk[ci],
                rho_raw[k_a:k_b], rho_raw[k_a - 1],
                d_poly_raw[a:b], prev_d_f,
                d0_sf_r, d0_sf_i, d0_hsf_r, d0_hsf_i,
                None, None, r00_hsf_r, r00_hsf_i,
                r4096_sf_r, r4096_sf_i, r4096_hsf_r, r4096_hsf_i,
                rho_raw[a:b], pref_r[a:b], pref_i[a:b],
            )
            pr_p2_pk[ci] = None
            pi_p2_pk[ci] = None
            Ur_p2_pk[ci] = None
            Ui_p2_pk[ci] = None
            s3_futs2.append((k_a, pool.submit(_stage3a_chunk_worker, job)))
            del job
        del pr_p2_pk, pi_p2_pk, Ur_p2_pk, Ui_p2_pk, er_p2, ei_p2, pref_r, pref_i
        gc.collect()
        s2_tot2 = 0
        s3_tot2 = 0
        for k_a, fut in s3_futs2:
            r_ch, _, err_m, c2, c3 = fut.result()
            if err_m is not None:
                return (False, err_m)
            R_bound[k_a:k_a + step3] = r_ch
            s2_tot2 += c2
            s3_tot2 += c3
        del s3_futs2
        if consume:
            cert["d_poly"] = None
            d_poly_raw = None
        gc.collect()
        if verbose:
            print(f"  [Pass 2] total={fmt_ms(t_p2)}, s3a={fmt_ms(t_s3a_2)} (sub2={s2_tot2}, sub3={s3_tot2})")

        if verbose:
            regs = [("1..16", 1, 17), ("17..B0", 17, B0), ("B0..4095", B0, N2),
                    ("4096", N2, N2 + 1), ("4097..4111", N2 + 1, N2 + 16), ("4112..4096+B1", N2 + 16, N2 + B1), ("rest", N2 + B1, N)]
            rstr = ", ".join(f"{nm}={max(R_bound[a:b])}" for nm, a, b in regs)
            print(f"[Stage 2+3a] R0_div={R0_div}/10^20 | {rstr} ({fmt_ms(t2)})")

        # Stage 3b: Comparison majorant E_k >= sup_{I_k} |rho(t) - rho_tilde(t)|
        t4 = time.monotonic_ns()
        E_bound = [0] * N
        if D_bound[0] >= S_RES:
            return (False, "D_bound[0] >= 1")
        E_bound[0] = ceildiv(R0_div * S_RES, S_RES - D_bound[0])

        for k in range(1, 64):
            s_acc = 0
            for m in range(k):
                dm = max(D_bound[k - m], D_bound[k - 1 - m])
                s_acc += ceildiv(dm * E_bound[m], S_RES)
            den = k * S_RES - D_bound[0]
            if den <= 0:
                return (False, f"Cell {k} contraction denominator <= 0")
            E_bound[k] = ceildiv((N * R_bound[k] + s_acc) * S_RES, den)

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
        for b in range(4, n_blk):
            cur_pw = (0, 0) if b == n_blk - 1 else pow_rat_real_iv(N - (b + 1) * BLK, N, one_m_a, S_EF)
            wt_hi = ceildiv((prev_pw[1] - cur_pw[0]) * S_EF, one_m_a[0])
            delta_p1 += ceildiv(E_blk[b] * wt_hi, S_EF)
            prev_pw = cur_pw

        # Exact non-overlapping weights for delta_D: individual cells k=0..63, then blocks b=4..n_blk2-1!
        n_blk2 = N2 // BLK
        delta_D = 0
        for k in range(64):
            rem_pw = pow_rat_real_iv(N2 - k, N, one_m_a, S_EF)
            wt_k_hi = ceildiv(2 * rem_pw[1] * S_EF, N * one_m_a[0])
            delta_D += ceildiv(E_bound[k] * wt_k_hi, S_EF)
        for b in range(4, n_blk2):
            rem_pw = pow_rat_real_iv(N2 - b * BLK, N, one_m_a, S_EF)
            wt_b_hi = ceildiv(2 * BLK * rem_pw[1] * S_EF, N * one_m_a[0])
            delta_D += ceildiv(E_blk[b] * wt_b_hi, S_EF)

        if verbose:
            print(f"[Stage 3b] Majorant OK: E_0={E_bound[0]}/10^20, E_end={E_bound[-1]}/10^20, d|p1|={delta_p1}/10^20, dD={delta_D}/10^20 ({fmt_ms(t4)})")

        # Exact 1-ULP moments for high-deg cells j = 0..16 AND j = 4096 (zero monomial cancellation!)
        M_rho_hi = [exact_poly_moments_ef(rho_raw[j][0::2], rho_raw[j][1::2], 45) for j in range(N_hi_r1)]
        M_rho4096 = exact_poly_moments_ef(rho_4096_r, rho_4096_i, 12)

        # Stage 4: Rigorous upper bound on |p(1)|
        t5 = time.monotonic_ns()
        one_m_g = (iv_sub((S_EF, S_EF), gamma_r), iv_neg(gamma_i))
        neg_g = (iv_neg(gamma_r), iv_neg(gamma_i))
        h1mg = pow_rat_complex_iv(1, N, one_m_g, S_EF)

        chunks = []
        step_c = (N + W_POOL - 1) // W_POOL
        for ci_idx in range(W_POOL):
            j_lo = ci_idx * step_c
            j_hi = min(N, (ci_idx + 1) * step_c)
            if j_lo >= j_hi:
                continue
            sl = [None if (j < N_hi_r1 or j == N2) else rho_raw[j] for j in range(j_lo, j_hi)]
            chunks.append((N, j_lo, j_hi, sl, gamma_r, gamma_i))
        chunk_res = list(pool.map(_stage4_chunk_worker, chunks))
        del chunks

        p1_acc_r = (0, 0)
        p1_acc_i = (0, 0)
        for cr_iv, ci_iv in chunk_res:
            p1_acc_r = iv_add(p1_acc_r, cr_iv)
            p1_acc_i = iv_add(p1_acc_i, ci_iv)

        for j_sp, M_sp in [(j, M_rho_hi[j]) for j in range(N_hi_r1)] + [(N2, M_rho4096)]:
            m = N - j_sp
            mg = pow_rat_complex_iv(m, 1, neg_g, S_EF)
            r_max = 10
            poch = [((S_EF, S_EF), (0, 0))]
            for r in range(1, r_max + 1):
                fac = (iv_add(gamma_r, ((r - 1) * S_EF, (r - 1) * S_EF)), gamma_i)
                nxt = civ_mul(poch[-1], fac, S_EF)
                poch.append((iv_div_int(nxt[0], r * m), iv_div_int(nxt[1], r * m)))
            t_mag = iv_abs_max(poch[r_max][0]) + iv_abs_max(poch[r_max][1])
            tail_j = ceildiv(2 * t_mag * M_rho[j_sp], m * S_CONV) + 10
            sr = (0, 0)
            si = (0, 0)
            for r in range(r_max + 1):
                prod = civ_mul(poch[r], M_sp[r], S_EF)
                sr = iv_add(sr, prod[0])
                si = iv_add(si, prod[1])
            contrib = civ_mul(mg, ((sr[0] - tail_j, sr[1] + tail_j), (si[0] - tail_j, si[1] + tail_j)), S_EF)
            p1_acc_r = iv_add(p1_acc_r, contrib[0])
            p1_acc_i = iv_add(p1_acc_i, contrib[1])

        p1_civ = civ_add(((S_EF, S_EF), (0, 0)), civ_mul(h1mg, (p1_acc_r, p1_acc_i), S_EF))
        p1_tilde_hi_ef = isqrt_ceil(iv_abs_max(p1_civ[0]) ** 2 + iv_abs_max(p1_civ[1]) ** 2)
        p1_upper_res = ceildiv(p1_tilde_hi_ef, EF_PER_RES) + delta_p1

        if verbose:
            print(f"[Stage 4] |p(1)|_upper = {p1_upper_res} / 10^20 ({fmt_ms(t5)})")
        if consume:
            for j in range(N2, N):
                rho_raw[j] = None
            gc.collect()

        # Stage 5: Rigorous lower bound on D = int_0^{1/2} |p(t)| / (1 - t) dt
        t6 = time.monotonic_ns()
        M_rho_max_half = max(M_rho[:N2])
        h1ma = pow_rat_real_iv(1, N, one_m_a, S_EF)

        # 5a: Cell 0 (16 sub-cells) at S_C0 = 10^48
        S_C0 = S_EF * S_EF
        C0_PER_CONV = S_C0 // S_CONV
        gr_c0 = (gamma_r[0] * S_EF, gamma_r[1] * S_EF)
        gi_c0 = (gamma_i[0] * S_EF, gamma_i[1] * S_EF)
        one_m_a_c0 = iv_sub((S_C0, S_C0), gr_c0)
        h1ma_c0 = pow_rat_real_iv(1, N, one_m_a_c0, S_C0)

        q0_r = [(S_C0, S_C0)]
        q0_i = [(0, 0)]
        pden = ((S_C0, S_C0), (0, 0))
        for b in range(L0):
            pden = civ_mul(pden, (iv_sub(((b + 1) * S_C0, (b + 1) * S_C0), gr_c0), iv_neg(gi_c0)), S_C0)
            num_r = (rho_00_r[b] * FACT[b] * C0_PER_CONV) // N
            num_i = (rho_00_i[b] * FACT[b] * C0_PER_CONV) // N
            c_civ = civ_div(((num_r - 1, num_r + 1), (num_i - 1, num_i + 1)), pden, S_C0)
            q0_r.append(c_civ[0])
            q0_i.append(c_civ[1])

        q0_sup_ef = S_EF + ceildiv(M_rho[0] * EF_PER_CONV * S_EF, N * one_m_a[0])
        c0_t3_tail_ef = ceildiv(2 * q0_sup_ef * h1ma[1], N * N * N * one_m_a[0])
        D_cell0_c0_lo = 0
        for sub, nsub, ur, ui, ai, bi in cell_w[0]:
            dr, di = expand_U_in_d(ur, ui, ai, bi)
            sr, si = shift_d_to_s(dr, di)
            ux_r = [0] * 9
            ux_i = [0] * 9
            for j in range(9):
                p_sub = 1
                for r in range(j, -1, -1):
                    fac = BINOM[j][r] * (nsub ** r) * p_sub
                    if (j - r) & 1:
                        ux_r[r] -= sr[j] * fac
                        ux_i[r] -= si[j] * fac
                    else:
                        ux_r[r] += sr[j] * fac
                        ux_i[r] += si[j] * fac
                    p_sub *= sub
            P_lo = [0] * (len(q0_r) + 8)
            P_hi = [0] * (len(q0_r) + 8)
            for j in range(9):
                ur_j = ux_r[j]
                ui_j = ux_i[j]
                for m in range(len(q0_r)):
                    d_iv = iv_sub(iv_div_int(iv_mul_int(q0_r[m], ur_j), S_EF),
                                  iv_div_int(iv_mul_int(q0_i[m], ui_j), S_EF))
                    P_lo[j + m] += d_iv[0]
                    P_hi[j + m] += d_iv[1]
            a0_pw = (0, 0) if sub == 0 else pow_rat_real_iv(sub, nsub, one_m_a_c0, S_C0)
            b0_pw = pow_rat_real_iv(sub + 1, nsub, one_m_a_c0, S_C0)
            Q_lo = [0] * (len(P_lo) + 2)
            Q_hi = [0] * (len(P_lo) + 2)
            for m in range(len(P_lo)):
                Q_lo[m] += P_lo[m]
                Q_hi[m] += P_hi[m]
                Q_lo[m + 1] += P_lo[m] // N
                Q_hi[m + 1] += ceildiv(P_hi[m], N)
                Q_lo[m + 2] += P_lo[m] // (N * N)
                Q_hi[m + 2] += ceildiv(P_hi[m], N * N)
            p_a = a0_pw
            p_b = b0_pw
            sub_lo = 0
            for m in range(len(Q_lo)):
                J_iv = iv_div(iv_sub(p_b, p_a), iv_add((m * S_C0, m * S_C0), one_m_a_c0), S_C0)
                sub_lo += iv_mul((Q_lo[m], Q_hi[m]), J_iv, S_C0)[0]
                if sub > 0:
                    p_a = iv_div_int(iv_mul_int(p_a, sub), nsub)
                p_b = iv_div_int(iv_mul_int(p_b, sub + 1), nsub)
            sub_rnd_c0 = ceildiv(1024 * (nsub ** 8) * q0_sup_ef * S_EF, nsub * S_EF) + 10**6 * S_EF
            D_cell0_c0_lo += iv_mul(h1ma_c0, (sub_lo - sub_rnd_c0, sub_lo - sub_rnd_c0), S_C0)[0]
        D_cell0_lo = (D_cell0_c0_lo // S_EF) - c0_t3_tail_ef

        def int_pow_g(na, da, nb, db, max_r, S_loc=S_EF):
            sc = S_loc // S_EF
            ng_loc = ((neg_g[0][0] * sc, neg_g[0][1] * sc), (neg_g[1][0] * sc, neg_g[1][1] * sc))
            one_m_g_l = (iv_add((S_loc, S_loc), ng_loc[0]), ng_loc[1])
            p_hi = pow_rat_complex_iv(nb, db, one_m_g_l, S_loc)
            p_lo = ((0, 0), (0, 0)) if na == 0 else pow_rat_complex_iv(na, da, one_m_g_l, S_loc)
            out = []
            for r in range(max_r + 1):
                exp_r = (iv_add(((r + 1) * S_loc, (r + 1) * S_loc), ng_loc[0]), ng_loc[1])
                out.append(civ_div(civ_sub(p_hi, p_lo), exp_r, S_loc))
                if r < max_r:
                    p_hi = (iv_div_int(iv_mul_int(p_hi[0], nb), db), iv_div_int(iv_mul_int(p_hi[1], nb), db))
                    if na != 0:
                        p_lo = (iv_div_int(iv_mul_int(p_lo[0], na), da), iv_div_int(iv_mul_int(p_lo[1], na), da))
            return out

        C_ng = [((S_EF, S_EF), (0, 0))]
        for p in range(1, 47):
            fac = (iv_add(gamma_r, ((p - 1) * S_EF, (p - 1) * S_EF)), gamma_i)
            nxt = civ_mul(C_ng[-1], fac, S_EF)
            C_ng.append((iv_div_int(iv_neg(nxt[0]), p), iv_div_int(iv_neg(nxt[1]), p)))

        def exact_self_int(a0_n, b0_n, d_ab, max_p, max_b, S_loc=S_EF):
            sc = S_loc // S_EF
            gr_l = (gamma_r[0] * sc, gamma_r[1] * sc)
            gi_l = (gamma_i[0] * sc, gamma_i[1] * sc)
            J = int_pow_g(a0_n, d_ab, b0_n, d_ab, max_p + max_b + 1, S_loc)
            beta_b = []
            pden = ((S_loc, S_loc), (0, 0))
            for b in range(max_b + 1):
                pden = civ_mul(pden, (iv_sub(((b + 1) * S_loc, (b + 1) * S_loc), gr_l), iv_neg(gi_l)), S_loc)
                beta_b.append(civ_div(((FACT[b] * S_loc, FACT[b] * S_loc), (0, 0)), pden, S_loc))
            return [[civ_mul(beta_b[b], J[p + b + 1], S_loc) for b in range(max_b + 1)] for p in range(max_p + 1)]

        # Precompute signed moments (-1)^q M_rho_hi[j][q] and j-independent W_mom matrices on 4-worker pool!
        Ms_hi = [[((iv_neg(M_rho_hi[j][q][0]), iv_neg(M_rho_hi[j][q][1])) if (q & 1) else M_rho_hi[j][q])
                  for q in range(46)] for j in range(N_hi_r1)]

        def contract_wmom(W_info, j_idx, max_p_use):
            W_mat, t_unit, Rm = W_info
            t_sl = ceildiv(t_unit * M_rho[j_idx], S_CONV) + 10
            Ms_j = Ms_hi[j_idx]
            out = []
            for p in range(max_p_use + 1):
                wp = W_mat[p]
                ar = (0, 0)
                ai_iv = (0, 0)
                for q in range(Rm + 1):
                    prod = civ_mul(wp[q], Ms_j[q], S_EF)
                    ar = iv_add(ar, prod[0])
                    ai_iv = iv_add(ai_iv, prod[1])
                out.append(((ar[0] - t_sl, ar[1] + t_sl), (ai_iv[0] - t_sl, ai_iv[1] + t_sl)))
            return out

        I_xi_sub = []
        for s in range(4):
            ix = []
            p4 = 4
            ps0 = s
            ps1 = s + 1
            for q in range(60):
                num = (ps1 - ps0) * S_EF
                den = p4 * (q + 1)
                ix.append((num // den, ceildiv(num, den)))
                p4 *= 4
                ps0 *= s
                ps1 *= (s + 1)
            I_xi_sub.append(ix)
        I_xi_unit = [(S_EF // (q + 1), ceildiv(S_EF, q + 1)) for q in range(60)]

        # Build ALL 16 (5b) + 28 (5c) j-independent W_mom matrices in parallel (~0.5s total!)
        R_EXP = 6
        M_CUT = 32
        P_NEAR = 5
        wmom_all = []
        for s in range(4):
            for m in range(4, 8):
                wmom_all.append((("sub", m, s), m, I_xi_sub[s], 1, 4, 10, 44))
        for m in range(4, M_CUT):
            p_max_m = 12 if m < 16 else P_NEAR
            Rm_m = 44 if m < 8 else (32 if m < 16 else 24)
            wmom_all.append((("unit", m, 0), m, I_xi_unit, 1, 1, p_max_m, Rm_m))
        wmom_batches = [wmom_all[ci::W_POOL] for ci in range(W_POOL)]
        wmom_res = list(pool.map(_stage5_wmom_worker, [(b, neg_g, C_ng) for b in wmom_batches if b]))
        W_mom_sub = {}
        W_mom_unit = {}
        for grp in wmom_res:
            for key, W_mat, t_unit, Rm in grp:
                if key[0] == "sub":
                    W_mom_sub[(key[1], key[2])] = (W_mat, t_unit, Rm)
                else:
                    W_mom_unit[key[1]] = (W_mat, t_unit, Rm)
        del wmom_all, wmom_res

        # Dispatch ALL 27 exact small-lag double integrals to worker pool (LPT order: m=3 first!)
        S_LOC_J0 = {1: 10**76, 2: 10**90, 3: 10**98}
        S_LOC_HI1 = {1: 10**58, 2: 10**68, 3: 10**76}
        ed_jobs = []
        ed_keys = []
        for m in (3, 2, 1):
            for s in range(4):
                ed_jobs.append((m, s, s + 1, 4, 10, P_r0, S_LOC_J0[m], gamma_r, gamma_i, (rho_00_r, rho_00_i)))
                ed_keys.append(("j0", m, s))
            for s in range(4):
                ed_jobs.append((m, s, s + 1, 4, 10, P_r_hi1, S_LOC_HI1[m], gamma_r, gamma_i, None))
                ed_keys.append(("sub", m, s))
            ed_jobs.append((m, 0, 1, 1, 12, P_r_hi1, S_LOC_HI1[m], gamma_r, gamma_i, None))
            ed_keys.append(("rect", m, 0))
        ed_res = list(pool.map(_exact_double_int_worker, ed_jobs))
        del ed_jobs

        j0_sub_cache = {}
        K_sub_cache = {}
        K_near = [None] * M_CUT
        for key, val in zip(ed_keys, ed_res):
            kind, m, s = key
            if kind == "j0":
                j0_sub_cache[(m, s)] = val
            elif kind == "sub":
                K_sub_cache[(m, s)] = val
            else:
                K_near[m] = val
        del ed_res

        K_self_sub_c0 = [exact_self_int(s, s + 1, 4, 10, P_r_hi1, S_C0) for s in range(4)]
        K_near_0_c0 = exact_self_int(0, 1, 1, 12, P_r_hi1, S_C0)
        K_near[0] = [[(iv_div_int(K_near_0_c0[p][b][0], S_EF), iv_div_int(K_near_0_c0[p][b][1], S_EF))
                      for b in range(24)] for p in range(13)]

        D_1to7_r = (0, 0)
        D_1to7_i = (0, 0)
        for k in range(1, 8):
            for sub, nsub, ur, ui, ai, bi in cell_w[k]:
                dr, di = expand_U_in_d(ur, ui, ai, bi)
                sr, si = shift_d_to_s(dr, di)
                ux_r = [0] * 9
                ux_i = [0] * 9
                for j in range(9):
                    p_sub = 1
                    for r in range(j, -1, -1):
                        fac = BINOM[j][r] * (nsub ** r) * p_sub
                        if (j - r) & 1:
                            ux_r[r] -= sr[j] * fac
                            ux_i[r] -= si[j] * fac
                        else:
                            ux_r[r] += sr[j] * fac
                            ux_i[r] += si[j] * fac
                        p_sub *= sub
                denk = N - k
                f0 = (N * S_EF) // denk
                f1 = (N * S_EF) // (denk * denk)
                f2 = (N * S_EF) // (denk * denk * denk)
                wx_r = [0] * 11
                wx_i = [0] * 11
                for j in range(9):
                    wx_r[j] += (ux_r[j] * f0) // S_EF
                    wx_i[j] += (ux_i[j] * f0) // S_EF
                    wx_r[j + 1] += (ux_r[j] * f1) // S_EF
                    wx_i[j + 1] += (ux_i[j] * f1) // S_EF
                    wx_r[j + 2] += (ux_r[j] * f2) // S_EF
                    wx_i[j + 2] += (ux_i[j] * f2) // S_EF
                w_rad = 10**8
                w_civs = [((wx_r[p] - w_rad, wx_r[p] + w_rad), (wx_i[p] - w_rad, wx_i[p] + w_rad)) for p in range(11)]
                Jk = int_pow_g(4 * k + sub, 4, 4 * k + sub + 1, 4, 10)
                for p in range(11):
                    ar = (0, 0)
                    ai_iv = (0, 0)
                    kp = 1
                    for c in range(p, -1, -1):
                        fac = BINOM[p][c] * kp
                        if (p - c) & 1:
                            fac = -fac
                        ar = iv_add(ar, iv_mul_int(Jk[c][0], fac))
                        ai_iv = iv_add(ai_iv, iv_mul_int(Jk[c][1], fac))
                        kp *= k
                    prod = civ_mul(w_civs[p], (ar, ai_iv), S_EF)
                    D_1to7_r = iv_add(D_1to7_r, prod[0])
                    D_1to7_i = iv_add(D_1to7_i, prod[1])
                rho_sub_r = (0, 0)
                rho_sub_i = (0, 0)
                for j in range(k + 1):
                    m = k - j
                    if m >= 4:
                        v_vec = contract_wmom(W_mom_sub[(m, sub)], j, 10)
                        for p in range(11):
                            prod = civ_mul(w_civs[p], v_vec[p], S_EF)
                            rho_sub_r = iv_add(rho_sub_r, prod[0])
                            rho_sub_i = iv_add(rho_sub_i, prod[1])
                    elif j == 0:
                        v0 = j0_sub_cache[(m, sub)]
                        for p in range(11):
                            prod = civ_mul(w_civs[p], v0[p], S_EF)
                            rho_sub_r = iv_add(rho_sub_r, prod[0])
                            rho_sub_i = iv_add(rho_sub_i, prod[1])
                    elif m == 0:
                        K_s0 = K_self_sub_c0[sub]
                        row_j = rho_raw[j]
                        Lj = len(row_j) // 2
                        for p in range(11):
                            sr_l = (0, 0)
                            si_l = (0, 0)
                            for b in range(Lj):
                                rr = row_j[2 * b]
                                ri = row_j[2 * b + 1]
                                kr, ki = K_s0[p][b]
                                sr_l = iv_add(sr_l, iv_div_int(iv_sub(iv_mul_int(kr, rr), iv_mul_int(ki, ri)), S_CONV))
                                si_l = iv_add(si_l, iv_div_int(iv_add(iv_mul_int(kr, ri), iv_mul_int(ki, rr)), S_CONV))
                            prod = civ_mul(w_civs[p], (iv_div_int(sr_l, S_EF), iv_div_int(si_l, S_EF)), S_EF)
                            rho_sub_r = iv_add(rho_sub_r, prod[0])
                            rho_sub_i = iv_add(rho_sub_i, prod[1])
                    else:
                        K_mat = K_sub_cache[(m, sub)]
                        row_j = rho_raw[j]
                        Lj = len(row_j) // 2
                        for p in range(11):
                            sr_iv = (0, 0)
                            si_iv = (0, 0)
                            for b in range(Lj):
                                rr = row_j[2 * b]
                                ri = row_j[2 * b + 1]
                                kr, ki = K_mat[p][b]
                                sr_iv = iv_add(sr_iv, iv_div_int(iv_sub(iv_mul_int(kr, rr), iv_mul_int(ki, ri)), S_CONV))
                                si_iv = iv_add(si_iv, iv_div_int(iv_add(iv_mul_int(kr, ri), iv_mul_int(ki, rr)), S_CONV))
                            prod = civ_mul(w_civs[p], (sr_iv, si_iv), S_EF)
                            rho_sub_r = iv_add(rho_sub_r, prod[0])
                            rho_sub_i = iv_add(rho_sub_i, prod[1])
                D_1to7_r = iv_add(D_1to7_r, iv_div_int(rho_sub_r, N))
                D_1to7_i = iv_add(D_1to7_i, iv_div_int(rho_sub_i, N))

        p_int_1to7_hi = ceildiv(pow_rat_real_iv(8, N, one_m_a, S_EF)[1] * S_EF, one_m_a[0])
        p_int_1to7_hi += ceildiv(max(M_rho[:8]) * EF_PER_CONV * 8 * p_int_1to7_hi, N * S_EF)
        tail_1to7_ef = ceildiv(2 * p_int_1to7_hi, N * N * N)
        D_1to7_lo = civ_mul(h1mg, (D_1to7_r, D_1to7_i), S_EF)[0][0] - tail_1to7_ef
        del K_sub_cache, j0_sub_cache, K_self_sub_c0, W_mom_sub, I_xi_sub

        # 5c: Parallel t_base + weights (cells 8..4095), parallel V_r (m=32..4095), parallel K_near (m=4..31), parallel far!
        mcut_pw_hi = pow_rat_real_iv(M_CUT, N, one_m_a, S_EF)[1]
        near_ker_hi = ceildiv(mcut_pw_hi * S_EF, one_m_a[0])

        tb_jobs = []
        n_tb = N2 - 8
        step_tb = (n_tb + W_POOL - 1) // W_POOL
        for ci in range(W_POOL):
            a = 8 + ci * step_tb
            b = min(N2, a + step_tb)
            if a >= b:
                continue
            w_sl = [cell_w[k][0] for k in range(a, b)]
            mw_sl = [max(M_rho[max(0, k - M_CUT + 1):k + 1]) for k in range(a, b)]
            tb_jobs.append((a, b, N, R_EXP, P_NEAR, M_CUT, w_sl, mw_sl, near_ker_hi, neg_g, C_ng))
        tb_res = list(pool.map(_stage5_tbase_worker, tb_jobs))
        del tb_jobs, cell_w
        gc.collect()

        Wp_r = [[0] * N2 for _ in range(R_EXP + 1)]
        Wp_i = [[0] * N2 for _ in range(R_EXP + 1)]
        Wxi_r = [[0] * N2 for _ in range(P_NEAR + 1)]
        Wxi_i = [[0] * N2 for _ in range(P_NEAR + 1)]
        Wxi_hi = {}
        w_trunc_ef_num = 0
        t_base_r = (0, 0)
        t_base_i = (0, 0)
        for a, b, wpr, wpi, wxr, wxi, wxh, wt_n, tbr, tbi in tb_res:
            for p in range(R_EXP + 1):
                Wp_r[p][a:b] = wpr[p]
                Wp_i[p][a:b] = wpi[p]
            for p in range(P_NEAR + 1):
                Wxi_r[p][a:b] = wxr[p]
                Wxi_i[p][a:b] = wxi[p]
            Wxi_hi.update(wxh)
            w_trunc_ef_num += wt_n
            t_base_r = iv_add(t_base_r, tbr)
            t_base_i = iv_add(t_base_i, tbi)
        del tb_res
        w_trunc_ef = ceildiv(w_trunc_ef_num, N * S_EF)

        # Parallel Case 1a+1b (j in 0..16) BEFORE closing pool (~0.4s instead of 2.5s!)
        nh_jobs = []
        K_near_123 = {1: K_near[1], 2: K_near[2], 3: K_near[3]}
        Wxi_r_hi_sl = [Wxi_r[p][:N_hi_r1 + M_CUT] for p in range(P_NEAR + 1)]
        Wxi_i_hi_sl = [Wxi_i[p][:N_hi_r1 + M_CUT] for p in range(P_NEAR + 1)]
        for ci in range(W_POOL):
            jl = [j for j in range(ci, N_hi_r1, W_POOL)]
            if jl:
                nh_jobs.append((
                    jl, N2, M_CUT, P_NEAR,
                    [rho_raw[j] for j in jl], [M_rho[j] for j in jl], [Ms_hi[j] for j in jl],
                    W_mom_unit, K_near_0_c0, K_near_123, Wxi_hi, Wxi_r_hi_sl, Wxi_i_hi_sl,
                ))
        nh_res = list(pool.map(_stage5_near_hi_worker, nh_jobs))
        near_r = (0, 0)
        near_i = (0, 0)
        for nr_c, ni_c in nh_res:
            near_r = iv_add(near_r, nr_c)
            near_i = iv_add(near_i, ni_c)
        del nh_jobs, nh_res, W_mom_unit, K_near_0_c0, K_near_123, Wxi_hi, Ms_hi, M_rho_hi, Wxi_r_hi_sl, Wxi_i_hi_sl

        # Parallel V_r_lo/hi for m = M_CUT..N2-1
        vr_jobs = []
        n_vr = N2 - M_CUT
        step_vr = (n_vr + W_POOL - 1) // W_POOL
        for ci in range(W_POOL):
            a = M_CUT + ci * step_vr
            b = min(N2, a + step_vr)
            if a < b:
                vr_jobs.append((a, b, R_EXP, neg_g, C_ng))
        vr_res = list(pool.map(_stage5_vr_worker, vr_jobs))
        del vr_jobs
        V_r_lo = [[0] * N2 for _ in range(R_EXP + 1)]
        V_r_hi = [[0] * N2 for _ in range(R_EXP + 1)]
        V_i_lo = [[0] * N2 for _ in range(R_EXP + 1)]
        V_i_hi = [[0] * N2 for _ in range(R_EXP + 1)]
        for a, b, vrl, vrh, vil, vih in vr_res:
            for r in range(R_EXP + 1):
                V_r_lo[r][a:b] = vrl[r]
                V_r_hi[r][a:b] = vrh[r]
                V_i_lo[r][a:b] = vil[r]
                V_i_hi[r][a:b] = vih[r]
        del vr_res

        # Far moments Q_r, Q_i with precomputed W_Q[q][b] table (50x faster!)
        W_Q = [[0] * L0 for _ in range(R_EXP + 1)]
        for q in range(R_EXP + 1):
            for b in range(L0):
                w_num = 0
                for c in range(q + 1):
                    term = BINOM[q][c] * (1 << c) * (LCM_INT // (b + c + 1))
                    w_num = (w_num - term) if (c & 1) else (w_num + term)
                W_Q[q][b] = w_num
        Q_r = [[0] * N2 for _ in range(R_EXP + 1)]
        Q_i = [[0] * N2 for _ in range(R_EXP + 1)]
        for j in range(N2):
            row = rho_raw[j]
            L = len(row) // 2
            for q in range(R_EXP + 1):
                wq = W_Q[q]
                sr = 0
                si = 0
                for b in range(L):
                    w_num = wq[b]
                    sr += row[2 * b] * w_num
                    si += row[2 * b + 1] * w_num
                den_q = LCM_INT << q
                Q_r[q][j] = sr // den_q
                Q_i[q][j] = si // den_q

        S_C2 = S_CONV * S_CONV
        far_r = (0, 0)
        far_i = (0, 0)
        max_w = max(max(abs(x) for x in Wp_r[p]) + max(abs(x) for x in Wp_i[p]) for p in range(R_EXP + 1))
        max_q = max(max(abs(x) for x in Q_r[q]) + max(abs(x) for x in Q_i[q]) for q in range(R_EXP + 1))
        nb_far = safe_nbytes_1d((4 << R_EXP) * max_w, max_q, N2)

        pW_r = [pack_signed(Wp_r[p], nb_far) for p in range(R_EXP + 1)]
        pW_i = [pack_signed(Wp_i[p], nb_far) for p in range(R_EXP + 1)]
        pW_s = [pW_r[p] + pW_i[p] for p in range(R_EXP + 1)]
        del Wp_r, Wp_i
        pQ_r = [pack_signed(Q_r[q][::-1], nb_far) for q in range(R_EXP + 1)]
        pQ_i = [pack_signed(Q_i[q][::-1], nb_far) for q in range(R_EXP + 1)]
        pQ_s = [pQ_r[q] + pQ_i[q] for q in range(R_EXP + 1)]
        del Q_r, Q_i

        far_pairs = []
        far_meta = []
        for r in range(R_EXP + 1):
            for p in range(r + 1):
                q = r - p
                far_pairs.append((pW_r[p], pQ_r[q]))
                far_pairs.append((pW_i[p], pQ_i[q]))
                far_pairs.append((pW_s[p], pQ_s[q]))
                far_meta.append((r, BINOM[r][p]))
        far_prods = list(pool.map(_mul_pair, far_pairs))
        del pW_r, pW_i, pW_s, pQ_r, pQ_i, pQ_s, far_pairs

        big_far_r = [0] * (R_EXP + 1)
        big_far_i = [0] * (R_EXP + 1)
        for idx, (r, c_rp) in enumerate(far_meta):
            rr = far_prods[3 * idx]
            ii = far_prods[3 * idx + 1]
            ss = far_prods[3 * idx + 2]
            big_far_r[r] += c_rp * (rr - ii)
            big_far_i[r] += c_rp * (ss - rr - ii)
        del far_prods

        i0_far = N2 - 1 + M_CUT
        i1_far = 2 * N2 - 1
        for r in range(R_EXP + 1):
            xr_sl = unpack_signed(big_far_r[r], 2 * N2 - 1, nb_far)[i0_far:i1_far]
            xi_sl = unpack_signed(big_far_i[r], 2 * N2 - 1, nb_far)[i0_far:i1_far]
            big_far_r[r] = 0
            big_far_i[r] = 0
            vr_lo_r = V_r_lo[r]
            vr_hi_r = V_r_hi[r]
            vi_lo_r = V_i_lo[r]
            vi_hi_r = V_i_hi[r]
            for m in range(M_CUT, N2):
                dm = m - M_CUT
                xr = xr_sl[dm]
                xi_v = xi_sl[dm]
                vr_iv = (vr_lo_r[m], vr_hi_r[m])
                vi_iv = (vi_lo_r[m], vi_hi_r[m])
                far_r = iv_add(far_r, iv_div_int(iv_sub(iv_mul_int(vr_iv, xr), iv_mul_int(vi_iv, xi_v)), S_C2))
                far_i = iv_add(far_i, iv_div_int(iv_add(iv_mul_int(vr_iv, xi_v), iv_mul_int(vi_iv, xr)), S_C2))
            V_r_lo[r] = None
            V_r_hi[r] = None
            V_i_lo[r] = None
            V_i_hi[r] = None
        del V_r_lo, V_r_hi, V_i_lo, V_i_hi, big_far_r, big_far_i
        gc.collect()

        # Parallel K_near[4..M_CUT-1] built AFTER far arrays are freed (-12 MB Stage 5 peak RSS!)
        kn_batches = [[m for m in range(4 + ci, M_CUT, W_POOL)] for ci in range(W_POOL)]
        kn_res = list(pool.map(_stage5_knear_worker, [(ml, P_NEAR, neg_g, C_ng) for ml in kn_batches if ml]))
        for grp in kn_res:
            for m, kmat in grp:
                K_near[m] = kmat
        del kn_res

    # Pool closed cleanly! Now run fast near sums
    c_tail_mag = iv_abs_max(C_ng[R_EXP + 1][0]) + iv_abs_max(C_ng[R_EXP + 1][1])
    sum_mrho_half = sum(M_rho[:N2])
    far_tail_ef = ceildiv(
        ceildiv(3 * c_tail_mag * sum_mrho_half, N * R_EXP * ((M_CUT - 1) ** R_EXP) * S_CONV) * h1ma[1],
        S_EF,
    )
    far_rnd_ef = ceildiv(16 * (sum_mrho_half + N2 * S_CONV) * EF_PER_CONV, N * S_CONV)

    # Case 2b: Fast C-level sum(map(_MUL, ...)) for near bulk lags m = 0..M_CUT-1 (j >= 24, b = 0..3)
    rb_cols_r = [[0] * N_hi_r0 + [rho_raw[N_hi_r0 + j][2 * b] for j in range(n_b0)] for b in range(4)]
    rb_cols_i = [[0] * N_hi_r0 + [rho_raw[N_hi_r0 + j][2 * b + 1] for j in range(n_b0)] for b in range(4)]
    rb_cols_s = [[rb_cols_r[b][j] + rb_cols_i[b][j] for j in range(N2)] for b in range(4)]
    wx_cols_s = [[Wxi_r[p][k] + Wxi_i[p][k] for k in range(N2)] for p in range(P_NEAR + 1)]

    for p in range(P_NEAR + 1):
        wr_p = Wxi_r[p]
        wi_p = Wxi_i[p]
        ws_p = wx_cols_s[p]
        for b in range(4):
            rr_b = rb_cols_r[b]
            ri_b = rb_cols_i[b]
            rs_b = rb_cols_s[b]
            for m in range(M_CUT):
                sl_w_r = wr_p[m:]
                sl_w_i = wi_p[m:]
                sl_w_s = ws_p[m:]
                nlen = N2 - m
                rr = sum(map(_MUL, sl_w_r, rr_b[:nlen]))
                ii = sum(map(_MUL, sl_w_i, ri_b[:nlen]))
                ss = sum(map(_MUL, sl_w_s, rs_b[:nlen]))
                xr = rr - ii
                xi_v = ss - rr - ii
                kr, ki = K_near[m][p][b]
                near_r = iv_add(near_r, iv_div_int(iv_sub(iv_mul_int(kr, xr), iv_mul_int(ki, xi_v)), S_C2))
                near_i = iv_add(near_i, iv_div_int(iv_add(iv_mul_int(kr, xi_v), iv_mul_int(ki, xr)), S_C2))

    # Case 2c: j in 17..23 (deg 23, pure-int acc) + j in 24..B0-1 (b=4..10, C-level sum(map(_MUL, ...))!)
    xr_acc = [[[0] * 24 for _ in range(P_NEAR + 1)] for _ in range(M_CUT)]
    xi_acc = [[[0] * 24 for _ in range(P_NEAR + 1)] for _ in range(M_CUT)]
    for j in range(N_hi_r1, N_hi_r0):
        row_j = rho_raw[j]
        Lj = len(row_j) // 2
        for k in range(j, min(N2, j + M_CUT)):
            m = k - j
            xrm = xr_acc[m]
            xim = xi_acc[m]
            for p in range(P_NEAR + 1):
                wr_p = Wxi_r[p][k]
                wi_p = Wxi_i[p][k]
                xrmp = xrm[p]
                ximp = xim[p]
                for b in range(Lj):
                    rr = row_j[2 * b]
                    ri = row_j[2 * b + 1]
                    xrmp[b] += wr_p * rr - wi_p * ri
                    ximp[b] += wr_p * ri + wi_p * rr
    for m in range(M_CUT):
        K_mat = K_near[m]
        for p in range(P_NEAR + 1):
            for b in range(24):
                xr = xr_acc[m][p][b]
                xi_v = xi_acc[m][p][b]
                if xr != 0 or xi_v != 0:
                    kr, ki = K_mat[p][b]
                    near_r = iv_add(near_r, iv_div_int(iv_sub(iv_mul_int(kr, xr), iv_mul_int(ki, xi_v)), S_C2))
                    near_i = iv_add(near_i, iv_div_int(iv_add(iv_mul_int(kr, xi_v), iv_mul_int(ki, xr)), S_C2))

    # Fast C-level sum(map(_MUL, ...)) for j in 24..B0-1, b = 4..L_mid-1
    n_m1 = B0 - N_hi_r0
    rm_cols_r = [[rho_raw[N_hi_r0 + j][2 * b] for j in range(n_m1)] for b in range(4, L_mid)]
    rm_cols_i = [[rho_raw[N_hi_r0 + j][2 * b + 1] for j in range(n_m1)] for b in range(4, L_mid)]
    rm_cols_s = [[rm_cols_r[bi][j] + rm_cols_i[bi][j] for j in range(n_m1)] for bi in range(L_mid - 4)]
    for p in range(P_NEAR + 1):
        wr_p = Wxi_r[p]
        wi_p = Wxi_i[p]
        ws_p = wx_cols_s[p]
        for bi in range(L_mid - 4):
            b = 4 + bi
            rr_b = rm_cols_r[bi]
            ri_b = rm_cols_i[bi]
            rs_b = rm_cols_s[bi]
            for m in range(M_CUT):
                k0 = N_hi_r0 + m
                nlen = min(n_m1, N2 - k0)
                if nlen <= 0:
                    continue
                rr = sum(map(_MUL, wr_p[k0:k0 + nlen], rr_b[:nlen]))
                ii = sum(map(_MUL, wi_p[k0:k0 + nlen], ri_b[:nlen]))
                ss = sum(map(_MUL, ws_p[k0:k0 + nlen], rs_b[:nlen]))
                xr = rr - ii
                xi_v = ss - rr - ii
                kr, ki = K_near[m][p][b]
                near_r = iv_add(near_r, iv_div_int(iv_sub(iv_mul_int(kr, xr), iv_mul_int(ki, xi_v)), S_C2))
                near_i = iv_add(near_i, iv_div_int(iv_add(iv_mul_int(kr, xi_v), iv_mul_int(ki, xr)), S_C2))

    # Explicit 5-term 1/(1-t) Taylor remainder on cells 8..4095: <= 2 / N^5 * int_0^{1/2} |p_tilde| dt
    half_pw_hi = pow_rat_real_iv(1, 2, one_m_a, S_EF)[1]
    p_int_half_hi = ceildiv(half_pw_hi * S_EF, one_m_a[0])
    p_int_half_hi += ceildiv(M_rho_max_half * EF_PER_CONV * p_int_half_hi, 2 * S_EF)
    taylor5_tail_ef = ceildiv(2 * p_int_half_hi, N * N * N * N * N)

    rho_tot_r = iv_div_int(iv_add(near_r, far_r), N)
    rho_tot_i = iv_div_int(iv_add(near_i, far_i), N)
    tot_8_r = iv_add(t_base_r, rho_tot_r)
    tot_8_i = iv_add(t_base_i, rho_tot_i)
    D_8to4095_lo = (civ_mul(h1mg, (tot_8_r, tot_8_i), S_EF)[0][0]
                    - far_tail_ef - far_rnd_ef - w_trunc_ef - taylor5_tail_ef)

    D_tilde_lo_ef = D_cell0_lo + D_1to7_lo + D_8to4095_lo
    D_lower_res = (D_tilde_lo_ef // EF_PER_RES) - delta_D

    if verbose:
        print(f"[Stage 5] D_lower = {D_lower_res} / 10^20 (cell0={D_cell0_lo // EF_PER_RES}, 1..7={D_1to7_lo // EF_PER_RES}, "
              f"8..4095={D_8to4095_lo // EF_PER_RES}, far_tail={far_tail_ef // EF_PER_RES}, "
              f"w_trunc={w_trunc_ef // EF_PER_RES}, t5={taylor5_tail_ef // EF_PER_RES}) ({fmt_ms(t6)})")

    ok, msg = check_final_inequality(p1_upper_res, D_lower_res, T_num, T_den)
    if verbose and ok:
        F_upper_15 = ceildiv(p1_upper_res * 10**15, D_lower_res)
        T_15 = (T_num * 10**15) // T_den
        margin_15 = T_15 - F_upper_15
        print(f"[Stage 6] F_upper = 0.{F_upper_15:015d} vs T = 0.{T_15:015d} (margin = {margin_15} / 10^15, elapsed = {fmt_ms(t0)})")
    return (ok, msg, p1_upper_res, D_lower_res)


# ============================================================================
# AST Zero-Float Audit + 13 Planted-Error Negative Controls (Zero Deepcopy!)
# ============================================================================

def ast_zero_float_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=filepath)
    float_lits = 0
    float_calls = 0
    assert_nodes = 0
    banned_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex", "round"):
            float_calls += 1
        elif isinstance(node, ast.Assert):
            assert_nodes += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".", 1)[0] in ("math", "cmath", "numpy", "scipy", "mpmath", "decimal"):
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".", 1)[0] in ("math", "cmath", "numpy", "scipy", "mpmath", "decimal"):
                banned_imports += 1
    del tree, src
    gc.collect()
    return (float_lits, float_calls, assert_nodes, banned_imports)


def run_negative_controls(cert, p1_upper_res, D_lower_res):
    refused = 0
    total = 0

    def check_ctrl(name, mutate, restore):
        nonlocal refused, total
        total += 1
        mutate()
        try:
            res = verify_certificate(cert, verbose=False)
            ok, msg = res[0], res[1]
        finally:
            restore()
        if not ok:
            refused += 1
            print(f"  [NEG CONTROL REFUSED] {name}: {msg}")
        else:
            print(f"  [NEG CONTROL FAILED TO REFUSE!] {name}: {msg}")

    old_T = cert["T_num"]
    check_ctrl(
        "1. |s(0)| > T (T below |gamma|)",
        lambda: cert.__setitem__("T_num", old_T - 100),
        lambda: cert.__setitem__("T_num", old_T),
    )

    old_gr = cert["gamma"][0]
    check_ctrl(
        "2. Re(gamma) <= 0",
        lambda: cert["gamma"].__setitem__(0, -1000),
        lambda: cert["gamma"].__setitem__(0, old_gr),
    )

    old_d00 = cert["d_poly"][0][0]
    check_ctrl(
        "3. d(0) != 0",
        lambda: cert["d_poly"][0].__setitem__(0, 1),
        lambda: cert["d_poly"][0].__setitem__(0, old_d00),
    )

    old_d10 = cert["d_poly"][1][0]
    check_ctrl(
        "4. d_poly discontinuity at k=1",
        lambda: cert["d_poly"][1].__setitem__(0, old_d10 + 1),
        lambda: cert["d_poly"][1].__setitem__(0, old_d10),
    )

    old_c100_1 = cert["d_poly"][100][2]
    old_c100_2 = cert["d_poly"][100][4]

    def mut5():
        cert["d_poly"][100][2] -= 10**12
        cert["d_poly"][100][4] += 10**12

    def rst5():
        cert["d_poly"][100][2] = old_c100_1
        cert["d_poly"][100][4] = old_c100_2

    check_ctrl("5. |s(t)| > T on interior cell 100", mut5, rst5)

    c2000 = cert["d_poly"][2000]
    old_c2000 = list(c2000)

    def mut6():
        gr0, gi0 = cert["gamma"][0], cert["gamma"][1]
        zt_r = (-9 * gr0) // 10
        zt_i = (-9 * gi0) // 10
        s0_r = gr0 - c2000[0]
        s0_i = gi0 - c2000[1]
        del_r = zt_r - s0_r
        del_i = zt_i - s0_i
        c2000[2] -= 4 * del_r
        c2000[4] += 4 * del_r
        c2000[3] -= 4 * del_i
        c2000[5] += 4 * del_i

    def rst6():
        c2000[:] = old_c2000

    check_ctrl("6. Contraction |d(t)| >= 1 on cell 2000", mut6, rst6)

    old_u100 = (cert["u_weights"][100][3], cert["u_weights"][100][4])

    def mut7():
        cert["u_weights"][100][3] = S_U + 1
        cert["u_weights"][100][4] = 0

    def rst7():
        cert["u_weights"][100][3], cert["u_weights"][100][4] = old_u100

    check_ctrl("7. |u_k| > 1 unit-modulus violation", mut7, rst7)

    old_a100 = cert["u_weights"][100][5]
    check_ctrl(
        "8. |theta| > 2 phase bound violation",
        lambda: cert["u_weights"][100].__setitem__(5, 5 * S_U),
        lambda: cert["u_weights"][100].__setitem__(5, old_a100),
    )

    old_sub0 = cert["u_weights"][0][1]
    check_ctrl(
        "9. Non-partitioning u_weights sub-cells",
        lambda: cert["u_weights"][0].__setitem__(1, 1),
        lambda: cert["u_weights"][0].__setitem__(1, old_sub0),
    )

    old_r00 = cert["rho"][0][0]
    check_ctrl(
        "10. Corrupted rho[0] (R0_div >= 1)",
        lambda: cert["rho"][0].__setitem__(0, old_r00 + 10**18),
        lambda: cert["rho"][0].__setitem__(0, old_r00),
    )

    old_r0_row = cert["rho"][0]
    check_ctrl(
        "11. Bad rho[0] degree/length",
        lambda: cert["rho"].__setitem__(0, old_r0_row[:20]),
        lambda: cert["rho"].__setitem__(0, old_r0_row),
    )

    total += 1
    F_sub_num = ceildiv(p1_upper_res * cert["T_den"], D_lower_res) - 1
    ok12, msg12 = check_final_inequality(p1_upper_res, D_lower_res, F_sub_num, cert["T_den"])
    if not ok12:
        refused += 1
        print(f"  [NEG CONTROL REFUSED] 12. Stage 6 T below F_upper: {msg12}")
    else:
        print(f"  [NEG CONTROL FAILED TO REFUSE!] 12. Stage 6 T below F_upper: {msg12}")

    total += 1
    ok13, msg13 = check_final_inequality(p1_upper_res, 0, cert["T_num"], cert["T_den"])
    if not ok13:
        refused += 1
        print(f"  [NEG CONTROL REFUSED] 13. Stage 6 D_lower <= 0: {msg13}")
    else:
        print(f"  [NEG CONTROL FAILED TO REFUSE!] 13. Stage 6 D_lower <= 0: {msg13}")

    return (refused, total)


def main():
    t_all = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "certificate.json.gz")
    if not os.path.exists(cert_path):
        fail("Certificate file not found: " + cert_path)

    with open(cert_path, "rb") as fb:
        cert_sha = hashlib.sha256(fb.read()).hexdigest()
    print(f"Certificate: {os.path.basename(cert_path)}  SHA-256: {cert_sha}")

    with ProcessPoolExecutor(max_workers=1) as ast_pool:
        fl, fc, an, bi = ast_pool.submit(ast_zero_float_audit, os.path.abspath(__file__)).result()
    print(f"AST Audit: float_literals={fl}, float_calls={fc}, asserts={an}, banned_imports={bi}")
    if fl != 0 or fc != 0 or an != 0 or bi != 0:
        fail("AST zero-float / zero-assert audit failed")

    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = json.load(f)
    gc.collect()

    res = verify_certificate(cert, verbose=True, consume=True)
    ok, msg = res[0], res[1]
    if not ok:
        fail(msg)
    p1_upper_res, D_lower_res = res[2], res[3]
    print("PASS:", msg)
    del cert
    gc.collect()

    if "--skip-controls" not in sys.argv:
        print("\nRunning 13 planted-error negative controls...")
        with gzip.open(cert_path, "rt", encoding="utf-8") as f:
            cert = json.load(f)
        refused, total = run_negative_controls(cert, p1_upper_res, D_lower_res)
        print(f"Negative controls refused: {refused}/{total}")
        if refused != total:
            fail(f"Only {refused}/{total} negative controls refused")

    print(f"\nALL CHECKS PASSED in {fmt_ms(t_all)}")


if __name__ == "__main__":
    main()
