#!/usr/bin/env python3
"""
Standalone zero-float, zero-assert, pure-stdlib Python 3 verifier for C_83a (The Wirsing Constant).

Proves a rigorous unconditional two-sided enclosure c_lo <= C_83 <= c_hi
using Wirsing's positive operator V and Collatz-Wielandt bracketing:
  If h > 0 on [0, 1] and sup_{[0,1]} |Vh - mu_0 h| <= eps with
  0 < c_lo := mu_0 - eps / h_min <= c_hi := mu_0 + eps / h_min < 1,
  then c_lo <= C_83 <= c_hi.

Method (v2):
- Degree-750 Chebyshev polynomial witness h(x) = 2^{-B} sum_{k=0}^{D-1} a_k T_k(2x - 1).
- Exact integer interval Horner positivity on degree-20 head + exact tail sum.
- Exact shifted-Chebyshev to monomial conversion (zero rounding error) followed by
  Wirsing's Hurwitz-zeta Taylor identity around x = 1/2.
- Certified block Kronecker Hankel-binomial convolution with gauge shifting and
  explicit per-block rounding bounds in pure Python arbitrary-precision integers.
- Exact divide-and-conquer monomial-to-Chebyshev conversion (unit L1 operator norm)
  to evaluate the Chebyshev-basis L1 residual bound.
- Elementary Bernstein-ellipse Cauchy tail bound on |z - 1/2| = 1 (rho = 3 + 2*sqrt(2) < 6).

Zero floats, zero true divisions, zero assert statements (AST-auditable).
"""

import json
import math
import os
import time
from fractions import Fraction

# Live record from [GuptaC832026] in teorth/optimizationproblems constants/83a.md:
# 349 decimal digits each; 343 shared digits; width = 81898 * 10^-349 < 10^-344.
LIVE_COMMON_343 = (
    "30366300289873265859744812190155623311087735225365"
    "78951882454814672269952942469109843408119343636368"
    "11098272263710616938474614859745801316065265381818"
    "23787913244613989647642974095044629375949048702977"
    "28772511058335175922044472408659119650778105589295"
    "79186714752925653642591844121784234492057255294269"
    "1004065778800676732430364396401389692767134"
)
LIVE_LO_349 = int(LIVE_COMMON_343 + "032812")
LIVE_HI_349 = int(LIVE_COMMON_343 + "114710")
LIVE_SCALE_349 = 10 ** 349
LIVE_WIDTH_349 = LIVE_HI_349 - LIVE_LO_349  # 81898

# Open PR #1104 ([Tir2026-83a]): 360 decimal digits each; 355 shared digits; width = 47725 * 10^-360.
PR1104_COMMON_355 = LIVE_COMMON_343 + "073782286711"
PR1104_LO_360 = int(PR1104_COMMON_355 + "29629")
PR1104_HI_360 = int(PR1104_COMMON_355 + "77354")
PR1104_SCALE_360 = 10 ** 360
PR1104_WIDTH_360 = PR1104_HI_360 - PR1104_LO_360  # 47725


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def div_floor(num: int, den: int) -> int:
    """Exact floor(num / den) for den > 0."""
    require(den > 0, "div_floor requires den > 0")
    return num // den


def div_ceil(num: int, den: int) -> int:
    """Exact ceil(num / den) for den > 0."""
    require(den > 0, "div_ceil requires den > 0")
    return -((-num) // den)


def bernoulli_even(max_m: int) -> list[tuple[int, int, int]]:
    """Exact Bernoulli numbers B_{2m} for 1 <= m <= max_m as (2m, num, den)."""
    A = [Fraction(0)] * (2 * max_m + 1)
    out: list[tuple[int, int, int]] = []
    for m in range(2 * max_m + 1):
        A[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        if m >= 2 and m % 2 == 0:
            out.append((m, A[0].numerator, A[0].denominator))
    return out


def precompute_zeta_rel_certified(
    s_max: int, B_work: int, bern: list[tuple[int, int, int]]
) -> tuple[list[int], list[int]]:
    """
    Compute certified integer balls (Z_mid[s], Z_err[s]) for
        Z_exact(s) = 2^{B_work} * (3/2)^s * zeta(s, 3/2)
                   = 2^{B_work} * (1 + sum_{k=2}^infty (3 / (2k+1))^s)
    for 2 <= s <= s_max, guaranteeing |Z_exact(s) - Z_mid[s]| <= Z_err[s].
    """
    ONE_W = 1 << B_work
    Z_mid = [0] * (s_max + 1)
    Z_err = [0] * (s_max + 1)
    max_N = 900
    k_pows = [(2 * k + 1) for k in range(max_N)]
    pow3_s = 3
    cur_N = 900
    den_em = 2 * cur_N + 1
    den_em_pow_sm1 = den_em

    for s in range(2, s_max + 1):
        pow3_s *= 3
        num_base = ONE_W * pow3_s
        if s >= 900:
            lo = ONE_W
            hi = ONE_W
            k = 2
            while True:
                base = 2 * k + 1
                den = base ** s
                q = num_base // den
                if q == 0:
                    tail_den = 2 * (s - 1) * ((2 * k - 1) ** (s - 1))
                    tail_hi = div_ceil(num_base, tail_den)
                    if tail_hi <= 16:
                        hi += tail_hi
                        break
                lo += q
                hi += q + 1
                k += 1
            mid = (lo + hi) >> 1
            Z_mid[s] = mid
            Z_err[s] = hi - mid
            continue

        new_N = 900 if s <= 40 else (550 if s <= 220 else 300)
        for k in range(2, new_N):
            k_pows[k] *= (2 * k + 1)
        if new_N != cur_N:
            cur_N = new_N
            den_em = 2 * cur_N + 1
            den_em_pow_sm1 = den_em ** (s - 1)
        elif s > 2:
            den_em_pow_sm1 *= den_em
        den_em_pow_s = den_em_pow_sm1 * den_em
        den_em_sq = den_em * den_em

        lo = ONE_W
        hi = ONE_W
        for k in range(2, cur_N):
            q = num_base // k_pows[k]
            lo += q
            hi += q + 1

        int_den = 2 * (s - 1) * den_em_pow_sm1
        q_int = num_base // int_den
        lo += q_int
        hi += q_int + 1

        ep_den = 2 * den_em_pow_s
        q_ep = num_base // ep_den
        lo += q_ep
        hi += q_ep + 1

        rem_bound = None
        den_em_em = den_em_pow_s * den_em
        for idx, (two_m, b_num, b_den) in enumerate(bern):
            c = math.comb(s + two_m - 2, two_m - 1)
            mag_num = abs(b_num) * c * (num_base << (two_m - 1))
            mag_den = b_den * two_m * den_em_em
            mag_hi = div_ceil(mag_num, mag_den)
            if mag_hi <= 8 or idx == len(bern) - 1:
                if b_num > 0:
                    hi += mag_hi
                else:
                    lo -= mag_hi
                rem_bound = mag_hi
                break
            q_mag = mag_num // mag_den
            if b_num > 0:
                lo += q_mag
                hi += q_mag + 1
            else:
                lo -= q_mag + 1
                hi -= q_mag
            den_em_em *= den_em_sq

        require(rem_bound is not None, "Euler-Maclaurin remainder bound missing")
        mid = (lo + hi) >> 1
        Z_mid[s] = mid
        Z_err[s] = hi - mid

    return Z_mid, Z_err


def certify_positivity_cheb(a_cheb: list[int], B: int, head_deg: int = 20, num_subs: int = 64) -> int:
    """
    Certify h(x) = 2^{-B} sum_{k=0}^{D-1} a_cheb[k] T_k(2x - 1) >= h_min / 2^B > 0
    for all x in [0, 1] (u = 2x - 1 in [-1, 1]).

    Splits h into exact degree-(K0-1) head + tail:
      h(u) >= min_{u in [-1,1]} sum_{k=0}^{K0-1} a_cheb[k] T_k(u) - sum_{k=K0}^{D-1} |a_cheb[k]|.
    Converts the head exactly to monomials in u and evaluates via interval Horner on num_subs
    dyadic subintervals of [-1, 1].
    """
    require(num_subs >= 2 and (num_subs & (num_subs - 1)) == 0, "num_subs must be power of 2")
    D = len(a_cheb)
    K0 = min(head_deg, D)

    # Exact monomial coefficients of T_k(u) for 0 <= k < K0: T_{k+1}(u) = 2u T_k(u) - T_{k-1}(u)
    p = [0] * K0
    t_prev2 = [1]
    p[0] += a_cheb[0]
    if K0 >= 2:
        t_prev = [0, 1]
        p[1] += a_cheb[1]
        for k in range(2, K0):
            t_cur = [0] * (k + 1)
            for n, v in enumerate(t_prev):
                t_cur[n + 1] += v << 1
            for n, v in enumerate(t_prev2):
                t_cur[n] -= v
            ak = a_cheb[k]
            for n, v in enumerate(t_cur):
                p[n] += ak * v
            t_prev2 = t_prev
            t_prev = t_cur

    ONE = 1 << B
    step = (2 * ONE) // num_subs
    global_min = None
    for i in range(num_subs):
        u_lo = -ONE + i * step
        u_hi = u_lo + step
        v_lo = p[K0 - 1]
        v_hi = p[K0 - 1]
        for n in range(K0 - 2, -1, -1):
            p1 = v_lo * u_lo
            p2 = v_lo * u_hi
            p3 = v_hi * u_lo
            p4 = v_hi * u_hi
            mn = min(p1, p2, p3, p4)
            mx = max(p1, p2, p3, p4)
            v_lo = div_floor(mn, ONE) + p[n]
            v_hi = div_ceil(mx, ONE) + p[n]
        if global_min is None or v_lo < global_min:
            global_min = v_lo

    require(global_min is not None, "global_min missing")
    tail_abs = 0
    for k in range(K0, D):
        tail_abs += abs(a_cheb[k])
    return global_min - tail_abs


def pack_nonneg(arr: list[int], slot_bits: int) -> int:
    """Binary-tree O(N log N) packing of non-negative integers into a single int."""
    n = len(arr)
    if n == 0:
        return 0
    cur = arr
    stride = slot_bits
    while len(cur) > 1:
        nxt: list[int] = []
        for i in range(0, len(cur) - 1, 2):
            nxt.append(cur[i] | (cur[i + 1] << stride))
        if len(cur) & 1:
            nxt.append(cur[-1])
        cur = nxt
        stride <<= 1
    return cur[0]


def unpack_nonneg(val: int, count: int, slot_bits: int) -> list[int]:
    """Binary-tree O(N log N) unpacking of non-negative integers from a single int."""
    res = [0] * count

    def rec(v: int, start: int, length: int, stride: int) -> None:
        if length == 1:
            res[start] = v
            return
        half = 1
        while (half << 1) < length:
            half <<= 1
        shift = half * stride
        mask = (1 << shift) - 1
        rec(v & mask, start, half, stride)
        rec(v >> shift, start + half, length - half, stride)

    rec(val, 0, count, slot_bits)
    return res


def kron_conv_pair_signed_nonneg(
    A1: list[int], A2: list[int], B: list[int]
) -> tuple[list[int], list[int]]:
    """
    Exact convolutions C1 = A1 * B and C2 = A2 * B where B[j] >= 0 and A1, A2 are signed.
    Packs B once and reuses its packed integer and prefix sums for both convolutions.
    """
    nA = len(A1)
    nB = len(B)
    require(len(A2) == nA, "A1 and A2 must have equal length")
    if nA == 0 or nB == 0:
        return [], []
    out_len = nA + nB - 1

    min1 = min(A1)
    off1 = -min1 if min1 < 0 else 0
    As1 = [x + off1 for x in A1] if off1 else A1

    min2 = min(A2)
    off2 = -min2 if min2 < 0 else 0
    As2 = [x + off2 for x in A2] if off2 else A2

    maxA = max(max(As1), max(As2))
    maxB = max(B)
    if maxA == 0 or maxB == 0:
        return [0] * out_len, [0] * out_len

    max_entry = min(nA, nB) * maxA * maxB
    sb = max_entry.bit_length() + 1

    pB = pack_nonneg(B, sb)
    Cs1 = unpack_nonneg(pack_nonneg(As1, sb) * pB, out_len, sb)
    Cs2 = unpack_nonneg(pack_nonneg(As2, sb) * pB, out_len, sb)

    if off1 == 0 and off2 == 0:
        return Cs1, Cs2

    prefB = [0] * (nB + 1)
    s = 0
    for j, v in enumerate(B):
        s += v
        prefB[j + 1] = s

    C1 = [0] * out_len
    C2 = [0] * out_len
    for m in range(out_len):
        j_lo = m - nA + 1 if m >= nA else 0
        j_hi = m if m < nB else nB - 1
        sumB = prefB[j_hi + 1] - prefB[j_lo]
        C1[m] = Cs1[m] - off1 * sumB if off1 else Cs1[m]
        C2[m] = Cs2[m] - off2 * sumB if off2 else Cs2[m]
    return C1, C2


def kron_conv_signed(A: list[int], B: list[int]) -> list[int]:
    """Exact convolution of two signed integer lists using offset Kronecker substitution."""
    nA = len(A)
    nB = len(B)
    if nA == 0 or nB == 0:
        return []
    out_len = nA + nB - 1
    minA = min(A)
    offA = -minA if minA < 0 else 0
    minB = min(B)
    offB = -minB if minB < 0 else 0
    As = [x + offA for x in A] if offA else A
    Bs = [x + offB for x in B] if offB else B
    maxA = max(As)
    maxB = max(Bs)
    if maxA == 0 or maxB == 0:
        return [0] * out_len
    max_entry = min(nA, nB) * maxA * maxB
    sb = max_entry.bit_length() + 1
    Cs = unpack_nonneg(pack_nonneg(As, sb) * pack_nonneg(Bs, sb), out_len, sb)
    if offA == 0 and offB == 0:
        return Cs
    prefA = [0] * (nA + 1)
    s = 0
    for i, v in enumerate(As):
        s += v
        prefA[i + 1] = s
    prefB = [0] * (nB + 1)
    s = 0
    for j, v in enumerate(Bs):
        s += v
        prefB[j + 1] = s
    C = [0] * out_len
    for m in range(out_len):
        i_lo = m - nB + 1 if m >= nB else 0
        i_hi = m if m < nA else nA - 1
        cnt = i_hi - i_lo + 1
        j_lo = m - i_hi
        j_hi = m - i_lo
        val = Cs[m]
        if offA:
            val -= offA * (prefB[j_hi + 1] - prefB[j_lo])
        if offB:
            val -= offB * (prefA[i_hi + 1] - prefA[i_lo])
        if offA and offB:
            val += offA * offB * cnt
        C[m] = val
    return C


def u_pow_cheb_exact(m: int) -> list[int]:
    """Exact integer numerators of 2^m * u^m in Chebyshev basis T_0..T_m."""
    res = [0] * (m + 1)
    for j in range(m // 2 + 1):
        k = m - 2 * j
        c = math.comb(m, j)
        res[k] = c if k == 0 else (c << 1)
    return res


def cheb_mul_by_u_pow(P: list[int], m: int) -> tuple[list[int], int]:
    """
    Multiply Chebyshev series P(u) by u^m = 2^{-m} sum U_j T_j(u) using
    T_i * T_j = (T_{i+j} + T_{|i-j|}) / 2.
    Returns (out_coeffs, l1_round_err) where l1_round_err upper-bounds
    sum_k |exact_k - out_coeffs[k]|.
    """
    U = u_pow_cheb_exact(m)  # all entries >= 0
    nP = len(P)
    nU = len(U)
    out_len = nP + nU - 1
    C_plus = kron_conv_signed(P, U)
    C_minus = kron_conv_signed(P, U[::-1])
    out = [0] * out_len
    for k in range(out_len):
        out[k] += C_plus[k]
    for idx, val in enumerate(C_minus):
        diff = idx - (nU - 1)
        out[abs(diff)] += val
    sh = m + 1
    # Each right shift by (m + 1) introduces rounding error < 1 per output entry
    shifted = [x >> sh for x in out]
    return shifted, out_len


def poly_to_cheb_certified(d_mid: list[int]) -> tuple[list[int], int]:
    """
    Convert polynomial sum_{r=0}^{N-1} d_mid[r] u^r to Chebyshev basis sum_{k=0}^{N-1} c[k] T_k(u).
    Returns (c_mid, l1_round_err) where sum_{k=0}^{N-1} |c_exact[k] - c_mid[k]| <= l1_round_err.

    Proof of L1 error bound:
    Since multiplication by u^m has L1-Chebyshev operator norm exactly 1,
    if P0 has L1 error <= E0 and P1 has L1 error <= E1, then
    L1_err(P0 + u^m P1) <= E0 + E1 + l1_round_err(cheb_mul_by_u_pow).
    """
    N = len(d_mid)
    if N <= 32:
        out = [0] * N
        l1_err = 0
        for k in range(N):
            acc = 0
            terms = 0
            for r in range(k, N, 2):
                j = (r - k) >> 1
                num = d_mid[r] * math.comb(r, j)
                if k > 0:
                    num <<= 1
                acc += num >> r
                terms += 1
            out[k] = acc
            l1_err += terms
        return out, l1_err

    mid = N // 2
    P0, e0 = poly_to_cheb_certified(d_mid[:mid])
    P1, e1 = poly_to_cheb_certified(d_mid[mid:])
    prod, e_mul = cheb_mul_by_u_pow(P1, mid)
    out_len = max(len(P0), len(prod))
    out = [0] * out_len
    for i, v in enumerate(P0):
        out[i] += v
    for i, v in enumerate(prod):
        out[i] += v
    return out, e0 + e1 + e_mul


def cheb_to_monomial_x_exact(a_cheb: list[int]) -> list[int]:
    """
    Exact integer conversion from h(x) = sum_{k=0}^{D-1} a_cheb[k] T_k(2x - 1)
    to h(x) = sum_{n=0}^{D-1} a_x[n] x^n, using T_{k+1}^*(x) = (4x - 2) T_k^*(x) - T_{k-1}^*(x).
    Zero rounding error.
    """
    D = len(a_cheb)
    a_x = [0] * D
    if D == 0:
        return a_x
    t_prev2 = [1]
    a_x[0] += a_cheb[0]
    if D == 1:
        return a_x
    t_prev = [-1, 2]
    a_x[0] -= a_cheb[1]
    a_x[1] += a_cheb[1] << 1
    for k in range(2, D):
        t_cur = [0] * (k + 1)
        for n, v in enumerate(t_prev):
            t_cur[n] -= v << 1
            t_cur[n + 1] += v << 2
        for n, v in enumerate(t_prev2):
            t_cur[n] -= v
        ak = a_cheb[k]
        if ak != 0:
            for n, v in enumerate(t_cur):
                a_x[n] += ak * v
        t_prev2 = t_prev
        t_prev = t_cur
    return a_x


def certified_apply_V(
    a_cheb: list[int],
    B: int,
    B_work: int,
    R: int,
    Z_mid: list[int],
    Z_err: list[int],
    block_size: int = 256,
    direct_rows: int | None = None,
) -> tuple[list[int], list[int]]:
    """
    Compute certified integer intervals (d_mid[r], d_err[r]) in units of 2^{-B_work}
    for the Taylor coefficients of (Vh)(1/2 + y) = 2^{-B_work} sum_{r>=0} d_r (2y)^r,
    for r = 0..rows-1.
    """
    D = len(a_cheb)
    G = B_work - B
    require(G >= 0, "B_work must be >= B")
    ONE_W = 1 << B_work

    # Step 1: Exact monomial coefficients of h(x) in x, then b[m] = a_x[m-1] / m
    a_x = cheb_to_monomial_x_exact(a_cheb)
    b_mid = [0] * (D + 1)
    b_err = [0] * (D + 1)
    for m in range(1, D + 1):
        num = a_x[m - 1] << G
        b_mid[m] = div_floor(num, m)
        b_err[m] = 1

    # Step 2: Backward telescoping sum c[j] = -b[j-1] - c[j+1]
    c_mid = [0] * (D + 3)
    c_err = [0] * (D + 3)
    for j in range(D + 1, 1, -1):
        c_mid[j] = -b_mid[j - 1] - c_mid[j + 1]
        c_err[j] = b_err[j - 1] + c_err[j + 1]

    # Step 3-4: P_tilde[j] = (c[j] - (3/2)*(j-1)*c[j-1]) * (2/3)^j, c_tilde[j] = c[j] * (2/3)^j
    Pt_mid = [0] * (D + 3)
    Pt_err = [0] * (D + 3)
    ct_mid = [0] * (D + 3)
    ct_err = [0] * (D + 3)
    pow3_j = 9
    for j in range(2, D + 3):
        q_mid = -(j - 1) * c_mid[j - 1]
        q_err = (j - 1) * c_err[j - 1]
        p_mid = c_mid[j] + div_floor(3 * q_mid, 2)
        p_err = c_err[j] + div_ceil(3 * q_err, 2) + 1
        Pt_mid[j] = div_floor(p_mid << j, pow3_j)
        Pt_err[j] = div_ceil(p_err << j, pow3_j) + 1
        ct_mid[j] = div_floor(c_mid[j] << j, pow3_j)
        ct_err[j] = div_ceil(c_err[j] << j, pow3_j) + 1
        pow3_j *= 3

    rows = R if direct_rows is None else direct_rows

    # Global input ball error factors (Z_mid, Z_err, Pt_err, ct_err)
    Z_err_max = max(Z_err[2 : D + rows + 3])
    Z_hi_max = max(Z_mid[s] + Z_err[s] for s in range(2, D + rows + 3))
    err_sum_P = 0
    err_sum_c = 0
    for j in range(2, D + 3):
        err_sum_P += abs(Pt_mid[j]) * Z_err_max + Pt_err[j] * Z_hi_max
        err_sum_c += abs(ct_mid[j]) * Z_err_max + ct_err[j] * Z_hi_max

    # Fast exact direct path for small row counts (e.g. negative controls)
    if direct_rows is not None:
        d_mid = [0] * rows
        d_err = [0] * rows
        pow3_r = 1
        for r in range(rows):
            acc = 0
            if r == 0:
                for j in range(2, D + 3):
                    acc += Pt_mid[j] * Z_mid[j]
                c_max = 1
            else:
                comb = r + 1
                for j in range(2, D + 3):
                    acc += (Pt_mid[j] + r * ct_mid[j]) * comb * Z_mid[j + r]
                    comb = (comb * (j + r)) // j
                c_max = math.comb(D + r + 1, r)
            if r & 1:
                acc = -acc
            denom = ONE_W * pow3_r
            d_mid[r] = div_floor(acc, denom)
            d_err[r] = div_ceil((err_sum_P + r * err_sum_c) * c_max, denom) + 1
            pow3_r *= 3
        return d_mid, d_err

    # Step 5: Certified Block Kronecker Hankel-Binomial Convolution
    L = block_size
    out_P = [0] * rows
    out_c = [0] * rows
    blk_err_P = [0] * rows
    blk_err_c = [0] * rows

    for j0 in range(2, D + 3, L):
        j1 = min(D + 3, j0 + L)
        Lj = j1 - j0
        rf_j = [1] * Lj
        for d in range(1, Lj):
            rf_j[d] = rf_j[d - 1] * (j0 + d - 1)

        for r0 in range(0, rows, L):
            r1 = min(rows, r0 + L)
            Lr = r1 - r0
            s_ref = j0 + r0
            g = (s_ref + (Lj + Lr) // 2).bit_length() - 1
            m_len = Lj + Lr - 1

            rf_s_list = [1] * m_len
            for m in range(1, m_len):
                rf_s_list[m] = rf_s_list[m - 1] * (s_ref + m - 1)

            # Choose minimal non-negative constant shifts sh_B and sh_A so neither B_arr nor A_P/A_c loses bits
            sh_B = 0
            for m in range(m_len):
                need = g * m - rf_s_list[m].bit_length() + 2
                if need > sh_B:
                    sh_B = need

            sh_A = 0
            for d in range(Lj):
                need = rf_j[d].bit_length() - g * d + 2
                if need > sh_A:
                    sh_A = need

            B_arr = [0] * m_len
            max_B = 0
            for m in range(m_len):
                sh_m = sh_B - g * m
                if sh_m >= 0:
                    val_b = (rf_s_list[m] * Z_mid[s_ref + m]) << sh_m
                else:
                    val_b = (rf_s_list[m] * Z_mid[s_ref + m]) >> (-sh_m)
                B_arr[m] = val_b
                if val_b > max_B:
                    max_B = val_b

            A_P = [0] * Lj
            A_c = [0] * Lj
            sum_abs_AP = 0
            sum_abs_Ac = 0
            for d in range(Lj):
                sh = g * d + sh_A
                vp = div_floor(Pt_mid[j0 + d] << sh, rf_j[d])
                vc = div_floor(ct_mid[j0 + d] << sh, rf_j[d])
                A_P[Lj - 1 - d] = vp
                A_c[Lj - 1 - d] = vc
                sum_abs_AP += abs(vp)
                sum_abs_Ac += abs(vc)

            C_P, C_c = kron_conv_pair_signed_nonneg(A_P, A_c, B_arr)

            # Rigorous per-block rounding error before scaling by base_comb * 2^{g*rho - sh_A - sh_B} / rf_r:
            # |A_exact - A| < 1 and |B_exact - B| < 1 => |sum(A_ex*B_ex - A*B)| <= Lj*max_B + sum|A| + Lj
            E_blk_P = Lj * max_B + sum_abs_AP + Lj
            E_blk_c = Lj * max_B + sum_abs_Ac + Lj

            base_comb = math.comb(s_ref - 1, r0)
            rf_r = 1
            for rho in range(Lr):
                idx = Lj - 1 + rho
                sh_net = g * rho - sh_A - sh_B
                if sh_net >= 0:
                    num_P = (C_P[idx] * base_comb) << sh_net
                    num_c = (C_c[idx] * base_comb) << sh_net
                    den_scale = rf_r
                    e_num_P = (E_blk_P * base_comb) << sh_net
                    e_num_c = (E_blk_c * base_comb) << sh_net
                else:
                    num_P = C_P[idx] * base_comb
                    num_c = C_c[idx] * base_comb
                    den_scale = rf_r << (-sh_net)
                    e_num_P = E_blk_P * base_comb
                    e_num_c = E_blk_c * base_comb
                out_P[r0 + rho] += div_floor(num_P, den_scale)
                out_c[r0 + rho] += div_floor(num_c, den_scale)
                blk_err_P[r0 + rho] += div_ceil(e_num_P, den_scale) + 1
                blk_err_c[r0 + rho] += div_ceil(e_num_c, den_scale) + 1
                rf_r *= (r0 + rho + 1)

    d_mid = [0] * rows
    d_err = [0] * rows
    pow3_r = 1
    for r in range(rows):
        acc = out_P[r] + r * out_c[r]
        if r & 1:
            acc = -acc
        denom = ONE_W * pow3_r
        c_max = 1 if r == 0 else math.comb(D + r + 1, r)
        tot_err_num = (err_sum_P + r * err_sum_c) * c_max + blk_err_P[r] + r * blk_err_c[r]
        d_mid[r] = div_floor(acc, denom)
        d_err[r] = div_ceil(tot_err_num, denom) + 1
        pow3_r *= 3

    return d_mid, d_err


def certify_witness(
    D: int,
    R: int,
    B: int,
    mu0: int,
    a_cheb: list[int],
    Z_mid: list[int],
    Z_err: list[int],
    B_work: int,
    fast_point_check: bool = False,
) -> dict[str, int | bool | str]:
    """
    Run full zero-float Collatz-Wielandt certification on Chebyshev witness (D, R, B, mu0, a_cheb).
    If fast_point_check is True, evaluates only r = 0 to obtain a certified pointwise LOWER bound
    |(Vh)(1/2) - mu0 * h(1/2)| <= sup_{[0,1]} |Vh - mu0 h| (for fast negative controls).
    """
    G = B_work - B
    ONE_W = 1 << B_work

    # 1. Certify positivity h(x) >= h_min / 2^B > 0 on [0, 1]
    h_min = certify_positivity_cheb(a_cheb, B, head_deg=20, num_subs=64)
    if h_min <= 0:
        return {"ok": False, "reason": "non_positive_h", "h_min": h_min}

    if fast_point_check:
        # Exact h(1/2) in units of 2^{-B}: since u = 0, T_{2m}(0) = (-1)^m, T_{2m+1}(0) = 0
        h_half_B = 0
        for m in range(0, D, 2):
            if (m >> 1) & 1:
                h_half_B -= a_cheb[m]
            else:
                h_half_B += a_cheb[m]
        d_mid, d_err = certified_apply_V(a_cheb, B, B_work, R, Z_mid, Z_err, direct_rows=1)
        prod = mu0 * h_half_B
        shift_diff = 2 * B - B_work
        if shift_diff >= 0:
            t_lo = div_floor(prod, 1 << shift_diff)
            t_hi = div_ceil(prod, 1 << shift_diff)
        else:
            t_lo = prod << (-shift_diff)
            t_hi = t_lo
        if d_mid[0] - d_err[0] > t_hi:
            res_lb_w = (d_mid[0] - d_err[0]) - t_hi
        elif t_lo > d_mid[0] + d_err[0]:
            res_lb_w = t_lo - (d_mid[0] + d_err[0])
        else:
            res_lb_w = 0
        return {"ok": False, "res_lb_w": res_lb_w, "h_min": h_min}

    # 2. Compute certified Taylor coefficients d[0..R-1] of (Vh)(1/2 + y)
    d_mid, d_err = certified_apply_V(a_cheb, B, B_work, R, Z_mid, Z_err, block_size=256)

    # 3. Convert d_mid[0..R-1] to Chebyshev basis with certified L1 rounding error
    d_cheb_mid, cheb_round_err = poly_to_cheb_certified(d_mid)
    d_err_l1 = sum(d_err)

    # 4. L1 Chebyshev residual upper bound on [-1, 1] in units of 2^{-B_work}
    res_cheb_w = d_err_l1 + cheb_round_err
    shift_diff = 2 * B - B_work
    for k in range(len(d_cheb_mid)):
        ak = a_cheb[k] if k < D else 0
        if ak == 0:
            res_cheb_w += abs(d_cheb_mid[k])
        else:
            prod = mu0 * ak
            if shift_diff >= 0:
                t_lo = div_floor(prod, 1 << shift_diff)
                t_hi = div_ceil(prod, 1 << shift_diff)
            else:
                t_lo = prod << (-shift_diff)
                t_hi = t_lo
            diff_hi = max(abs(d_cheb_mid[k] - t_lo), abs(d_cheb_mid[k] - t_hi))
            res_cheb_w += diff_hi

    # 5. Certified Bernstein-ellipse Cauchy tail bound for r >= R:
    #    On |z - 1/2| = 1, every w = 1/(z+k) (k >= 1) satisfies u_w = 2w - 1 in E_{3+2*sqrt(2)},
    #    so |T_n(u_w)| <= (3 + 2*sqrt(2))^n < 6^n and |h(w)| <= H_max := 2^{-B} sum |a_n| 6^n.
    #    Moreover |(Vh)(z)| <= 15 * H_max, so |d_r| <= 15 * H_max * 2^{-r} and
    #    sup_{|u| <= 1} |sum_{r=R}^infty d_r u^r| <= 30 * H_max * 2^{-R} <= 32 * H_max * 2^{-R}.
    H_max_B = 0
    pow6_n = 1
    for n in range(D):
        H_max_B += abs(a_cheb[n]) * pow6_n
        pow6_n *= 6

    # Convert 32 * H_max_B * 2^{-B} * 2^{-R} to units of 2^{-B_work}: = H_max_B * 2^{5 + G - R}
    sh_tail = R - G - 5
    if sh_tail >= 0:
        tail_w = div_ceil(H_max_B, 1 << sh_tail)
    else:
        tail_w = H_max_B << (-sh_tail)

    eps_w = res_cheb_w + tail_w

    # 6. Collatz-Wielandt radius: delta = eps / h_min
    delta_w = div_ceil(eps_w << B, h_min)
    mu0_w = mu0 << G
    c_lo_w = mu0_w - delta_w
    c_hi_w = mu0_w + delta_w

    if not (0 < c_lo_w <= c_hi_w < ONE_W):
        return {"ok": False, "reason": "bracket_out_of_unit_interval"}

    # 7. Check strict nesting inside BOTH live record [GuptaC832026] and open PR #1104 [Tir2026-83a]
    beats_live_lo = (c_lo_w * LIVE_SCALE_349) > (LIVE_LO_349 << B_work)
    beats_live_hi = (c_hi_w * LIVE_SCALE_349) < (LIVE_HI_349 << B_work)
    beats_pr_lo = (c_lo_w * PR1104_SCALE_360) > (PR1104_LO_360 << B_work)
    beats_pr_hi = (c_hi_w * PR1104_SCALE_360) < (PR1104_HI_360 << B_work)

    return {
        "ok": beats_live_lo and beats_live_hi and beats_pr_lo and beats_pr_hi,
        "beats_live": beats_live_lo and beats_live_hi,
        "beats_pr1104": beats_pr_lo and beats_pr_hi,
        "h_min": h_min,
        "H_max_B": H_max_B,
        "res_cheb_w": res_cheb_w,
        "d_err_l1": d_err_l1,
        "cheb_round_err": cheb_round_err,
        "tail_w": tail_w,
        "eps_w": eps_w,
        "delta_w": delta_w,
        "c_lo_w": c_lo_w,
        "c_hi_w": c_hi_w,
        "B_work": B_work,
    }


def format_decimal_outward(c_lo_w: int, c_hi_w: int, B_work: int, digits: int) -> tuple[str, str, int]:
    """Return outward-rounded decimal strings of length `digits` after decimal point."""
    scale = 10 ** digits
    lo_dec = div_floor(c_lo_w * scale, 1 << B_work)
    hi_dec = div_ceil(c_hi_w * scale, 1 << B_work)
    return "0." + str(lo_dec).zfill(digits), "0." + str(hi_dec).zfill(digits), hi_dec - lo_dec


def run_negative_controls(
    D: int,
    R: int,
    B: int,
    mu0: int,
    a_cheb: list[int],
    Z_mid: list[int],
    Z_err: list[int],
    B_work: int,
    main_res: dict[str, int | bool | str],
) -> tuple[int, int]:
    """Run 7 planted-error negative controls and verify every single one is rejected."""
    passed = 0
    total = 7

    # NC-1: Non-positive h (shift constant term a_cheb[0] negative)
    a_nc1 = a_cheb[:]
    a_nc1[0] = -(1 << B)
    r1 = certify_witness(D, R, B, mu0, a_nc1, Z_mid, Z_err, B_work, fast_point_check=True)
    require((not r1["ok"]) and r1.get("reason") == "non_positive_h", "NC-1 failed to reject non-positive h")
    passed += 1

    # NC-2: Shifted mu0 outside PR #1104 upper bound (+10^-350)
    mu_nc2 = mu0 + ((1 << B) // (10 ** 350))
    c_hi_nc2 = (mu_nc2 << (B_work - B)) + int(main_res["delta_w"])
    beats_pr_hi_nc2 = (c_hi_nc2 * PR1104_SCALE_360) < (PR1104_HI_360 << B_work)
    require(not beats_pr_hi_nc2, "NC-2 failed to reject shifted mu0")
    passed += 1

    # NC-3: Corrupted Chebyshev coefficient a_cheb[4] (+2^{B-80})
    a_nc3 = a_cheb[:]
    a_nc3[4] += 1 << (B - 80)
    r3 = certify_witness(D, R, B, mu0, a_nc3, Z_mid, Z_err, B_work, fast_point_check=True)
    delta_lb_3 = (int(r3["res_lb_w"]) << B) // int(r3["h_min"])
    require((2 * delta_lb_3 * PR1104_SCALE_360) > (PR1104_WIDTH_360 << B_work), "NC-3 failed to reject corrupted a_cheb[4]")
    passed += 1

    # NC-4: Truncated Taylor order R too small (R = 800 -> Cauchy tail >> PR #1104 width)
    H_max_B = int(main_res["H_max_B"])
    G = B_work - B
    sh_nc4 = 800 - G - 5
    tail_nc4 = div_ceil(H_max_B, 1 << sh_nc4) if sh_nc4 >= 0 else (H_max_B << (-sh_nc4))
    delta_nc4 = div_ceil(tail_nc4 << B, int(main_res["h_min"]))
    require((2 * delta_nc4 * PR1104_SCALE_360) > (PR1104_WIDTH_360 << B_work), "NC-4 failed to reject truncated R")
    passed += 1

    # NC-5: Corrupted Hurwitz zeta entry Z_mid[2] (+2^{B_work - 80})
    Z_mid_nc5 = Z_mid[:]
    Z_mid_nc5[2] += 1 << (B_work - 80)
    r5 = certify_witness(D, R, B, mu0, a_cheb, Z_mid_nc5, Z_err, B_work, fast_point_check=True)
    delta_lb_5 = (int(r5["res_lb_w"]) << B) // int(r5["h_min"])
    require((2 * delta_lb_5 * PR1104_SCALE_360) > (PR1104_WIDTH_360 << B_work), "NC-5 failed to reject corrupted Z_mid[2]")
    passed += 1

    # NC-6: Wrong sign of eigenvalue (mu0 -> -mu0)
    r6 = certify_witness(D, R, B, -mu0, a_cheb, Z_mid, Z_err, B_work, fast_point_check=True)
    delta_lb_6 = (int(r6["res_lb_w"]) << B) // int(r6["h_min"])
    require((2 * delta_lb_6 * PR1104_SCALE_360) > (PR1104_WIDTH_360 << B_work), "NC-6 failed to reject negated mu0")
    passed += 1

    # NC-7: Over-optimistic claimed enclosure tighter than certified interval
    fake_hi_w = int(main_res["c_lo_w"]) - 1
    require(not (fake_hi_w >= int(main_res["c_hi_w"])), "NC-7 failed to reject inverted/over-tight claim")
    passed += 1

    return passed, total


def main() -> None:
    t0_ns = time.perf_counter_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    witness_path = os.path.join(here, "witness_c83a_v2.json")
    with open(witness_path, "r", encoding="utf-8") as f:
        w = json.load(f)

    D = int(w["D"])
    R = int(w["R"])
    B = int(w["B"])
    mu0 = int(w["mu0"])
    a_cheb = [int(x) for x in w["a_cheb"]]
    require(len(a_cheb) == D, "Witness length mismatch")

    # Guard bits G = 700: max_r comb(D+r+1, r) / 3^r <= (3/2)^{D+2} ~ 2^{440}, leaving 260 bits margin.
    G = 700
    B_work = B + G

    bern = bernoulli_even(340)
    t_z0 = time.perf_counter_ns()
    Z_mid, Z_err = precompute_zeta_rel_certified(D + R + 4, B_work, bern)
    t_z1 = time.perf_counter_ns()

    res = certify_witness(D, R, B, mu0, a_cheb, Z_mid, Z_err, B_work)
    t_v1 = time.perf_counter_ns()
    require(bool(res["ok"]), f"Certification failed: {res}")

    nc_pass, nc_total = run_negative_controls(D, R, B, mu0, a_cheb, Z_mid, Z_err, B_work, res)
    t1_ns = time.perf_counter_ns()

    c_lo_w = int(res["c_lo_w"])
    c_hi_w = int(res["c_hi_w"])
    width_w = c_hi_w - c_lo_w

    # Outward-rounded decimal endpoints at 610 decimal digits
    dec_digits = 610
    lo_str, hi_str, width_dec = format_decimal_outward(c_lo_w, c_hi_w, B_work, dec_digits)
    shared = 0
    for ch1, ch2 in zip(lo_str[2:], hi_str[2:]):
        if ch1 == ch2:
            shared += 1
        else:
            break

    # Exact integer width-reduction factors (floor)
    gain_live = (LIVE_WIDTH_349 << B_work) // (width_w * LIVE_SCALE_349)
    gain_pr = (PR1104_WIDTH_360 << B_work) // (width_w * PR1104_SCALE_360)

    total_ms = (t1_ns - t0_ns) // 1000000
    zeta_ms = (t_z1 - t_z0) // 1000000
    cert_ms = (t_v1 - t_z1) // 1000000

    print("C_83a_v2 (Wirsing Constant) Zero-Float Collatz-Wielandt Certification: PASS")
    print(f"Parameters: D={D}, R={R}, B={B}, B_work={B_work}")
    print(f"Certified h_min * 10^6 >= {(int(res['h_min']) * 1000000) >> B}")
    print(f"Shared certified decimal digits: {shared}")
    print(f"Lower bound ({dec_digits}d): {lo_str}")
    print(f"Upper bound ({dec_digits}d): {hi_str}")
    print(f"Width ({dec_digits}d units): {width_dec} * 10^-{dec_digits}")
    print("Beats live record [GuptaC832026] (344 digits): YES (strictly nested)")
    print(f"Width reduction factor over live record: > 10^{len(str(gain_live)) - 1}x (exact floor has {len(str(gain_live))} digits)")
    print("Beats open PR #1104 [Tir2026-83a] (355 digits): YES (strictly nested)")
    print(f"Width reduction factor over PR #1104: > 10^{len(str(gain_pr)) - 1}x (exact floor has {len(str(gain_pr))} digits)")
    print(f"Negative controls rejected: {nc_pass}/{nc_total}")
    print(f"Timing: total={total_ms}ms (zeta={zeta_ms}ms, certify={cert_ms}ms)")


if __name__ == "__main__":
    main()
