#!/usr/bin/env python3
"""
Standalone, zero-dependency, zero-float, zero-assert verifier for the C_3e lower bound:
    C_3e = sup_A log|A - A| / log|A + A| > 1.27255836389733213

Construction: L-variable resonant large-gap 2nd-level nested geometric-chain projection
of the 2-variable projected numerical semigroup M_1 = {71s + 72t : s, t in <4, 5> cap [0, U]}:
    M_2^{(L)} = { sum_{i=0}^{L-1} A^{L-1-i} B^i x_i : x_i in M_1 },
with B = 197 * 72 = 14184 (zero s-shift) and A = 35 * 71 + 162 * 72 = 14149 = B - 35
(gcd(A, B) = 1), where s = B - A = 35 maximizes the middle-coordinate difference suppression
mod 72 while preserving the full adjacent-pair sum collision gain across all L - 1 links.

All arithmetic is exact Python int fixed-point outward-rounded interval
arithmetic at scale 10^50. Zero floats, zero float divisions, zero asserts,
zero third-party dependencies.
"""

import ast
import json
import os
import sys
import time

SCALE = 10 ** 50


def igcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def ceil_div(num, den):
    if den <= 0:
        raise ValueError("ceil_div requires positive denominator")
    return -((-num) // den)


def iv_mul(a, b):
    alo, ahi = a
    blo, bhi = b
    if alo < 0 or blo < 0 or alo > ahi or blo > bhi:
        raise ValueError("iv_mul requires valid non-negative intervals")
    lo = (alo * blo) // SCALE
    hi = ceil_div(ahi * bhi, SCALE)
    return (lo, hi)


def iv_exp_neg_rat(p, q):
    """
    Outward-rounded interval for exp(-p / q) at scale SCALE, for integers 0 <= p < q.
    Alternating Taylor series with m = 45 terms (error < 10^(-65) << 10^(-50)).
    """
    if not (0 <= p < q):
        raise ValueError("iv_exp_neg_rat requires 0 <= p < q")
    m = 45
    n_max = 2 * m + 1
    fact = [1] * (n_max + 1)
    for k in range(1, n_max + 1):
        fact[k] = fact[k - 1] * k
    p_pow = [1] * (n_max + 1)
    q_pow = [1] * (n_max + 1)
    for k in range(1, n_max + 1):
        p_pow[k] = p_pow[k - 1] * p
        q_pow[k] = q_pow[k - 1] * q

    den = q_pow[n_max] * fact[n_max]
    num_even = 0
    for k in range(0, 2 * m + 1):
        term_num = p_pow[k] * q_pow[n_max - k] * (fact[n_max] // fact[k])
        if k % 2 == 0:
            num_even += term_num
        else:
            num_even -= term_num
    num_odd = num_even - p_pow[n_max]

    if not (0 < num_odd < num_even < den):
        raise ValueError("Taylor enclosure check failed in iv_exp_neg_rat")
    lo = (num_odd * SCALE) // den
    hi = ceil_div(num_even * SCALE, den)
    return (lo, hi)


def iv_ln_rat_gt1(num, den):
    """
    Outward-rounded interval for ln(num / den) at scale SCALE, for num >= den > 0.
    """
    if not (num >= den > 0):
        raise ValueError("iv_ln_rat_gt1 requires num >= den > 0")
    e = 0
    d_shift = den
    while d_shift * 2 <= num:
        d_shift *= 2
        e += 1

    def ln_reduced(a, b):
        tn = a - b
        td = a + b
        if tn == 0:
            return (0, 0)
        M = 65
        g = 10 ** 65
        tn2 = tn * tn
        td2 = td * td
        pn = tn
        pd = td
        sum_lo = 0
        sum_hi = 0
        for j in range(M + 1):
            denom = (2 * j + 1) * pd
            t_lo = (2 * pn * g) // denom
            t_hi = ceil_div(2 * pn * g, denom)
            sum_lo += t_lo
            sum_hi += t_hi
            pn *= tn2
            pd *= td2
        rem_num = 2 * pn * td2
        rem_den = (2 * M + 3) * pd * (td2 - tn2)
        rem_hi = ceil_div(rem_num * g, rem_den)
        sum_hi += rem_hi
        ratio = g // SCALE
        return (sum_lo // ratio, ceil_div(sum_hi, ratio))

    u_lo, u_hi = ln_reduced(num, d_shift)
    if e == 0:
        return (u_lo, u_hi)
    ln2_lo, ln2_hi = ln_reduced(2, 1)
    return (u_lo + e * ln2_lo, u_hi + e * ln2_hi)


def iv_pow_hi(val_hi, exp_n):
    """Upper bound on (val_hi / SCALE)^exp_n at scale SCALE."""
    res = SCALE
    base = val_hi
    e = exp_n
    while e > 0:
        if e & 1:
            res = ceil_div(res * base, SCALE)
        e >>= 1
        if e > 0:
            base = ceil_div(base * base, SCALE)
    return res


def format_rat(num, den):
    s = str(den)
    if s[0] == "1" and s[1:] == "0" * (len(s) - 1):
        k = len(s) - 1
        return f"{num // den}.{num % den:0{k}d}"
    return f"{num}/{den}"


def bucket_diff_map(D1, xD1_hi, shift, bin_w, flip_key=False):
    mp = {}
    d_get = D1.get
    for x, (cx, _, _) in D1.items():
        x2 = x + shift
        e2 = d_get(x2)
        if e2 is not None:
            d = (e2[0] - cx) if flip_key else (cx - e2[0])
            k = d // bin_w
            e = mp.get(k)
            if e is None:
                mp[k] = [xD1_hi[x], xD1_hi[x2]]
            else:
                e[0] += xD1_hi[x]
                e[1] += xD1_hi[x2]
    return mp


def diff_layer_2d_hi(D1, xD1_hi, s1, s2):
    """Exact upper bound on sum_{u,v} min(x(u)x(v), x(u+s1)x(v+s2)) at scale SCALE."""
    du_d = {}
    d_get = D1.get
    for u, (cu, _, _) in D1.items():
        u2 = u + s1
        e2 = d_get(u2)
        if e2 is not None:
            d = cu - e2[0]
            e = du_d.get(d)
            if e is None:
                du_d[d] = [xD1_hi[u], xD1_hi[u2]]
            else:
                e[0] += xD1_hi[u]
                e[1] += xD1_hi[u2]
    if not du_d:
        return 0
    dv_d = {}
    for v, (cv, _, _) in D1.items():
        v2 = v + s2
        e2 = d_get(v2)
        if e2 is not None:
            d = e2[0] - cv
            e = dv_d.get(d)
            if e is None:
                dv_d[d] = [xD1_hi[v], xD1_hi[v2]]
            else:
                e[0] += xD1_hi[v]
                e[1] += xD1_hi[v2]
    if not dv_d:
        return 0
    duk = sorted(du_d)
    dvk = sorted(dv_d)
    pref_0 = [0] * (len(dvk) + 1)
    for i, key in enumerate(dvk):
        pref_0[i + 1] = pref_0[i] + dv_d[key][0]
    suff_1 = [0] * (len(dvk) + 1)
    for i in range(len(dvk) - 1, -1, -1):
        suff_1[i] = suff_1[i + 1] + dv_d[dvk[i]][1]
    tot = 0
    j = 0
    for du in duk:
        while j < len(dvk) and dvk[j] < du:
            j += 1
        a1, b1 = du_d[du]
        if j > 0:
            tot += ceil_div(a1 * pref_0[j], SCALE)
        if j < len(dvk):
            tot += ceil_div(b1 * suff_1[j], SCALE)
    return tot


def diff_layer_3d_hi(D1, xD1_hi, s1, s2, s3, bin_w):
    """
    Rigorous upper bound on sum_{u,v,w} min(x(u)x(v)x(w), x(u+s1)x(v+s2)x(w+s3)) at scale SCALE.
    Uses unconditional partition inequality: sum min(a, b) <= sum_{P} a + sum_{not P} b.
    """
    m1 = bucket_diff_map(D1, xD1_hi, s1, bin_w, flip_key=False)
    m2 = bucket_diff_map(D1, xD1_hi, s2, bin_w, flip_key=False)
    m3 = bucket_diff_map(D1, xD1_hi, s3, bin_w, flip_key=True)
    if not m1 or not m2 or not m3:
        return 0
    m12 = {}
    for k1, (a1, b1) in m1.items():
        for k2, (a2, b2) in m2.items():
            k = k1 + k2
            a12 = ceil_div(a1 * a2, SCALE)
            b12 = ceil_div(b1 * b2, SCALE)
            e = m12.get(k)
            if e is None:
                m12[k] = [a12, b12]
            else:
                e[0] += a12
                e[1] += b12
    k12_list = sorted(m12)
    k3_list = sorted(m3)
    pref_0 = [0] * (len(k3_list) + 1)
    for i, k in enumerate(k3_list):
        pref_0[i + 1] = pref_0[i] + m3[k][0]
    suff_1 = [0] * (len(k3_list) + 1)
    for i in range(len(k3_list) - 1, -1, -1):
        suff_1[i] = suff_1[i + 1] + m3[k3_list[i]][1]
    tot = 0
    j = 0
    for k in k12_list:
        while j < len(k3_list) and k3_list[j] < k:
            j += 1
        a12, b12 = m12[k]
        if j > 0:
            tot += ceil_div(a12 * pref_0[j], SCALE)
        if j < len(k3_list):
            tot += ceil_div(b12 * suff_1[j], SCALE)
    return tot


def diff_layer_4d_hi(D1, xD1_hi, s1, s2, s3, s4, bin_w):
    """
    Rigorous upper bound on sum_{u1..u4} min(prod x, prod x') at scale SCALE.
    Uses unconditional partition inequality: sum min(a, b) <= sum_{P} a + sum_{not P} b.
    """
    m1 = bucket_diff_map(D1, xD1_hi, s1, bin_w, flip_key=False)
    m2 = bucket_diff_map(D1, xD1_hi, s2, bin_w, flip_key=False)
    m3 = bucket_diff_map(D1, xD1_hi, s3, bin_w, flip_key=False)
    m4 = bucket_diff_map(D1, xD1_hi, s4, bin_w, flip_key=True)
    if not m1 or not m2 or not m3 or not m4:
        return 0
    m23 = {}
    for k2, (a2, b2) in m2.items():
        for k3, (a3, b3) in m3.items():
            k = k2 + k3
            a23 = ceil_div(a2 * a3, SCALE)
            b23 = ceil_div(b2 * b3, SCALE)
            e = m23.get(k)
            if e is None:
                m23[k] = [a23, b23]
            else:
                e[0] += a23
                e[1] += b23
    m123 = {}
    for k1, (a1, b1) in m1.items():
        for k23, (a23, b23) in m23.items():
            k = k1 + k23
            a_v = ceil_div(a1 * a23, SCALE)
            b_v = ceil_div(b1 * b23, SCALE)
            e = m123.get(k)
            if e is None:
                m123[k] = [a_v, b_v]
            else:
                e[0] += a_v
                e[1] += b_v
    k123_list = sorted(m123)
    k4_list = sorted(m4)
    pref_0 = [0] * (len(k4_list) + 1)
    for i, k in enumerate(k4_list):
        pref_0[i + 1] = pref_0[i] + m4[k][0]
    suff_1 = [0] * (len(k4_list) + 1)
    for i in range(len(k4_list) - 1, -1, -1):
        suff_1[i] = suff_1[i + 1] + m4[k4_list[i]][1]
    tot = 0
    j = 0
    for k in k123_list:
        while j < len(k4_list) and k4_list[j] < k:
            j += 1
        a_v, b_v = m123[k]
        if j > 0:
            tot += ceil_div(a_v * pref_0[j], SCALE)
        if j < len(k4_list):
            tot += ceil_div(b_v * suff_1[j], SCALE)
    return tot


def compute_exact_k_bounds(A, B, L, diam_D1):
    """
    Exact proven upper bound on |k_j| for every j = 1 .. L-1 such that
    u = sum_{j=1}^{L-1} k_j v^(j) satisfies |u_i| <= diam_D1 for all i = 0 .. L-1.
    """
    bounds = [0] * (L + 1)
    dBA = B - A
    for j in range(1, L):
        left_b = (diam_D1 * (B ** j - A ** j)) // ((B ** j) * dBA)
        right_b = (diam_D1 * (B ** (L - j) - A ** (L - j))) // ((A ** (L - j)) * dBA)
        bounds[j] = left_b if left_b < right_b else right_b
    return bounds


def transfer_matrix_state9_hi(D1, sqD1_hi, Z_D1_lo, A, B, L, diam_D1):
    """
    Exact zero-subtraction upper bound on (1/2) * sum_{u in Lambda_L \\ P_0123} prod_i (F_1(u_i) / Z_D1),
    where P_0123 consists of u = 0, +/- v^(j), +/- (v^(j)+v^(j+1)), +/- (v^(j)+v^(j+1)+v^(j+2)).
    Uses a 10-state finite automaton so every state-9 transition is non-negative and rounded upward.
    """
    k_bounds = compute_exact_k_bounds(A, B, L, diam_D1)

    min_d = min(D1)
    max_d = max(D1)
    span = max_d - min_d + 1
    sq_arr = [0] * span
    for u, val in sqD1_hi.items():
        sq_arr[u - min_d] = val
    nz_indices = [u - min_d for u in D1]

    f1_cache = {0: SCALE}

    def get_f1_norm_hi(s):
        sa = abs(s)
        if sa > diam_D1:
            return 0
        val = f1_cache.get(sa)
        if val is not None:
            return val
        tot_raw = 0
        limit = span - sa
        for idx in nz_indices:
            if idx < limit:
                v2 = sq_arr[idx + sa]
                if v2:
                    tot_raw += sq_arr[idx] * v2
        # tot_raw / SCALE >= F_1(sa) * SCALE, so ceil_div(tot_raw, Z_D1_lo) >= F_1(sa) / Z_D1 * SCALE!
        # Check scaling: sq_arr[i] = SCALE * sq(u_i).
        # tot_raw = SCALE^2 * sum sq(u)*sq(u+s) = SCALE^2 * F_1(s).
        # Z_D1_lo = SCALE * Z_D1.
        # Therefore tot_raw / Z_D1_lo = SCALE * (F_1(s) / Z_D1)!! Exact!!
        norm_hi = ceil_div(tot_raw, Z_D1_lo)
        f1_cache[sa] = norm_hi
        return norm_hi

    def next_state(st, k):
        if st == 9:
            return 9
        if st == 0:
            if k == 0: return 0
            if k == 1: return 1
            if k == -1: return 5
            return 9
        if st == 1:
            if k == 0: return 4
            if k == 1: return 2
            return 9
        if st == 2:
            if k == 0: return 4
            if k == 1: return 3
            return 9
        if st == 3:
            if k == 0: return 4
            return 9
        if st == 4:
            if k == 0: return 4
            return 9
        if st == 5:
            if k == 0: return 8
            if k == -1: return 6
            return 9
        if st == 6:
            if k == 0: return 8
            if k == -1: return 7
            return 9
        if st == 7:
            if k == 0: return 8
            return 9
        if st == 8:
            if k == 0: return 8
            return 9
        return 9

    dp = {}
    kb1 = k_bounds[1]
    for k1 in range(-kb1, kb1 + 1):
        u0 = -k1 * B
        if abs(u0) <= diam_D1:
            f = get_f1_norm_hi(u0)
            if f > 0:
                st = next_state(0, k1)
                dp[(k1, st)] = dp.get((k1, st), 0) + f

    for j in range(1, L - 1):
        ndp = {}
        kbn = k_bounds[j + 1]
        for (kj, st), val in dp.items():
            lo_kn = ceil_div(kj * A - diam_D1, B)
            hi_kn = (kj * A + diam_D1) // B
            if lo_kn < -kbn:
                lo_kn = -kbn
            if hi_kn > kbn:
                hi_kn = kbn
            for kn in range(lo_kn, hi_kn + 1):
                uj = kj * A - kn * B
                f = get_f1_norm_hi(uj)
                if f > 0:
                    nst = next_state(st, kn)
                    contrib = ceil_div(val * f, SCALE)
                    ndp[(kn, nst)] = ndp.get((kn, nst), 0) + contrib
        dp = ndp

    tot_state9 = 0
    for (kl, st), val in dp.items():
        if st != 9:
            continue
        ul = kl * A
        if abs(ul) <= diam_D1:
            f = get_f1_norm_hi(ul)
            if f > 0:
                tot_state9 += ceil_div(val * f, SCALE)

    return ceil_div(tot_state9, 2), k_bounds, len(f1_cache)


def verify_certificate(
    U=230,
    gaps=(1, 2, 3, 6, 7, 11),
    a1=71,
    b1=72,
    w1=16081466450610438,
    w2=16088727277398987,
    A=14149,
    B=14184,
    L=32,
    tau_den=10 ** 17,
    R_num=1272558363897332129,
    R_den=10 ** 18,
    N=10 ** 225,
    Q_override=None,
    bin_w3=10 ** 15,
    bin_w4=2 * 10 ** 15,
    verbose=True,
):
    if igcd(a1, b1) != 1:
        return (False, {"error": f"gcd(a1, b1) = {igcd(a1, b1)} != 1"})
    if igcd(A, B) != 1:
        return (False, {"error": f"gcd(A, B) = {igcd(A, B)} != 1"})
    if not (0 < A < B):
        return (False, {"error": "Require 0 < A < B"})
    if L < 2:
        return (False, {"error": "Require chain length L >= 2"})
    if w1 <= 0 or w2 <= 0 or N <= 0 or R_num <= R_den:
        return (False, {"error": "Invalid positive parameters"})

    gap_set = set(gaps)
    if 0 in gap_set:
        return (False, {"error": "0 must be in S_0"})
    S0 = [m for m in range(U + 1) if m not in gap_set]

    B1_max = (a1 + b1) * U
    geom_sum = (B ** L - A ** L) // (B - A)
    BL_max = geom_sum * B1_max
    Q = (2 * BL_max + 1) if Q_override is None else Q_override
    if Q <= 2 * BL_max:
        return (False, {"error": "Carry-free violation: Q <= 2*BL_max"})

    k1 = {}
    m1 = {}
    for x in S0:
        for z in S0:
            d = x - z
            c = x + z
            if d not in k1 or c < k1[d]:
                k1[d] = c
            if c not in m1 or c < m1[c]:
                m1[c] = c

    D1 = {}
    for d1, c1 in k1.items():
        ad1 = a1 * d1
        wc1 = w1 * c1
        for d2, c2 in k1.items():
            v = ad1 + b1 * d2
            c = wc1 + w2 * c2
            prev = D1.get(v)
            if prev is None or c < prev[0]:
                D1[v] = (c, c1, c2)

    S1 = {}
    for s1, c1 in m1.items():
        as1 = a1 * s1
        wc1 = w1 * c1
        for s2, c2 in m1.items():
            v = as1 + b1 * s2
            c = wc1 + w2 * c2
            prev = S1.get(v)
            if prev is None or c < prev[0]:
                S1[v] = (c, c1, c2)

    y1_iv = iv_exp_neg_rat(w1, tau_den)
    y2_iv = iv_exp_neg_rat(w2, tau_den)
    tauD_den = tau_den * R_den
    x1_iv = iv_exp_neg_rat(R_num * w1, tauD_den)
    x2_iv = iv_exp_neg_rat(R_num * w2, tauD_den)
    sq1_iv = iv_exp_neg_rat(R_num * w1, 2 * tauD_den)
    sq2_iv = iv_exp_neg_rat(R_num * w2, 2 * tauD_den)

    maxc = 2 * U
    py1 = [(SCALE, SCALE)] * (maxc + 1)
    py2 = [(SCALE, SCALE)] * (maxc + 1)
    px1 = [(SCALE, SCALE)] * (maxc + 1)
    px2 = [(SCALE, SCALE)] * (maxc + 1)
    psq1 = [(SCALE, SCALE)] * (maxc + 1)
    psq2 = [(SCALE, SCALE)] * (maxc + 1)
    for i in range(1, maxc + 1):
        py1[i] = iv_mul(py1[i - 1], y1_iv)
        py2[i] = iv_mul(py2[i - 1], y2_iv)
        px1[i] = iv_mul(px1[i - 1], x1_iv)
        px2[i] = iv_mul(px2[i - 1], x2_iv)
        psq1[i] = iv_mul(psq1[i - 1], sq1_iv)
        psq2[i] = iv_mul(psq2[i - 1], sq2_iv)

    yS1_lo = {}
    yS1_hi = {}
    Z_S1_lo = 0
    Z_S1_hi = 0
    for u, (_, c1, c2) in S1.items():
        lo, hi = iv_mul(py1[c1], py2[c2])
        yS1_lo[u] = lo
        yS1_hi[u] = hi
        Z_S1_lo += lo
        Z_S1_hi += hi

    xD1_lo = {}
    xD1_hi = {}
    sqD1_hi = {}
    Z_D1_lo = 0
    Z_D1_hi = 0
    for u, (_, c1, c2) in D1.items():
        lo, hi = iv_mul(px1[c1], px2[c2])
        xD1_lo[u] = lo
        xD1_hi[u] = hi
        Z_D1_lo += lo
        Z_D1_hi += hi
        sqD1_hi[u] = iv_mul(psq1[c1], psq2[c2])[1]

    # 1) Bonferroni UPPER bound on Z_S2^{(L)}
    du_map = {}
    S_ge_B_hi = 0
    s_get = S1.get
    for u, (cu, _, _) in S1.items():
        ub = u - B
        e2 = s_get(ub)
        if e2 is not None:
            d = cu - e2[0]
            du_map[d] = du_map.get(d, 0) + yS1_lo[u]
            S_ge_B_hi += yS1_hi[u]
    dv_map = {}
    for v, (cv, _, _) in S1.items():
        va = v + A
        e2 = s_get(va)
        if e2 is not None:
            d = e2[0] - cv
            dv_map[d] = dv_map.get(d, 0) + yS1_lo[v]
    duk = sorted(du_map)
    dvk = sorted(dv_map)
    pref = [0] * (len(dvk) + 1)
    for i, key in enumerate(dvk):
        pref[i + 1] = pref[i] + dv_map[key]
    dS2_lo = 0
    j = 0
    for du in duk:
        while j < len(dvk) and dvk[j] < du:
            j += 1
        if j > 0:
            dS2_lo += (du_map[du] * pref[j]) // SCALE

    Z_S1_sq_hi = ceil_div(Z_S1_hi * Z_S1_hi, SCALE)
    Z_S1_sq_lo = (Z_S1_lo * Z_S1_lo) // SCALE
    fS2_lo = (dS2_lo * SCALE) // Z_S1_sq_hi
    S_ge_B_sq_hi = ceil_div(S_ge_B_hi * S_ge_B_hi, SCALE)
    fS_ov_hi = ceil_div(S_ge_B_sq_hi * SCALE, Z_S1_sq_lo)
    n_pairs = (L - 1) * (L - 2) // 2
    alpha_S_lo = (L - 1) * fS2_lo - n_pairs * fS_ov_hi
    if alpha_S_lo <= 0 or alpha_S_lo >= SCALE:
        return (False, {"error": f"Invalid alpha_S_lo={alpha_S_lo}"})

    # 2) Exhaustive LOWER bound on Z_D2^{(L)}
    diam_D1 = max(D1) - min(D1)
    s_gap = B - A
    dD2_hi = diff_layer_2d_hi(D1, xD1_hi, -B, A)
    Z_D1_2_lo = (Z_D1_lo * Z_D1_lo) // SCALE
    fD2_hi = ceil_div(dD2_hi * SCALE, Z_D1_2_lo)

    fD3_hi = 0
    if L >= 3:
        dD3_hi = diff_layer_3d_hi(D1, xD1_hi, -B, -s_gap, A, bin_w3)
        Z_D1_3_lo = (Z_D1_2_lo * Z_D1_lo) // SCALE
        fD3_hi = ceil_div(dD3_hi * SCALE, Z_D1_3_lo)

    fD4_hi = 0
    if L >= 4:
        dD4_hi = diff_layer_4d_hi(D1, xD1_hi, -B, -s_gap, -s_gap, A, bin_w4)
        Z_D1_4_lo = (Z_D1_3_lo * Z_D1_lo) // SCALE
        fD4_hi = ceil_div(dD4_hi * SCALE, Z_D1_4_lo)

    resid_hi, k_bounds, n_f1_cached = transfer_matrix_state9_hi(
        D1, sqD1_hi, Z_D1_lo, A, B, L, diam_D1
    )

    alpha_D_hi = (L - 1) * fD2_hi
    if L >= 3:
        alpha_D_hi += (L - 2) * fD3_hi
    if L >= 4:
        alpha_D_hi += (L - 3) * fD4_hi
    alpha_D_hi += resid_hi
    if alpha_D_hi >= SCALE:
        return (False, {"error": "alpha_D_hi >= 1"})

    # 3) Outward-rounded logarithms
    ln_ZD1_lo = iv_ln_rat_gt1(Z_D1_lo, SCALE)[0]
    ln_ZS1_hi = iv_ln_rat_gt1(Z_S1_hi, SCALE)[1]
    neg_ln_1m_aD_hi = iv_ln_rat_gt1(SCALE, SCALE - alpha_D_hi)[1]
    neg_ln_1m_aS_lo = iv_ln_rat_gt1(SCALE, SCALE - alpha_S_lo)[0]

    ln_ZDL_lo = L * ln_ZD1_lo - neg_ln_1m_aD_hi
    ln_ZSL_hi = L * ln_ZS1_hi - neg_ln_1m_aS_lo
    R_ln_ZSL_hi = ceil_div(R_num * ln_ZSL_hi, R_den)
    delta_lo = ln_ZDL_lo - R_ln_ZSL_hi

    # 4) Explicit finite-N penalty bound
    K_upper = len(D1) ** L
    Z_D1_L_hi = iv_pow_hi(Z_D1_hi, L)
    ln3_hi = iv_ln_rat_gt1(3, 1)[1]
    lnN_hi = iv_ln_rat_gt1(N, 1)[1]
    pen_per_label_hi = ln3_hi + ceil_div(lnN_hi, 2) + Z_D1_L_hi
    total_penalty_hi = K_upper * pen_per_label_hi
    main_term_lo = N * delta_lo
    net_margin_lo = main_term_lo - total_penalty_hi

    nondeg_ok = (N * SCALE > Z_D1_L_hi) and (N * px1[4][0] > Z_D1_L_hi)
    ok = (delta_lo > 0) and (net_margin_lo > 0) and nondeg_ok

    details = {
        "U": U,
        "A": A,
        "B": B,
        "L": L,
        "s_gap": s_gap,
        "Q_digits": len(str(Q)),
        "len_S0": len(S0),
        "len_D1": len(D1),
        "len_S1": len(S1),
        "fS2_lo_e18": fS2_lo // (10 ** 32),
        "fD2_hi_e18": fD2_hi // (10 ** 32),
        "fD3_hi_e18": fD3_hi // (10 ** 32),
        "fD4_hi_e18": fD4_hi // (10 ** 32),
        "resid_hi_e18": resid_hi // (10 ** 32),
        "delta_lo_scaled": delta_lo,
        "main_term_lo_int": main_term_lo // SCALE,
        "total_penalty_hi_int": ceil_div(total_penalty_hi, SCALE),
        "net_margin_lo_int": net_margin_lo // SCALE,
        "nondeg_ok": nondeg_ok,
        "R_str": format_rat(R_num, R_den),
        "max_k_bound": max(k_bounds),
        "n_f1_cached": n_f1_cached,
    }
    if verbose:
        sign = "+" if delta_lo >= 0 else "-"
        ad = abs(delta_lo)
        u18 = 10 ** 32
        print(f"Target R             = {details['R_str']}")
        print(f"Parameters           : U={U}, (a1,b1)=({a1},{b1}), (A,B)=({A},{B}), L={L}, N=10^{len(str(N))-1}")
        print(f"Carry-free check     : Q has {details['Q_digits']} digits, Q = 2*BL_max+1 (PASS)")
        print(f"M1 sizes             : |S0|={len(S0)}, |D1|={len(D1)}, |S1|={len(S1)}")
        print(f"Collision fractions  : fS2_lo={details['fS2_lo_e18']}e-18, fD2_hi={details['fD2_hi_e18']}e-18, fD3_hi={details['fD3_hi_e18']}e-18, fD4_hi={details['fD4_hi_e18']}e-18, resid_hi={details['resid_hi_e18']}e-18")
        print(f"Transfer matrix DP   : max|k_j|={details['max_k_bound']}, cached F1 entries={n_f1_cached}")
        print(f"Block Delta_lo       = {sign}{ad // u18}.{(ad % u18) // (10 ** 26):06d} x 10^-18")
        print(f"Main term N*Delta_lo > 10^{len(str(max(1, abs(details['main_term_lo_int']))))-1} (sign {'+' if details['main_term_lo_int'] > 0 else '-'})")
        print(f"Finite-N penalty_hi  < 10^{len(str(max(1, details['total_penalty_hi_int'])))-1}")
        print(f"Status               : {'CERTIFIED' if ok else 'REJECTED'}")
    return (ok, details)


def ast_zero_float_audit(filepath):
    """Verify via Python AST that this file contains 0 floats, 0 float() calls, 0 TrueDiv, 0 asserts."""
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)
    float_lits = 0
    float_calls = 0
    true_divs = 0
    asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Div):
            true_divs += 1
        elif isinstance(node, ast.Assert):
            asserts += 1
    return (float_lits == 0 and float_calls == 0 and true_divs == 0 and asserts == 0,
            {"float_lits": float_lits, "float_calls": float_calls, "true_divs": true_divs, "asserts": asserts})


def run_negative_controls(base):
    controls = [
        ("NC1_overclaimed_R", dict(base, R_num=base["R_num"] + 1)),
        ("NC2_carry_free_violation", dict(base, Q_override=10)),
        ("NC3_non_coprime_AB", dict(base, A=14150, B=14184)),
        ("NC4_too_small_N", dict(base, N=10 ** 100)),
        ("NC5_corrupted_semigroup", dict(base, gaps=(1, 2, 3, 6, 7))),
        ("NC6_small_gap_See2026_chained", dict(base, A=13963, B=13968, L=8, N=10 ** 75)),
        ("NC7_bad_scale_AB", dict(base, A=10001, B=10036, L=8, N=10 ** 75)),
        ("NC8_See2026_2var_cannot_reach_new_R", dict(base, A=13963, B=13968, L=2, N=10 ** 32)),
    ]
    passed = 0
    for name, params in controls:
        ok, info = verify_certificate(**params, verbose=False)
        if not ok:
            passed += 1
            reason = info.get("error", f"delta_lo_scaled={info.get('delta_lo_scaled')}, net_margin_lo_int={info.get('net_margin_lo_int')}")
            print(f"  [PASS] {name} REJECTED ({reason})")
        else:
            print(f"  [FAIL] {name} UNEXPECTEDLY PASSED!")
    return passed, len(controls)


def main():
    t0 = time.monotonic_ns()
    ast_ok, ast_counts = ast_zero_float_audit(os.path.abspath(__file__))
    print(f"AST zero-float audit : {'PASS' if ast_ok else 'FAIL'} {ast_counts}")
    if not ast_ok:
        sys.exit(1)

    base = dict(
        U=230,
        gaps=(1, 2, 3, 6, 7, 11),
        a1=71,
        b1=72,
        w1=16081466450610438,
        w2=16088727277398987,
        A=14149,
        B=14184,
        L=32,
        tau_den=10 ** 17,
        R_num=1272558363897332129,
        R_den=10 ** 18,
        N=10 ** 225,
    )
    print("\n=== Primary Certificate Verification ===")
    ok, details = verify_certificate(**base, verbose=True)
    if not ok:
        print("PRIMARY CERTIFICATE FAILED!")
        sys.exit(1)

    print("\n=== Planted-Error Negative Controls ===")
    nc_pass, nc_total = run_negative_controls(base)
    elapsed_ms = (time.monotonic_ns() - t0) // (10 ** 6)
    print(f"\nNegative controls    : {nc_pass}/{nc_total} rejected")
    print(f"Total runtime        : {elapsed_ms // 1000}.{elapsed_ms % 1000:03d}s")
    if nc_pass != nc_total:
        sys.exit(1)


if __name__ == "__main__":
    main()
