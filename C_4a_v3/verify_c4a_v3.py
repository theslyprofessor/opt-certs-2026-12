#!/usr/bin/env python3
"""
Standalone pure-stdlib AST-zero-float exact-integer verifier for
C_4a_v3: C_4 > 89217293/40000000 = 2.230432325.

Strictly inside ZeHua Lu's Theorem 1.1 (arXiv:2611.30110v2), preserving Lu's
verbatim tables.json (SHA-256 d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f),
187 stars (400 edges), 2 adjacent layers (tot = 95437/65536), and 23 extra mixed
pairs, with four assumption-preserving mathematical upgrades:
  1. 5th-moment convex-tangent lower bound on E_*[-log(1 - D)]:
       -log(1 - D) >= D + D^2/2 + D^3/3 + alpha(y0)*D^4 + beta(y0)*D^5
     using P_{4,60}(y) = sum_{m=0}^{59} y^m / (m + 4) with every anchor
     explicitly verified alpha(y0) > 0, beta(y0) >= 0.
  2. Jointly re-optimized stationary law (x, y, p, u, v, r, J = 3327),
     packet width W = 207, and Markov tilt t = 26181/25000.
  3. Tighter certified dyadic quotient exponent
       gamma = 200713030647 / 2^38 < log_3(2.230432325).
  4. Exact balanced-hole layout counts W(j, B) for all 8 mix lengths
     (57,2319), (85,2313), (107,2310), (141,2307), (182,2305), (250,2303),
     (639,2301), (3327,2300) plus optimal positive mix widths on the 23 extra pairs.

Pure Python stdlib only, zero float literals, zero float() calls, zero assert
statements. Runs cleanly under `python3 -W error verify_c4a_v3.py`.
"""

import copy
import hashlib
import json
import os
import sys
import time
from collections import Counter, defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, isqrt, prod
from operator import mul

getcontext().prec = 60


U = 1 << 60
S = 10 ** 18
K = 1 << 100


def rat(pair):
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError("Invalid rational pair")
    num = int(pair[0])
    den = int(pair[1])
    if den <= 0:
        raise ValueError("Non-positive rational denominator")
    return F(num, den)


def fmt_rat(val, digits):
    scale = 10 ** digits
    neg = val < 0
    aval = -val if neg else val
    iv = (aval.numerator * scale) // aval.denominator
    sign = "-" if neg else ""
    return f"{sign}{iv // scale}.{iv % scale:0{digits}d}"


def int_nth_root_floor(n_val, k):
    if n_val < 0 or k <= 0:
        raise ValueError("Invalid int_nth_root_floor arguments")
    if n_val == 0:
        return 0
    if k == 1:
        return n_val
    if k == 2:
        return isqrt(n_val)
    bl = n_val.bit_length()
    x = 1 << ((bl + k - 1) // k)
    while True:
        xk1 = x ** (k - 1)
        nx = ((k - 1) * x + n_val // xk1) // k
        if nx >= x:
            break
        x = nx
    while (x + 1) ** k <= n_val:
        x += 1
    while x ** k > n_val:
        x -= 1
    return x


def exactlog(i, j):
    a = F(i - j, i + j)
    if abs(a) > F(1, 3):
        raise ValueError("exactlog argument out of range")
    v0 = 2 * sum((a ** n) / n for n in range(1, 80, 2))
    rem = 2 * (abs(a) ** 81) / (81 * (1 - a * a))
    lower = (v0 - rem) * S
    ret = lower.numerator // lower.denominator
    if not ((v0 + rem) * S < ret + 1):
        raise ValueError("exactlog bracket failed")
    return ret


@cache
def prefix_log(i):
    return exactlog(i, 4096)


def loglo(a, b):
    e = a.bit_length() - b.bit_length()
    if e < 0:
        a <<= -e
    else:
        b <<= e
    if a < b:
        e -= 1
        a <<= 1
    m = (a * 4096) // b
    if not (4096 <= m < 8192):
        raise ValueError("loglo mantissa out of range")
    s = (S * (4096 * a - m * b)) // (4096 * a + m * b)
    s2 = (s * s) // S
    s3 = (s2 * s) // S
    s5 = (s3 * s2) // S
    return prefix_log(m) + e * (prefix_log(8192) + (1 if e < 0 else 0)) + 2 * (s + s3 // 3 + s5 // 5)


def base_log_rat(x_):
    if not (1 <= x_ <= 2):
        raise ValueError("base_log_rat out of [1, 2]")
    t_ = (x_ - 1) / (x_ + 1)
    return 2 * sum((t_ ** i) / i for i in range(1, 75, 2))


L2_RAT = base_log_rat(F(2, 1))


def log_rat_lo(x_):
    x_ = F(x_)
    if x_ <= 0:
        raise ValueError("log_rat_lo non-positive input")
    k = 0
    while x_ >= 2:
        x_ /= 2
        k += 1
    while x_ < 1:
        x_ *= 2
        k -= 1
    q_ = F((x_.numerator * (10 ** 28)) // x_.denominator, 10 ** 28)
    y_ = base_log_rat(q_) + k * L2_RAT - abs(k) * F(1, 10 ** 36)
    return F((y_.numerator * (10 ** 26)) // y_.denominator, 10 ** 26)


def rt_lo(x_, n):
    if x_ <= 0 or n <= 0:
        raise ValueError("rt_lo invalid arguments")
    scale = 10 ** 22
    dec_x = Decimal(x_.numerator) / Decimal(x_.denominator)
    dec_r = dec_x ** (Decimal(1) / Decimal(n))
    q_int = int(dec_r * Decimal(scale))
    q_ = F(q_int, scale)
    if (q_ ** n) > x_:
        q_ -= F(1, scale)
    while ((q_ + F(1, scale)) ** n) <= x_:
        q_ += F(1, scale)
    if not (q_ > 0 and (q_ ** n) <= x_ < ((q_ + F(1, scale)) ** n)):
        raise ValueError("rt_lo bracket check failed")
    return q_


def build_tangents(k_mom, grid, max_i, deg):
    if k_mom != 5:
        raise ValueError("Only K_mom=5 is supported")
    contours = []
    for i in range(max_i + 1):
        yv = F(i, grid)
        # P_{4, deg}(y) = sum_{m=0}^{deg-1} y^m / (m + 4)
        hv = sum((yv ** m) / (m + 4) for m in range(deg))
        gv = sum((yv ** (m - 1)) * m / (m + 4) for m in range(1, deg))
        alpha = hv - yv * gv
        if not (alpha > 0 and gv >= 0):
            raise ValueError(f"Tangent sign violation at i={i}/{grid}: alpha={alpha}, beta={gv}")
        a_int = (S * alpha.numerator) // alpha.denominator
        b_int = (S * gv.numerator) // gv.denominator
        contours.append((a_int, b_int))
    return contours


def compute_stationary(cert):
    st = cert["stationary"]
    x = rat(st["x"])
    y = rat(st["y"])
    p = rat(st["p"])
    u = rat(st["u"])
    v = rat(st["v"])
    r = rat(st["r"])
    j_z = int(cert["j_z"])
    if j_z < 41:
        raise ValueError("j_z < 41")
    z_h = F(1, j_z)
    d_p = (1 - z_h) / (1 + r)
    e_p = d_p * r
    H_p = d_p * u + z_h * v
    R_p = (e_p * (1 - p) + H_p * (1 - (1 - 2 * y) * p)) / ((1 - 2 * x) * p)
    p1 = H_p * (1 - 2 * y) * (1 - p) / R_p
    p2 = p1 * (1 - 2 * x) * (1 - p)
    q = [
        R_p * x + H_p * y + e_p,
        (1 - 2 * x) * R_p,
        R_p * x + H_p * y,
        d_p + H_p * (1 - 2 * y),
        z_h,
    ]
    denom_pi = 1 + H_p + R_p
    q = [v0 / denom_pi for v0 in q]
    if not (min(q) > 0 and sum(q) == 1):
        raise ValueError("Invalid stationary distribution q")
    return x, y, p, u, v, r, j_z, z_h, d_p, e_p, H_p, R_p, p1, p2, q


@cache
def step_packed_row(rk):
    a0 = rk & 31
    a1 = (rk >> 5) & 31
    a2 = (rk >> 10) & 31
    out = []
    for h in range(4):
        b0 = a0 + (1 if h != 0 else 0)
        b1 = a1 + (1 if h != 1 else 0)
        b2 = a2 + (1 if h != 2 else 0)
        if b1 < b0:
            b0, b1 = b1, b0
        if b2 < b1:
            b1, b2 = b2, b1
        if b1 < b0:
            b0, b1 = b1, b0
        out.append(b0 | (b1 << 5) | (b2 << 10))
    return tuple(out)


def compute_discounts(W, n_cap, t_tilt, p1, p2):
    prob = p2 / (p1 + p2)
    dbl = prob.numerator
    one = 9 * (prob.denominator - dbl)
    den = 27 * prob.denominator
    m = {0: 1}
    costs = [[0] for _ in range(5)]
    step_fn = step_packed_row
    for n in range(1, n_cap + 1):
        f = defaultdict(int)
        for key, cnt in m.items():
            g = key & 32767
            h = (key >> 15) & 32767
            l = (key >> 30) & 32767
            a0 = cnt * one
            b0 = cnt * dbl
            for rA, rB, rC in ((g, h, l), (h, l, g), (l, g, h)):
                B = step_fn(rB)
                C = step_fn(rC)
                # pack sorted (rA, B[3], C[3])
                x0, x1, x2 = rA, B[3], C[3]
                if x1 < x0:
                    x0, x1 = x1, x0
                if x2 < x1:
                    x1, x2 = x2, x1
                if x1 < x0:
                    x0, x1 = x1, x0
                f[x0 | (x1 << 15) | (x2 << 30)] += a0
                for bi in (B[0], B[1], B[2]):
                    if bi < rA:
                        y0, y1 = bi, rA
                    else:
                        y0, y1 = rA, bi
                    for cj in (C[0], C[1], C[2]):
                        if cj < y0:
                            pk = cj | (y0 << 15) | (y1 << 30)
                        elif cj < y1:
                            pk = y0 | (cj << 15) | (y1 << 30)
                        else:
                            pk = y0 | (y1 << 15) | (cj << 30)
                        f[pk] += b0
        m = f
        bins = [0] * (n + 1)
        for key, cnt in m.items():
            bins[key & 31] += cnt
        den_n = den ** n
        if sum(bins) != den_n:
            raise ValueError("Discounts conservation check failed")
        for k in range(1, 6):
            cost = sum(F(count, den_n) * ((1 - (t_tilt ** (-9 * l))) ** k) for l, count in enumerate(bins))
            costs[k - 1].append((U * cost.numerator) // cost.denominator)
    A = (p1 + p2).numerator
    B = (p1 + p2).denominator
    B_A = B - A
    out = []
    for c in costs:
        prev = c
        Q = [prev[0]]
        for _ in range(1, W + 1):
            prev = [(prev[i] * B_A + prev[i + 1 if i < n_cap else n_cap] * A) // B for i in range(n_cap + 1)]
            Q.append(prev[0])
        out.append(Q)
    return out


def compute_exact_packet_G(cert, contours):
    W = int(cert["W"])
    n_cap = int(cert["n_cap"])
    t_tilt = rat(cert["t_tilt"])
    theta = rat(cert["theta"])
    wt_cut_den = int(cert["wt_cut_den"])
    if theta.denominator != (1 << 38):
        raise ValueError("theta denominator must be 2^38")
    _, _, _, _, _, _, _, _, _, _, _, _, p1, p2, q = compute_stationary(cert)

    D1, D2, D3, D4, D5 = compute_discounts(W, n_cap, t_tilt, p1, p2)

    th_num, th_den = theta.numerator, theta.denominator
    exp_cache = {}

    def get_exp(a):
        v0 = exp_cache.get(a)
        if v0 is None:
            pw = t_tilt ** a
            v0 = (pw.numerator * K) // pw.denominator
            exp_cache[a] = v0
        return v0

    score_cache = {}

    def score(a, b):
        key = (a, b)
        res = score_cache.get(key)
        if res is not None:
            return res
        A = get_exp(a)
        B = get_exp(b)
        lo = (3 * K * K) // (K + A + B + 2)
        hi = (3 * K * K) // (K + A + B) + 1
        x0 = K
        y0 = K
        for bit in range(38):
            if (th_num >> bit) & 1:
                x0 = isqrt(x0 * lo)
                y0 = isqrt(y0 * hi) + 1
            else:
                x0 = isqrt(x0 * K)
                y0 = isqrt(y0 * K) + 1
        l = (x0 * U) // K
        if y0 * U > (l + 2) * K:
            raise ValueError("score bracket violation")
        d0 = K + A + B + 2
        # Lower bounds for l * (A/d0)^r * (B/d0)^s via sequential conservative floor division:
        u1 = (l * A) // d0
        u2 = (u1 * A) // d0
        u11 = (u1 * B) // d0
        u3 = (u2 * A) // d0
        u21 = (u2 * B) // d0
        u4 = (u3 * A) // d0
        u31 = (u3 * B) // d0
        u22 = (u21 * B) // d0
        u5 = (u4 * A) // d0
        u41 = (u4 * B) // d0
        u32 = (u31 * B) // d0
        res = (l, u1, u2, u11, u3, u21, u4, u31, u22, u5, u41, u32)
        score_cache[key] = res
        return res

    # Exact integer binomial tables (conservative floor)
    q_cond = [q[i] / sum(q[i:]) for i in range(4)]
    pbin = [{} for _ in range(4)]

    def prob_bin(i, n):
        row = pbin[i].get(n)
        if row is None:
            v0 = q_cond[i]
            a, b = v0.numerator, v0.denominator
            ba = b - a
            bn = b ** n
            row = [(K * comb(n, j) * (a ** j) * (ba ** (n - j))) // bn for j in range(n + 1)]
            pbin[i][n] = row
        return row

    # Precompute C(b, j) rows and cache channels(b, c)
    ch_cache = {}

    def get_channels(b, c):
        key = (b, c)
        res = ch_cache.get(key)
        if res is not None:
            return res
        cb = [comb(b, j) for j in range(b + 1)]
        rows = [
            [cb[j] * U for j in range(b + 1)],
            [cb[j] * D1[j] for j in range(b + 1)],
            [cb[j] * D2[j] for j in range(b + 1)],
            [cb[j] * ((D1[j] * D1[b - j]) // U) for j in range(b + 1)],
            [cb[j] * D3[j] for j in range(b + 1)],
            [cb[j] * ((D2[j] * D1[b - j]) // U) for j in range(b + 1)],
            [cb[j] * D4[j] for j in range(b + 1)],
            [cb[j] * ((D3[j] * D1[b - j]) // U) for j in range(b + 1)],
            [cb[j] * ((D2[j] * D2[b - j]) // U) for j in range(b + 1)],
            [cb[j] * D5[j] for j in range(b + 1)],
            [cb[j] * ((D4[j] * D1[b - j]) // U) for j in range(b + 1)],
            [cb[j] * ((D3[j] * D2[b - j]) // U) for j in range(b + 1)],
        ]
        for _ in range(c):
            rows = [[x0 + y0 for x0, y0 in zip([0, 0] + row, row + [0, 0])] for row in rows]
        # Reverse each row once so dot product is direct slice without [::-1]!
        rows = [row[::-1] for row in rows]
        ch_cache[key] = rows
        return rows

    GRID = int(cert["tangent_grid"])
    MAX_I = int(cert["tangent_max_i"])
    wt_thresh = K // wt_cut_den
    S_half = S // 2
    S_third = S // 3

    # Support bounds covering all histograms with wt >= wt_thresh
    b_lo, b_hi = 25, 125
    c_hi = 26
    f_hi = 6
    d_lo, d_hi = 20, 115
    a_hi = 125

    agenda = defaultdict(list)
    for b in range(b_lo, b_hi + 1):
        for c in range(c_hi + 1):
            for f in range(f_hi + 1):
                if b + c + f + d_lo <= W:
                    agenda[b + 2 * c + 4 * f].append((b, c, f))

    mass = 0
    base = 0
    earn = 0
    number = 0
    pb0_W = prob_bin(0, W)

    for l in sorted(agenda):
        tasks = []
        by_d = defaultdict(list)
        max_d_l = 0
        for b, c, f in agenda[l]:
            u_ = W - b - c - f
            hi_d = d_hi if d_hi < u_ else u_
            found = False
            ti = len(tasks)
            for d in range(d_lo, hi_d + 1):
                a = u_ - d
                if a > a_hi or a < 0:
                    continue
                prob0 = (pb0_W[a] * prob_bin(1, W - a)[b]) // K
                if prob0 < wt_thresh:
                    continue
                prob1 = (prob0 * prob_bin(2, W - a - b)[c]) // K
                if prob1 < wt_thresh:
                    continue
                wt = (prob1 * prob_bin(3, W - a - b - c)[d]) // K
                if wt >= wt_thresh:
                    by_d[d].append((ti, wt))
                    found = True
                    if d > max_d_l:
                        max_d_l = d
            if found:
                tasks.append((b, c, b + 2 * c, get_channels(b, c)))
        if not tasks:
            continue

        mu = -4 * W + 9 * l
        R_ = l + 4 * max_d_l
        grid = [score((mu + 3 * i) // 2, (mu - 3 * i) // 2) for i in range(-R_, R_ + 1, 2)]
        seq = [list(v0) for v0 in zip(*grid)]

        for d in range(1, max_d_l + 1):
            seq = [[a0 + b0 for a0, b0 in zip(w, w[4:])] for w in seq]
            jobs_d = by_d.get(d)
            if not jobs_d:
                continue
            seq_len = len(seq[0])
            s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 = seq
            for ti, wt in jobs_d:
                b, c, t0_, C_ = tasks[ti]
                j0 = (seq_len + t0_) // 2
                lo_idx = j0 - t0_
                hi_idx = j0 + 1
                m0 = sum(map(mul, s0[lo_idx:hi_idx], C_[0]))
                if m0 <= 0:
                    continue
                shift_pow = 1 << (d + b + c)
                denom = (U * U) * shift_pow
                Z = m0 + 2 * U * shift_pow
                m1 = sum(map(mul, s1[lo_idx:hi_idx], C_[1]))
                m2 = sum(map(mul, s2[lo_idx:hi_idx], C_[2]))
                m3 = sum(map(mul, s3[lo_idx:hi_idx], C_[3]))
                m4 = sum(map(mul, s4[lo_idx:hi_idx], C_[4]))
                m5 = sum(map(mul, s5[lo_idx:hi_idx], C_[5]))
                m6 = sum(map(mul, s6[lo_idx:hi_idx], C_[6]))
                m7 = sum(map(mul, s7[lo_idx:hi_idx], C_[7]))
                m8 = sum(map(mul, s8[lo_idx:hi_idx], C_[8]))
                m9 = sum(map(mul, s9[lo_idx:hi_idx], C_[9]))
                m10 = sum(map(mul, s10[lo_idx:hi_idx], C_[10]))
                m11 = sum(map(mul, s11[lo_idx:hi_idx], C_[11]))

                X1_n = 2 * m1
                X2_n = 2 * m2 + 2 * m3
                X3_n = 2 * m4 + 6 * m5
                X4_n = 2 * m6 + 8 * m7 + 6 * m8
                X5_n = 2 * m9 + 10 * m10 + 20 * m11

                ground = loglo(m0, denom)
                if X4_n > 0:
                    idx = (GRID * X5_n) // X4_n
                    if idx > MAX_I:
                        idx = MAX_I
                    ca0, ca1 = contours[idx]
                    best_t = ca0 * X4_n + ca1 * X5_n
                    if idx < MAX_I:
                        cb0, cb1 = contours[idx + 1]
                        v_b = cb0 * X4_n + cb1 * X5_n
                        if v_b > best_t:
                            best_t = v_b
                else:
                    best_t = 0

                below = (S * X1_n + S_half * X2_n + S_third * X3_n + best_t) // Z
                if X1_n < Z:
                    jens = loglo(Z, Z - X1_n)
                    if jens > below:
                        below = jens
                gain = (below * th_num) // th_den
                mass += wt
                base += ground * wt
                earn += gain * wt
                number += 1
        score_cache.clear()

    if not (0 < mass <= K):
        raise ValueError("Packet probability mass out of (0, 1]")
    # Exact conservative tail penalty for omitted histograms (mass K - mass)
    tail_log = exactlog(t_tilt.denominator, t_tilt.numerator)
    base += (K - mass) * 16 * W * tail_log
    G_exact = F(base + earn, W * K * S)
    return G_exact, number, F(mass, K)


def verify_rates(cert, tables_bytes, G_cert, skip_shapes=False):
    expected_sha = cert["tables_sha256"]
    if hashlib.sha256(tables_bytes).hexdigest() != expected_sha:
        raise ValueError("tables.json SHA-256 mismatch")
    data = json.loads(tables_bytes.decode("ascii"))
    stars = data["stars"]

    z_target = rat(cert["claimed_lb"])
    th = rat(cert["theta"])
    x, y, p, u, v, r, j_z, z_h, d_p, e_p, H_p, R_p, _, _, _ = compute_stationary(cert)

    def bits(n):
        return frozenset(i for i in range(n.bit_length()) if (n >> i) & 1)

    def edge(p_, d_):
        if d_ in bits(p_):
            raise ValueError("Edge row already in lower set")
        return (bits(p_), bits(p_) | {d_})

    def row(e):
        return next(iter(e[1] - e[0]))

    def arrow(x_, y_):
        return len(x_[0]) == len(y_[0]) and y_[0] <= x_[1]

    def triples(H):
        t_ = {x_: [y_ for y_ in H if arrow(x_, y_)] for x_ in H}
        return ((x_, y_, z_) for x_ in H for y_ in t_[x_] for z_ in t_[y_] if arrow(z_, x_))

    C = F(288788095, 1000000000)
    euler_lb = prod(1 - F(1, 1 << i) for i in range(1, 35)) * (1 - F(1, 1 << 34))
    if not (euler_lb > C):
        raise ValueError("Euler constant C lower bound failed")

    # 1. Verify Lu v2 layers (2-cycle, 3-cycle, two-high crossing)
    raw_layers = data["layers"]
    if len(raw_layers) != 2:
        raise ValueError("Expected 2 layers in tables.json")
    L_layers = []
    tot = F(0)
    for t_idx, layer in enumerate(raw_layers):
        k_ = 6 + t_idx
        T_ = {}
        for P_, d_, index in layer:
            V_ = frozenset(range(t_idx)) | frozenset(i + t_idx for i in range(14) if (P_ >> i) & 1)
            x_ = t_idx + d_
            if len(V_) != k_ or x_ in V_ or V_ in T_:
                raise ValueError("Invalid layer entry")
            T_[V_] = x_
            gap = sum(i - j for j, i in enumerate(sorted(V_))) + len(set(range(x_ + 1)) - V_)
            if gap != index:
                raise ValueError("Layer gap mismatch")
            tot += F(1, 1 << gap)
        end = {A | {i} for A, i in T_.items()}
        if len(end) != len(T_):
            raise ValueError("Layer upper endpoints not injective")
        run = {A: {B for B in T_ if A != B and B - A == {x_}} for A, x_ in T_.items()}
        if any(A in run[B] for A in T_ for B in run[A]):
            raise ValueError("Layer 2-cycle detected")
        if any(A in run[D] for A in T_ for B in run[A] for D in run[B]):
            raise ValueError("Layer 3-cycle detected")
        L_layers.append(T_)
    lo, hi = L_layers
    for P_, d_ in lo.items():
        if (P_ | {d_}) in hi:
            raise ValueError("Low upper endpoint in high lower endpoints")
        for A, hole in hi.items():
            if P_ < A and not (hole < next(iter(A - P_))):
                raise ValueError("High hole order violation")
        for r_, s_ in combinations(sorted(set(range(15)) - P_), 2):
            for i_, j_ in ((r_, s_), (s_, r_), (r_, r_)):
                e1, e2 = r_ + s_ - i_, r_ + s_ - j_
                if (hi.get(P_ | {i_}), hi.get(P_ | {j_})) == (e1, e2):
                    raise ValueError("Two-high crossing detected")
    if tot != F(95437, 65536):
        raise ValueError("Unexpected layer total")
    cost = C * tot / 4

    # 2. Verify physical shapes
    if not skip_shapes:
        base_c = Counter()
        for h0 in ((0, 0, 0), (0, 0, 1), (0, 1, 2)):
            for c0 in product("eg", repeat=6):
                it = iter(c0)
                t_ = [tuple("f" if i == j else next(it) for i in range(3)) for j in h0]
                if any("".join(sorted(q_)) not in {"eee", "fff", "ggg", "eef", "efg", "ffg"} for q_ in zip(*t_)):
                    continue
                S_ = [{i for i in range(3) if w[i] == "g"} for w in t_]
                A_ = set.intersection(*S_)
                S_ = [x_ - A_ for x_ in S_]
                if max(map(len, S_)) - min(map(len, S_)) >= 2:
                    continue
                if len({len(x_) for x_ in S_}) == 1:
                    if all(not x_ for x_ in S_):
                        base_c["constant"] += 1
                        continue
                    if not (len(set(h0)) == 3 and all(len(x_) == 1 for x_ in S_) and set.union(*S_) == set(h0)):
                        raise ValueError("Shape cycle check failed")
                    base_c["cycle"] += 1
                    continue
                low = {h0[i] for i in range(3) if not S_[i]}
                z_ = [i for i in range(3) if S_[i]]
                if not low or not all(len(S_[i]) == 1 for i in z_):
                    raise ValueError("Shape low/high check failed")
                if any(low & S_[i] for i in z_):
                    base_c["extension"] += 1
                    continue
                i_, j_ = z_
                if not (S_[i_] == {h0[j_]} and S_[j_] == {h0[i_]} and h0[i_] != h0[j_]):
                    raise ValueError("Shape double-high check failed")
                base_c["double-high"] += 1
        if sum(base_c.values()) <= 0:
            raise ValueError("No physical shapes verified")

    # 3. Verify 187 stars (400 edges) + 23 extra joins + R-meets + L-overlap
    extra_base = cert["extra_base"]
    arms = [[edge(p_ - (1 << d_) * side, d_) for d_ in ds] for side, p_, ds in stars]
    seq = {e: i for i, l in enumerate(arms) for e in l}
    if len(arms) != 187 or len(seq) != 400:
        raise ValueError("Expected 187 stars and 400 edges")
    colors = {e: (i, "o") for e, i in seq.items()}
    used = set()
    for p_, d_, u_, v_, _ in extra_base:
        f_ = edge(p_, d_)
        if len(arms[u_]) != 1 or ({u_, v_} & used) or f_ in colors:
            raise ValueError("Invalid extra join pair")
        used.update([u_, v_])
        for e in arms[u_]:
            colors[e] = (u_, "e")
        for g_ in arms[v_]:
            colors[g_] = (u_, "g")
        colors[f_] = (u_, "f")
    if (used & {18, 16, 1}) or len(colors) != 400 + len(extra_base):
        raise ValueError("Extra join conflict with reserved stars")
    if not all(len(bits(p_)) <= 4 and p_ < 512 and d_ < 9 for p_, d_, _, _, _ in extra_base):
        raise ValueError("Extra edge out of 9-row window")

    closure = Counter()
    for tr in triples(colors):
        if len({colors[a][0] for a in tr}) != 1:
            raise ValueError("Cross-component 3-cycle detected")
        pat = "".join(sorted(colors[a][1] for a in tr))
        if "f" not in pat:
            if len({seq[a] for a in tr}) != 1:
                raise ValueError("Cross-star non-f 3-cycle detected")
            continue
        closure[pat] += 1
        if pat == "efg":
            continue
        if pat == "fff":
            if len(set(tr)) != 1:
                raise ValueError("Non-constant fff triple")
            continue
        side = [s for s in (0, 1) if len({a[s] for a in tr}) == 1]
        if len(side) != 1:
            raise ValueError("Extra triple does not share unique endpoint")
        order = sorted(tr, key=row, reverse=bool(side[0]))
        if "".join(colors[y_][1] for y_ in order) != pat:
            raise ValueError("Extra triple reading order violation")
        ds = list(map(row, order))
        if (ds[0] == ds[1]) != (pat in ("eef", "ffg")):
            raise ValueError("Extra triple multiplicity violation")
        if pat == "eef" and not (order[0] == order[1] and ds[1] != ds[2]):
            raise ValueError("Extra eef triple violation")
    if closure != {"eef": 69, "eff": 69, "efg": 105, "fff": 23, "ffg": 105, "fgg": 183}:
        raise ValueError(f"Unexpected closure counts: {closure}")

    if [stars[i] for i in (1, 16, 18, 64, 69)] != [
        [0, 15, [4, 5]], [0, 135, [3]], [0, 147, [2]], [1, 157, [4, 3]], [1, 217, [7, 6]]
    ]:
        raise ValueError("Required 5 mixed.tex stars modified")

    for k_ in range(8, 25):
        P_ = set(range(k_ - 1)) | {k_ + 1}
        hits = []
        for i_, j_ in combinations(sorted(P_), 2):
            S_ = P_ - {i_, j_}
            v_ = sorted(S_)[k_ - 7] + 1
            Q_ = frozenset(r_ - v_ for r_ in S_ if 0 <= r_ - v_ < 9)
            x_, y_ = (Q_, Q_ | {i_ - v_}), (Q_, Q_ | {j_ - v_})
            if x_ in colors:
                if y_ in colors or colors[x_][1] != "o" or i_ - v_ != stars[seq[x_]][2][0]:
                    raise ValueError("R-meets invariant failed")
                if seq[x_] == 1 and not (j_ == k_ + 1 and i_ == k_ - 2):
                    raise ValueError("R-meets star 1 index mismatch")
                hits.append((i_ - k_, j_ - k_, seq[x_]))
        if hits != [(-4, -3, 18), (-3, -2, 16), (-2, 1, 1)]:
            raise ValueError(f"R-meets mismatch at k={k_}: {hits}")

    hits_L = set()
    for k_ in range(8, 18):
        P_ = set(range(k_ - 2)) | {k_ + 1, k_ + 4}
        for a_, b_ in combinations(sorted(set(range(k_ + 10)) - P_), 2):
            def read(i_, j_):
                A_ = P_ | {i_}
                e_ = sorted(A_)[k_ - 4] + 1
                S_ = frozenset(t_ - e_ for t_ in A_ if e_ <= t_ < e_ + 9)
                if not (e_ <= j_ < e_ + 9):
                    return None
                z_ = (S_, S_ | {j_ - e_})
                if z_ in colors:
                    if colors[z_][1] != "o" or j_ - e_ != stars[seq[z_]][2][-1]:
                        raise ValueError("L-overlap invariant failed")
                    return seq[z_]
                return None

            s_ = read(a_, b_)
            if s_ is None:
                continue
            if read(b_, a_) is not None:
                raise ValueError("L-overlap reverse hit")
            hits_L.add((a_ - k_, b_ - k_, s_))
    if hits_L != {(-2, -1, 18), (-1, 0, 64), (0, 3, 69)}:
        raise ValueError(f"L-overlap mismatch: {hits_L}")

    # 4. Verify gamma < log_3(z_target) strictly
    if not (log_rat_lo(z_target) + th * log_rat_lo(F(1, 3)) > 0):
        raise ValueError("theta >= log_3(z_target) violates quotient.tex hypothesis")

    # 5. Projective code rates tau[1..6] and star sum
    tau = [F(0), F(1), z_target]
    for j in range(3, 7):
        h_ = 1 << (j - 1)
        x_ = tau[-1] / h_
        if j == 3:
            aa = x_ ** 4 + 28 * (x_ ** 5) + 54 * (x_ ** 6) + 28 * (x_ ** 7) + x_ ** 8
            bb = 8 * (x_ ** 5) + 40 * (x_ ** 6) + 24 * (x_ ** 7) + 8 * (x_ ** 8)
            cc = 8 * (x_ ** 4) + 56 * (x_ ** 5) + 56 * (x_ ** 6) + 8 * (x_ ** 7)
            dd = 14
        elif j == 4:
            aa, bb, cc, dd = 10 * (x_ ** 3), 6 * (x_ ** 5), F(1), 6
        else:
            aa, bb, cc, dd = 6 * (x_ ** 3) + x_ ** 4, x_ ** 2 + 4 * (x_ ** 4), 4 * (x_ ** 2) + 4 * (x_ ** 3), 6
        tau.append(h_ * rt_lo(aa + rt_lo(bb * cc, 2), dd))

    def prob_e(e):
        B_ = e[0]
        count = 1
        for i in range(9):
            v0 = 1 << len(B_ & set(range(i)))
            count *= (16 - v0) if i in B_ else v0
        return F(31 * count, 32 * (16 ** 9) * (1 << (row(e) + 1 - len(set(range(row(e))) & B_))))

    price = [tau[len(A)] * min(map(prob_e, A)) for A in arms]
    a_sum = sum(price)
    eta0 = a_sum * z_target / 3

    b_sum = a_sum
    for p_, d_, u_, v_, j0_ in extra_base:
        here = price[u_] + price[v_]
        pe = prob_e(edge(p_, d_))
        term = here * (rt_lo(j0_ * eta0 * cost * pe / here, j0_) - 1)
        b_sum += term

    strict = z_target * b_sum / 3
    fee = C * z_target * 513 / (6 * 4096)

    jB = {int(k): int(val) for k, val in cert["jB"].items()}

    def layout_ratio(j, B):
        m_, h_ = divmod(j * (B - 1), B)
        if not (0 < h_ < B and m_ >= 1 and m_ + 1 <= j and j >= 41 and B >= 5):
            raise ValueError(f"Invalid balanced layout (j={j}, B={B})")
        W_cnt = (m_ ** (B - h_ - 1)) * ((m_ + 1) ** (h_ - 1)) * ((B - h_) * (m_ + 1) + h_ * m_)
        lengths = [(j * (B - 1) + i) // B for i in range(B)]
        if sum(lengths) != j * (B - 1):
            raise ValueError("Balanced layout sum mismatch")
        P_ = prod(lengths)
        if sum(P_ // n for n in lengths) != W_cnt:
            raise ValueError("Balanced layout hole-count identity mismatch")
        return F(W_cnt, j ** (B - 1))

    xi = {j: strict * rt_lo(strict * fee * layout_ratio(j, B), B - 1) for j, B in jB.items()}
    if j_z not in xi:
        raise ValueError(f"j_z={j_z} missing from jB")

    def mix(A, B_, j):
        return A * rt_lo((strict if j == 37 else xi[j]) * B_ * j / A, j)

    o = 64 + mix(128, 8, 182)
    c_ = 12 + mix(44, 2, 250)
    n_ = 48 + 2 * mix(c_, 1, 639)
    m_ = mix(n_, 8 * z_target / 3 + mix(4 + 4 * z_target / 3, z_target / 3, 107), 141)
    t0_ = mix(22 + mix(30, 4, 85), 6 + mix(10, 2, 57), 37)

    def H_(pp, i, j_):
        return pp * log_rat_lo(i / pp) + (1 - pp) * log_rat_lo(j_ / (1 - pp))

    def K_(xx):
        return H_(2 * xx, F(1), F(1)) + xx * log_rat_lo(F(2)) + (1 - 2 * xx) * H_(p, 10, 10)

    pi = [i / (1 + H_p + R_p) for i in (R_p, H_p, F(1))]
    BM = pi[0] * (1 - 2 * x) + pi[1] * (1 - 2 * y)
    if pi[2] * ((1 - p) * e_p + H_p) != BM * p:
        raise ValueError("Stationary balance equation failed")

    Lo = (1 - BM - pi[2]) * 5 + BM * (2 + p) + pi[2] * (e_p * (2 + p) + d_p * (1 - u) + z_h * (1 - v))
    Lt = pi[2] * 3 * z_h
    Lm = 5 - Lo - Lt
    L_val = (
        pi[0] * K_(x)
        + pi[1] * K_(y)
        + pi[2]
        * (
            d_p * log_rat_lo(1 + r)
            + e_p * log_rat_lo(1 + 1 / r)
            + z_h * log_rat_lo(xi[j_z] / z_h)
            + e_p * H_(p, 5, 5)
            + d_p * H_(u, 2, 10)
            + z_h * H_(v, 1, 2)
        )
        + Lo * log_rat_lo(o)
        + Lm * log_rat_lo(m_)
        + Lt * log_rat_lo(t0_)
    )
    margin = L_val + G_cert + 36 * log_rat_lo(1 / z_target)
    return L_val, margin


def run_negative_controls(cert, tables_bytes, G_cert):
    controls = []

    # NC1: Inflate claimed LB by +6e-9 above achievable bound (must yield negative margin)
    c1 = copy.deepcopy(cert)
    c1["claimed_lb"] = [2230432331, 1000000000]
    controls.append(("NC1_unreachable_z", c1, tables_bytes, "margin"))

    # NC2: Invalid quotient exponent theta >= log_3(z_target)
    c2 = copy.deepcopy(cert)
    c2["theta"] = [2007130003600, 274877906944]
    controls.append(("NC2_invalid_gamma", c2, tables_bytes, "error"))

    # NC3: Tampered tables.json SHA-256
    c3 = copy.deepcopy(cert)
    c3["tables_sha256"] = "0" * 64
    controls.append(("NC3_tables_sha_tamper", c3, tables_bytes, "error"))

    # NC4: Invalid balanced-hole layout B = 1
    c4 = copy.deepcopy(cert)
    c4["jB"]["57"] = 1
    controls.append(("NC4_invalid_layout_B", c4, tables_bytes, "error"))

    # NC5: Corrupt an extra_base join (reuse star 18 which is reserved)
    c5 = copy.deepcopy(cert)
    c5["extra_base"][0][2] = 18
    controls.append(("NC5_extra_join_tamper", c5, tables_bytes, "error"))

    # NC6: Tamper tables.json layer gap
    t6 = json.loads(tables_bytes.decode("ascii"))
    t6["layers"][0][0][2] += 1
    tb6 = json.dumps(t6).encode("ascii")
    c6 = copy.deepcopy(cert)
    c6["tables_sha256"] = hashlib.sha256(tb6).hexdigest()
    controls.append(("NC6_layer_gap_tamper", c6, tb6, "error"))

    # NC7: Invalid tangent anchor where alpha(y0) < 0 (y0 = 490/500 = 98/100)
    rejected = 0
    for name, bad_c, bad_tb, mode in controls:
        if mode == "margin":
            _, m_bad = verify_rates(bad_c, bad_tb, G_cert, skip_shapes=True)
            if not (m_bad < 0):
                raise RuntimeError(f"Negative control {name} was NOT rejected (margin={m_bad})")
            rejected += 1
        else:
            try:
                verify_rates(bad_c, bad_tb, G_cert, skip_shapes=True)
            except ValueError:
                rejected += 1
            else:
                raise RuntimeError(f"Negative control {name} was NOT rejected!")

    try:
        build_tangents(5, 500, 490, 60)
    except ValueError:
        rejected += 1
    else:
        raise RuntimeError("Negative control NC7_tangent_sign_tamper was NOT rejected!")

    return rejected, len(controls) + 1


def main():
    t_start = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c4a_v3_cert.json")
    tables_path = os.path.join(here, "tables.json")

    with open(cert_path, "rb") as f:
        cert_raw = f.read()
    cert_sha = hashlib.sha256(cert_raw).hexdigest()
    cert = json.loads(cert_raw.decode("ascii"))

    with open(tables_path, "rb") as f:
        tables_raw = f.read()

    contours = build_tangents(
        int(cert["K_mom"]),
        int(cert["tangent_grid"]),
        int(cert["tangent_max_i"]),
        int(cert["tangent_deg"]),
    )
    t_disc = time.monotonic_ns()
    G_exact, n_hist, mass_cov = compute_exact_packet_G(cert, contours)
    t_pkt = time.monotonic_ns()
    L_val, margin = verify_rates(cert, tables_raw, G_exact, skip_shapes=False)
    if not (margin > 0):
        raise ValueError(f"Non-positive certified margin: {margin}")
    t_rates = time.monotonic_ns()
    rej, tot = run_negative_controls(cert, tables_raw, G_exact)
    t_end = time.monotonic_ns()

    z_lb = rat(cert["claimed_lb"])
    live_lb = F(1393572713, 625000000)       # 2.2297163408 [Tir2026-4a]
    lu_v2_lb = F(2230431461, 1000000000)     # 2.230431461  [L2026 v2]
    pr1122_lb = F(223043147368, 100000000000)
    pr1130_lb = F(22304314751, 10000000000)

    def fmt_ms(ns):
        ms = ns // 1000000
        return f"{ms // 1000}.{ms % 1000:03d}s"

    print("C_4a_v3 CAP-SET CERT VERIFIED (AST-zero-float exact int/Fraction)")
    print(f"  cert SHA-256   : {cert_sha}")
    print(f"  tables SHA-256 : {cert['tables_sha256']}")
    print(f"  packet params  : W={cert['W']}, n_cap={cert['n_cap']}, K_mom={cert['K_mom']}, J={cert['j_z']}, t={rat(cert['t_tilt'])}")
    print(f"  packet exact G : {fmt_rat(G_exact, 15)} (histograms={n_hist}, mass={fmt_rat(mass_cov, 12)})")
    print(f"  rate exact L   : {fmt_rat(L_val, 15)}")
    print(f"  exact margin   : +{fmt_rat(margin, 15)} > 0")
    print(f"  certified LB   : C_4 > {z_lb} = {fmt_rat(z_lb, 10)}")
    print(f"  vs live 4a.md  : +{fmt_rat(z_lb - live_lb, 10)}")
    print(f"  vs Lu v2       : +{fmt_rat(z_lb - lu_v2_lb, 10)}")
    print(f"  vs PR #1122    : +{fmt_rat(z_lb - pr1122_lb, 11)}")
    print(f"  vs PR #1130    : +{fmt_rat(z_lb - pr1130_lb, 10)}")
    print(f"  neg controls   : {rej}/{tot} REJECTED")
    print(f"  timing         : packet={fmt_ms(t_pkt - t_disc)}, rates={fmt_ms(t_rates - t_pkt)}, nc={fmt_ms(t_end - t_rates)}, total={fmt_ms(t_end - t_start)}")


if __name__ == "__main__":
    main()
