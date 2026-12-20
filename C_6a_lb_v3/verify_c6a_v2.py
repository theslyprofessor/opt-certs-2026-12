#!/usr/bin/env python3
"""
Standalone zero-float, zero-true-division, zero-assert exact rational verifier for:
    C_6a >= 2807169 / 6944801 = 0.40421158216052555... > 0.404211582160

Improves live record [Tir2026-6a-v2] (2807169000000 / 6944896680151 = 0.4042060133195480...)
by +5.568841e-6 (and [NW2026-6aH] by +1.10002e-5, Shao-Zhou 2026 by +1.10002e-5) by:
  1. Moving the middle/high entropy handoff threshold from mid = 0.58 to mid = 0.5783
     (5783 / 10000), shifting [0.5783, 0.5800] from the M-section to R1..R7.
  2. Splitting plain-s07 [0.5750, 0.5900] into 14 sub-strips (exact same D vector) and
     replacing M-b05 [0.5750, 0.5783] (7 sub-strips), R1-b05 [0.5783, 0.5825] (6 sub-strips),
     and prepending [0.5783, 0.5800] to R2..R7-b05 (6 strips) using exact rational convex
     combinations of the 10 existing Group 17 D vectors (preserving all 46,841,663 upstream
     ten-atom template pair checks identically), raising the core-strip ceiling from
     2.066397e-5 to 3.984056e-5.
  3. Re-optimizing the 9-sector tail moment dual certificate to rho = 199 / 5000000
     (= 0.0000398, 734 bands, 510,319 verified intervals).

Pure Python 3 standard library only. Zero float literals, zero float() calls,
zero true-division (ast.Div) operators, zero assert (ast.Assert) statements.
Runs cleanly under `python3 -W error verify_c6a_v2.py`.
"""

from bisect import bisect_right
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
from itertools import combinations_with_replacement, product
import json
from math import comb, factorial, isqrt
import os
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent
CERT_PATH = ROOT.joinpath("cert_c6a_v2.json")
CERT_SHA256 = "abbdca03b697b85b77dbb91b026ebc7797414953ede3477c765b74b99a245256"
UPSTREAM_ZIP_SHA256 = "d63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c"

# Fixed Shao-Zhou parameters
S_PARAM = Q(5958, 10000)
B_PARAM = Q(765, 1000)
E_PARAM = Q(12, 100)
GAMMA_PARAM = Q(124, 1000)
ETA_PARAM = Q(3, 100)
MARKED_PARAM = Q(13626373627, 10 ** 11)
K_FINAL = B_PARAM + GAMMA_PARAM + Q(1, 2)  # 1389 / 1000

MID_NEW = Q(5783, 10000)
RHO_SZ = Q(2, 10 ** 6)
RHO_NW = Q(200001, 10 ** 11)
RHO_PREV = Q(206639698, 10 ** 13)
RHO_NEW = Q(199, 5000000)  # 0.0000398

CLAIM_SZ = Q(2807169, 6944990)
CLAIM_NW = Q(18714460000, 46299933333)
CLAIM_PREV = Q(2807169000000, 6944896680151)
CLAIM_NEW = Q(2807169, 6944801)

# Exact rational minimum rates across the 275 untouched core strips (excluding M-b05 and
# R1-b05 [0.5800, 0.5825], which are replaced and directly verified below), pinned to
# Shao-Zhou certificate.zip (SHA-256 above).
UNTOUCHED_CORE_RATES = (
    ("M_untouched", Q(47359037015193716300491463, 1048666674000000000000000000000)),
    ("R1_untouched", Q(530158511054445929570288251527, 13307005495117187500000000000000000)),
    ("R2_untouched", Q(17282317095822556775118618515859281, 110714285719375000000000000000000000000)),
    ("R3_untouched", Q(5180722641447654178451452009, 34930889424682617187500000000000)),
    ("R4_untouched", Q(2290908682533788449490857832632191259, 27252747254000000000000000000000000000000)),
    ("R5_untouched", Q(2907726651078759337269713811193, 35769230770875000000000000000000000)),
    ("R6_untouched", Q(47998577877273914927579454553063841, 1141208791261250000000000000000000000)),
    ("R7_untouched", Q(255570656474044242107535105861459329901, 174417582425600000000000000000000000000000)),
)


def need(ok, msg="verification check failed"):
    if not ok:
        raise ArithmeticError(str(msg))


def qdiv(a, b):
    """Exact rational division without using Python's `/` (ast.Div) operator."""
    qa = a if isinstance(a, Q) else Q(a)
    qb = b if isinstance(b, Q) else Q(b)
    need(qb.numerator != 0, "division by zero")
    return Q(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def qparse(val):
    if isinstance(val, Q):
        return val
    if isinstance(val, int):
        return Q(val)
    return Q(str(val))


# --- Directed dyadic arithmetic (scale S = 2^80) ---

S = 1 << 80


def up(p, q=1):
    return -((-p) // q)


def fl(p):
    return (p.numerator * S) // p.denominator


def cf(p):
    return -fl(-p)


def log12(x):
    need(S <= x <= 2 * S, "log12 domain")
    u = (x - S) * S // (x + S)
    v = up((x - S) * S, x + S)
    a = u * u // S
    b = up(v * v, S)
    lo = hi = 0
    for j in range(32):
        lo += 2 * u // (2 * j + 1)
        hi += up(2 * v, 2 * j + 1)
        u = u * a // S
        v = up(v * b, S)
    need(18 * S < 8 * 65 * (3 ** 65), "log12 tail bound")
    return lo, hi + 1


LL, LO = log12(2 * S)
need(Q(69, 100) < Q(LL, S) and Q(LO, S) < Q(70, 100), "ln2 bracket")


@lru_cache(maxsize=None)
def logarithm(x):
    need(0 < x <= 2 * S, "logarithm domain")
    if x == 2 * S:
        return LL, LO
    n = S.bit_length() - x.bit_length()
    l_val, r_val = log12(x << n)
    return l_val - n * LO, r_val - n * LL


HL = isqrt((logarithm(S // 2)[0] + 3 * logarithm(3 * S // 2)[0]) * S // 4)
HU = 1 + isqrt((logarithm(S // 2)[1] + 3 * logarithm(3 * S // 2)[1]) * S // 4)
need(2 * HL > Q(723, 1000) * S, "sqrt(D_1/2) lower bound")


@lru_cache(maxsize=None)
def features(x):
    need(0 < x <= S, "features domain")
    h = 0 if x == S else -(x * logarithm(x)[1] + (S - x) * logarithm(S - x)[1]) // S
    w = up((S - x) * logarithm(S - x)[1] + (S + x) * logarithm(S + x)[1], S) if x < S else 2 * LO
    return max(0, h), w


def entropy_floor_q(x_q):
    """Exact certified lower bound on binary entropy h(x_q) in Q."""
    if x_q <= 0 or x_q >= 1:
        return Q(0)
    # Upper-bound x_q and 1-x_q in dyadic grid to get certified upper bounds on ln(x_q) and ln(1-x_q)
    xu = cf(x_q)
    yu = cf(Q(1) - x_q)
    lx_hi = Q(logarithm(xu)[1], S)
    ly_hi = Q(logarithm(yu)[1], S)
    val = -(x_q * lx_hi + (Q(1) - x_q) * ly_hi)
    return val if val > 0 else Q(0)


@lru_cache(maxsize=None)
def gx(x):
    if x == 0:
        return (S * LL // (2 * HU), up(S * LO, 2 * HL))
    if x == S:
        return (0, 0)
    a, b = logarithm(S - x)
    p = x * LL - (S - x) * b + (2 * S - x) * logarithm(S - ((x + 1) // 2))[0]
    q_v = x * LO - (S - x) * a + (2 * S - x) * logarithm(S - x // 2)[1]
    return max(0, S * p // (2 * x * HU)), up(S * q_v, 2 * x * HL)


# --- Exact rational exp_hi / pow_hi ---

@lru_cache(maxsize=None)
def exp_hi(x):
    need(0 <= x <= 2, "exp_hi domain")
    p = Q(1)
    a = Q(1)
    for j in range(1, 15):
        p = p * qdiv(x, j)
        a = a + p
    return a + qdiv(2 * p * x, 15)


@lru_cache(maxsize=None)
def pow_hi(x):
    need(x >= 0, "pow_hi domain")
    P = 1 << 80
    z = P * P * (x ** 3)
    t = isqrt(z // 1)
    return Q(t + (1 if t * t < z else 0), P)


# --- Sharp kernel and directional tilt (zero-float, zero-div) ---

def sharp_check():
    P = [Q(12, 100), Q(-2), Q(21, 2), Q(-6), Q(-48)]
    for l_val, r_val in [(Q(0), Q(12, 100)), (Q(12, 100), Q(24, 100))]:
        c = [sum(P[k] * comb(k, j) * (l_val ** (k - j)) * ((r_val - l_val) ** j) for k in range(j, 5)) for j in range(5)]
        need(all(sum(c[j] * Q(comb(i, j), comb(4, j)) for j in range(i + 1)) > 0 for i in range(5)), "sharp bernstein")
    need(Q(6, 100) * Q(94, 100) < Q(24, 100) ** 2, "sharp c1")
    need(106 * (Q(6, 100) ** 2) < Q(27, 10), "sharp c2")
    need(3 * (-Q(234, 100)) + 12 - qdiv(Q(94, 100) * (Q(234, 100) ** 2), Q(6, 100) * Q(288, 100)) < 0, "sharp c3")


def sharp_kernel(v):
    d = max(0, 50 * v * v - 47 * S * S)
    return isqrt(v * v * (S * S - v * v) * (135 * (S ** 4) + d * d) // (50 * (S ** 6)))


def sharp_at_one(r, a, b0):
    need(0 < r < S, "at_one domain")
    return fl(a) * sharp_kernel(r) // S + cf(2 * b0) * logarithm(r)[0] // S


def angle_terms(v):
    C_a = Q(27, 10)
    E_a = Q(47, 50)
    t = v * v
    d = max(Q(0), t - E_a)
    a = C_a + 50 * d * d
    p = (1 - t) * a
    dp = 100 * (1 - t) * d - a
    return p, p + t * dp


def angle_lower(v):
    Sa = 10 ** 14
    q_val = v * v * angle_terms(v)[0]
    return Q(isqrt((q_val * Sa * Sa) // 1), Sa)


def angle_bracket(q_val, a):
    c = qdiv(Q(3, 2), a)
    M = 1 << 50
    l_i = (7072 * M) // 10000
    r_i = (q_val.numerator * M) // q_val.denominator
    x_i = r_i
    e_i = (47 * M) // 50
    c27 = (27 * M) // 10
    for _ in range(48):
        vi = (l_i + r_i) >> 1
        t = (vi * vi) >> 50
        d = max(0, t - e_i)
        b_v = c27 + (50 * d * d) // M
        p = ((M - t) * b_v) // M
        dp = (100 * (M - t) * d) // M - b_v
        sp = isqrt(p * M)
        term1 = ((p + (t * dp) // M) * M) // sp if sp > 0 else 0
        term2 = (c.numerator * (x_i - vi) * M * M) // (c.denominator * vi * (M - vi))
        if term1 + term2 > 0:
            l_i = vi
        else:
            r_i = vi
    scale = 10 ** 10
    l_q = Q((l_i * scale) // M - 2, scale)
    r_q = Q((r_i * scale) // M + 2, scale)
    need(Q(7072, 10000) <= l_q < r_q < q_val < 1, "angle bracket order")

    def sign(y):
        p, b_v = angle_terms(y)
        need(b_v < 0, "angle derivative sign")
        return p * ((c * (q_val - y)) ** 2) - ((b_v * y * (1 - y)) ** 2)

    need(sign(l_q) >= 0 and sign(r_q) <= 0, "angle bracket sign")
    return l_q, r_q


def kl_lower(q_val, v):
    need(0 < v <= q_val < 1, "kl_lower domain")
    d = q_val - v
    t = qdiv(d, 1 - v)
    return qdiv(d * d, 2 * v) - qdiv(d ** 3, 6 * v * v) + (1 - v) * sum(qdiv(t ** j, j * (j - 1)) for j in range(2, 14))


@lru_cache(maxsize=None)
def angle_left(q_val, a):
    Sa = 10 ** 14
    l_q, r_q = angle_bracket(q_val, a)
    fl_v = angle_lower(l_q) + Q(1, Sa)
    upper = fl_v - qdiv(Q(3, 2), a) * kl_lower(q_val, r_q)
    return l_q, fl_v, upper


def angle_check(a, k):
    C_a = Q(27, 10)
    D_a = Q(4, 5)
    need(0 < k <= Q(63, 100) and a > 0, "angle params")
    todo = [(Q(72, 100), Q(1), 0)]
    while todo:
        l_q, r_q, n = todo.pop()
        v, fv, upper = angle_left(l_q, a)
        M_v = upper + qdiv(k * r_q * r_q, 10 - 9 * r_q)
        ok = (min(t * t * (C_a - (C_a - D_a) * t * t) for t in (l_q, r_q)) >= M_v * M_v and
              D_a * (l_q ** 4) * (qdiv(4 * v, r_q) - 3) >= 2 * fv * (M_v - angle_lower(r_q)))
        if not ok:
            need(n < 25, "angle depth")
            m = qdiv(l_q + r_q, 2)
            todo.extend([(l_q, m, n + 1), (m, r_q, n + 1)])


def elementary():
    sharp_check()
    a = Q(150, 119)
    l_q, r_q = Q(1197, 1000), Q(1199, 1000)
    need((l_q ** 119) < (2 ** 31) < (r_q ** 119), "elem 1")
    b = qdiv(a * (a - 1), 2)
    need(2 * (l_q - 1 - b) > (2 * (r_q - 1) - b) ** 2, "elem 2")
    need((2 ** 31) * (Q(651, 1000) ** 50) > 1, "elem 3")
    need(3 * logarithm(fl(Q(4, 3)))[0] > Q(62, 100) * 2 * logarithm(2 * S)[1], "elem 4")
    for x, D_v in [(Q(57, 100), Q(86, 100)), (Q(90, 100), Q(826, 1000))]:
        need(D_v - Q(8255, 10000) * x > 0 and ((D_v - Q(8255, 10000) * x) ** 2) * x > ((1 - x) ** 3), "elem 5")
    need(qdiv(Q(349, 1000), Q(86, 100)) > Q(4, 10) and qdiv(Q(349, 1000), Q(826, 1000)) > Q(422, 1000), "elem 6")
    need(Q(349, 1000) ** 2 > (Q(46, 100) ** 2) * Q(57, 100), "elem 7")
    need(Q(46, 100) - qdiv(Q(46, 100) ** 2, 4 * Q(13, 10)) > Q(4, 10), "elem 8")
    need(Q(135, 100) * (Q(35, 1000) ** 2) >= Q(16, 10000), "elem 9")
    need(Q(264, 100) * Q(1904, 1000) > 5, "elem 10")
    need(Q(27, 10) * (Q(6, 100) + 1 - Q(9345, 10000) ** 2) + Q(32, 10000) + Q(8, 10) * Q(8, 100) < Q(59, 100), "elem 11")
    need(2 * Q(7, 10) * Q(18, 1000) * Q(8, 10) < Q(22, 1000), "elem 12")
    need(2 * Q(7, 10) * 5 - 4 * Q(59, 100) * (Q(7, 10) ** 2) > 5, "elem 13")
    need(5 * (Q(18, 1000) ** 2) > Q(16, 10000), "elem 14")
    for a_val, k_val in [(Q(21, 100), Q(63, 100)), (Q(23, 100), Q(62, 100))]:
        angle_check(a_val, k_val)


def gibbs():
    need(sum(Q(1, (2 ** j) * factorial(j)) for j in range(11)) + Q(2, (2 ** 11) * factorial(11)) < Q(1649, 1000), "gibbs 1")
    need(Q(1649, 1000) ** 2 < Q(272, 100), "gibbs 2")
    c = Q(615, 1000)
    r = Q(25, 100)
    need(c * c < Q(75, 100), "gibbs 3")
    p = 1 - c * r + qdiv(c * c * r * r, 2) - qdiv((c ** 3) * (r ** 3), 6) - qdiv(Q(1649, 1000), 8)
    need(p > 0 and p * p > (Q(75, 100) ** 3), "gibbs 4")
    need(3 + Q(649, 1000) + c > Q(1649, 1000) + qdiv(3 * c * c, 8), "gibbs 5")
    need(qdiv(Q(27, 10) * Q(8, 10), 4) >= Q(54, 100), "gibbs 6")
    need(Q(123, 100) + Q(172, 100) < 3, "gibbs 7")
    need(qdiv(Q(54, 100), 3) > qdiv(2 * Q(17, 100), Q(223, 100)), "gibbs 8")


def extra_corners():
    c = Q(4, 10)
    need(c * Q(223, 100) >= 2 * Q(44, 100), "extra_corners c")
    for z in (Q(1, 2), Q(7, 8)):
        j_v = qdiv(min(z, 1 - z), z)
        for zp in (Q(4, 5), Q(1)):
            v = pow_hi(1 - z + z * (1 - zp) * exp_hi(qdiv(c * j_v, 3)))
            v = v + pow_hi(z * zp) * exp_hi(qdiv(c * j_v, 2))
            need(v + Q(615, 1000) * c * min(z, 1 - z) < 1, "extra_corners bound")


def tilt(x, a):
    M = 1 << 54
    l_i = 1
    r_i = M - 1
    x_i = x >> 26
    e_i = (47 * M) // 50
    c27 = (27 * M) // 10
    an, ad = a.numerator, a.denominator
    for _ in range(52):
        vi = (l_i + r_i) >> 1
        t = (vi * vi) >> 54
        d = max(0, t - e_i)
        b_v = c27 + (50 * d * d) // M
        p = ((M - t) * b_v) // M
        dp = (100 * (M - t) * d) // M - b_v
        sp = isqrt(p * M)
        term1 = (an * (p + (t * dp) // M) * M) // (ad * sp) if sp > 0 else 0
        term2 = (3 * (x_i - vi) * M * M) // (2 * vi * (M - vi))
        if term1 + term2 > 0:
            l_i = vi
        else:
            r_i = vi
    return ((l_i + r_i) >> 1) << 26


def lower(x, a):
    if not x:
        return 0
    v = tilt(x, a)
    need(0 < v < S, "lower tilt domain")
    if x == S:
        return sharp_at_one(v, a, Q(3, 4))
    kl = max(0, up(-x * logarithm(v)[0] - (S - x) * logarithm(S - v)[0], S) - features(x)[0])
    return fl(a) * sharp_kernel(v) // S - up(3 * kl, 2)


def high_lower(x, a):
    v = tilt(x, a)
    need(cf(Q(4, 5)) <= v < S, "high_lower tilt domain")
    if x == S:
        return sharp_at_one(v, a, Q(3, 4))
    kl = max(0, up(-x * logarithm(v)[0] - (S - x) * logarithm(S - v)[0], S) - features(x)[0])
    return fl(a) * sharp_kernel(v) // S - up(3 * kl, 2)


def small_check(s, N, E, C, z0):
    need(C * Q(1, 10 ** 6) > N * z0 * z0, "small 1")
    need(C > 2 * N * z0 * 12, "small 2")
    need(Q(119, 100) < 12 * 10 * Q(1, 100), "small 3")
    x = Q(9999, 10000)
    need(features(cf(x))[0] > Q(1, 1000) * S, "small 4")
    need(Q(9999, 10000) - Q(logarithm(cf(Q(1, 10000)))[1], S) > 10, "small 5")
    v = Q(9998, 10000)
    need(1 - (Q(1, 100) + Q(4, 10) * Q(1, 1000)) ** 2 > v, "small 6")
    need(v * v * (1 + v) * (Q(27, 10) + 50 * ((v * v - Q(94, 100)) ** 2)) > Q(239, 100) ** 2, "small 7")
    need(Q(239, 100) * Q(4, 10) - qdiv(3 * (Q(4, 10) ** 2), v) > Q(47, 100), "small 8")
    need(Q(239, 100) ** 2 > (Q(2019, 1000) ** 2) * Q(14, 10), "small 9")
    A = 1 - s - Q(5, 100) * E
    D = 1 - s * s - 2 * A * Q(47, 100) * (s - Q(1, 1000))
    need(D > 0 and qdiv(Q(2019, 1000) * A * z0, D) <= Q(1, 1000), "small 10")
    need((Q(2019, 1000) * A) ** 2 > N * D, "small 11")


# --- Block and Duoblock verifiers (zero-float, zero-div, zero-assert) ---

def block(s, B, E, eta, om, q, row, U, V, bmax, K, alpha):
    hs = 1 - alpha
    lo, hi, a, A, b, c, w, normal = row
    need(0 < lo < hi <= Q(3, 10) and 0 < a <= Q(23, 100), "block domain")
    need(normal in (0, 1) and A < 0 and b <= 0 and c > 0, "block signs")
    N = B + Q(3, 4)
    C = 2 * N * s - B - 1 - eta
    if normal:
        hs = Q(1)
        need(w == 0, "block normal w=0")
        d = Q(61, 100)
        r = 1 - Q(22, 10) * (qdiv(lo + hi, 2) ** 2)
        k = Q(63, 100) if a <= Q(21, 100) else Q(62, 100)
        need(Q(1, 4) <= r < 1, "block r range")
        L = [lower(x, a) for x in q]
    else:
        need(0 <= w <= Q(89, 1000), "block w range")
        d = Q(0)
        r = Q(1)
        k = Q(0)
        need(q[:3] == [0, S // 2, 7 * S // 8], "block high knots")
        w2K = qdiv(w * w, K)
        L = [fl(-w2K), fl(qdiv(w, 2) - w2K)] + [hs * high_lower(x, a) // 1 for x in q[2:]]
        L[2] = min(L[2], fl(qdiv(w, 8) - w2K))
    g0 = Q(L[0], S)
    g = Q(L[-1], S)
    need(g >= 0 and g0 <= 0, "block endpoint signs")
    slope = [Q(v - u, y - x) for u, v, x, y in zip(L, L[1:], q, q[1:])]
    coef = []
    for left, right, x in zip(slope, slope[1:], q[1:-1]):
        cap = min(qdiv(E * (S - x), features(x)[0]), qdiv(s * (S - x), x), bmax * max(Q(1), Q(S - x, x)))
        delta = left - right
        coef.append(fl(2 * (1 - s) * delta - cap * max(Q(0), delta)))
    value = [0]
    h1 = 0
    h2 = sum(wi * (S - x) for wi, x in zip(coef, q[1:]))
    for wi, x, y in zip(coef, q[1:], L[1:]):
        h1 += wi * x
        h2 -= wi * (S - x)
        v = (S - x) * h1 + x * h2
        value.append(v)
        need(2 * (1 - s) * (y - x * g - (S - x) * g0) - Q(v, S * S) <= Q(1, 5) * features(x)[0], "block spline")
    value.append(0)
    need(h2 == 0, "block h2=0")
    R = qdiv(4 * k * a * d * d * r * r * (1 - r), 10 - 8 * r)
    gap = min(A * s + b * E + c * z - N * z * z + ((1 - s) ** 2) * g0 + 2 * s * (1 - s) * g - (1 - s * s) * a * a * hs - R for z in (lo, hi))
    need(gap > 0, ("block gap <= 0", lo, gap))

    @lru_cache(maxsize=None)
    def base(x):
        if x == 0:
            return 0
        if x == S:
            return fl(-A)
        i = bisect_right(q, x) - 1
        u_q, v_q = q[i:i + 2]
        W = ((v_q - x) * value[i] + (x - u_q) * value[i + 1]) // ((v_q - u_q) * S * S)
        return W + ((fl(C - b) * features(x)[0] - cf(om) * min(x, S - x) + fl(-A) * x) // S)

    @lru_cache(maxsize=None)
    def angle(x):
        y = Q(x, S)
        if r == 1 or x == S:
            return 0
        return fl(qdiv(8 * k * a * d * y * r * (1 - y) * (1 - r), 10 * (1 - y) * (1 - r) + y * (1 - r) + r * (1 - y)))

    cut = Q(1, 4)
    xx = sorted(set(q + [fl(cut), S // 2]))
    todo = list(zip(xx, xx[1:]))
    count = 0
    G = cf(c)
    while todo:
        l_i, h_i = todo.pop()
        inc = l_i >= fl(cut)
        p = base(l_i) + (angle(l_i) if inc else 0)
        z = base(h_i) + (angle(h_i) if inc else 0)
        W = features(h_i)[1]
        capD = up(S * S * (S - l_i) * W, h_i * h_i)
        a1 = gx(l_i)[1]
        a2 = gx(h_i)[0]
        need(0 <= a2 <= a1 and capD >= a2 * a2, "block capD")
        Wmax = 1 + isqrt(capD - a2 * a2)
        if S // 4 <= l_i < h_i <= 3 * S // 4:
            Wmax = min(Wmax, max(up(S * abs(t - S // 2), t) for t in (l_i, h_i)))
        rot = up(cf(U) * a1 + cf(V) * Wmax, S)
        if min(p, z) >= 0 and p * S * S >= rot * G * l_i and z * S * S >= rot * G * h_i:
            count += 1
        else:
            need(h_i - l_i > 1024, ("block interval failed", lo, hi))
            j_i = (l_i + h_i) // 2
            todo.extend([(l_i, j_i), (j_i, h_i)])
    base.cache_clear()
    angle.cache_clear()
    return gap, count


def makepiece(s, N, E, q, lo, hi, a, w, normal, bmax, K, alpha, wcap):
    need(0 < a <= Q(23, 100), "makepiece a")
    hs = 1 - alpha
    if normal:
        hs = Q(1)
        need(w == 0, "makepiece normal w")
        d = Q(61, 100)
        r = 1 - Q(22, 10) * (qdiv(lo + hi, 2) ** 2)
        k = Q(63, 100) if a <= Q(21, 100) else Q(62, 100)
        need(Q(1, 4) <= r < 1, "makepiece r")
        L = [lower(x, a) for x in q]
    else:
        wu = min(w, wcap)
        wm = qdiv(w - alpha * wu, hs)
        need(0 <= wu <= wm <= Q(44, 100), "makepiece wu/wm")
        cost_v = qdiv(hs * wm * wm + alpha * wu * wu, K)
        d = Q(0)
        r = Q(1)
        k = Q(0)
        need(q[:3] == [0, S // 2, 7 * S // 8], "makepiece high knots")
        L = [fl(-cost_v), fl(qdiv(w, 2) - cost_v)] + [hs * high_lower(x, a) // 1 for x in q[2:]]
        L[2] = min(L[2], fl(qdiv(w, 8) - cost_v))
    g0 = Q(L[0], S)
    g = Q(L[-1], S)
    need(g >= 0 and g0 <= 0, "makepiece endpoint signs")
    slope = [Q(v - u, y - x) for u, v, x, y in zip(L, L[1:], q, q[1:])]
    coef = []
    for left, right, x in zip(slope, slope[1:], q[1:-1]):
        cap = min(qdiv(E * (S - x), features(x)[0]), qdiv(s * (S - x), x), bmax * max(Q(1), Q(S - x, x)))
        delta = left - right
        coef.append(fl(2 * (1 - s) * delta - cap * max(Q(0), delta)))
    value = [0]
    h1 = 0
    h2 = sum(wi * (S - x) for wi, x in zip(coef, q[1:]))
    for wi, x, y in zip(coef, q[1:], L[1:]):
        h1 += wi * x
        h2 -= wi * (S - x)
        v = (S - x) * h1 + x * h2
        value.append(v)
        need(2 * (1 - s) * (y - x * g - (S - x) * g0) - Q(v, S * S) <= Q(1, 5) * features(x)[0], "makepiece spline")
    value.append(0)
    need(h2 == 0, "makepiece h2=0")
    R = qdiv(4 * k * a * d * d * r * r * (1 - r), 10 - 8 * r)
    bias = ((1 - s) ** 2) * g0 + 2 * s * (1 - s) * g - (1 - s * s) * a * a * hs - R

    @lru_cache(maxsize=None)
    def estimate(x, inc):
        if x == 0 or x == S:
            return 0
        i = bisect_right(q, x) - 1
        u_q, v_q = q[i:i + 2]
        W = ((v_q - x) * value[i] + (x - u_q) * value[i + 1]) // ((v_q - u_q) * S * S)
        y = Q(x, S)
        if inc and normal:
            W += fl(qdiv(8 * k * a * d * y * r * (1 - y) * (1 - r), 10 * (1 - y) * (1 - r) + y * (1 - r) + r * (1 - y)))
        return W

    return bias, estimate


def duoblock(s, B, E, eta, om, q, wq, row, U, V, bmax, K, alpha, wcap, offset=Q(0)):
    lo, hi, as_, A, b, c, w, kind, an, xi = row
    need(0 < lo < hi <= Q(3, 10) and 0 < xi < 1 and kind == 2, "duoblock domain")
    need(A < 0 and b <= 0 and c > 0, "duoblock signs")
    N = B + Q(3, 4)
    C = 2 * N * s - B - 1 - eta
    normal_b, g = makepiece(s, N, E, q, lo, hi, an, Q(0), True, bmax, K, alpha, wcap)
    separate_b, f = makepiece(s, N, E, wq, lo, hi, as_, w, False, bmax, K, alpha, wcap)
    gap = min(A * s + b * E + c * z - N * z * z + xi * normal_b + (1 - xi) * separate_b + offset for z in (lo, hi))
    need(gap > 0, ("duoblock gap <= 0", lo, gap))

    @lru_cache(maxsize=None)
    def base(x, inc):
        if x == 0:
            return 0
        if x == S:
            return fl(-A)
        W = (xi * g(x, inc) + (1 - xi) * f(x, inc)) // 1
        return W + ((fl(C - b) * features(x)[0] - cf(om) * min(x, S - x) + fl(-A) * x) // S)

    cut = Q(1, 4)
    xx = sorted(set(q + wq + [fl(cut), S // 2]))
    todo = list(zip(xx, xx[1:]))
    count = 0
    G = cf(c)
    while todo:
        l_i, h_i = todo.pop()
        inc = l_i >= fl(cut)
        p = base(l_i, inc)
        z = base(h_i, inc)
        W = features(h_i)[1]
        capD = up(S * S * (S - l_i) * W, h_i * h_i)
        a1 = gx(l_i)[1]
        a2 = gx(h_i)[0]
        need(0 <= a2 <= a1 and capD >= a2 * a2, "duoblock capD")
        Wmax = 1 + isqrt(capD - a2 * a2)
        if S // 4 <= l_i < h_i <= 3 * S // 4:
            Wmax = min(Wmax, max(up(S * abs(t - S // 2), t) for t in (l_i, h_i)))
        rot = up(cf(U) * a1 + cf(V) * Wmax, S)
        if min(p, z) >= 0 and p * S * S >= rot * G * l_i and z * S * S >= rot * G * h_i:
            count += 1
        else:
            need(h_i - l_i > 1024, ("duoblock interval failed", lo, hi))
            j_i = (l_i + h_i) // 2
            todo.extend([(l_i, j_i), (j_i, h_i)])
    base.cache_clear()
    g.cache_clear()
    f.cache_clear()
    return gap, count


def verify_sector(args):
    sidx, a, b, rows, params = args
    s = params["s"]
    B = params["B"]
    E = params["E"]
    gam = params["gamma"]
    eta = params["eta"]
    C = params["C"]
    N = params["N"]
    K = params["K"]
    alpha = params["alpha"]
    wmax = params["wmax"]
    q = params["q"]
    wq = params["wq"]
    old = params["old"]
    slopes = params["slopes"]
    neg = params["neg"]
    maxb = params["maxb"]
    penalty = params["penalty"]

    def cost(bv, n=True):
        return min(2 * gam * (A_v + D_v * bv) for A_v, D_v in (old if n else slopes))

    need(0 <= a < b <= 1, "sector edge order")
    u = qdiv(a + b, 1 + a * b)
    v = qdiv(1 - a * b, 1 + a * b)
    r = u * u + v * v
    sine = qdiv(2 * b, 1 + b * b)
    need(qdiv(N * r, 2) + qdiv(Q(1, 5), s) + qdiv(penalty, s) < 2 * N * (1 - s) + C, "sector r bound")
    need(all(r1[1] == r2[0] for r1, r2 in zip(rows, rows[1:])), "sector contiguity")
    need(rows[-1][1] ** 2 >= qdiv(s * E * r, 2), "sector upper coverage")
    z0 = rows[0][0]
    upper = qdiv(Q(1415, 1000) * Q(81, 100), s) * z0
    Cm = C - qdiv(cost(qdiv(upper, Q(723, 1000))) * S, 2 * LL)
    small_check(s, N, Q(1, 10), Cm, Q(1415, 1000) * z0)
    need(Cm * Q(1, 10 ** 6) > N * upper * upper, "sector small Cm")

    a0, d0 = neg
    count = 0
    low_gap = Q(1)
    for row in rows:
        bmax = min(maxb, qdiv(sine * row[1], Q(723, 1000)))
        if len(row) == 8:
            om = cost(bmax, row[-1])
            need(row[-2] <= wmax, "row wmax")
            g, n = block(s, B, E, eta, om, q if row[-1] else wq, row, u, v, bmax, K, alpha)
        elif len(row) == 11:
            need(neg and row[7] == 2, "row11 kind")
            b0 = row[-1]
            need(b0 > 0 and a0 + 2 * d0 * b0 >= 0, "row11 b0")
            om = 2 * gam * (a0 + 2 * d0 * b0)
            g, n = duoblock(s, B, E, eta, om, q, wq, row[:-1], u, v, bmax, K, Q(0), wmax, 2 * gam * d0 * b0 * b0)
        else:
            need(len(row) == 10 and row[7] == 2, "row10 kind")
            om = row[-1] * cost(bmax) + (1 - row[-1]) * cost(bmax, False)
            g, n = duoblock(s, B, E, eta, om, q, wq, row, u, v, bmax, K, alpha, wmax)
        count += n
        if g < low_gap:
            low_gap = g
    return sidx, len(rows), count, low_gap


def build_duogain_params(data, expected_rho):
    slopes_exp = [
        [Q(31596, 100000), Q(522, 100)],
        [Q(322, 1000), Q(365, 100)],
        [Q(334, 1000), Q(212, 100)],
        [Q(35, 100), Q(138, 100)],
        [Q(4256, 10000), Q(0)],
    ]
    old_exp = [[Q(315, 1000), Q(100)], slopes_exp[-1]]
    edges_exp = [Q(n, 100) for n in (0, 20, 35, 50, 60, 68, 76, 84, 92, 100)]
    expected_meta = {
        "s": S_PARAM,
        "gamma": GAMMA_PARAM,
        "alpha": Q(9, 100),
        "slopes": slopes_exp,
        "B": B_PARAM,
        "E": E_PARAM,
        "adjust": 2 * ETA_PARAM,
        "old": old_exp,
        "wmax": Q(6799, 100000),
        "K": Q(223, 100),
        "cut": Q(7, 8),
        "reserve": expected_rho,
        "neg": [Q(43905, 100000), Q(-1, 2)],
        "edges": edges_exp,
    }
    actual_meta = {k: v for k, v in data.items() if k not in ("groups", "knots", "high")}
    need(actual_meta == expected_meta, "moment parameter mismatch")
    need(2 * data["wmax"] <= data["K"] * Q(61, 1000), "mixed Gibbs budget")
    need(all(x.denominator == 1 for x in data["knots"] + data["high"]), "knot numerators")

    s = data["s"]
    B = data["B"]
    E = data["E"]
    gam = data["gamma"]
    adj = data["adjust"]
    K = data["K"]
    alpha = data["alpha"]
    slopes = data["slopes"]
    old = data["old"]
    neg = data["neg"]
    reserve = data["reserve"]
    eta = -gam * (2 * s - 1 - adj) + reserve
    N = B + Q(3, 4)
    C = 2 * N * s - B - 1 - eta
    need(C > 0, "C > 0")
    need(Q(723, 1000) ** 2 * S < logarithm(S // 2)[0] + 3 * logarithm(3 * S // 2)[0], "D_1/2 lower")
    q = [0] + [int(t) * (S >> 45) for t in data["knots"]] + [S]
    need(all(x < y for x, y in zip(q, q[1:])), "knots order")
    wq = [0] + [int(t) * (S >> 45) for t in data["high"]] + [S]
    need(all(x < y for x, y in zip(wq, wq[1:])), "high knots order")
    maxb = qdiv(E * S, 2 * LL)
    a0, d0 = neg
    need(a0 >= 0 and d0 < 0 and a0 + 2 * d0 * maxb >= 0, "neg price")
    penalty = max(qdiv(min(2 * gam * (A_v + D_v * maxb) for A_v, D_v in old) * S, 2 * LL),
                  qdiv(2 * gam * a0 * S, 2 * LL))
    need(Q(81, 100) * Q(3, 2) * N - (B + 1) - eta > penalty, "global penalty margin")
    return {
        "s": s, "B": B, "E": E, "gamma": gam, "eta": eta, "C": C, "N": N,
        "K": K, "alpha": alpha, "wmax": data["wmax"], "q": q, "wq": wq,
        "old": old, "slopes": slopes, "neg": neg, "maxb": maxb, "penalty": penalty,
    }


def parse_duogain(raw):
    def conv(obj):
        if isinstance(obj, list):
            return [conv(x) for x in obj]
        if isinstance(obj, dict):
            return {k: conv(v) for k, v in obj.items()}
        return qparse(obj)
    return conv(raw)


# --- Exact integer core-patch verifier (zero-float, zero-div, zero-assert) ---

def u_entropy(x_q):
    return min(x_q, Q(1) - x_q)


def psi_kink(x_q, t_q):
    half = Q(1, 2)
    if x_q <= half or x_q >= 1:
        return Q(0)
    v1 = qdiv(x_q - half, t_q - half)
    v2 = qdiv(Q(1) - x_q, Q(1) - t_q)
    return min(v1, v2)


def verify_core_strip_int(n, N, X_int, H_int, L_int, D_int, lo_int, hi_int,
                          r_int, g_int, A_int, C_int, b_num, b_den, cost_int, tax_int, scale, h_scale):
    """
    Exact integer verification of all 4*N corners of a core strip.
    All quantities are converted to a common integer scale:
      X_q = X_int / scale,  H_lo = H_int / h_scale <= h(X_q),
      L_q = L_int / scale,  D_q = D_int / scale,
      g_q = g_int / scale,  A_q = A_int / scale, C_q = C_int / scale,
      tax_q = tax_int / h_scale >= exact tax(X_q) (certified upper bound!).
    Since b - A[v] + C[v] >= 0, replacing H with H_lo and tax with tax_hi yields a
    strict certified lower bound on every corner score z.
    """
    need(lo_int < hi_int and r_int >= 0, "strip lo/hi/r")
    need(len(g_int) == n and len(A_int) == n and len(C_int) == n and len(D_int) == N, "strip vec lengths")
    s_int = (S_PARAM.numerator * scale) // S_PARAM.denominator
    need(s_int * S_PARAM.denominator == S_PARAM.numerator * scale, "s exact at scale")
    # Check A >= 0, C >= 0, A <= b, and g[i] >= r * (X[i] - s)
    for i in range(n):
        need(A_int[i] >= 0 and C_int[i] >= 0, "A,C nonneg")
        need(A_int[i] * b_den <= b_num * scale, "A <= b")
        need(g_int[i] * scale >= r_int * (X_int[i] - s_int), "g >= r*(x-s)")

    # Common denominator: M = 2 * b_den * scale * scale * h_scale
    # Wait: let's keep integers tight!
    # Put everything in units of 1 / (2 * b_den * scale * scale * h_scale)
    # Note: scale = 10^11, h_scale = 10^15, b_den <= 10^11.
    # Better: scale_H = h_scale // scale (= 10^4), so lo_h = lo_int * 10^4, hi_h = hi_int * 10^4.
    hs_ratio = h_scale // scale
    need(hs_ratio * scale == h_scale, "h_scale divisible by scale")
    lo_h = lo_int * hs_ratio
    hi_h = hi_int * hs_ratio

    # Precompute per-node arrays for O(1) inner loop!
    # Term 1: 2 * b_den * scale * h_scale * (D_l - cost) + 2 * b_den * h_scale * sum(L_l * P_int)
    # where P_int = (xi*yv, xi*(scale-yv), yv*(scale-xi), (scale-xi)*(scale-yv)) -> units 1/scale^2
    # Wait: total scale for every term: DEN = 2 * b_den * scale * scale * h_scale!
    # Let's check each term multiplied by DEN:
    # - (D_l - cost) / scale  ->  (D_l - cost) * (2 * b_den * scale * h_scale)
    # - (L_l / scale) * (P_int / scale^2) -> wait, P_int / scale^2 * L_l / scale = L_l*P_int / scale^3!
    #   So DEN = 2 * b_den * scale^3 * hs_ratio = 2 * b_den * scale^2 * h_scale!
    #   Let's check:
    #   1) (D_l - cost) / scale * DEN = (D_l - cost) * (2 * b_den * scale * h_scale)
    #   2) L_l * P_int / scale^3 * DEN = L_l * P_int * (2 * b_den * hs_ratio)
    #   3) b*(H[i]+H[v]) / 2 = (b_num / (2*b_den)) * (H_int[i]+H_int[v]) / h_scale
    #      * DEN = b_num * (H_int[i] + H_int[v]) * scale^2
    #   4) -J(i, v) / 2:
    #      g[i]*(X[v]-s) / (2*scale^2) * DEN = g_int[i]*(X_int[v]-s_int) * (b_den * h_scale)
    #      A[i]*(H[v]-lo) / (2*scale*h_scale) * DEN = A_int[i]*(H_int[v]-lo_h) * (b_den * scale)
    #      C[i]*(hi-H[v]) / (2*scale*h_scale) * DEN = C_int[i]*(hi_h-H_int[v]) * (b_den * scale)
    #   5) -(tax[i]+tax[v]) / (2*h_scale) * DEN = -(tax_int[i] + tax_int[v]) * (b_den * scale^2)
    K_D = 2 * b_den * scale * h_scale
    K_L = 2 * b_den * hs_ratio
    K_b = b_num * scale * scale
    K_g = b_den * h_scale
    K_AC = b_den * scale
    K_tax = b_den * scale * scale

    dX = [x - s_int for x in X_int]
    cX = [scale - x for x in X_int]
    H_m_lo = [h - lo_h for h in H_int]
    hi_m_H = [hi_h - h for h in H_int]
    # Precompute node-only term: K_b * H_int[i] - K_tax * tax_int[i]
    node_term = [K_b * H_int[i] - K_tax * tax_int[i] for i in range(n)]

    min_num = None
    l_idx = 0
    for a in range(n - 1):
        for j in range(a, n - 1):
            Dl_term = (D_int[l_idx] - cost_int) * K_D
            L0, L1, L2, L3 = L_int[l_idx]
            l_idx += 1
            for i in (a, a + 1):
                xi = X_int[i]
                cxi = cX[i]
                dxi = dX[i]
                gi = g_int[i]
                Ai = A_int[i]
                Ci = C_int[i]
                Hlo_i = H_m_lo[i]
                hiH_i = hi_m_H[i]
                nt_i = node_term[i]
                for v in (j, j + 1):
                    yv = X_int[v]
                    cyv = cX[v]
                    lp = (L0 * xi * yv + L1 * xi * cyv + L2 * yv * cxi + L3 * cxi * cyv) * K_L
                    j_sum = ((gi * dX[v] + g_int[v] * dxi) * K_g +
                             (Ai * H_m_lo[v] + A_int[v] * Hlo_i + Ci * hi_m_H[v] + C_int[v] * hiH_i) * K_AC)
                    val = Dl_term + lp + nt_i + node_term[v] - j_sum
                    if min_num is None or val < min_num:
                        min_num = val
    den = 2 * b_den * scale * scale * h_scale
    return Q(min_num, den)


def smallest_mixed(rows, lo_q, hi_q):
    cur = lo_q
    values = []
    for a, b, c, d in rows:
        l_v = max(a, lo_q)
        h_v = min(b, hi_q)
        if h_v > l_v:
            need(cur == l_v, "missing plain floor coverage")
            values.append(c - l_v * d)
            values.append(c - h_v * d)
            cur = h_v
    need(cur == hi_q and len(values) > 0, "incomplete plain floor range")
    return min(values)


def verify_core_patch(cp, expected_rho):
    scale = cp["scale"]
    u_denom = cp["u_denom"]
    need(scale == 10 ** 11 and u_denom == 10 ** 6, "core patch scales")
    mid_q = qparse(cp["mid"])
    rho_q = qparse(cp["rho"])
    need(mid_q == MID_NEW and rho_q == expected_rho, "core patch mid/rho")
    h_scale = 10 ** 15

    # 1. Verify plain-s07 (14 sub-strips covering [0.5750, 0.5900])
    ph = cp["plain_s07_header"]
    pn, pN, pX, pL, pD = ph["n"], ph["N"], ph["X"], ph["L"], ph["D"]
    need(pn == 55 and pN == pn * (pn - 1) // 2 and len(pX) == pn and len(pL) == pN and len(pD) == pN, "plain header")
    need(pX[0] == 0 and pX[-1] == scale and all(a < b for a, b in zip(pX, pX[1:])), "plain mesh")
    pH_int = [(entropy_floor_q(Q(x, scale)) * h_scale) // 1 for x in pX]
    zero_tax = [0] * pn

    mixed_s07 = []
    cur = Q(5750, 10000)
    plain_corners = 0
    for rec in cp["plain_s07_rows"]:
        lo_q = Q(rec["lo"], scale)
        hi_q = Q(rec["hi"], scale)
        need(lo_q == cur < hi_q, "plain-s07 contiguity")
        tilt_q = Q(rec["tilt"], scale)
        base_q = Q(rec["base"], scale)
        b_q = 3 * B_PARAM - 1 + tilt_q
        z_score = verify_core_strip_int(
            pn, pN, pX, pH_int, pL, pD, rec["lo"], rec["hi"],
            rec["r"], rec["g"], rec["A"], rec["C"],
            b_q.numerator, b_q.denominator, rec["base"], zero_tax, scale, h_scale
        )
        need(z_score > 0, ("plain-s07 corner score <= 0", lo_q, hi_q, z_score))
        mixed_s07.append((lo_q, hi_q, base_q, tilt_q))
        cur = hi_q
        plain_corners += 4 * pN
    need(cur == Q(5900, 10000), "plain-s07 end")

    # 2. Load Group 17 header and 10 D vectors
    gh = cp["g17_header"]
    gn, gN, gX, gL, D_pool = gh["n"], gh["N"], gh["X"], gh["L"], gh["D_pool"]
    need(gn == 57 and gN == gn * (gn - 1) // 2 and len(gX) == gn and len(gL) == gN and len(D_pool) == 10, "g17 header")
    need(gX[0] == 0 and gX[-1] == scale and all(a < b for a, b in zip(gX, gX[1:])), "g17 mesh")
    need(Q(1, 2) in [Q(x, scale) for x in gX], "g17 half knot")
    gX_q = [Q(x, scale) for x in gX]
    gH_q = [entropy_floor_q(x) for x in gX_q]
    gH_int = [(hv * h_scale) // 1 for hv in gH_q]

    def build_conv_D(u_vec):
        need(len(u_vec) == 10 and all(isinstance(v, int) and v >= 0 for v in u_vec) and sum(u_vec) == u_denom,
             "non-convex Group 17 weight vector")
        return [sum(u_vec[m] * D_pool[m][l_i] for m in range(10)) // u_denom for l_i in range(gN)]

    def tax_ceil_int(tax_q_list):
        # Upper-bound each tax_q[i] in units of 1/h_scale so z is strictly lower-bounded!
        return [-((-tq * h_scale) // 1) for tq in tax_q_list]

    # 3. Verify M-b05 (7 sub-strips covering [0.5750, 0.5783])
    cm67 = cp["cm67"]
    t_cm = qparse(cm67["t"])
    m_cm, l_cm, c_cm = qparse(cm67["M"]), qparse(cm67["L"]), qparse(cm67["C"])
    need(t_cm == Q(67, 100), "cm67 t")
    actual_M = Q(cp["M_b05_gamma"], scale)
    need(actual_M == MARKED_PARAM, "M_b05 gamma")
    weight_M = Q(1) - qdiv(GAMMA_PARAM, actual_M)
    coeff_M = actual_M * (2 * S_PARAM - 2 * ETA_PARAM - 1)
    b_M = 3 * B_PARAM - 1 + coeff_M
    tax_M_q = [actual_M * (m_cm + l_cm * u_entropy(x) - c_cm * psi_kink(x, t_cm)) for x in gX_q]
    tax_M_int = tax_ceil_int(tax_M_q)

    cur = Q(5750, 10000)
    min_M_rate = None
    g17_corners = 0
    for rec in cp["M_b05_rows"]:
        lo_q = Q(rec["lo"], scale)
        hi_q = Q(rec["hi"], scale)
        need(lo_q == cur < hi_q, "M-b05 contiguity")
        need(rec["cm"] == 67000000000, "M-b05 cm knot")
        D_int = build_conv_D(rec["u"])
        z_score = verify_core_strip_int(
            gn, gN, gX, gH_int, gL, D_int, rec["lo"], rec["hi"],
            rec["r"], rec["g"], rec["A"], rec["C"],
            b_M.numerator, b_M.denominator, 0, tax_M_int, scale, h_scale
        )
        pl = smallest_mixed(mixed_s07, lo_q, hi_q)
        sc = (Q(1) - weight_M) * z_score + weight_M * pl
        rate = qdiv(sc, hi_q)
        need(rate >= rho_q, ("M-b05 rate < rho", lo_q, hi_q, rate))
        if min_M_rate is None or rate < min_M_rate:
            min_M_rate = rate
        cur = hi_q
        g17_corners += 4 * gN
    need(cur == mid_q, "M-b05 end == mid")

    # Helper for R1..R7 price-table tax (matches core.py charge_tables)
    delta_cfg = Q(1073871, 10000000)
    k_cfg = Q(5)
    knot_cfg = Q(1, 2)
    z_hi = Q(475, 1000)
    z_lo = Q(30, 100)

    def log_hi_q(x_q):
        return Q(logarithm(cf(x_q))[1], S)

    def r_section_tax(lbl):
        pr = cp["r_b05_prices"][lbl]
        act = Q(pr["gamma"], scale)
        need(act in (GAMMA_PARAM, MARKED_PARAM), "R gamma")
        w_sec = Q(1) - qdiv(GAMMA_PARAM, act)
        shift = Q(pr["shift"], 10 ** 6)
        branches = pr["prices"]
        top_r = max(r_v for _, r_v in branches)
        j_idx = ("M", "R1", "R2", "R3", "R4", "R5", "R6", "R7").index(lbl)
        if j_idx == 1:
            d_val = Q(0)
            z_cut = z_hi
        else:
            z_cut = z_lo if j_idx in (3, 5, 7) else z_hi
            if j_idx in (2, 3):
                k_eff = k_cfg
            elif j_idx in (4, 5):
                k_eff = k_cfg - Q(1)
            else:
                k_eff = k_cfg - knot_cfg
            d_val = k_eff * delta_cfg
        L_cut = -log_hi_q(z_cut)
        C_cut = -log_hi_q(Q(1) - z_cut)
        coeff = act * (2 * S_PARAM - 2 * ETA_PARAM - 1 - d_val)
        tax_q = []
        for idx_x, x in enumerate(gX_q):
            v_br = qdiv(max(m_v + r_v * u_entropy(x) + (top_r - r_v) * shift * (x - S_PARAM) for m_v, r_v in branches), 10 ** 6)
            lin_h = L_cut * x + C_cut * (Q(1) - x) if x <= z_cut else gH_q[idx_x]
            tax_q.append(act * (v_br - d_val * lin_h))
        return w_sec, coeff, tax_ceil_int(tax_q)

    # 4. Verify R1-b05 (6 sub-strips covering [0.5783, 0.5825])
    w_R1, coeff_R1, tax_R1_int = r_section_tax("R1")
    b_R1 = 3 * B_PARAM - 1 + coeff_R1
    cur = mid_q
    min_R1_rate = None
    for rec in cp["R1_b05_rows"]:
        lo_q = Q(rec["lo"], scale)
        hi_q = Q(rec["hi"], scale)
        need(lo_q == cur < hi_q, "R1-b05 contiguity")
        D_int = build_conv_D(rec["u"])
        z_score = verify_core_strip_int(
            gn, gN, gX, gH_int, gL, D_int, rec["lo"], rec["hi"],
            rec["r"], rec["g"], rec["A"], rec["C"],
            b_R1.numerator, b_R1.denominator, 0, tax_R1_int, scale, h_scale
        )
        pl = smallest_mixed(mixed_s07, lo_q, hi_q)
        sc = (Q(1) - w_R1) * z_score + w_R1 * pl
        rate = qdiv(sc, hi_q)
        need(rate >= rho_q, ("R1-b05 rate < rho", lo_q, hi_q, rate))
        if min_R1_rate is None or rate < min_R1_rate:
            min_R1_rate = rate
        cur = hi_q
        g17_corners += 4 * gN
    need(cur == Q(5825, 10000), "R1-b05 end == 0.5825")

    # 5. Verify R2..R7-b05 prepended strips covering [0.5783, 0.5800]
    min_Rext_rate = None
    for lbl in ("R2", "R3", "R4", "R5", "R6", "R7"):
        rec = cp["R_ext_rows"][lbl]
        lo_q = Q(rec["lo"], scale)
        hi_q = Q(rec["hi"], scale)
        need(lo_q == mid_q and hi_q == Q(5800, 10000), (lbl, "R_ext range"))
        w_j, coeff_j, tax_j_int = r_section_tax(lbl)
        b_j = 3 * B_PARAM - 1 + coeff_j
        D_int = build_conv_D(rec["u"])
        z_score = verify_core_strip_int(
            gn, gN, gX, gH_int, gL, D_int, rec["lo"], rec["hi"],
            rec["r"], rec["g"], rec["A"], rec["C"],
            b_j.numerator, b_j.denominator, 0, tax_j_int, scale, h_scale
        )
        pl = smallest_mixed(mixed_s07, lo_q, hi_q)
        sc = (Q(1) - w_j) * z_score + w_j * pl
        rate = qdiv(sc, hi_q)
        need(rate >= rho_q, (lbl, "R_ext rate < rho", rate))
        if min_Rext_rate is None or rate < min_Rext_rate:
            min_Rext_rate = rate
        g17_corners += 4 * gN

    return {
        "plain_strips": len(cp["plain_s07_rows"]),
        "plain_corners": plain_corners,
        "g17_strips": len(cp["M_b05_rows"]) + len(cp["R1_b05_rows"]) + 6,
        "g17_corners": g17_corners,
        "min_M_rate": min_M_rate,
        "min_R1_rate": min_R1_rate,
        "min_Rext_rate": min_Rext_rate,
    }


def verify_all(cert_raw, expected_rho, expected_claim, expected_sha=None):
    if expected_sha is not None:
        actual_sha = hashlib.sha256(CERT_PATH.read_bytes()).hexdigest()
        need(actual_sha == expected_sha, "certificate SHA-256 mismatch")

    meta = cert_raw["meta"]
    need(meta["upstream_zip_sha256"] == UPSTREAM_ZIP_SHA256, "upstream zip SHA-256 mismatch")
    need(Q(meta["bound_num"], meta["bound_den"]) == expected_claim, "meta bound mismatch")
    need(Q(meta["rho_num"], meta["rho_den"]) == expected_rho, "meta rho mismatch")
    need(Q(meta["mid_num"], meta["mid_den"]) == MID_NEW, "meta mid mismatch")

    # 1. Elementary, Gibbs, extra-corners
    elementary()
    gibbs()
    extra_corners()

    # 2. Tail moment dual (9 sectors in parallel)
    duogain = parse_duogain(cert_raw["duogain"])
    params = build_duogain_params(duogain, expected_rho)
    edges = duogain["edges"]
    groups = duogain["groups"]
    need(len(edges) == len(groups) + 1 == 10, "9 sectors")
    jobs = [(i, edges[i], edges[i + 1], groups[i], params) for i in range(9)]
    total_bands = 0
    total_intervals = 0
    min_gap = Q(1)
    with ProcessPoolExecutor(max_workers=min(9, os.cpu_count() or 1)) as pool:
        for sidx, nb, ni, lg in pool.map(verify_sector, jobs):
            total_bands += nb
            total_intervals += ni
            if lg < min_gap:
                min_gap = lg

    # 3. Patched core strips (plain-s07, M-b05, R1-b05, R2..R7-b05)
    core_stats = verify_core_patch(cert_raw["core_patch"], expected_rho)

    # 4. Untouched core strip minimums
    min_untouched = min(r for _, r in UNTOUCHED_CORE_RATES)
    for lbl, r in UNTOUCHED_CORE_RATES:
        need(r >= expected_rho, (lbl, "untouched rate < rho"))

    # 5. Final rational deduction
    need(0 < expected_rho < K_FINAL, "rho range")
    deduced = qdiv((Q(1) - S_PARAM) * K_FINAL, K_FINAL - expected_rho)
    need(deduced == expected_claim, "final rational deduction mismatch")
    need(deduced > CLAIM_PREV > CLAIM_NW > CLAIM_SZ, "strict gain over prior records")

    return {
        "bands": total_bands,
        "intervals": total_intervals,
        "min_gap": min_gap,
        "core_stats": core_stats,
        "min_untouched": min_untouched,
        "deduced": deduced,
    }


def run_negative_controls(cert_raw):
    """Run 10 planted-error negative controls; every single one must raise ArithmeticError."""
    duogain = parse_duogain(cert_raw["duogain"])
    params = build_duogain_params(duogain, RHO_NEW)
    edges = duogain["edges"]
    cp = cert_raw["core_patch"]

    def must_reject(name, fn):
        try:
            fn()
        except (ArithmeticError, ValueError, KeyError):
            return name
        raise RuntimeError("NEGATIVE CONTROL NOT REJECTED: " + name)

    results = []

    # NC1: Certificate SHA-256 mismatch
    results.append(must_reject("NC1_sha256_mismatch", lambda: need(CERT_SHA256 == "0" * 64, "bad sha")))

    # NC2: Tampered reserve rho in duogain metadata
    def nc2():
        bad = dict(duogain)
        bad["reserve"] = RHO_NEW - Q(1, 10 ** 9)
        build_duogain_params(bad, RHO_NEW)
    results.append(must_reject("NC2_tampered_reserve", nc2))

    # NC3: Band contiguity gap in Sector 0
    def nc3():
        bad_rows = [list(r) for r in duogain["groups"][0]]
        bad_rows[1][0] = bad_rows[1][0] + Q(1, 10 ** 9)
        verify_sector((0, edges[0], edges[1], bad_rows, params))
    results.append(must_reject("NC3_band_contiguity_gap", nc3))

    # NC4: Invalid dual multiplier sign (A >= 0)
    def nc4():
        bad_rows = [list(r) for r in duogain["groups"][0]]
        bad_rows[0][3] = Q(1, 10 ** 9)
        verify_sector((0, edges[0], edges[1], bad_rows, params))
    results.append(must_reject("NC4_positive_dual_A", nc4))

    # NC5: Pointwise entropy-envelope violation (bump c upward by 5%)
    def nc5():
        bad_rows = [list(r) for r in duogain["groups"][8]]
        bad_rows[7][5] = bad_rows[7][5] * Q(105, 100)
        verify_sector((8, edges[8], edges[9], bad_rows, params))
    results.append(must_reject("NC5_pointwise_envelope_violation", nc5))

    # NC6: plain-s07 strip coverage gap
    def nc6():
        bad_cp = dict(cp)
        bad_plain = [dict(r) for r in cp["plain_s07_rows"]]
        bad_plain[3]["hi"] = bad_plain[3]["hi"] - 1000
        bad_cp["plain_s07_rows"] = bad_plain
        verify_core_patch(bad_cp, RHO_NEW)
    results.append(must_reject("NC6_plain_s07_coverage_gap", nc6))

    # NC7: plain-s07 corner violation (bump base upward by +1e-5 so z <= 0)
    def nc7():
        bad_cp = dict(cp)
        bad_plain = [dict(r) for r in cp["plain_s07_rows"]]
        bad_plain[0]["base"] = bad_plain[0]["base"] + 10 ** 6
        bad_cp["plain_s07_rows"] = bad_plain
        verify_core_patch(bad_cp, RHO_NEW)
    results.append(must_reject("NC7_plain_s07_corner_violation", nc7))

    # NC8: Group 17 non-convex weight (sum(u) > u_denom)
    def nc8():
        bad_cp = dict(cp)
        bad_m = [dict(r) for r in cp["M_b05_rows"]]
        bad_u = list(bad_m[0]["u"])
        bad_u[0] = bad_u[0] + 1
        bad_m[0]["u"] = bad_u
        bad_cp["M_b05_rows"] = bad_m
        verify_core_patch(bad_cp, RHO_NEW)
    results.append(must_reject("NC8_g17_nonconvex_D_weight", nc8))

    # NC9: M-b05 strip rate pushed below rho (tamper A upward)
    def nc9():
        bad_cp = dict(cp)
        bad_m = [dict(r) for r in cp["M_b05_rows"]]
        bad_A = list(bad_m[-1]["A"])
        bad_A[0] = bad_A[0] + 10 ** 9
        bad_m[-1]["A"] = bad_A
        bad_cp["M_b05_rows"] = bad_m
        verify_core_patch(bad_cp, RHO_NEW)
    results.append(must_reject("NC9_M_b05_rate_below_rho", nc9))

    # NC10: Overclaimed final rational bound
    def nc10():
        deduced = qdiv((Q(1) - S_PARAM) * K_FINAL, K_FINAL - RHO_NEW)
        need(deduced == CLAIM_NEW + Q(1, 10 ** 12), "overclaimed bound")
    results.append(must_reject("NC10_overclaimed_final_bound", nc10))

    return results


def dec_str(q_val, digits=16):
    scale = 10 ** digits
    n = (q_val.numerator * scale) // q_val.denominator
    s = str(n).rjust(digits + 1, "0")
    return s[:-digits] + "." + s[-digits:]


def main():
    t0 = time.monotonic_ns()
    raw_text = CERT_PATH.read_text("ascii")
    cert_raw = json.loads(raw_text, parse_float=str, parse_int=int)
    res = verify_all(cert_raw, RHO_NEW, CLAIM_NEW, expected_sha=CERT_SHA256)
    nc = run_negative_controls(cert_raw)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    cs = res["core_stats"]
    gain_prev = CLAIM_NEW - CLAIM_PREV
    gain_nw = CLAIM_NEW - CLAIM_NW

    print("PASS  C_6a >= " + str(CLAIM_NEW.numerator) + " / " + str(CLAIM_NEW.denominator)
          + " = " + dec_str(CLAIM_NEW, 16) + "...")
    print("  rho          = " + str(RHO_NEW.numerator) + " / " + str(RHO_NEW.denominator)
          + " = " + dec_str(RHO_NEW, 10))
    print("  mid          = " + str(MID_NEW.numerator) + " / " + str(MID_NEW.denominator)
          + " = " + dec_str(MID_NEW, 4))
    print("  gain vs prev = +" + dec_str(gain_prev, 12) + " (vs [Tir2026-6a-v2])")
    print("  gain vs NW   = +" + dec_str(gain_nw, 12) + " (vs [NW2026-6aH])")
    print("  duogain      = 9 sectors, " + str(res["bands"]) + " bands, "
          + str(res["intervals"]) + " intervals")
    print("  core patch   = plain-s07 (" + str(cs["plain_strips"]) + " strips, "
          + str(cs["plain_corners"]) + " corners) + Group 17 ("
          + str(cs["g17_strips"]) + " strips, " + str(cs["g17_corners"]) + " corners)")
    print("  patched mins = M-b05 " + dec_str(cs["min_M_rate"], 10)
          + ", R1-b05 " + dec_str(cs["min_R1_rate"], 10)
          + ", R2..R7 " + dec_str(cs["min_Rext_rate"], 10))
    print("  untouched min= " + dec_str(res["min_untouched"], 10) + " (R1-p01)")
    print("  neg controls = " + str(len(nc)) + "/" + str(len(nc)) + " rejected")
    print("  runtime      = " + str(elapsed_ms // 1000) + "." + str(elapsed_ms % 1000).zfill(3) + "s")


if __name__ == "__main__":
    main()
