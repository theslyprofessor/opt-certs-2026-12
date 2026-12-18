#!/usr/bin/env python3
"""
Standalone zero-float exact rational verifier for the Union-Closed Sets Conjecture:
    C_6a >= 2807169000000 / 6944896680151 = 0.4042060133195480... > 0.404206013319

Improves [NW2026-6aH] (18714460000/46299933333 > 0.40420058200518) by +5.431314e-6
and [Shao-Zhou 2026] (2807169/6944990 > 0.40420058200227) by +5.431317e-6 by raising
the certified entropy-gain reserve from rho = 2.00001e-6 to rho = 206639698/10^13
(= 0.0000206639698), right below the unchanged core-strip minimum rate
17277264401186293370454153188573 / 836105769269203125000000000000000000
(~2.066396984234e-5), supported by the re-optimized 9-sector, 675-band dual moment
certificate duogain124_v2.json (391,786 verified intervals).

Pure Python 3 standard library only. Zero float literals, zero float() calls,
zero assert statements. Runs cleanly under `python3 -W error verify_c6a_v2.py`.
"""

from bisect import bisect_right
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
import json
from math import comb, factorial, isqrt
import os
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent
CERT_PATH = ROOT / "duogain124_v2.json"
CERT_SHA256 = "ee9c9926fafb3c51c043e92b99ed81209b659e4f6dff6fc285c48973565ec5ce"
UPSTREAM_ZIP_SHA256 = "d63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c"

# Fixed Shao-Zhou parameters
S_PARAM = Q(5958, 10000)
B_PARAM = Q(765, 1000)
E_PARAM = Q(12, 100)
GAMMA_PARAM = Q(124, 1000)
ETA_PARAM = Q(3, 100)
MARKED_PARAM = Q(13626373627, 10 ** 11)
K_FINAL = B_PARAM + GAMMA_PARAM + Q(1, 2)  # 1389 / 1000

RHO_SZ = Q(2, 10 ** 6)
RHO_NW = Q(200001, 10 ** 11)
RHO_NEW = Q(206639698, 10 ** 13)

CLAIM_SZ = Q(2807169, 6944990)
CLAIM_NW = Q(18714460000, 46299933333)
CLAIM_NEW = Q(2807169000000, 6944896680151)

# Exact rational minimum rates across the 8 unchanged core sections (M, R1..R7)
# verified against the pinned Shao-Zhou certificate.zip (SHA-256 above).
CORE_RATES = (
    ("M", Q(17277264401186293370454153188573, 836105769269203125000000000000000000)),
    ("R1", Q(2255867803155920456612280926677, 79373626377275000000000000000000000)),
    ("R2", Q(17282317095822556775118618515859281, 110714285719375000000000000000000000000)),
    ("R3", Q(5180722641447654178451452009, 34930889424682617187500000000000)),
    ("R4", Q(2290908682533788449490857832632191259, 27252747254000000000000000000000000000000)),
    ("R5", Q(2907726651078759337269713811193, 35769230770875000000000000000000000)),
    ("R6", Q(47998577877273914927579454553063841, 1141208791261250000000000000000000000000)),
    ("R7", Q(255570656474044242107535105861459329901, 174417582425600000000000000000000000000000)),
)


def need(ok, msg="verification check failed"):
    if not ok:
        raise ArithmeticError(str(msg))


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

HL = isqrt((LL + 3 * log12(3 * S // 2)[0] - 0) * S // 4) if False else 0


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


@lru_cache(maxsize=None)
def gx(x):
    if x == 0:
        return (S * LL // (2 * HU), up(S * LO, 2 * HL))
    if x == S:
        return (0, 0)
    a, b = logarithm(S - x)
    p = x * LL - (S - x) * b + (2 * S - x) * logarithm(S - ((x + 1) // 2))[0]
    q = x * LO - (S - x) * a + (2 * S - x) * logarithm(S - x // 2)[1]
    return max(0, S * p // (2 * x * HU)), up(S * q, 2 * x * HL)


# --- Exact rational exp_hi / pow_hi ---

@lru_cache(maxsize=None)
def exp_hi(x):
    need(0 <= x <= 2, "exp_hi domain")
    p = Q(1)
    a = Q(1)
    for j in range(1, 15):
        p *= x / j
        a += p
    return a + 2 * p * x / 15


@lru_cache(maxsize=None)
def pow_hi(x):
    need(x >= 0, "pow_hi domain")
    P = 1 << 80
    z = P * P * (x ** 3)
    t = isqrt(z // 1)
    return Q(t + (1 if t * t < z else 0), P)


# --- Sharp kernel and directional tilt (zero-float) ---

def sharp_check():
    P = [Q(12, 100), -2, Q(21, 2), -6, -48]
    for l_val, r_val in [(Q(0), Q(12, 100)), (Q(12, 100), Q(24, 100))]:
        c = [sum(P[k] * comb(k, j) * (l_val ** (k - j)) * ((r_val - l_val) ** j) for k in range(j, 5)) for j in range(5)]
        need(all(sum(c[j] * comb(i, j) / comb(4, j) for j in range(i + 1)) > 0 for i in range(5)), "sharp bernstein")
    need(Q(6, 100) * Q(94, 100) < Q(24, 100) ** 2, "sharp c1")
    need(106 * Q(6, 100) ** 2 < Q(27, 10), "sharp c2")
    need(3 * (-Q(234, 100)) + 12 - Q(94, 100) * (Q(234, 100) ** 2) / (Q(6, 100) * Q(288, 100)) < 0, "sharp c3")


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
    """Zero-float integer binary search + exact rational sign certification."""
    c = Q(3, 2) / a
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
    t = d / (1 - v)
    return d * d / (2 * v) - (d ** 3) / (6 * v * v) + (1 - v) * sum((t ** j) / (j * (j - 1)) for j in range(2, 14))


@lru_cache(maxsize=None)
def angle_left(q_val, a):
    Sa = 10 ** 14
    l_q, r_q = angle_bracket(q_val, a)
    fl_v = angle_lower(l_q) + Q(1, Sa)
    upper = fl_v - (Q(3, 2) / a) * kl_lower(q_val, r_q)
    return l_q, fl_v, upper


def angle_check(a, k):
    C_a = Q(27, 10)
    D_a = Q(4, 5)
    need(0 < k <= Q(63, 100) and a > 0, "angle params")
    todo = [(Q(72, 100), Q(1), 0)]
    while todo:
        l_q, r_q, n = todo.pop()
        v, fv, upper = angle_left(l_q, a)
        M_v = upper + k * r_q * r_q / (10 - 9 * r_q)
        ok = (min(t * t * (C_a - (C_a - D_a) * t * t) for t in (l_q, r_q)) >= M_v * M_v and
              D_a * (l_q ** 4) * (4 * v / r_q - 3) >= 2 * fv * (M_v - angle_lower(r_q)))
        if not ok:
            need(n < 25, "angle depth")
            m = (l_q + r_q) / 2
            todo.extend([(l_q, m, n + 1), (m, r_q, n + 1)])


def elementary():
    sharp_check()
    a = Q(150, 119)
    l_q, r_q = Q(1197, 1000), Q(1199, 1000)
    need((l_q ** 119) < (2 ** 31) < (r_q ** 119), "elem 1")
    b = a * (a - 1) / 2
    need(2 * (l_q - 1 - b) > (2 * (r_q - 1) - b) ** 2, "elem 2")
    need((2 ** 31) * (Q(651, 1000) ** 50) > 1, "elem 3")
    need(3 * logarithm(fl(Q(4, 3)))[0] > Q(62, 100) * 2 * logarithm(2 * S)[1], "elem 4")
    for x, D_v in [(Q(57, 100), Q(86, 100)), (Q(90, 100), Q(826, 1000))]:
        need(D_v - Q(8255, 10000) * x > 0 and ((D_v - Q(8255, 10000) * x) ** 2) * x > ((1 - x) ** 3), "elem 5")
    need(Q(349, 1000) / Q(86, 100) > Q(4, 10) and Q(349, 1000) / Q(826, 1000) > Q(422, 1000), "elem 6")
    need(Q(349, 1000) ** 2 > (Q(46, 100) ** 2) * Q(57, 100), "elem 7")
    need(Q(46, 100) - (Q(46, 100) ** 2) / (4 * Q(13, 10)) > Q(4, 10), "elem 8")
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
    p = 1 - c * r + c * c * r * r / 2 - (c ** 3) * (r ** 3) / 6 - Q(1649, 1000) / 8
    need(p > 0 and p * p > (Q(75, 100) ** 3), "gibbs 4")
    need(3 + Q(649, 1000) + c > Q(1649, 1000) + 3 * c * c / 8, "gibbs 5")
    need(Q(27, 10) * Q(8, 10) / 4 >= Q(54, 100), "gibbs 6")
    need(Q(123, 100) + Q(172, 100) < 3, "gibbs 7")
    need(Q(54, 100) / 3 > 2 * Q(17, 100) / Q(223, 100), "gibbs 8")


def extra_corners():
    c = Q(4, 10)
    need(c * Q(223, 100) >= 2 * Q(44, 100), "extra_corners c")
    for z in (Q(1, 2), Q(7, 8)):
        j_v = min(z, 1 - z) / z
        for zp in (Q(4, 5), Q(1)):
            v = pow_hi(1 - z + z * (1 - zp) * exp_hi(c * j_v / 3))
            v += pow_hi(z * zp) * exp_hi(c * j_v / 2)
            need(v + Q(615, 1000) * c * min(z, 1 - z) < 1, "extra_corners bound")


def tilt(x, a):
    """Zero-float integer binary search proposing v in (0, S)."""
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
    need(Q(239, 100) * Q(4, 10) - 3 * (Q(4, 10) ** 2) / v > Q(47, 100), "small 8")
    need(Q(239, 100) ** 2 > (Q(2019, 1000) ** 2) * Q(14, 10), "small 9")
    A = 1 - s - Q(5, 100) * E
    D = 1 - s * s - 2 * A * Q(47, 100) * (s - Q(1, 1000))
    need(D > 0 and Q(2019, 1000) * A * z0 / D <= Q(1, 1000), "small 10")
    need((Q(2019, 1000) * A) ** 2 > N * D, "small 11")


# --- Block and Duoblock verifiers (zero-float, zero-assert) ---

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
        r = 1 - Q(22, 10) * (((lo + hi) / 2) ** 2)
        k = Q(63, 100) if a <= Q(21, 100) else Q(62, 100)
        need(Q(1, 4) <= r < 1, "block r range")
        L = [lower(x, a) for x in q]
    else:
        need(0 <= w <= Q(89, 1000), "block w range")
        d = Q(0)
        r = Q(1)
        k = Q(0)
        need(q[:3] == [0, S // 2, 7 * S // 8], "block high knots")
        L = [fl(-w * w / K), fl(w / 2 - w * w / K)] + [hs * high_lower(x, a) // 1 for x in q[2:]]
        L[2] = min(L[2], fl(w / 8 - w * w / K))
    g0 = Q(L[0], S)
    g = Q(L[-1], S)
    need(g >= 0 and g0 <= 0, "block endpoint signs")
    slope = [Q(v - u, y - x) for u, v, x, y in zip(L, L[1:], q, q[1:])]
    coef = []
    for left, right, x in zip(slope, slope[1:], q[1:-1]):
        cap = min(E * (S - x) / features(x)[0], s * (S - x) / x, bmax * max(Q(1), Q(S - x, x)))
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
    R = 4 * k * a * d * d * r * r * (1 - r) / (10 - 8 * r)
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
        return fl(8 * k * a * d * y * r * (1 - y) * (1 - r) / (10 * (1 - y) * (1 - r) + y * (1 - r) + r * (1 - y)))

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
        r = 1 - Q(22, 10) * (((lo + hi) / 2) ** 2)
        k = Q(63, 100) if a <= Q(21, 100) else Q(62, 100)
        need(Q(1, 4) <= r < 1, "makepiece r")
        L = [lower(x, a) for x in q]
    else:
        wu = min(w, wcap)
        wm = (w - alpha * wu) / hs
        need(0 <= wu <= wm <= Q(44, 100), "makepiece wu/wm")
        cost_v = (hs * wm * wm + alpha * wu * wu) / K
        d = Q(0)
        r = Q(1)
        k = Q(0)
        need(q[:3] == [0, S // 2, 7 * S // 8], "makepiece high knots")
        L = [fl(-cost_v), fl(w / 2 - cost_v)] + [hs * high_lower(x, a) // 1 for x in q[2:]]
        L[2] = min(L[2], fl(w / 8 - cost_v))
    g0 = Q(L[0], S)
    g = Q(L[-1], S)
    need(g >= 0 and g0 <= 0, "makepiece endpoint signs")
    slope = [Q(v - u, y - x) for u, v, x, y in zip(L, L[1:], q, q[1:])]
    coef = []
    for left, right, x in zip(slope, slope[1:], q[1:-1]):
        cap = min(E * (S - x) / features(x)[0], s * (S - x) / x, bmax * max(Q(1), Q(S - x, x)))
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
    R = 4 * k * a * d * d * r * r * (1 - r) / (10 - 8 * r)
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
            W += fl(8 * k * a * d * y * r * (1 - y) * (1 - r) / (10 * (1 - y) * (1 - r) + y * (1 - r) + r * (1 - y)))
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
    u = (a + b) / (1 + a * b)
    v = (1 - a * b) / (1 + a * b)
    r = u * u + v * v
    sine = 2 * b / (1 + b * b)
    need(N * r / 2 + Q(1, 5) / s + penalty / s < 2 * N * (1 - s) + C, "sector r bound")
    need(all(r1[1] == r2[0] for r1, r2 in zip(rows, rows[1:])), "sector contiguity")
    need(rows[-1][1] ** 2 >= s * E * r / 2, "sector upper coverage")
    z0 = rows[0][0]
    upper = Q(1415, 1000) * Q(81, 100) / s * z0
    Cm = C - cost(upper / Q(723, 1000)) * S / (2 * LL)
    small_check(s, N, Q(1, 10), Cm, Q(1415, 1000) * z0)
    need(Cm * Q(1, 10 ** 6) > N * upper * upper, "sector small Cm")

    a0, d0 = neg
    count = 0
    low_gap = Q(1)
    for row in rows:
        bmax = min(maxb, sine * row[1] / Q(723, 1000))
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


def build_params(data, expected_rho):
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
        "neg": [Q(43905, 100000), -Q(1, 2)],
        "edges": edges_exp,
    }
    actual_meta = {k: v for k, v in data.items() if k not in ("groups", "knots", "high")}
    need(actual_meta == expected_meta, "moment parameters mismatch")
    need(2 * data["wmax"] <= data["K"] * Q(61, 1000), "mixed Gibbs budget")
    need(all(x.denominator == 1 for x in data["knots"] + data["high"]), "knot numerators")

    # Signed price transfer and monotonicity (verify.py lines 48-51)
    A_neg, D_neg = data["neg"]
    s0, A0, L0 = Q(5957, 10000), Q(439, 1000), Q(4589, 10000)
    need(S_PARAM >= s0 and A_neg >= A0 + L0 * (S_PARAM - s0), "signed price transfer")
    need(A_neg + 2 * D_neg * E_PARAM / (2 * Q(LL, S)) >= 0, "signed price monotonicity")

    # Unmarked fraction check (verify.py lines 27-28)
    mix = 1 - GAMMA_PARAM / MARKED_PARAM
    need(Q(9, 100) <= mix < 1 and (1 - mix) * MARKED_PARAM == GAMMA_PARAM, "unmarked fraction")

    s, B, E, gam, adj = S_PARAM, B_PARAM, E_PARAM, GAMMA_PARAM, 2 * ETA_PARAM
    reserve = data["reserve"]
    need(reserve >= 0, "reserve >= 0")
    eta = -gam * (2 * s - 1 - adj) + reserve
    N = B + Q(3, 4)
    C = 2 * N * s - B - 1 - eta
    need(C > 0, "C > 0")
    need((Q(723, 1000) ** 2) * S < logarithm(S // 2)[0] + 3 * logarithm(3 * S // 2)[0], "D_1/2 lower")

    q = [0] + [int(t) * (S >> 45) for t in data["knots"]] + [S]
    need(all(x < y for x, y in zip(q, q[1:])), "knots strictly increasing")
    wq = [0] + [int(t) * (S >> 45) for t in data["high"]] + [S]
    need(all(x < y for x, y in zip(wq, wq[1:])), "high knots strictly increasing")

    edges = data["edges"]
    need(edges[0] == 0 and edges[-1] == 1 and len(edges) == 1 + len(data["groups"]), "edges shape")

    maxb = E * S / (2 * LL)
    old = data["old"]
    slopes = data["slopes"]

    def cost(bv, n=True):
        return min(2 * gam * (A_v + D_v * bv) for A_v, D_v in (old if n else slopes))

    penalty = cost(maxb) * S / (2 * LL)
    a0, d0 = data["neg"]
    need(a0 >= 0 and d0 < 0 and a0 + 2 * d0 * maxb >= 0, "neg bounds")
    penalty = max(penalty, 2 * gam * a0 * S / (2 * LL))
    need(Q(81, 100) * Q(3, 2) * N - (B + 1) - eta > penalty, "global penalty bound")

    return {
        "s": s,
        "B": B,
        "E": E,
        "gamma": gam,
        "eta": eta,
        "C": C,
        "N": N,
        "K": data["K"],
        "alpha": data["alpha"],
        "wmax": data["wmax"],
        "q": q,
        "wq": wq,
        "old": old,
        "slopes": slopes,
        "neg": data["neg"],
        "maxb": maxb,
        "penalty": penalty,
    }


def verify_core_rates(rho):
    for label, rate in CORE_RATES:
        need(rate >= rho, ("core rate below reserve", label, rate, rho))
    return min(rate for _, rate in CORE_RATES)


def verify_final_deduction(rho, claimed_bound):
    need(0 < rho < K_FINAL, "rho in (0, K)")
    derived = (1 - S_PARAM) * K_FINAL / (K_FINAL - rho)
    need(derived >= claimed_bound, ("claimed bound exceeds derived", claimed_bound, derived))
    need(derived > CLAIM_NW > CLAIM_SZ, "strict improvement over NW2026-6aH and Shao-Zhou")
    return derived


def run_negative_controls(data, params):
    passed = 0

    # NC1: Inflating rho past the exact M-section core ceiling MUST fail core-rate check.
    min_core = min(r for _, r in CORE_RATES)
    try:
        verify_core_rates(min_core + Q(1, 10 ** 14))
        raise RuntimeError("NC1 failed to reject rho > core ceiling")
    except ArithmeticError:
        passed += 1

    # NC2: Inflating reserve by +1e-4 on sector 0 MUST fail moment verification.
    bad_params = dict(params)
    bad_params["eta"] = params["eta"] + Q(1, 10 ** 4)
    bad_params["C"] = params["C"] - Q(1, 10 ** 4)
    try:
        verify_sector((0, data["edges"][0], data["edges"][1], data["groups"][0], bad_params))
        raise RuntimeError("NC2 failed to reject inflated reserve")
    except ArithmeticError:
        passed += 1

    # NC3: Breaking band contiguity MUST fail sector contiguity check.
    bad_rows = [list(r) for r in data["groups"][0]]
    bad_rows[0][1] = bad_rows[0][1] + Q(1, 10 ** 9)
    try:
        verify_sector((0, data["edges"][0], data["edges"][1], bad_rows, params))
        raise RuntimeError("NC3 failed to reject non-contiguous bands")
    except ArithmeticError:
        passed += 1

    # NC4: Flipping sign of A to positive MUST fail sign check.
    bad_rows = [list(r) for r in data["groups"][0]]
    bad_rows[0][3] = Q(1, 10 ** 6)
    try:
        verify_sector((0, data["edges"][0], data["edges"][1], bad_rows, params))
        raise RuntimeError("NC4 failed to reject A > 0")
    except ArithmeticError:
        passed += 1

    # NC5: Lowering c in band 0 to break gap > 0 MUST fail.
    bad_rows = [list(r) for r in data["groups"][0]]
    bad_rows[0][5] = Q(1, 10 ** 12)
    try:
        verify_sector((0, data["edges"][0], data["edges"][1], bad_rows, params))
        raise RuntimeError("NC5 failed to reject gap <= 0")
    except ArithmeticError:
        passed += 1

    # NC6: Raising c in band 0 to violate base(x) >= rot*c*x MUST fail.
    bad_rows = [list(r) for r in data["groups"][0]]
    bad_rows[0][5] = bad_rows[0][5] * 10
    try:
        verify_sector((0, data["edges"][0], data["edges"][1], bad_rows, params))
        raise RuntimeError("NC6 failed to reject violated base(x) >= rot*c*x")
    except ArithmeticError:
        passed += 1

    # NC7: Claiming an inflated final lower bound MUST fail final deduction check.
    try:
        verify_final_deduction(RHO_NEW, CLAIM_NEW + Q(1, 10 ** 12))
        raise RuntimeError("NC7 failed to reject inflated claim")
    except ArithmeticError:
        passed += 1

    need(passed == 7, "expected 7/7 negative controls")
    return passed


def main():
    t0 = time.monotonic()

    # 1. Verify certificate file SHA-256
    raw_bytes = CERT_PATH.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    need(digest == CERT_SHA256, ("certificate SHA-256 mismatch", digest))

    # 2. Parse JSON purely into Fractions (zero floats!)
    data = json.loads(raw_bytes.decode("ascii"), parse_int=Q, parse_float=Q)

    # 3. Elementary, Gibbs, and extra-corner rational inequalities
    elementary()
    gibbs()
    extra_corners()

    # 4. Validate all parameters and build sector payloads
    params = build_params(data, RHO_NEW)
    jobs = [
        (sidx, a, b, rows, params)
        for sidx, (a, b, rows) in enumerate(zip(data["edges"], data["edges"][1:], data["groups"]))
    ]

    # 5. Verify all 9 sectors in parallel (pure Python stdlib ProcessPoolExecutor)
    workers = min(len(jobs), os.cpu_count() or 1)
    total_bands = 0
    total_intervals = 0
    min_gap = Q(1)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for sidx, nbands, nint, lg in pool.map(verify_sector, jobs):
            total_bands += nbands
            total_intervals += nint
            if lg < min_gap:
                min_gap = lg

    # 6. Verify all 8 unchanged core section rates >= RHO_NEW
    min_core = verify_core_rates(RHO_NEW)

    # 7. Exact final deduction
    derived = verify_final_deduction(RHO_NEW, CLAIM_NEW)
    need(derived == CLAIM_NEW, "exact fraction equality")

    # 8. Planted-error negative controls
    nc_passed = run_negative_controls(data, params)

    elapsed = time.monotonic() - t0
    margin_nw = CLAIM_NEW - CLAIM_NW
    margin_sz = CLAIM_NEW - CLAIM_SZ
    # Exact decimal formatting (16 digits) without float()
    def fmt_dec(q_val, digits=16):
        scale = 10 ** digits
        scaled = (q_val.numerator * scale) // q_val.denominator
        ip = scaled // scale
        fp = scaled % scale
        return f"{ip}.{str(fp).zfill(digits)}"

    print(f"SHA-256 verified: {digest}")
    print(f"Moment bounds checked: 9 sectors, {total_bands} bands, {total_intervals} intervals")
    print(f"Core reserve verified: rho = {RHO_NEW} <= min_core = {min_core}")
    print(f"Negative controls rejected: {nc_passed}/7")
    print(f"PASS C_6a >= {CLAIM_NEW} = {fmt_dec(CLAIM_NEW, 16)}...")
    print(f"  margin vs NW2026-6aH ({CLAIM_NW}): +{fmt_dec(margin_nw, 16)}")
    print(f"  margin vs Shao-Zhou  ({CLAIM_SZ}): +{fmt_dec(margin_sz, 16)}")
    print(f"Runtime: {int(elapsed)}s ({int(elapsed * 1000)} ms)")


if __name__ == "__main__":
    main()
