#!/usr/bin/env python3
"""Convert a float schedule JSON into exact Lean-compatible rationals (10^9 / 10^12 scales)
with exact integer-isqrt root witnesses, and verify 100% in pure Fraction."""
import json
import math
import sys
import time
from fractions import Fraction as Q
from test_schedule_1760 import (
    sq, sparse, discount, saved, lower, load, rowOK, atEnd, err,
    capAt, remnant, capOk, heavy, better, starBand, star, affPoint, affCost, fixed
)

SCALE9 = 10**9
SCALE12 = 10**12


def isqrt_floor_rat(x: Q, scale: int) -> int:
    """Largest integer k >= 0 such that (k / scale)^2 <= x."""
    if x <= 0:
        return 0
    num = x.numerator * scale * scale
    den = x.denominator
    k = math.isqrt(num // den)
    while Q(k + 1, scale) ** 2 <= x:
        k += 1
    while k > 0 and Q(k, scale) ** 2 > x:
        k -= 1
    return k


def isqrt_ceil_rat(x: Q, scale: int) -> int:
    """Smallest integer k >= 0 such that (k / scale)^2 >= x."""
    if x <= 0:
        return 0
    num = x.numerator * scale * scale
    den = x.denominator
    q_val = (num + den - 1) // den
    k = math.isqrt(q_val)
    if k * k < q_val:
        k += 1
    while k > 0 and Q(k - 1, scale) ** 2 >= x:
        k -= 1
    while Q(k, scale) ** 2 < x:
        k += 1
    return k


def solve_p_exact(a: Q, e: Q, z: Q) -> Q:
    """Smallest k / 10^12 > e such that a < 2*(p-e)*(1-z-p)."""
    # Use float only for initial guess, then verify/step in exact Q
    bf = 1.0 - float(z) + float(e)
    cf = float(e) * (1.0 - float(z)) + float(a) / 2.0
    disc = bf * bf - 4.0 * cf
    pf = (bf - math.sqrt(max(0.0, disc))) / 2.0
    k = int(math.ceil(pf * SCALE12)) + 2
    while k > 0 and sparse(a, e, z, Q(k - 1, SCALE12)) and Q(k - 1, SCALE12) >= e:
        k -= 1
    while not (sparse(a, e, z, Q(k, SCALE12)) and Q(k, SCALE12) >= e):
        k += 1
    return Q(k, SCALE12)


def build_star_roots(cl: bool, x: Q, K: Q, count: Q, width: Q, e: Q, eta: Q, J: Q, beta: Q, L: Q) -> list[Q]:
    """Compute exact 50-element root witness list (as Q(k, 10^12)) for `star`."""
    if not (J < Q(3, 10) and 2 < L):
        return [Q(0)] * 50
    F = (L - 1) * beta
    low_k = isqrt_floor_rat(1 - J, SCALE12)
    low = Q(low_k, SCALE12)
    k_val = 2 / (1 + low)
    p_top = e * (1 + beta / (2 * (1 - e))) + sq(k_val * J + eta) / 4 + beta / 2
    high_k = isqrt_ceil_rat(p_top, SCALE12)
    bound = min(J, beta) / 2
    hi_list, tri_list, quad_list = [], [], []
    for idx in range(16):
        aa = bound * idx / 16
        bb = bound * (idx + 1) / 16
        d_a = min(J - 2 * aa, F - 2 * (L - 1) * aa)
        peak = k_val * d_a + eta + bb / (1 - e)
        cap = 1 + bb / (1 - e)
        n = count / L
        D = width / L
        inc = lambda qv: min(bb, peak * D + sq(D) / 2 + e * (qv * n + sq(n) / 2))
        p_b = e + sq(peak) / 4 + inc(Q(2)) if cl else e * cap + sq(peak) / 4 + bb
        hi_list.append(Q(isqrt_ceil_rat(p_b, SCALE12), SCALE12))
        if cl:
            t_rhs = sq(peak) / 12 + 3 * e / 4 + inc(Q(3)) / 4
            q_rhs = sq(peak) / 24 + 2 * e / 3 + inc(Q(4)) / 9
            tri_list.append(Q(isqrt_ceil_rat(t_rhs, SCALE12), SCALE12))
            quad_list.append(Q(isqrt_ceil_rat(q_rhs, SCALE12), SCALE12))
        else:
            tri_list.append(Q(0))
            quad_list.append(Q(0))
    return [low, Q(high_k, SCALE12)] + hi_list + tri_list + quad_list


def rationalize_row(rf: dict, R: int, extra: int, tail: Q, u: Q, a_q: Q) -> dict:
    """Convert float row to exact Lean-scale Q row and compute exact root witnesses."""
    e = Q(1, R)
    r = {
        'n': int(rf['n']),
        'keep': int(rf['keep']),
        'a': a_q,
        'm': Q(round(rf['m'] * SCALE9), SCALE9),
        'w': Q(round(rf['w'] * SCALE9), SCALE9),
        's': Q(round(rf['s'] * SCALE9), SCALE9),
        'V': Q(round(rf['V'] * SCALE9), SCALE9),
        'l': Q(round(rf['l'] * SCALE9), SCALE9),
        'q': Q(round(rf['q'] * SCALE9), SCALE9),
        'x': Q(round(rf['x'] * SCALE9), SCALE9),
        'Q': Q(round(rf['Q'] * SCALE9), SCALE9),
        'mult': Q(round(rf['mult'] * SCALE9), SCALE9),
    }
    # Ensure a^2 + e < w^2
    while sq(r['a']) + e >= sq(r['w']):
        r['w'] += Q(1, SCALE9)
    r['p0'] = solve_p_exact(r['a'], e, r['w'])
    r['p'] = solve_p_exact(r['a'], e, r['V'])
    lo = lower(r, e)
    p1 = solve_p_exact(r['a'], e, lo)
    p2 = solve_p_exact(r['a'], e, 2 * lo)
    r['p1'] = max(r['p0'], p1)
    r['p2'] = max(r['p1'], p2)
    r['p'] = max(r['p2'], r['p'])

    # Compute exact roots for pivot and feedback
    K = Q(r['n'] + extra)
    P = Q(1) / (1 - r['w'] - r['p0'])
    L = r['mult']
    firstA = min(tail, 1 - u + r['x'])
    firstEta = min(firstA * (P - 1), (1 - u) * (1 - 1 / P))
    J = lambda d: err(r, L, e, u, K, d)
    J2 = lambda d: err(r, Q(2), e, u, K, d)
    initial = max(J2(r['x']), max(J2(-firstEta), J2(Q(0))))
    firstBeta = max(J(r['x']), max(J(-firstEta), J(Q(0)))) / (L - 1)
    r['roots'] = build_star_roots(False, Q(0), Q(0), Q(0), Q(0), e, firstEta, initial, firstBeta, L)
    pivot = star(False, Q(0), Q(0), Q(0), Q(0), e, firstEta, initial, firstBeta, L, r['roots'])
    x1 = min(r['x'], pivot[1] / (1 - e))
    A = min(tail, 1 - u + x1)
    eta = min(A * (P - 1), (1 - u) * (1 - 1 / P))
    zero = load(r, e, 0, r['p0'])
    Q0 = min(zero['c'] * (1 + x1 - u), zero['base'] * (1 + x1 - u) + max(Q(0), zero['perA'] - zero['base']) * A)

    def refineJ(t: Q, f) -> Q:
        land = t * min(r['a'] * Q0, zero['cap'] * A)
        tight = max(sq(x1), sq(eta + land)) + e * (sq(K + t * Q0) - K)
        return min(
            min(tight, max(f(x1), max(f(-eta), f(Q(0))))),
            min(affCost(t, e, u, K, land, zero['c'], Q(0), x1, eta),
                affCost(t, e, u, K, land, zero['base'], max(Q(0), zero['perA'] - zero['base']) * A, x1, eta))
        )

    beta = refineJ(L, J) / (L - 1)
    r['nextRoots'] = build_star_roots(True, x1, K, L * Q0, L * min(r['a'] * Q0, zero['cap'] * A),
                                      e, eta, refineJ(Q(2), J2), beta, L)
    return r


def verify_json(path: str):
    t0 = time.time()
    data = json.load(open(path))
    R = int(data['R'])
    origin = Q(str(data['origin']))
    tail = Q(583, 1000)
    prev = 3
    total_rows = 0
    for blk in data['blocks']:
        b = blk['b']
        N = blk['N']
        k = blk['k']
        a_q = Q(round(blk['a'] * 10**7), 10**7)
        if b == 0:
            assert a_q > Q(36, 1000), f'Block 0 a={a_q} <= 0.036'
        u = Q(0)
        for pos, rf in enumerate(blk['rows']):
            r = rationalize_row(rf, R, pos, tail, u, a_q)
            assert rowOK(r, R, prev, tail), f'rowOK failed at b={b} pos={pos}'
            assert fixed(r, R, pos, tail, u), f'fixed failed at b={b} pos={pos}'
            u += r['m']
            total_rows += 1
        assert u > 1, f'mass {u} <= 1 at b={b}'
        prev = k
        tail = origin - (k - 3) * a_q
    assert tail <= 0, f'Final tail {tail} > 0'
    print(f'EXACT FRACTION PASS: R={R}, {len(data["blocks"])} blocks, {total_rows} rows, final tail={tail} ({float(tail):.7f}) in {time.time()-t0:.2f}s!')


if __name__ == '__main__':
    verify_json(sys.argv[1])
