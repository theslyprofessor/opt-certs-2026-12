#!/usr/bin/env python3
"""Convert float schedule JSON (from solve_1750.py) into exact integer-encoded certificate JSON."""
import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path
import verify_c101a as V

SCALE9 = 10**9
SCALE12 = 10**12


def isqrt_floor_rat(x: Q, scale: int) -> int:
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


def solve_p_exact_int(a: Q, e: Q, z: Q) -> int:
    bf = 1.0 - float(z) + float(e)
    cf = float(e) * (1.0 - float(z)) + float(a) / 2.0
    disc = bf * bf - 4.0 * cf
    pf = (bf - math.sqrt(max(0.0, disc))) / 2.0
    k = int(math.ceil(pf * SCALE12)) + 2
    while k > 0 and V.sparse(a, e, z, Q(k - 1, SCALE12)) and Q(k - 1, SCALE12) >= e:
        k -= 1
    while not (V.sparse(a, e, z, Q(k, SCALE12)) and Q(k, SCALE12) >= e):
        k += 1
    return k


def build_star_roots_int(cl: bool, x: Q, K: Q, count: Q, width: Q, e: Q, eta: Q, J: Q, beta: Q, L: Q) -> list[int]:
    if not (J < Q(3, 10) and 2 < L):
        return [0] * 50
    F = (L - 1) * beta
    low_k = isqrt_floor_rat(1 - J, SCALE12)
    low = Q(low_k, SCALE12)
    k_val = 2 / (1 + low)
    p_top = e * (1 + beta / (2 * (1 - e))) + V.sq(k_val * J + eta) / 4 + beta / 2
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
        inc = lambda qv: min(bb, peak * D + V.sq(D) / 2 + e * (qv * n + V.sq(n) / 2))
        p_b = e + V.sq(peak) / 4 + inc(Q(2)) if cl else e * cap + V.sq(peak) / 4 + bb
        hi_list.append(isqrt_ceil_rat(p_b, SCALE12))
        if cl:
            t_rhs = V.sq(peak) / 12 + 3 * e / 4 + inc(Q(3)) / 4
            q_rhs = V.sq(peak) / 24 + 2 * e / 3 + inc(Q(4)) / 9
            tri_list.append(isqrt_ceil_rat(t_rhs, SCALE12))
            quad_list.append(isqrt_ceil_rat(q_rhs, SCALE12))
        else:
            tri_list.append(0)
            quad_list.append(0)
    return [low_k, high_k] + hi_list + tri_list + quad_list


def convert_row(rf: dict, R: int, extra: int, tail: Q, u: Q, a_int: int, N: int, k_keep: int) -> dict:
    e = Q(1, R)
    a_q = Q(a_int, SCALE9)
    raw = {
        'n': N,
        'keep': k_keep,
        'a': a_int,
        'm': round(rf['m'] * SCALE9),
        'w': round(rf['w'] * SCALE9),
        's': round(rf['s'] * SCALE9),
        'V': round(rf['V'] * SCALE9),
        'l': round(rf['l'] * SCALE9),
        'q': round(rf['q'] * SCALE9),
        'x': round(rf['x'] * SCALE9),
        'Q': round(rf['Q'] * SCALE9),
        'mult': round(rf['mult'] * SCALE9),
    }
    while V.sq(a_q) + e >= V.sq(Q(raw['w'], SCALE9)):
        raw['w'] += 1
    w_q = Q(raw['w'], SCALE9)
    V_q = Q(raw['V'], SCALE9)
    raw['p0'] = solve_p_exact_int(a_q, e, w_q)
    raw['p'] = solve_p_exact_int(a_q, e, V_q)
    tmp = {
        'a': a_q, 'm': Q(raw['m'], SCALE9), 'w': w_q, 's': Q(raw['s'], SCALE9),
        'V': V_q, 'l': Q(raw['l'], SCALE9), 'q': Q(raw['q'], SCALE9), 'x': Q(raw['x'], SCALE9),
        'p0': Q(raw['p0'], SCALE12), 'p': Q(raw['p'], SCALE12), 'Q': Q(raw['Q'], SCALE9),
        'mult': Q(raw['mult'], SCALE9), 'n': N, 'keep': k_keep,
    }
    lo = V.lower(tmp, e)
    p1_i = solve_p_exact_int(a_q, e, lo)
    p2_i = solve_p_exact_int(a_q, e, 2 * lo)
    raw['p1'] = max(raw['p0'], p1_i)
    raw['p2'] = max(raw['p1'], p2_i)
    raw['p'] = max(raw['p2'], raw['p'])
    tmp['p1'] = Q(raw['p1'], SCALE12)
    tmp['p2'] = Q(raw['p2'], SCALE12)
    tmp['p'] = Q(raw['p'], SCALE12)

    # Clamp mult below 1 / zero['cap']
    cap0 = V.load(tmp, e, 0, tmp['p0'])['cap']
    if tmp['mult'] * cap0 >= 1:
        max_m = int((Q(1) / cap0) * SCALE9) - 2
        raw['mult'] = max_m
        tmp['mult'] = Q(max_m, SCALE9)

    # Compute exact roots
    K = Q(N + extra)
    P = Q(1) / (1 - tmp['w'] - tmp['p0'])
    L = tmp['mult']
    firstA = min(tail, 1 - u + tmp['x'])
    firstEta = min(firstA * (P - 1), (1 - u) * (1 - 1 / P))
    J = lambda d: V.err(tmp, L, e, u, K, d)
    J2 = lambda d: V.err(tmp, Q(2), e, u, K, d)
    initial = max(J2(tmp['x']), max(J2(-firstEta), J2(Q(0))))
    firstBeta = max(J(tmp['x']), max(J(-firstEta), J(Q(0)))) / (L - 1)
    raw['roots'] = build_star_roots_int(False, Q(0), Q(0), Q(0), Q(0), e, firstEta, initial, firstBeta, L)
    roots_q = [Q(v, SCALE12) for v in raw['roots']]
    pivot = V.star(False, Q(0), Q(0), Q(0), Q(0), e, firstEta, initial, firstBeta, L, roots_q)
    x1 = min(tmp['x'], pivot[1] / (1 - e))
    A = min(tail, 1 - u + x1)
    eta = min(A * (P - 1), (1 - u) * (1 - 1 / P))
    zero = V.load(tmp, e, 0, tmp['p0'])
    b0_aff = max(Q(0), zero['perA'] - zero['base']) * A
    Q0 = min(zero['c'] * (1 + x1 - u), zero['base'] * (1 + x1 - u) + b0_aff)

    def refineJ(t: Q, f) -> Q:
        land = t * min(a_q * Q0, zero['cap'] * A)
        tight = max(V.sq(x1), V.sq(eta + land)) + e * (V.sq(K + t * Q0) - K)
        val = min(
            min(tight, max(f(x1), max(f(-eta), f(Q(0))))),
            min(V.affCost(t, e, u, K, land, zero['c'], Q(0), x1, eta),
                V.affCost(t, e, u, K, land, zero['base'], b0_aff, x1, eta))
        )
        for cv, bv in ((zero['c'], Q(0)), (zero['base'], b0_aff)):
            afw = lambda d: max(V.sq(d), V.sq(t * a_q * (cv * (1 + d - u) + bv) - d)) + e * (V.sq(K + t * (cv * (1 + d - u) + bv)) - K)
            val = min(val, max(afw(x1), afw(-eta)))
        return val

    beta = refineJ(L, J) / (L - 1)
    w_fb = L * min(a_q * Q0, zero['cap'] * A)
    raw['nextRoots'] = build_star_roots_int(True, x1, K, L * Q0, w_fb, e, eta, refineJ(Q(2), J2), beta, L)
    return raw


def build(in_path: str, out_path: str):
    data = json.loads(Path(in_path).read_text())
    R = int(data['R'])
    base_origin = Q(583, 1000)
    high_origin = Q(564, 1000)
    tail = base_origin
    switched = False
    out_blocks = []
    for blk in data['blocks']:
        N = int(blk['N'])
        k = int(blk['k'])
        a_int = round(blk['a'] * SCALE9)
        a_q = Q(a_int, SCALE9)
        u = Q(0)
        out_rows = []
        for pos, rf in enumerate(blk['rows']):
            raw_r = convert_row(rf, R, pos, tail, u, a_int, N, k)
            out_rows.append(raw_r)
            u += Q(raw_r['m'], SCALE9)
        out_blocks.append({'N': N, 'k': k, 'a': a_int, 'rows': out_rows})
        if a_q > Q(36, 1000):
            switched = True
        origin = high_origin if switched else base_origin
        tail = origin - (k - 3) * a_q
    cert = {
        'constant': '101a',
        'R': R,
        'scale9': SCALE9,
        'scale12': SCALE12,
        'three_row_base_tail': '583/1000',
        'three_row_high_tail': '564/1000',
        'three_row_switch_Z': '36/1000',
        'blocks': out_blocks,
    }
    Path(out_path).write_text(json.dumps(cert, separators=(',', ':')))
    print(f'Wrote {out_path} ({len(out_blocks)} blocks, {sum(len(b["rows"]) for b in out_blocks)} rows, final_tail={tail})')


if __name__ == '__main__':
    build(sys.argv[1], sys.argv[2])
