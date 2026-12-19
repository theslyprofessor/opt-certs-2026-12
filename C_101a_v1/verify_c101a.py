#!/usr/bin/env python3
"""Zero-float exact rational verifier for C_101a <= 1,750 (Erdos-Gyarfas balanced-coloring cutoff).

Checks:
  1. All block/row inequalities of LowNewArithmetic.lean extended with exact convex-endpoint
     refinements (tierEnds, costEnds, affine-width refineJ, feeEnds) and delayed Z > 36/1000 switch,
     reusing Sne617k's Lean-verified r >= 1750 three-row covers (D+Y+Z > 417/1000 unconditionally,
     D+Y+Z > 436/1000 when Z > 36/1000).
  2. 7 mandatory planted-error negative controls (all must be rejected).
  3. Zero-float AST self-audit on this verifier file.
"""
import ast
import copy
import json
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

SCALE9 = 10**9
SCALE12 = 10**12


def sq(u: Q) -> Q:
    return u * u


def sparse(a: Q, e: Q, z: Q, p: Q) -> bool:
    return a < 2 * (p - e) * (1 - z - p)


def discount(r: dict, e: Q) -> Q:
    P = Q(1) / (1 - r['w'] - r['p0'])
    return min(1 - e - r['V'] - r['a'] * P - r['Q'], r['w'] / (P - 1))


def saved(r: dict, e: Q) -> Q:
    P = Q(1) / (1 - r['w'] - r['p0'])
    return discount(r, e) * max(Q(0), r['a'] * (P - 1) - e)


def lower(r: dict, e: Q) -> Q:
    off = r['a'] * (Q(1) / (1 - r['w'] - r['p0']) - 1)
    limit = (r['Q'] * (r['Q'] / 2 + e) + sq(r['a']) / 2 - saved(r, e)) / (r['Q'] - 2 * r['a'])
    if discount(r, e) < 0:
        return r['l']
    return min(r['l'], max(r['w'], max(r['Q'] / 2 + off + 2 * e, limit)) + Q(11, 10**6))


def load(r: dict, e: Q, j: int, p: Q) -> dict:
    v = j * r['l']
    lo = lower(r, e)
    vs = j * lo
    tau = 1 - j * r['a'] / r['Q'] * ((r['V'] - 2 * lo) / (r['V'] - lo) if j == 1 else Q(1))
    b = 1 - (r['m'] + e) / 2
    price = (vs + p) / (1 - vs - p) + 1 - Q(1) / (1 - r['w'] - r['p0']) if v > 0 else Q(0)
    far = lambda z: max(Q(0), 1 - price * (b - z)) / (z - v)
    direct = r['m'] * far(r['V'])
    endpt = b - r['a'] / r['m']
    high = max(r['a'] * far(r['V']) / (b - r['V']), r['m'] * far(endpt)) if r['V'] < endpt else direct
    slope = (r['p'] - p) / (r['V'] - vs)
    per = lambda z, h: (z + h) / (z * (1 - z - h))
    coeff = (1 + slope) / (1 - vs - p)
    short = coeff / (tau * (1 - r['V'] - r['p']))
    knot = min(r['V'], vs + (r['l'] - lo) * r['Q'] / r['a'])
    if j == 0:
        tiny = r['a'] * max(per(r['w'], r['p0']), per(r['V'], r['p']))
    elif j == 2 and knot < r['V']:
        tiny = r['a'] * coeff * max(Q(1) / (tau * (1 - knot - r['p'])),
                                    (r['V'] - vs) / ((r['V'] - v) * (1 - r['V'] - r['p'])))
    else:
        tiny = r['a'] * short
    if v == 0:
        unit = 1 + max(r['p0'] / r['w'], r['p'] / r['V'])
    else:
        unit = (1 + slope) / (tau * (1 - r['w'] - r['p0']) * (1 - vs - p))
    base = Q(1) / (b - v)
    X = 1 - r['V'] - r['p']
    branch = (b - r['V'] < X) and (r['V'] < endpt)
    if branch:
        large = max(r['m'] * far(endpt), r['a'] * max(Q(0), Q(1) / X - price) / (r['V'] - v))
        other = max(far(endpt) / (1 + r['a'] / r['m']),
                    max(Q(0), 1 - price * X) / (1 + X) / (r['V'] - v))
    else:
        large = high
        other = far(r['V']) / (1 + b - r['V'])
    return {
        'c': max(unit, max(base, other)),
        'cap': max(tiny, max(large, r['m'] / (b - v))),
        'off': Q(0) if v == 0 else (vs + p) / (1 - vs - p),
        'base': base,
        'perA': max(tiny / r['a'] if j == 0 else short, (far(r['V']) - base) / (b - r['V'])),
    }


def rowOK(r: dict, R: int, prev: int, tail: Q) -> bool:
    if R < 1750:
        return False
    e = Q(1, R)
    P = Q(1) / (1 - r['w'] - r['p0'])
    L = r['mult']
    lo = lower(r, e)
    xi = r['q'] / 2 + r['a'] * (P - 1) + e
    cond = (
        2 <= L and 2 * r['a'] < r['Q'] and r['Q'] <= r['q'] and r['V'] + r['a'] * P + e < 1 and
        r['w'] < lo and lo <= r['l'] and
        (lo == r['l'] or 2 * r['a'] * lo + sq(r['a']) / 2 < r['Q'] * (lo - e - r['Q'] / 2) + saved(r, e)) and
        r['Q'] / 2 + r['a'] * (P - 1) + 2 * e < lo and
        3 <= r['n'] and r['n'] < R and prev <= r['n'] and (r['keep'] == r['n'] or r['keep'] == r['n'] + 1) and
        0 < tail and tail <= 1 and 0 < r['a'] and 0 < r['m'] and r['m'] <= 1 and 0 < r['w'] and r['w'] < r['l'] and
        2 * r['l'] < r['V'] and r['V'] < 1 - (r['m'] + e) / 2 and 0 < r['q'] and r['q'] + 2 * e < 1 and
        0 < r['x'] and r['x'] <= Q(3, 10) and e < 2 * r['s'] and 2 * r['s'] < 1 and
        e <= r['p0'] and r['p0'] <= r['p1'] and r['p1'] <= r['p2'] and r['p2'] <= r['p'] and r['p'] + r['V'] < 1 and
        sq(r['a']) + e < sq(r['w']) and r['a'] < r['q'] * (r['l'] + r['a'] - e - r['q'] / 2) and
        xi + e < r['l'] and r['l'] - xi < r['s'] and r['w'] + r['a'] * P < r['s'] and
        r['s'] < r['V'] + r['a'] * P and r['V'] + r['a'] * P < 1 and r['w'] <= 1 - r['a'] - r['l'] and
        r['s'] < 1 - r['a'] - xi - r['w'] and L * load(r, e, 0, r['p0'])['cap'] < 1 and
        load(r, e, 1, r['p1'])['cap'] < 1 and load(r, e, 2, r['p2'])['cap'] < 1
    )
    return (cond and
            sparse(r['a'], e, r['w'], r['p0']) and
            sparse(r['a'], e, r['V'], r['p']) and
            sparse(r['a'], e, lo, r['p1']) and
            sparse(r['a'], e, 2 * lo, r['p2']))


def atEnd(L: Q, e: Q, a: Q, n: Q, c: Q, d: Q, u: Q) -> Q:
    z = L * c * (1 + d - u)
    return max(sq(d), sq(d - a * z)) + e * (sq(n + z) - n)


def err(r: dict, L: Q, e: Q, u: Q, k: Q, d: Q) -> Q:
    return atEnd(L, e, r['a'], k, load(r, e, 0, r['p0'])['c'], d, u)


def capAt(r: dict, e: Q, j: int, p: Q, b: Q) -> Q:
    lo = lower(r, e)
    vs = j * lo
    tau = 1 - j * r['a'] / r['Q'] * ((r['V'] - 2 * lo) / (r['V'] - lo) if j == 1 else Q(1))
    slope = (r['p'] - p) / (r['V'] - vs)
    knot = min(r['V'], 2 * lo + (b - lo) * r['Q'] / r['a'])
    sh = r['a'] * (1 + slope) / (1 - vs - p) * max(
        Q(1) / (tau * (1 - knot - r['p'])),
        (r['V'] - vs) / ((r['V'] - j * b) * (1 - r['V'] - r['p']))
    )
    B = 1 - (r['m'] + e) / 2
    price = (vs + p) / (1 - vs - p) + 1 - Q(1) / (1 - r['w'] - r['p0'])
    far = lambda z: max(Q(0), 1 - price * (B - z)) / (z - j * b)
    v = B - r['a'] / r['m']
    lg = r['m'] * far(r['V']) if B - r['a'] / r['m'] <= r['V'] else max(
        r['a'] * far(r['V']) / (B - r['V']), r['m'] * far(v))
    X = 1 - r['V'] - r['p']
    if B - r['V'] < X and r['V'] < v:
        large = max(r['m'] * far(v), r['a'] * max(Q(0), Q(1) / X - price) / (r['V'] - j * b))
    else:
        large = lg
    return max(sh, max(r['m'] / (B - j * b), large))


def remnant(r: dict, e: Q, j: int, p: Q, z: Q) -> Q:
    lo = lower(r, e)
    delta = r['a'] * (Q(1) / (1 - r['w'] - r['p0']) - 1)
    xi = r['q'] / 2 + delta + e
    th = min(r['l'] - xi - e, lo - r['Q'] / 2 - delta - 2 * e)
    hi = min(r['l'], lo + r['a'] * (r['V'] - 2 * lo) / r['Q'])
    a = load(r, e, j, p)['cap']
    basic = a * max(Q(0), z - r['l'] + xi) * (1 - r['q'] / (2 * (z + r['a'] + delta)))
    alt = lambda b: capAt(r, e, j, p, b) * max(Q(0), z - b + r['Q'] / 2 + delta + e)
    alt2 = max(alt(lo), alt(hi)) * (1 - r['Q'] / (2 * (z + delta))) if lo < r['l'] else Q(0)
    return max(Q(0), max(basic, alt2)) + a * e * z / (th + e)


def capOk(r: dict, e: Q, j: int, p: Q) -> bool:
    lo = lower(r, e)
    hi = min(r['l'], lo + r['a'] * (r['V'] - 2 * lo) / r['Q'])
    c_lo = capAt(r, e, j, p, lo)
    c_hi = capAt(r, e, j, p, hi)
    return 0 < c_lo and c_lo <= c_hi and c_hi <= load(r, e, j, p)['cap']


def better(w: Q, k: Q, pa: Q, m: Q, cap: Q, peak: Q, z: Q, z4: Q) -> Q:
    if 0 < m and pa < cap:
        g2 = min(peak, 2 * m)
        t2 = 2 - 2 * g2 + sq(g2) / (2 * m)
        C1 = 1 - 5 * m / 4 + sq(max(Q(0), 3 * m / 2 - peak)) / (2 * m)
        limit = max(pa, min(cap, t2 - C1))
        c2 = sq(pa) / limit
        c = 1 - 3 * m / 8 + sq(max(Q(0), m - peak)) / (3 * m)
        h3 = Q(3, 2) - 9 * m / 16 + sq(max(Q(0), 5 * m / 4 - peak)) / (3 * m)
        y = sq(z) / max(z, h3 - c)
        h = pa + m / 2
        j = t2 - 2 * pa
        rest = [
            (c2 + m / 2, t2 - limit - c2),
            (y + m / 4, c - y),
            (z + m / 4, max(c - z, h3 - 2 * z)),
            (z4 + m / 6, 1 - z4 - 7 * m / 36),
            (Q(0), Q(0)),
        ]
        best = w
        for v1, v2 in rest:
            if h > v1 and j > v2:
                u = (h - v1) / (j - v2)
                high = h - u * j
                for y1, y2 in rest:
                    high = max(high, y1 - u * y2)
                best = min(best, u + k * high)
        return best
    return w


def starBand(cl: bool, x: Q, K: Q, count: Q, width: Q, e: Q, eta: Q, k: Q, J: Q, F: Q, L: Q, bound: Q,
             idx: int, root: Q, triple: Q, quad: Q, fee_override: Q | None = None) -> tuple[bool, Q]:
    a = bound * idx / 16
    b = bound * (idx + 1) / 16
    d = lambda z: min(J - 2 * z, F - 2 * (L - 1) * z)
    H = root
    peak = k * d(a) + eta + b / (1 - e)
    cap = 1 + b / (1 - e)
    n = count / L
    D = width / L
    inc = lambda q: min(b, peak * D + sq(D) / 2 + e * (q * n + sq(n) / 2))
    p = e + sq(peak) / 4 + inc(Q(2)) if cl else e * cap + sq(peak) / 4 + b
    w0 = k * (H + k * d(a) / 2)
    w = better(w0, k, H, k * d(a), cap, peak, triple, quad) if cl else w0
    knot = min(b, max(a, (F - J) / (2 * (L - 2))))
    cost = lambda z: z + w * d(z)
    bybin = max(cost(a), max(cost(knot), cost(b)))
    if cl:
        t = min(Q(1), count / K)
        fee = (max(sq(t * x), sq(t * eta + width)) + e * (sq(t * K + count) - sq(t) * K)) / (2 * t * (L - 1))
        if fee_override is not None:
            fee = min(fee, fee_override)
        spread = L * w / (L - 1)

        def adjust(v: Q, rate: Q, mass: Q) -> Q:
            if rate > w:
                return min(v, (spread * rate * mass + (rate - w) * fee) / (rate - w + spread))
            return v

        v = adjust(min(bybin, fee + spread * d(a)), Q(1, 2), J)
        ok = (p <= sq(H) and
              sq(peak) / 12 + 3 * e / 4 + inc(Q(3)) / 4 <= sq(triple) and
              sq(peak) / 24 + 2 * e / 3 + inc(Q(4)) / 9 <= sq(quad) and
              0 < t <= 1)
        return ok, adjust(v, Q(1) / (2 * (L - 1)), F)
    else:
        return (p <= sq(H)), bybin


def star(cl: bool, x: Q, K: Q, count: Q, width: Q, e: Q, eta: Q, J: Q, beta: Q, L: Q,
         w: list[Q], fee_override: Q | None = None) -> tuple[bool, Q]:
    if J < Q(3, 10) and 2 < L:
        F = (L - 1) * beta
        low, high = w[0], w[1]
        k = 2 / (1 + low)
        p = e * (1 + beta / (2 * (1 - e))) + sq(k * J + eta) / 4 + beta / 2
        cost = k * (high + k * J / 2)
        if cost < Q(1, 2):
            first = min(J / 2, max(beta / 2, cost * J + (1 - 2 * cost) * max(Q(0), F - J) / (2 * (L - 2))))
        else:
            first = J / 2
        bound = min(J, beta) / 2
        ok = (sq(low) <= 1 - J) and (p <= sq(high))
        mx = None
        for idx in range(16):
            bi_ok, bi_val = starBand(cl, x, K, count, width, e, eta, k, J, F, L, bound,
                                     idx, w[2 + idx], w[18 + idx], w[34 + idx], fee_override=fee_override)
            ok = ok and bi_ok
            mx = bi_val if mx is None else max(mx, bi_val)
        return ok, min(first, mx)
    else:
        return True, J / 2


def affPoint(M: Q, e: Q, u: Q, k: Q, width: Q, c: Q, b: Q, d: Q) -> Q:
    return max(sq(d), sq(-d + width)) + e * (sq(k + M * (c * (1 + d - u) + b)) - k)


def affCost(M: Q, e: Q, u: Q, k: Q, width: Q, c: Q, b: Q, x: Q, eta: Q) -> Q:
    return max(affPoint(M, e, u, k, width, c, b, x), affPoint(M, e, u, k, width, c, b, -eta))


def fixed(r: dict, R: int, extra: int, tail: Q, u: Q) -> bool:
    n = Q(r['n'] + extra)
    e = Q(1, R)
    P = Q(1) / (1 - r['w'] - r['p0'])
    K = n
    firstA = min(tail, 1 - u + r['x'])
    firstEta = min(firstA * (P - 1), (1 - u) * (1 - 1 / P))
    g = sq(r['a']) + e
    L = r['mult']
    lo = lower(r, e)
    xi = r['q'] / 2 + r['a'] * (P - 1) + e
    th = min(r['l'] - xi - e, lo - r['Q'] / 2 - r['a'] * (P - 1) - 2 * e)
    H = 1 - r['a'] - xi
    f0 = 1 - r['a'] - r['l']
    J = lambda d: err(r, L, e, u, K, d)
    J2 = lambda d: err(r, Q(2), e, u, K, d)
    gap = lambda d: (1 + K / 2) * J(d) < (L - 1) * ((K + 2 - e * 3 * K) * d - sq(d) - e * K * (K - 1))
    initial = max(J2(r['x']), max(J2(-firstEta), J2(Q(0))))
    firstBeta = max(J(r['x']), max(J(-firstEta), J(Q(0)))) / (L - 1)
    pivot = star(False, Q(0), Q(0), Q(0), Q(0), e, firstEta, initial, firstBeta, L, r['roots'])
    x1 = min(r['x'], pivot[1] / (1 - e))
    A = min(tail, 1 - u + x1)
    eta = min(A * (P - 1), (1 - u) * (1 - 1 / P))
    zero = load(r, e, 0, r['p0'])
    Q0 = min(zero['c'] * (1 + x1 - u), zero['base'] * (1 + x1 - u) + max(Q(0), zero['perA'] - zero['base']) * A)
    b0_aff = max(Q(0), zero['perA'] - zero['base']) * A

    def refineJ(t: Q, f) -> Q:
        land = t * min(r['a'] * Q0, zero['cap'] * A)
        tight = max(sq(x1), sq(eta + land)) + e * (sq(K + t * Q0) - K)
        val = min(
            min(tight, max(f(x1), max(f(-eta), f(Q(0))))),
            min(affCost(t, e, u, K, land, zero['c'], Q(0), x1, eta),
                affCost(t, e, u, K, land, zero['base'], b0_aff, x1, eta))
        )
        # Convex-endpoint bound with affine width t * a * q(d):
        for cv, bv in ((zero['c'], Q(0)), (zero['base'], b0_aff)):
            afw = lambda d: max(sq(d), sq(t * r['a'] * (cv * (1 + d - u) + bv) - d)) + e * (sq(K + t * (cv * (1 + d - u) + bv)) - K)
            val = min(val, max(afw(x1), afw(-eta)))
        return val

    beta = refineJ(L, J) / (L - 1)
    tv0 = min(Q(1), (L * Q0) / K)
    w_fb = L * min(r['a'] * Q0, zero['cap'] * A)
    fee_ov = None
    for cv, bv in ((zero['c'], Q(0)), (zero['base'], b0_aff)):
        for use_aw in (False, True):
            def ff(d: Q) -> Q:
                qd = L * (cv * (1 + d - u) + bv)
                wd = r['a'] * qd if use_aw else w_fb
                return (max(sq(tv0 * d), sq(wd - tv0 * d)) + e * (sq(tv0 * K + qd) - sq(tv0) * K)) / (2 * tv0 * (L - 1))
            cand_fee = max(ff(-eta), ff(x1))
            fee_ov = cand_fee if fee_ov is None else min(fee_ov, cand_fee)

    feedback = star(True, x1, K, L * Q0, w_fb, e, eta, refineJ(Q(2), J2), beta, L, r['nextRoots'], fee_override=fee_ov)
    U = min(pivot[1], feedback[1])
    x = min(x1, U / (1 - e))
    Z = (U + eta) / (2 * r['s'] - e) + e
    B = 1 - Z
    hi = 1 + U / (1 - e)
    one = load(r, e, 1, r['p1'])
    two = load(r, e, 2, r['p2'])
    Qfn = lambda t: min(t['c'] * (1 + x - u), t['base'] * (1 + x - u) + max(Q(0), t['perA'] - t['base']) * A)

    def atD(t: dict, j: int, d: Q) -> Q:
        total = j + t['c'] * (1 + d - u)
        return max(sq(x), sq(max(Q(0), -d) + r['a'] * total) - j * sq(r['a'])) + e * (sq(n + total) - (n + j))

    def cost(t: dict, j: int) -> Q:
        land = j * r['a'] + min(r['a'] * Qfn(t), t['cap'] * A)
        tight = max(sq(x), sq(eta + land) - j * sq(r['a'])) + e * (sq(K + j + Qfn(t)) - K - j)
        val = min(tight, max(atD(t, j, -eta), atD(t, j, x)))
        b_aff = max(Q(0), t['perA'] - t['base']) * A
        for cv, bv in ((t['c'], Q(0)), (t['base'], b_aff)):
            for use_aw in (False, True):
                def fc(d: Q) -> Q:
                    qd = cv * (1 + d - u) + bv
                    wd = j * r['a'] + (r['a'] * qd if use_aw else min(r['a'] * Qfn(t), t['cap'] * A))
                    return max(sq(d), sq(wd - d) - j * sq(r['a'])) + e * (sq(K + j + qd) - K - j)
                val = min(val, max(fc(-eta), fc(x)))
        return U + val / 2

    def tier_bill_ok(load_t: dict, q_pairs, land: Q, uv: Q, vv: Q, P_heavy: Q, H_heavy: Q,
                     j_slot: Q, k_slot: Q, thresh: Q) -> bool:
        """Check whether U + tb/2 < thresh for any valid convex-endpoint bound on tierBill."""
        # Need tb < 2*(thresh - U)
        lim = 2 * (thresh - U)
        h = j_slot * r['a']
        k = k_slot * r['a']
        old_quad = max(sq(uv * x) / vv, sq(uv * eta + land + h + k) / vv - sq(h) - sq(k))
        old_cb = sq(P_heavy + Qfn(load_t) + j_slot + k_slot) - H_heavy - sq(j_slot) - sq(k_slot)
        if old_quad + e * old_cb < lim:
            return True
        corners = ((Q(0), Q(0)), (h, Q(0)), (Q(0), k), (h, k)) if k > 0 else ((Q(0), Q(0)), (h, Q(0)))
        jk_sum = j_slot + k_slot
        jk_sq = H_heavy + sq(j_slot) + sq(k_slot)
        qv_eta_base = sq(uv * (-eta)) / vv
        qv_x_base = sq(uv * x) / vv
        for q_neg, q_pos in q_pairs:
            cb_neg = e * (sq(P_heavy + q_neg + jk_sum) - jk_sq)
            cb_pos = e * (sq(P_heavy + q_pos + jk_sum) - jk_sq)
            if cb_neg >= lim or cb_pos >= lim:
                continue
            for L_neg, L_pos in ((land, land), (r['a'] * q_neg, r['a'] * q_pos)):
                qv_neg = qv_eta_base
                for sv, rv in corners:
                    qv_neg = max(qv_neg, sq(L_neg + sv + rv + uv * eta) / vv - sq(sv) - sq(rv))
                if qv_neg + cb_neg >= lim:
                    continue
                qv_pos = qv_x_base
                for sv, rv in corners:
                    qv_pos = max(qv_pos, sq(L_pos + sv + rv - uv * x) / vv - sq(sv) - sq(rv))
                if qv_pos + cb_pos < lim:
                    return True
        return False

    one_q_pairs = (
        (one['c'] * (1 - eta - u), one['c'] * (1 + x - u)),
        (one['base'] * (1 - eta - u) + max(Q(0), one['perA'] - one['base']) * A,
         one['base'] * (1 + x - u) + max(Q(0), one['perA'] - one['base']) * A),
    )
    two_q_pairs = (
        (two['c'] * (1 - eta - u), two['c'] * (1 + x - u)),
        (two['base'] * (1 - eta - u) + max(Q(0), two['perA'] - two['base']) * A,
         two['base'] * (1 + x - u) + max(Q(0), two['perA'] - two['base']) * A),
    )
    Q_one = Qfn(one)
    Q_two = Qfn(two)
    land_one = min(r['a'] * Q_one, one['cap'] * A)
    land_two = min(r['a'] * Q_two, two['cap'] * A)

    W = min((beta + max(sq(x), sq(eta) + 2 * eta * r['a']) + e * K * (K + 1)) / 2,
            U + e * (K + x) + r['a'] * eta) + g * Q_one
    C = max(W, cost(one, 1))
    D = min(A * one['off'], (1 - u + x) * (lo + r['p1']))
    D2 = min(A * two['off'], (1 - u) * (2 * lo + r['p2']))
    pay = eta
    delta = r['a'] * (P - 1)
    nu = min(r['q'], r['l'] + r['a'] - e)
    tau = r['l'] - nu / 2 - delta - e
    slope = 1 - nu / (2 * (hi + r['a'] + delta))
    cross = tau + (f0 - r['w']) / slope

    t_grid_h = [Q(i, 20) for i in range(8, 20)] + [Q(i, 50) for i in range(20, 50) if (2 * i) % 5 != 0]
    t_grid_p = [Q(i, 20) for i in range(6, 20)] + [Q(i, 50) for i in range(15, 50) if (2 * i) % 5 != 0]

    def hv(z: Q, E: Q, py: Q) -> bool:
        fv = max(r['w'], f0 - slope * max(Q(0), z - tau))
        charge = remnant(r, e, 1, r['p1'], z)
        partialCharge = remnant(r, e, 1, r['p1'], max(Q(0), z - cross))

        def chosen(y: Q, ex: Q, present: bool) -> bool:
            direct = (C - W) / E + W / min(y, E) if present else C / E
            if direct + ex < py:
                return True
            if z == r['s']:
                for t in t_grid_h:
                    wv = t * E
                    j = min(Q(1), wv / y) if present else Q(0)
                    fixup = W * max(Q(0), Q(1) / y - Q(1) / wv) if present else Q(0)
                    thresh = (py - fixup - ex) * wv
                    if thresh <= U:
                        continue

                    def bound(uv: Q, vv: Q) -> bool:
                        if vv <= 0:
                            return False
                        P_h = 1 + t + uv * (K - 2)
                        H_h = 1 + sq(t) + sq(uv) * (K - 2)
                        return tier_bill_ok(one, one_q_pairs, land_one, uv, vv, P_h, H_h, j, Q(0), thresh)

                    hv_h = 1 - z - e
                    rh = E / hv_h
                    if t * (E - z + py) >= py:
                        if bound(t, t * (2 - t)):
                            return True
                        if E <= hv_h and wv * (hv_h - D) >= py * hv_h and bound(t * rh, 1 - sq(1 - t * rh) - sq(1 - rh)):
                            return True
            return False

        return (0 < slope < 1 and 0 < nu and 0 < tau and B / 2 <= cross and
                0 < fv <= f0 and 0 < D and 0 < py and z <= E and
                chosen(f0, charge, False) and
                chosen(f0, charge, True) and
                chosen(fv, partialCharge, True))

    checkY = lambda z: hv(z, max(z, B - z), z - D)

    def checkA(z: Q) -> bool:
        E = B - z
        f = z - r['a'] * P
        full = B - r['s']
        shortE = min(full, 1 - z - e - (U + eta) / (2 * z - e))
        shortD = min(shortE + eta, 1 - z - e - U / (2 * z - e)) - D
        mid = (shortD + full) / 2
        assigned = ((C - W) / full + W / min(f, full) < shortD)
        if not assigned and ((C - W) / mid + W / min(f, mid) < mid):
            for t in t_grid_h:
                wv = t * full
                if wv < shortD:
                    continue
                j = min(Q(1), wv / f)
                vv = t * (2 - t)
                thresh = (shortD - W * max(Q(0), 1 / f - 1 / wv)) * wv
                if thresh <= U:
                    continue
                P_h = 1 + t * (K - 1)
                H_h = 1 + sq(t) * (K - 1)
                if tier_bill_ok(one, one_q_pairs, land_one, t, vv, P_h, H_h, j, Q(0), thresh):
                    assigned = True
                    break
        return (D < E and 0 < f and 0 < shortD and shortD <= full and
                (C - W) / full + W / min(f, full) + remnant(r, e, 1, r['p1'], z) < full - D + pay and
                assigned)

    E = 1 - 2 * r['s']
    F = 1 - r['a'] - 2 * r['l']
    f = F - max(Q(0), 1 - nu / (2 * (r['s'] + r['a'] + delta))) * max(Q(0), r['s'] - tau)
    d = E - 2 * Z + eta - D2 + pay
    C2 = cost(two, 2)
    w2 = (beta + max(sq(x), sq(eta) + 4 * eta * r['a'] + 2 * sq(r['a'])) + e * (K + 1) * (K + 2)) / 2
    W2 = min(C2, min(w2, 2 * (U + e * (K + x) + r['a'] * eta) + g) + 2 * g * Q_two)

    def pairOk(width: Q, extra_r: Q) -> bool:
        if (C2 - W2) / E + W2 / min(width, E) + d * g / sq(width) + extra_r < d:
            return True
        for t in t_grid_p:
            wv = t * (E - e)
            if wv < d:
                continue
            j = min(Q(1), wv / width)
            vv = t * (2 - t)
            thresh = (d - W2 * max(Q(0), 1 / width - 1 / wv) - g * max(Q(0), d / sq(width) - sq(j) / wv) - extra_r) * wv
            if thresh <= U:
                continue
            P_h = 1 + t * (K - 1)
            H_h = 1 + sq(t) * (K - 1)
            if tier_bill_ok(two, two_q_pairs, land_two, t, vv, P_h, H_h, j, j, thresh):
                return True
        return False

    return (capOk(r, e, 1, r['p1']) and capOk(r, e, 2, r['p2']) and
            pivot[0] and feedback[0] and gap(r['x']) and gap(Q(1)) and
            0 < th and hi - 1 + eta < 1 and r['s'] <= B / 2 and B / 2 <= H - r['w'] and H - r['w'] <= hi and
            D < r['s'] and eta <= D and eta <= D2 and 0 < d and d <= E and 0 < f and f <= F and
            pairOk(f, Q(0)) and pairOk(F, remnant(r, e, 2, r['p2'], r['s'])) and
            hv(r['s'], B - r['s'], r['s'] - D + pay) and
            hv(r['s'], B - r['s'] + eta / (2 * r['s'] - e), r['s'] - D) and
            checkY(B / 2) and checkY(min(hi, cross)) and checkY(hi) and
            checkA(r['s']) and checkA(r['V'] + r['a'] * P))


def decode_row(raw: dict) -> dict:
    return {
        'n': int(raw['n']),
        'keep': int(raw['keep']),
        'a': Q(raw['a'], SCALE9),
        'm': Q(raw['m'], SCALE9),
        'w': Q(raw['w'], SCALE9),
        's': Q(raw['s'], SCALE9),
        'V': Q(raw['V'], SCALE9),
        'l': Q(raw['l'], SCALE9),
        'q': Q(raw['q'], SCALE9),
        'x': Q(raw['x'], SCALE9),
        'p0': Q(raw['p0'], SCALE12),
        'p': Q(raw['p'], SCALE12),
        'p1': Q(raw['p1'], SCALE12),
        'p2': Q(raw['p2'], SCALE12),
        'Q': Q(raw['Q'], SCALE9),
        'mult': Q(raw['mult'], SCALE9),
        'roots': [Q(v, SCALE12) for v in raw['roots']],
        'nextRoots': [Q(v, SCALE12) for v in raw['nextRoots']],
    }


def verify_certificate(cert: dict) -> tuple[bool, str]:
    R = int(cert['R'])
    if R < 1750:
        return False, f'R={R} < 1750 (outside Lean-verified three-row covers)'
    base_origin = Q(583, 1000)
    high_origin = Q(564, 1000)
    switch_threshold = Q(36, 1000)

    tail = base_origin
    prev = 3
    switched = False
    total_rows = 0
    for b_idx, blk in enumerate(cert['blocks']):
        N = int(blk['N'])
        k = int(blk['k'])
        a_q = Q(blk['a'], SCALE9)
        if N != prev:
            return False, f'Block {b_idx}: N={N} != prev={prev}'
        if k not in (N, N + 1):
            return False, f'Block {b_idx}: illegal keep={k} for N={N}'
        if tail <= 0:
            return False, f'Block {b_idx}: tail={tail} <= 0 before block'
        u = Q(0)
        for pos, raw_r in enumerate(blk['rows']):
            r = decode_row(raw_r)
            if r['n'] != N or r['keep'] != k or r['a'] != a_q:
                return False, f'Block {b_idx} pos {pos}: header mismatch'
            if not (0 <= u <= 1):
                return False, f'Block {b_idx} pos {pos}: u={u} out of [0,1]'
            if not rowOK(r, R, prev, tail):
                return False, f'Block {b_idx} pos {pos}: rowOK failed'
            if not fixed(r, R, pos, tail, u):
                return False, f'Block {b_idx} pos {pos}: fixed failed'
            u += r['m']
            total_rows += 1
        if not (u > 1):
            return False, f'Block {b_idx}: total mass u={u} <= 1'
        if a_q > switch_threshold:
            switched = True
        origin = high_origin if switched else base_origin
        prev = k
        tail = origin - (k - 3) * a_q
    if not (tail <= 0):
        return False, f'Final tail={tail} > 0 (schedule did not close)'
    return True, f'R={R}, {len(cert["blocks"])} blocks, {total_rows} rows, final_tail={tail}'


def ast_zero_float_audit(path: Path) -> None:
    tree = ast.parse(path.read_text())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f'Float literal found in verifier: {node.value}')
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ('math', 'numpy', 'scipy', 'decimal'):
                    raise AssertionError(f'Disallowed numeric import: {alias.name}')
        if isinstance(node, ast.ImportFrom) and node.module in ('math', 'numpy', 'scipy', 'decimal'):
            raise AssertionError(f'Disallowed numeric import: {node.module}')
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'float':
            raise AssertionError('float() call found in verifier')


def run_negative_controls(cert: dict) -> int:
    ncs = []

    # NC1: Corrupt root witness low (+10^6 / 10^12) -> sq(low) > 1 - J
    c1 = copy.deepcopy(cert)
    c1['blocks'][0]['rows'][0]['roots'][0] += 10**6
    ncs.append(('NC1_corrupt_root_low', c1))

    # NC2: Corrupt sparse witness p0 (-10^6 / 10^12) -> sparse fails
    c2 = copy.deepcopy(cert)
    c2['blocks'][0]['rows'][0]['p0'] -= 10**6
    ncs.append(('NC2_corrupt_sparse_p0', c2))

    # NC3: Reduce last row m in block 0 so sum(m) <= 1
    c3 = copy.deepcopy(cert)
    c3['blocks'][0]['rows'][-1]['m'] = 10**6
    ncs.append(('NC3_mass_below_one', c3))

    # NC4: Corrupt R below 1750 (outside Lean-verified 3-row covers)
    c4 = copy.deepcopy(cert)
    c4['R'] = 1749
    ncs.append(('NC4_R_below_1750_cover', c4))

    # NC5: Corrupt rank transition keep = N + 2
    c5 = copy.deepcopy(cert)
    c5['blocks'][0]['k'] = 5
    for r in c5['blocks'][0]['rows']:
        r['keep'] = 5
    ncs.append(('NC5_illegal_rank_jump', c5))

    # NC6: Truncate schedule after 2 blocks so final tail remains > 0
    c6 = copy.deepcopy(cert)
    c6['blocks'] = c6['blocks'][:2]
    ncs.append(('NC6_unclosed_final_tail', c6))

    # NC7: Inflate price a in block 1 so fixed() fails
    c7 = copy.deepcopy(cert)
    c7['blocks'][1]['a'] += 2 * 10**6
    for r in c7['blocks'][1]['rows']:
        r['a'] += 2 * 10**6
    ncs.append(('NC7_inflated_price_a', c7))

    passed = 0
    for name, bad_cert in ncs:
        ok, msg = verify_certificate(bad_cert)
        if ok:
            raise AssertionError(f'Negative control {name} UNEXPECTEDLY PASSED!')
        print(f'  [NC PASS] {name} rejected: {msg}')
        passed += 1
    return passed


def main():
    t0 = time.monotonic()
    ast_zero_float_audit(Path(__file__))
    print('[AST PASS] Zero float literals, zero float() calls, zero math/numpy imports')
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / 'certificate_1750.json'
    cert = json.loads(cert_path.read_text())
    ok, msg = verify_certificate(cert)
    if not ok:
        print(f'FAIL: {msg}')
        sys.exit(1)
    t_verify = time.monotonic() - t0
    print(f'[CERT PASS] {msg} ({t_verify:.2f}s)')
    nc_pass = run_negative_controls(cert)
    t_total = time.monotonic() - t0
    print(f'[ALL PASS] Positive certificate + {nc_pass}/{nc_pass} negative controls passed in {t_total:.2f}s')


if __name__ == '__main__':
    main()
