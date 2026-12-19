#!/usr/bin/env python3
"""Exact rational port of LowNewArithmetic.lean scheduleOK, tested against Sne617k's 1760 tables."""
import csv
import time
from fractions import Fraction as Q
from pathlib import Path

REF = Path('/Users/ntiruviluamala/math-wave/C_101a_v1/ref/cutoff-1760')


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


def heavy(r: dict, e: Q, eta: Q, K: Q, U: Q, x: Q, A: Q, C: Q, W: Q, Q1: Q, B: Q, D: Q, hi: Q,
          z: Q, E: Q, pay: Q) -> bool:
    delta = r['a'] * (Q(1) / (1 - r['w'] - r['p0']) - 1)
    nu = min(r['q'], r['l'] + r['a'] - e)
    tau = r['l'] - nu / 2 - delta - e
    slope = 1 - nu / (2 * (hi + r['a'] + delta))
    f0 = 1 - r['a'] - r['l']
    cross = tau + (f0 - r['w']) / slope
    f = max(r['w'], f0 - slope * max(Q(0), z - tau))
    charge = remnant(r, e, 1, r['p1'], z)
    partialCharge = remnant(r, e, 1, r['p1'], max(Q(0), z - cross))
    M = load(r, e, 1, r['p1'])['cap']
    land = min(r['a'] * Q1, M * A)

    def chosen(y: Q, ex: Q, present: bool) -> bool:
        direct = (C - W) / E + W / min(y, E) if present else C / E
        if direct + ex < pay:
            return True
        if z == r['s']:
            for i in range(8, 20):
                t = Q(i, 20)
                w = t * E
                j = min(Q(1), w / y) if present else Q(0)
                fixup = W * max(Q(0), Q(1) / y - Q(1) / w) if present else Q(0)

                def bound(u: Q, v: Q) -> bool:
                    if v <= 0:
                        return False
                    quad = max(sq(u * x) / v, sq(u * eta + land + j * r['a']) / v - sq(j * r['a']))
                    cb = sq(1 + t + u * (K - 2) + j + Q1) - 1 - sq(t) - sq(u) * (K - 2) - sq(j)
                    return (U + (quad + e * cb) / 2) / w + fixup + ex < pay

                h = 1 - z - e
                rh = E / h
                if t * (E - z + pay) >= pay:
                    if bound(t, t * (2 - t)):
                        return True
                    if E <= h and w * (h - D) >= pay * h and bound(t * rh, 1 - sq(1 - t * rh) - sq(1 - rh)):
                        return True
        return False

    return (0 < slope < 1 and 0 < nu and 0 < tau and B / 2 <= cross and
            0 < f <= f0 and 0 < D and 0 < pay and z <= E and
            chosen(f0, charge, False) and
            chosen(f0, charge, True) and
            chosen(f, partialCharge, True))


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
             idx: int, root: Q, triple: Q, quad: Q) -> tuple[bool, Q]:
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


def star(cl: bool, x: Q, K: Q, count: Q, width: Q, e: Q, eta: Q, J: Q, beta: Q, L: Q, w: list[Q]) -> tuple[bool, Q]:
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
        mx = Q(-10**9)
        for idx in range(16):
            bi_ok, bi_val = starBand(cl, x, K, count, width, e, eta, k, J, F, L, bound,
                                     idx, w[2 + idx], w[18 + idx], w[34 + idx])
            ok = ok and bi_ok
            mx = max(mx, bi_val)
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

    def refineJ(t: Q, f) -> Q:
        land = t * min(r['a'] * Q0, zero['cap'] * A)
        tight = max(sq(x1), sq(eta + land)) + e * (sq(K + t * Q0) - K)
        return min(
            min(tight, max(f(x1), max(f(-eta), f(Q(0))))),
            min(affCost(t, e, u, K, land, zero['c'], Q(0), x1, eta),
                affCost(t, e, u, K, land, zero['base'], max(Q(0), zero['perA'] - zero['base']) * A, x1, eta))
        )

    beta = refineJ(L, J) / (L - 1)
    feedback = star(True, x1, K, L * Q0, L * min(r['a'] * Q0, zero['cap'] * A),
                    e, eta, refineJ(Q(2), J2), beta, L, r['nextRoots'])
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
        return U + min(tight, max(atD(t, j, -eta), atD(t, j, x))) / 2

    W = min((beta + max(sq(x), sq(eta) + 2 * eta * r['a']) + e * K * (K + 1)) / 2,
            U + e * (K + x) + r['a'] * eta) + g * Qfn(one)
    C = max(W, cost(one, 1))
    D = min(A * one['off'], (1 - u + x) * (lo + r['p1']))
    D2 = min(A * two['off'], (1 - u) * (2 * lo + r['p2']))
    pay = eta
    delta = r['a'] * (P - 1)
    nu = min(r['q'], r['l'] + r['a'] - e)
    tau = r['l'] - nu / 2 - delta - e
    slope = 1 - nu / (2 * (hi + r['a'] + delta))
    cross = tau + (f0 - r['w']) / slope
    hv = lambda z, E, py: heavy(r, e, eta, K, U, x, A, C, W, Qfn(one), B, D, hi, z, E, py)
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
            for i in range(8, 20):
                t = Q(i, 20)
                w = t * full
                j = min(Q(1), w / f)
                v = t * (2 - t)
                land = min(r['a'] * Qfn(one), one['cap'] * A)
                quad = max(sq(t * x) / v, sq(t * eta + land + j * r['a']) / v - sq(j * r['a']))
                cb = sq(1 + t * (K - 1) + j + Qfn(one)) - 1 - sq(t) * (K - 1) - sq(j)
                if w >= shortD and (U + (quad + e * cb) / 2) / w + W * max(Q(0), 1 / f - 1 / w) < shortD:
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
    W2 = min(C2, min(w2, 2 * (U + e * (K + x) + r['a'] * eta) + g) + 2 * g * Qfn(two))

    def pairOk(width: Q, extra_r: Q) -> bool:
        if (C2 - W2) / E + W2 / min(width, E) + d * g / sq(width) + extra_r < d:
            return True
        for i in range(6, 20):
            t = Q(i, 20)
            w = t * (E - e)
            j = min(Q(1), w / width)
            v = t * (2 - t)
            land = min(r['a'] * Qfn(two), two['cap'] * A)
            quad = max(sq(t * x) / v, sq(t * eta + land + 2 * j * r['a']) / v - 2 * sq(j * r['a']))
            cb = sq(1 + t * (K - 1) + 2 * j + Qfn(two)) - 1 - sq(t) * (K - 1) - 2 * sq(j)
            if (w >= d and
                (U + (quad + e * cb) / 2) / w + W2 * max(Q(0), 1 / width - 1 / w) +
                g * max(Q(0), d / sq(width) - sq(j) / w) + extra_r < d):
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


def parse_row(vals: list[Q]) -> dict:
    # vals[4:20] = n, keep, a, m, w, s, V, l, q, x, p0, p, p1, p2, Q, mult
    # vals[21:] = 100 roots (50 for roots, 50 for nextRoots)
    return {
        'n': int(vals[4]), 'keep': int(vals[5]),
        'a': vals[6], 'm': vals[7], 'w': vals[8], 's': vals[9],
        'V': vals[10], 'l': vals[11], 'q': vals[12], 'x': vals[13],
        'p0': vals[14], 'p': vals[15], 'p1': vals[16], 'p2': vals[17],
        'Q': vals[18], 'mult': vals[19],
        'roots': vals[21:71], 'nextRoots': vals[71:121],
    }


def main():
    t0 = time.time()
    with (REF / 'tables' / 'rows.tsv').open() as f:
        raw_rows = [[Q(s) for s in row] for row in list(csv.reader(f, delimiter='\t'))[1:]]
    with (REF / 'tables' / 'schedule.tsv').open() as f:
        sched = [[Q(s) for s in row] for row in list(csv.reader(f, delimiter='\t'))[1:]]

    rows = [parse_row(v) for v in raw_rows]
    R = 1760
    prev = 3
    for b, rec in enumerate(sched):
        idx, n, k, cap, price, count, first, last, mass, prior, new = rec
        u = Q(0)
        for pos in range(int(count)):
            r = rows[int(first) + pos]
            assert rowOK(r, R, prev, cap), f'rowOK failed at block {b} pos {pos}'
            assert fixed(r, R, pos, cap, u), f'fixed failed at block {b} pos {pos}'
            u += r['m']
        assert u > 1, f'mass <= 1 at block {b}'
        prev = int(k)
    print(f'PASS: All 40 blocks (279 rows) verified in exact Fraction for R={R} in {time.time()-t0:.2f}s!')


if __name__ == '__main__':
    main()
