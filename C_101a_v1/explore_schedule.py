#!/usr/bin/env python3
"""Diagnostic: see how Sne617k's 1760 schedule behaves as R decreases and where the bottleneck is."""
import csv
import math
from pathlib import Path

REF = Path('/Users/ntiruviluamala/math-wave/C_101a_v1/ref/cutoff-1760')


def load_tables():
    with (REF / 'tables' / 'rows.tsv').open() as f:
        raw_rows = [[float(eval(s)) for s in row] for row in list(csv.reader(f, delimiter='\t'))[1:]]
    with (REF / 'tables' / 'schedule.tsv').open() as f:
        sched = [[float(eval(s)) for s in row] for row in list(csv.reader(f, delimiter='\t'))[1:]]
    return raw_rows, sched


def parse_row_f(v):
    return {
        'n': int(v[4]), 'keep': int(v[5]),
        'a': v[6], 'm': v[7], 'w': v[8], 's': v[9],
        'V': v[10], 'l': v[11], 'q': v[12], 'x': v[13],
        'p0': v[14], 'p': v[15], 'p1': v[16], 'p2': v[17],
        'Q': v[18], 'mult': v[19],
    }


def eval_row_float(r, R, extra, tail, u):
    """Fast float evaluation of rowOK + fixed with optimal roots computed via math.sqrt."""
    e = 1.0 / R
    a, m, w, s, V, l, q, x0 = r['a'], r['m'], r['w'], r['s'], r['V'], r['l'], r['q'], r['x']
    p0, p, p1, p2, Qv, L = r['p0'], r['p'], r['p1'], r['p2'], r['Q'], r['mult']
    n = float(r['n'] + extra)
    K = n
    P = 1.0 / (1.0 - w - p0)

    def sparse_ok(z, pv):
        return a < 2.0 * (pv - e) * (1.0 - z - pv)

    disc = min(1.0 - e - V - a * P - Qv, w / (P - 1.0))
    sav = disc * max(0.0, a * (P - 1.0) - e)
    off_l = a * (P - 1.0)
    limit = (Qv * (Qv / 2.0 + e) + a * a / 2.0 - sav) / (Qv - 2.0 * a)
    lo = l if disc < 0 else min(l, max(w, max(Qv / 2.0 + off_l + 2.0 * e, limit)) + 11e-6)

    def load_f(j, pv):
        v = j * l
        vs = j * lo
        tau = 1.0 - j * a / Qv * ((V - 2.0 * lo) / (V - lo) if j == 1 else 1.0)
        b = 1.0 - (m + e) / 2.0
        price = (vs + pv) / (1.0 - vs - pv) + 1.0 - P if v > 0 else 0.0
        far = lambda z: max(0.0, 1.0 - price * (b - z)) / (z - v)
        direct = m * far(V)
        endpt = b - a / m
        high = max(a * far(V) / (b - V), m * far(endpt)) if V < endpt else direct
        slope = (p - pv) / (V - vs)
        per = lambda z, h: (z + h) / (z * (1.0 - z - h))
        coeff = (1.0 + slope) / (1.0 - vs - pv)
        short = coeff / (tau * (1.0 - V - p))
        knot = min(V, vs + (l - lo) * Qv / a)
        if j == 0:
            tiny = a * max(per(w, p0), per(V, p))
        elif j == 2 and knot < V:
            tiny = a * coeff * max(1.0 / (tau * (1.0 - knot - p)),
                                   (V - vs) / ((V - v) * (1.0 - V - p)))
        else:
            tiny = a * short
        unit = 1.0 + max(p0 / w, p / V) if v == 0 else (1.0 + slope) / (tau * (1.0 - w - p0) * (1.0 - vs - pv))
        base = 1.0 / (b - v)
        X = 1.0 - V - p
        branch = (b - V < X) and (V < endpt)
        if branch:
            large = max(m * far(endpt), a * max(0.0, 1.0 / X - price) / (V - v))
            other = max(far(endpt) / (1.0 + a / m), max(0.0, 1.0 - price * X) / (1.0 + X) / (V - v))
        else:
            large = high
            other = far(V) / (1.0 + b - V)
        return {
            'c': max(unit, base, other),
            'cap': max(tiny, large, m / (b - v)),
            'off': 0.0 if v == 0 else (vs + pv) / (1.0 - vs - pv),
            'base': base,
            'perA': max(tiny / a if j == 0 else short, (far(V) - base) / (b - V)),
        }

    zero = load_f(0, p0)
    one = load_f(1, p1)
    two = load_f(2, p2)

    xi = q / 2.0 + a * (P - 1.0) + e
    if not (2 <= L and 2 * a < Qv <= q and V + a * P + e < 1 and
            w < lo <= l and (lo == l or 2 * a * lo + a * a / 2 < Qv * (lo - e - Qv / 2) + sav) and
            Qv / 2 + a * (P - 1) + 2 * e < lo and 0 < w < l and 2 * l < V < 1 - (m + e) / 2 and
            a * a + e < w * w and a < q * (l + a - e - q / 2) and xi + e < l and l - xi < s and
            w + a * P < s < V + a * P < 1 and w <= 1 - a - l and s < 1 - a - xi - w and
            L * zero['cap'] < 1 and one['cap'] < 1 and two['cap'] < 1 and
            sparse_ok(w, p0) and sparse_ok(V, p) and sparse_ok(lo, p1) and sparse_ok(2 * lo, p2)):
        return False, 'rowOK'

    def capAt(j, pv, bval):
        vs = j * lo
        tau = 1.0 - j * a / Qv * ((V - 2.0 * lo) / (V - lo) if j == 1 else 1.0)
        slope = (p - pv) / (V - vs)
        knot = min(V, 2.0 * lo + (bval - lo) * Qv / a)
        sh = a * (1.0 + slope) / (1.0 - vs - pv) * max(
            1.0 / (tau * (1.0 - knot - p)),
            (V - vs) / ((V - j * bval) * (1.0 - V - p)))
        Bv = 1.0 - (m + e) / 2.0
        price = (vs + pv) / (1.0 - vs - pv) + 1.0 - P
        far = lambda z: max(0.0, 1.0 - price * (Bv - z)) / (z - j * bval)
        v = Bv - a / m
        lg = m * far(V) if v <= V else max(a * far(V) / (Bv - V), m * far(v))
        X = 1.0 - V - p
        large = max(m * far(v), a * max(0.0, 1.0 / X - price) / (V - j * bval)) if (Bv - V < X and V < v) else lg
        return max(sh, m / (Bv - j * bval), large)

    for j, pv, ld in [(1, p1, one), (2, p2, two)]:
        hi_c = min(l, lo + a * (V - 2.0 * lo) / Qv)
        c1, c2 = capAt(j, pv, lo), capAt(j, pv, hi_c)
        if not (0 < c1 <= c2 <= ld['cap']):
            return False, f'capOk{j}'

    def atEnd(Lv, c, d):
        z = Lv * c * (1.0 + d - u)
        return max(d * d, (d - a * z) ** 2) + e * ((K + z) ** 2 - K)

    def better_f(w0, kv, pa, mv, capv, peak, z3, z4):
        if mv > 0 and pa < capv:
            g2 = min(peak, 2.0 * mv)
            t2 = 2.0 - 2.0 * g2 + g2 * g2 / (2.0 * mv)
            C1 = 1.0 - 5.0 * mv / 4.0 + max(0.0, 1.5 * mv - peak) ** 2 / (2.0 * mv)
            lim = max(pa, min(capv, t2 - C1))
            c2 = pa * pa / lim
            cv = 1.0 - 3.0 * mv / 8.0 + max(0.0, mv - peak) ** 2 / (3.0 * mv)
            h3 = 1.5 - 9.0 * mv / 16.0 + max(0.0, 1.25 * mv - peak) ** 2 / (3.0 * mv)
            yv = z3 * z3 / max(z3, h3 - cv)
            hv = pa + mv / 2.0
            jv = t2 - 2.0 * pa
            rest = [
                (c2 + mv / 2.0, t2 - lim - c2),
                (yv + mv / 4.0, cv - yv),
                (z3 + mv / 4.0, max(cv - z3, h3 - 2.0 * z3)),
                (z4 + mv / 6.0, 1.0 - z4 - 7.0 * mv / 36.0),
                (0.0, 0.0),
            ]
            best = w0
            for v1, v2 in rest:
                if hv > v1 and jv > v2:
                    uv = (hv - v1) / (jv - v2)
                    high = max([hv - uv * jv] + [y1 - uv * y2 for y1, y2 in rest])
                    best = min(best, uv + kv * high)
            return best
        return w0

    def star_f(cl, xv, Kv, count, width, eta, Jv, beta):
        if Jv < 0.3 and L > 2:
            Fv = (L - 1.0) * beta
            low_r = math.sqrt(max(0.0, 1.0 - Jv)) - 1e-11
            kv = 2.0 / (1.0 + low_r)
            pv = e * (1.0 + beta / (2.0 * (1.0 - e))) + (kv * Jv + eta) ** 2 / 4.0 + beta / 2.0
            high_r = math.sqrt(max(0.0, pv)) + 1e-11
            cost = kv * (high_r + kv * Jv / 2.0)
            first = min(Jv / 2.0, max(beta / 2.0, cost * Jv + (1.0 - 2.0 * cost) * max(0.0, Fv - Jv) / (2.0 * (L - 2.0)))) if cost < 0.5 else Jv / 2.0
            bound = min(Jv, beta) / 2.0
            mx = -1e9
            for idx in range(16):
                aa = bound * idx / 16.0
                bb = bound * (idx + 1) / 16.0
                df = lambda z: min(Jv - 2.0 * z, Fv - 2.0 * (L - 1.0) * z)
                peak = kv * df(aa) + eta + bb / (1.0 - e)
                capv = 1.0 + bb / (1.0 - e)
                nv = count / L
                Dv = width / L
                inc = lambda qv: min(bb, peak * Dv + Dv * Dv / 2.0 + e * (qv * nv + nv * nv / 2.0))
                p_b = e + peak * peak / 4.0 + inc(2.0) if cl else e * capv + peak * peak / 4.0 + bb
                H = math.sqrt(max(0.0, p_b)) + 1e-11
                z3 = math.sqrt(max(0.0, peak * peak / 12.0 + 0.75 * e + inc(3.0) / 4.0)) + 1e-11 if cl else 0.0
                z4 = math.sqrt(max(0.0, peak * peak / 24.0 + 2.0 * e / 3.0 + inc(4.0) / 9.0)) + 1e-11 if cl else 0.0
                w0 = kv * (H + kv * df(aa) / 2.0)
                wv = better_f(w0, kv, H, kv * df(aa), capv, peak, z3, z4) if cl else w0
                knot = min(bb, max(aa, (Fv - Jv) / (2.0 * (L - 2.0))))
                cf = lambda z: z + wv * df(z)
                bybin = max(cf(aa), cf(knot), cf(bb))
                if cl:
                    tv = min(1.0, count / Kv)
                    fee = (max((tv * xv) ** 2, (tv * eta + width) ** 2) + e * ((tv * Kv + count) ** 2 - tv * tv * Kv)) / (2.0 * tv * (L - 1.0))
                    spread = L * wv / (L - 1.0)
                    adj = lambda v, rate, mass: min(v, (spread * rate * mass + (rate - wv) * fee) / (rate - wv + spread)) if rate > wv else v
                    vv = adj(min(bybin, fee + spread * df(aa)), 0.5, Jv)
                    vv = adj(vv, 1.0 / (2.0 * (L - 1.0)), Fv)
                    mx = max(mx, vv)
                else:
                    mx = max(mx, bybin)
            return min(first, mx)
        return Jv / 2.0

    firstA = min(tail, 1.0 - u + x0)
    firstEta = min(firstA * (P - 1.0), (1.0 - u) * (1.0 - 1.0 / P))
    J = lambda d: atEnd(L, zero['c'], d)
    J2 = lambda d: atEnd(2.0, zero['c'], d)
    gap = lambda d: (1.0 + K / 2.0) * J(d) < (L - 1.0) * ((K + 2.0 - 3.0 * e * K) * d - d * d - e * K * (K - 1.0))
    if not (gap(x0) and gap(1.0)):
        return False, 'gap'
    initial = max(J2(x0), J2(-firstEta), J2(0.0))
    firstBeta = max(J(x0), J(-firstEta), J(0.0)) / (L - 1.0)
    piv = star_f(False, 0.0, 0.0, 0.0, 0.0, firstEta, initial, firstBeta)
    x1 = min(x0, piv / (1.0 - e))
    A = min(tail, 1.0 - u + x1)
    eta = min(A * (P - 1.0), (1.0 - u) * (1.0 - 1.0 / P))
    Q0 = min(zero['c'] * (1.0 + x1 - u), zero['base'] * (1.0 + x1 - u) + max(0.0, zero['perA'] - zero['base']) * A)

    def affCost(M, width, c, bv):
        pt = lambda d: max(d * d, (-d + width) ** 2) + e * ((K + M * (c * (1.0 + d - u) + bv)) ** 2 - K)
        return max(pt(x1), pt(-eta))

    def refineJ(t, f):
        land = t * min(a * Q0, zero['cap'] * A)
        tight = max(x1 * x1, (eta + land) ** 2) + e * ((K + t * Q0) ** 2 - K)
        return min(tight, max(f(x1), f(-eta), f(0.0)),
                   affCost(t, land, zero['c'], 0.0),
                   affCost(t, land, zero['base'], max(0.0, zero['perA'] - zero['base']) * A))

    beta = refineJ(L, J) / (L - 1.0)
    fb = star_f(True, x1, K, L * Q0, L * min(a * Q0, zero['cap'] * A), eta, refineJ(2.0, J2), beta)
    U = min(piv, fb)
    x = min(x1, U / (1.0 - e))
    Z = (U + eta) / (2.0 * s - e) + e
    B = 1.0 - Z
    hi = 1.0 + U / (1.0 - e)
    Qfn = lambda t: min(t['c'] * (1.0 + x - u), t['base'] * (1.0 + x - u) + max(0.0, t['perA'] - t['base']) * A)

    def atD(t, j, d):
        tot = j + t['c'] * (1.0 + d - u)
        return max(x * x, (max(0.0, -d) + a * tot) ** 2 - j * a * a) + e * ((n + tot) ** 2 - (n + j))

    def cost(t, j):
        land = j * a + min(a * Qfn(t), t['cap'] * A)
        tight = max(x * x, (eta + land) ** 2 - j * a * a) + e * ((K + j + Qfn(t)) ** 2 - K - j)
        return U + min(tight, max(atD(t, j, -eta), atD(t, j, x))) / 2.0

    g = a * a + e
    W = min((beta + max(x * x, eta * eta + 2.0 * eta * a) + e * K * (K + 1.0)) / 2.0,
            U + e * (K + x) + a * eta) + g * Qfn(one)
    C = max(W, cost(one, 1))
    D = min(A * one['off'], (1.0 - u + x) * (lo + p1))
    D2 = min(A * two['off'], (1.0 - u) * (2.0 * lo + p2))
    pay = eta
    delta = a * (P - 1.0)
    nu = min(q, l + a - e)
    tau = l - nu / 2.0 - delta - e
    slope = 1.0 - nu / (2.0 * (hi + a + delta))
    f0 = 1.0 - a - l
    cross = tau + (f0 - w) / slope
    th = min(l - xi - e, lo - Qv / 2.0 - a * (P - 1.0) - 2.0 * e)
    H = 1.0 - a - xi

    def rem(j, pv, z):
        hi_c = min(l, lo + a * (V - 2.0 * lo) / Qv)
        av = load_f(j, pv)['cap']
        basic = av * max(0.0, z - l + xi) * (1.0 - q / (2.0 * (z + a + delta)))
        alt = lambda bv: capAt(j, pv, bv) * max(0.0, z - bv + Qv / 2.0 + delta + e)
        alt2 = max(alt(lo), alt(hi_c)) * (1.0 - Qv / (2.0 * (z + delta))) if lo < l else 0.0
        return max(0.0, basic, alt2) + av * e * z / (th + e)

    def hv(z, E, py):
        fv = max(w, f0 - slope * max(0.0, z - tau))
        ch = rem(1, p1, z)
        pch = rem(1, p1, max(0.0, z - cross))
        M = one['cap']
        land = min(a * Qfn(one), M * A)

        def chosen(y, ex, pres):
            direct = (C - W) / E + W / min(y, E) if pres else C / E
            if direct + ex < py:
                return True
            if z == s:
                for i in range(8, 20):
                    t = i / 20.0
                    wv = t * E
                    j = min(1.0, wv / y) if pres else 0.0
                    fix = W * max(0.0, 1.0 / y - 1.0 / wv) if pres else 0.0

                    def bnd(uv, vv):
                        if vv <= 0:
                            return False
                        quad = max((uv * x) ** 2 / vv, (uv * eta + land + j * a) ** 2 / vv - (j * a) ** 2)
                        cb = (1.0 + t + uv * (K - 2.0) + j + Qfn(one)) ** 2 - 1.0 - t * t - uv * uv * (K - 2.0) - j * j
                        return (U + (quad + e * cb) / 2.0) / wv + fix + ex < py

                    hv_h = 1.0 - z - e
                    rh = E / hv_h
                    if t * (E - z + py) >= py:
                        if bnd(t, t * (2.0 - t)):
                            return True
                        if E <= hv_h and wv * (hv_h - D) >= py * hv_h and bnd(t * rh, 1.0 - (1.0 - t * rh) ** 2 - (1.0 - rh) ** 2):
                            return True
            return False

        return (0 < slope < 1 and 0 < nu and 0 < tau and B / 2 <= cross and
                0 < fv <= f0 and 0 < D and 0 < py and z <= E and
                chosen(f0, ch, False) and chosen(f0, ch, True) and chosen(fv, pch, True))

    def checkA(z):
        E = B - z
        f = z - a * P
        full = B - s
        shortE = min(full, 1.0 - z - e - (U + eta) / (2.0 * z - e))
        shortD = min(shortE + eta, 1.0 - z - e - U / (2.0 * z - e)) - D
        mid = (shortD + full) / 2.0
        assigned = ((C - W) / full + W / min(f, full) < shortD)
        if not assigned and ((C - W) / mid + W / min(f, mid) < mid):
            for i in range(8, 20):
                t = i / 20.0
                wv = t * full
                j = min(1.0, wv / f)
                vv = t * (2.0 - t)
                land = min(a * Qfn(one), one['cap'] * A)
                quad = max((t * x) ** 2 / vv, (t * eta + land + j * a) ** 2 / vv - (j * a) ** 2)
                cb = (1.0 + t * (K - 1.0) + j + Qfn(one)) ** 2 - 1.0 - t * t * (K - 1.0) - j * j
                if wv >= shortD and (U + (quad + e * cb) / 2.0) / wv + W * max(0.0, 1.0 / f - 1.0 / wv) < shortD:
                    assigned = True
                    break
        return (D < E and 0 < f and 0 < shortD <= full and
                (C - W) / full + W / min(f, full) + rem(1, p1, z) < full - D + pay and assigned)

    E = 1.0 - 2.0 * s
    F = 1.0 - a - 2.0 * l
    f = F - max(0.0, 1.0 - nu / (2.0 * (s + a + delta))) * max(0.0, s - tau)
    d = E - 2.0 * Z + eta - D2 + pay
    C2 = cost(two, 2)
    w2 = (beta + max(x * x, eta * eta + 4.0 * eta * a + 2.0 * a * a) + e * (K + 1.0) * (K + 2.0)) / 2.0
    W2 = min(C2, min(w2, 2.0 * (U + e * (K + x) + a * eta) + g) + 2.0 * g * Qfn(two))

    def pairOk(width, extra_r):
        if (C2 - W2) / E + W2 / min(width, E) + d * g / (width * width) + extra_r < d:
            return True
        for i in range(6, 20):
            t = i / 20.0
            wv = t * (E - e)
            j = min(1.0, wv / width)
            vv = t * (2.0 - t)
            land = min(a * Qfn(two), two['cap'] * A)
            quad = max((t * x) ** 2 / vv, (t * eta + land + 2.0 * j * a) ** 2 / vv - 2.0 * (j * a) ** 2)
            cb = (1.0 + t * (K - 1.0) + 2.0 * j + Qfn(two)) ** 2 - 1.0 - t * t * (K - 1.0) - 2.0 * j * j
            if (wv >= d and
                (U + (quad + e * cb) / 2.0) / wv + W2 * max(0.0, 1.0 / width - 1.0 / wv) +
                g * max(0.0, d / (width * width) - j * j / wv) + extra_r < d):
                return True
        return False

    if not (0 < th and hi - 1.0 + eta < 1.0 and s <= B / 2 <= H - w <= hi and
            D < s and eta <= D and eta <= D2 and 0 < d <= E and 0 < f <= F):
        return False, 'basic_ineq'
    if not (pairOk(f, 0.0) and pairOk(F, rem(2, p2, s))):
        return False, 'pairOk'
    if not (hv(s, B - s, s - D + pay) and hv(s, B - s + eta / (2.0 * s - e), s - D)):
        return False, 'hv_s'
    if not (hv(B / 2, max(B / 2, B - B / 2), B / 2 - D) and
            hv(min(hi, cross), max(min(hi, cross), B - min(hi, cross)), min(hi, cross) - D) and
            hv(hi, max(hi, B - hi), hi - D)):
        return False, 'checkY'
    if not (checkA(s) and checkA(V + a * P)):
        return False, 'checkA'
    return True, 'ok'


def main():
    raw_rows, sched = load_tables()
    rows = [parse_row_f(v) for v in raw_rows]
    for R in [1760, 1755, 1750, 1740, 1720, 1700]:
        fails = []
        for b, rec in enumerate(sched):
            cap = rec[3]
            count = int(rec[5])
            first = int(rec[6])
            u = 0.0
            for pos in range(count):
                ok, reason = eval_row_float(rows[first + pos], R, pos, cap, u)
                if not ok:
                    fails.append((b, pos, reason))
                u += rows[first + pos]['m']
        print(f'R={R}: {len(fails)} row failures; first 8: {fails[:8]}')


if __name__ == '__main__':
    main()
