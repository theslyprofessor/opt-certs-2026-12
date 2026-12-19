#!/usr/bin/env python3
"""Diagnose which exact inequalities in `fixed` are binding at the N=12 pinch point!"""
import math
from explore_schedule import load_tables, parse_row_f
from explore_sensitivity import recompute_p


def diagnose_row(r, R, extra, tail, u):
    e = 1.0 / R
    a, m, w, s, V, l, q, x0 = r['a'], r['m'], r['w'], r['s'], r['V'], r['l'], r['q'], r['x']
    p0, p, p1, p2, Qv, L = r['p0'], r['p'], r['p1'], r['p2'], r['Q'], r['mult']
    n = float(r['n'] + extra)
    K = n
    P = 1.0 / (1.0 - w - p0)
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

    zero, one, two = load_f(0, p0), load_f(1, p1), load_f(2, p2)
    firstA = min(tail, 1.0 - u + x0)
    firstEta = min(firstA * (P - 1.0), (1.0 - u) * (1.0 - 1.0 / P))

    def atEnd(Lv, c, d):
        z = Lv * c * (1.0 + d - u)
        return max(d * d, (d - a * z) ** 2) + e * ((K + z) ** 2 - K)

    # Just use the exact values from eval_row_float by importing star logic
    # Quick check of which cost branch wins in cost(one, 1) and cost(two, 2):
    Q0 = min(zero['c'] * (1.0 + x0 - u), zero['base'] * (1.0 + x0 - u) + max(0.0, zero['perA'] - zero['base']) * firstA)
    Q1 = min(one['c'] * (1.0 + x0 - u), one['base'] * (1.0 + x0 - u) + max(0.0, one['perA'] - one['base']) * firstA)
    Q2 = min(two['c'] * (1.0 + x0 - u), two['base'] * (1.0 + x0 - u) + max(0.0, two['perA'] - two['base']) * firstA)
    print(f'  Q0: c_term={zero["c"]*(1+x0-u):.4f} base_term={zero["base"]*(1+x0-u)+max(0,zero["perA"]-zero["base"])*firstA:.4f}')
    print(f'  Q1: c_term={one["c"]*(1+x0-u):.4f} base_term={one["base"]*(1+x0-u)+max(0,one["perA"]-one["base"])*firstA:.4f}')
    print(f'  Q2: c_term={two["c"]*(1+x0-u):.4f} base_term={two["base"]*(1+x0-u)+max(0,two["perA"]-two["base"])*firstA:.4f}')
    for name, t, j, Qt in [('one', one, 1, Q1), ('two', two, 2, Q2)]:
        land = j * a + min(a * Qt, t['cap'] * firstA)
        tight = max(x0 * x0, (firstEta + land) ** 2 - j * a * a) + e * ((K + j + Qt) ** 2 - K - j)
        atD_fn = lambda d: max(x0 * x0, (max(0.0, -d) + a * (j + t['c'] * (1.0 + d - u))) ** 2 - j * a * a) + e * ((K + j + t['c'] * (1.0 + d - u)) ** 2 - (K + j))
        atD_val = max(atD_fn(-firstEta), atD_fn(x0))
        # Proposed affCost for j=1,2:
        b_aff = max(0.0, t['perA'] - t['base']) * firstA
        aff_fn = lambda c, bv, d: max(d * d, (land - d) ** 2 - j * a * a) + e * ((K + j + c * (1.0 + d - u) + bv) ** 2 - K - j)
        aff1 = max(aff_fn(t['c'], 0.0, -firstEta), aff_fn(t['c'], 0.0, x0))
        aff2 = max(aff_fn(t['base'], b_aff, -firstEta), aff_fn(t['base'], b_aff, x0))
        print(f'  cost({name},{j}): tight={tight:.6f}, atD={atD_val:.6f}, NEW aff1={aff1:.6f}, NEW aff2={aff2:.6f} (saving={min(tight,atD_val)-min(tight,atD_val,aff1,aff2):.6f})')


raw_rows, sched = load_tables()
rows = [parse_row_f(v) for v in raw_rows]
# Check block 9 (N=12, rows 50..57)
u = 0.0
for pos in range(8):
    r = rows[50 + pos]
    print(f'Block 9 pos {pos} (u={u:.4f}, m={r["m"]:.4f}):')
    diagnose_row(r, 1760, pos, sched[9][3], u)
    u += r['m']
