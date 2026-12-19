#!/usr/bin/env python3
"""Proper row feasibility repair (auto-solving p0,p1,p2,p and clamping L, w, l) + pinch-point scan."""
import math
import time
from explore_schedule import load_tables, parse_row_f, eval_row_float
from explore_sensitivity import solve_p

KEYS = ['w', 's', 'V', 'l', 'q', 'x', 'Q', 'mult']


def repair_row(r, R):
    """Auto-adjust p0,p1,p2,p, w, q, L to satisfy tight boundary constraints in rowOK."""
    r = dict(r)
    e = 1.0 / R
    a = r['a']
    min_w = math.sqrt(a * a + e) + 1e-6
    if r['w'] < min_w:
        r['w'] = min_w
    p0 = solve_p(a, e, r['w'])
    p = solve_p(a, e, r['V'])
    if p0 is None or p is None:
        return None
    r['p0'] = p0
    r['p'] = p
    # Check a < q*(l+a-e-q/2): if violated, bump l slightly
    need_l = a / r['q'] + r['q'] / 2.0 - a + e + 1e-6
    if r['l'] < need_l:
        r['l'] = need_l
    P = 1.0 / (1.0 - r['w'] - p0)
    disc = min(1.0 - e - r['V'] - a * P - r['Q'], r['w'] / (P - 1.0))
    sav = disc * max(0.0, a * (P - 1.0) - e)
    off_l = a * (P - 1.0)
    limit = (r['Q'] * (r['Q'] / 2.0 + e) + a * a / 2.0 - sav) / (r['Q'] - 2.0 * a)
    lo = r['l'] if disc < 0 else min(r['l'], max(r['w'], max(r['Q'] / 2.0 + off_l + 2.0 * e, limit)) + 11e-6)
    p1 = solve_p(a, e, lo)
    p2 = solve_p(a, e, 2.0 * lo)
    if p1 is None or p2 is None:
        return None
    r['p1'] = max(p0, p1)
    r['p2'] = max(r['p1'], p2)
    r['p'] = max(r['p2'], p)
    # Clamp L = mult below 1 / zero['cap']
    per = lambda z, h: (z + h) / (z * (1.0 - z - h))
    tiny0 = a * max(per(r['w'], r['p0']), per(r['V'], r['p']))
    b = 1.0 - (r['m'] + e) / 2.0
    far0 = lambda z: 1.0 / z
    endpt = b - a / r['m']
    high0 = max(a * far0(r['V']) / (b - r['V']), r['m'] * far0(endpt)) if r['V'] < endpt else r['m'] * far0(r['V'])
    X = 1.0 - r['V'] - r['p']
    large0 = max(r['m'] * far0(endpt), a / (X * r['V'])) if (b - r['V'] < X and r['V'] < endpt) else high0
    cap0 = max(tiny0, large0, r['m'] / b)
    max_L = 0.9999 / cap0
    if r['mult'] > max_L:
        r['mult'] = max_L
    return r


def opt_row(seed_r, R, extra, tail, u, a, max_iters=45):
    vec = [seed_r[k] for k in KEYS]
    m = seed_r['m']

    def check(mv, vv):
        rc = dict(seed_r)
        rc['a'] = a
        rc['m'] = mv
        for k, val in zip(KEYS, vv):
            rc[k] = val
        rc = repair_row(rc, R)
        if rc is None:
            return False, None
        ok, _ = eval_row_float(rc, R, extra, tail, u)
        return ok, rc

    ok, best_r = check(m, vec)
    if not ok:
        for sc in [0.97, 0.94, 0.9, 0.85, 0.8, 0.7, 0.6, 0.5, 0.4, 0.3]:
            ok, best_r = check(m * sc, vec)
            if ok:
                m = m * sc
                vec = [best_r[k] for k in KEYS]
                break
    if not ok:
        return None
    steps = [0.002, 0.004, 0.008, 0.003, 0.008, 0.003, 0.008, 0.15]
    m_step = 0.015
    for _ in range(max_iters):
        improved = False
        while True:
            ok2, r2 = check(m + m_step, vec)
            if ok2:
                m += m_step
                best_r = r2
                vec = [r2[k] for k in KEYS]
                improved = True
            else:
                break
        target_m = m + m_step
        for i in range(len(KEYS)):
            for sgn in [1, -1]:
                cand = list(vec)
                cand[i] += sgn * steps[i]
                ok2, r2 = check(target_m, cand)
                if ok2:
                    m = target_m
                    best_r = r2
                    vec = [r2[k] for k in KEYS]
                    improved = True
                    break
        if not improved:
            m_step *= 0.5
            steps = [s * 0.6 for s in steps]
            if m_step < 1e-4:
                break
    return best_r


def test_block_max_a(R, N, B, tpl_rows, a_lo, a_hi, max_rows=8):
    def feas(a):
        u = 0.0
        for pos in range(max_rows):
            tpl = dict(tpl_rows[min(pos, len(tpl_rows) - 1)])
            tpl['n'] = N
            tpl['keep'] = N
            r = opt_row(tpl, R, pos, B, u, a, max_iters=30)
            if r is None:
                return False
            u += r['m']
            if u > 1.0005:
                return True
        return False

    if not feas(a_lo):
        return None
    while feas(a_hi):
        a_lo = a_hi
        a_hi += 0.001
    for _ in range(9):
        mid = 0.5 * (a_lo + a_hi)
        if feas(mid):
            a_lo = mid
        else:
            a_hi = mid
    return a_lo


def main():
    raw_rows, sched = load_tables()
    rows = [parse_row_f(v) for v in raw_rows]
    tpl_12a = rows[50:58]
    tpl_12b = rows[143:151]
    for R in [1760, 1755, 1750, 1740, 1730, 1720, 1700]:
        t0 = time.time()
        a1 = test_block_max_a(R, 12, 0.218, tpl_12a, 0.0360, 0.0395, max_rows=8)
        a2 = test_block_max_a(R, 12, 0.200, tpl_12b, 0.0380, 0.0415, max_rows=8)
        need1 = (0.564 - 0.218) / 9.0
        need2 = (0.564 - 0.200) / 9.0
        s1 = f'{a1:.6f} (gap={a1-need1:+.6f})' if a1 else 'FAIL'
        s2 = f'{a2:.6f} (gap={a2-need2:+.6f})' if a2 else 'FAIL'
        print(f'R={R}: B=0.218 -> {s1}; B=0.200 -> {s2} [{time.time()-t0:.1f}s]')


if __name__ == '__main__':
    main()
