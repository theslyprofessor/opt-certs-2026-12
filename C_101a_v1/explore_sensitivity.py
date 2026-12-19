#!/usr/bin/env python3
"""Check how much lowering `origin` (T(3) upper bound) lowers the achievable cutoff R."""
import csv
import math
from pathlib import Path
from explore_schedule import load_tables, parse_row_f, eval_row_float


def solve_p(a, e, z, margin=1e-9):
    """Minimal p > e such that 2*(p-e)*(1-z-p) >= a + margin."""
    # -2 p^2 + 2(1-z+e) p - 2e(1-z) - (a+margin) = 0
    # 2 p^2 - 2(1-z+e) p + (2e(1-z) + a + margin) = 0
    b = 1.0 - z + e
    c = e * (1.0 - z) + (a + margin) / 2.0
    disc = b * b - 4.0 * c
    if disc <= 0:
        return None
    return (b - math.sqrt(disc)) / 2.0


def recompute_p(r, R):
    r = dict(r)
    e = 1.0 / R
    p0 = solve_p(r['a'], e, r['w'])
    p = solve_p(r['a'], e, r['V'])
    if p0 is None or p is None:
        return None
    r['p0'] = p0
    r['p'] = p
    # compute lo
    P = 1.0 / (1.0 - r['w'] - p0)
    disc = min(1.0 - e - r['V'] - r['a'] * P - r['Q'], r['w'] / (P - 1.0))
    sav = disc * max(0.0, r['a'] * (P - 1.0) - e)
    off_l = r['a'] * (P - 1.0)
    limit = (r['Q'] * (r['Q'] / 2.0 + e) + r['a'] ** 2 / 2.0 - sav) / (r['Q'] - 2.0 * r['a'])
    lo = r['l'] if disc < 0 else min(r['l'], max(r['w'], max(r['Q'] / 2.0 + off_l + 2.0 * e, limit)) + 11e-6)
    p1 = solve_p(r['a'], e, lo)
    p2 = solve_p(r['a'], e, 2.0 * lo)
    if p1 is None or p2 is None:
        return None
    r['p1'] = max(p0, p1)
    r['p2'] = max(r['p1'], p2)
    r['p'] = max(r['p2'], p)
    return r


def test_rows_at_R(rows, sched, R, origin=0.564):
    """Test how many blocks pass with adjusted p and slightly shifted B from `origin`."""
    tail = 0.583
    failed_blocks = []
    for b, rec in enumerate(sched):
        N = int(rec[1])
        k = int(rec[2])
        a = rec[4]
        count = int(rec[5])
        first = int(rec[6])
        B = tail if b == 0 else min(rec[3], origin - (N - 3) * sched[b - 1][4])
        u = 0.0
        bad = []
        for pos in range(count):
            r = recompute_p(rows[first + pos], R)
            if r is None:
                bad.append((pos, 'no_p'))
                continue
            ok, reason = eval_row_float(r, R, pos, B, u)
            if not ok:
                bad.append((pos, reason))
            u += r['m']
        if bad:
            failed_blocks.append((b, N, round(B, 5), round(a, 5), bad[:2]))
        tail = origin - (k - 3) * a
    return failed_blocks


def main():
    raw_rows, sched = load_tables()
    rows = [parse_row_f(v) for v in raw_rows]
    for R in [1760, 1750, 1740, 1720, 1700, 1650]:
        fb = test_rows_at_R(rows, sched, R, origin=0.564)
        print(f'R={R}, origin=0.564: {len(fb)}/40 blocks failed; sample: {fb[:5]}')
    print('--- Now testing lower origin (tighter 3-row bound) ---')
    for origin in [0.560, 0.555, 0.550, 0.545, 0.540]:
        for R in [1750, 1720, 1700, 1650, 1600]:
            fb = test_rows_at_R(rows, sched, R, origin=origin)
            if len(fb) <= 10:
                print(f'R={R}, origin={origin}: {len(fb)}/40 blocks failed; sample: {fb[:4]}')


if __name__ == '__main__':
    main()
