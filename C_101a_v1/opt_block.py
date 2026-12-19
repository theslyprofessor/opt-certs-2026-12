#!/usr/bin/env python3
"""Fast optimizer for a single row (maximize m) and a full block (check if sum m > 1) in scheduleOK."""
import math
import time
from explore_schedule import load_tables, parse_row_f, eval_row_float
from explore_sensitivity import recompute_p

KEYS = ['w', 's', 'V', 'l', 'q', 'x', 'Q', 'mult']


def test_row_params(base_r, R, extra, tail, u, a, m, vec):
    r = dict(base_r)
    r['a'] = a
    r['m'] = m
    for k, v in zip(KEYS, vec):
        r[k] = v
    r = recompute_p(r, R)
    if r is None:
        return False, None
    ok, _ = eval_row_float(r, R, extra, tail, u)
    return ok, r


def optimize_row_m(seed_r, R, extra, tail, u, a, max_iters=60):
    """Find a feasible row for (R, extra, tail, u, a) maximizing m via coordinate search."""
    e = 1.0 / R
    vec = [seed_r[k] for k in KEYS]
    # Ensure w > sqrt(a^2 + e)
    min_w = math.sqrt(a * a + e) + 1e-5
    if vec[0] < min_w:
        vec[0] = min_w

    # First find a feasible m (start from seed_r['m'], shrink if needed)
    m = seed_r['m']
    ok, best_r = test_row_params(seed_r, R, extra, tail, u, a, m, vec)
    if not ok:
        # Try shrinking m down
        for scale in [0.95, 0.9, 0.85, 0.8, 0.7, 0.6, 0.5, 0.4, 0.3, 0.2]:
            ok, best_r = test_row_params(seed_r, R, extra, tail, u, a, m * scale, vec)
            if ok:
                m = m * scale
                break
    if not ok:
        # Try nudging each coordinate to restore feasibility
        for scale in [0.9, 0.75, 0.6, 0.45, 0.3]:
            mt = seed_r['m'] * scale
            for i in range(len(KEYS)):
                step = 0.005 if i < 7 else 0.15
                for sgn in [-1, 1, -2, 2, -4, 4]:
                    cand = list(vec)
                    cand[i] += sgn * step
                    if cand[0] < min_w:
                        continue
                    ok2, r2 = test_row_params(seed_r, R, extra, tail, u, a, mt, cand)
                    if ok2:
                        vec = cand
                        m = mt
                        ok, best_r = True, r2
                        break
                if ok:
                    break
            if ok:
                break
    if not ok:
        return None

    # Now maximize m by alternating coordinate nudges and m increases
    steps = [0.004, 0.004, 0.01, 0.004, 0.01, 0.004, 0.01, 0.2]
    m_step = 0.02
    for it in range(max_iters):
        improved = False
        # Try increasing m directly
        while True:
            ok2, r2 = test_row_params(seed_r, R, extra, tail, u, a, m + m_step, vec)
            if ok2:
                m += m_step
                best_r = r2
                improved = True
            else:
                break
        # Try coordinate moves that allow m + m_step
        target_m = m + m_step
        for i in range(len(KEYS)):
            for sgn in [1, -1]:
                cand = list(vec)
                cand[i] += sgn * steps[i]
                if i == 0 and cand[0] < min_w:
                    cand[0] = min_w
                ok2, r2 = test_row_params(seed_r, R, extra, tail, u, a, target_m, cand)
                if ok2:
                    vec = cand
                    m = target_m
                    best_r = r2
                    improved = True
                    break
        if not improved:
            m_step *= 0.5
            steps = [s * 0.6 for s in steps]
            if m_step < 1e-4:
                break
    return best_r


def max_a_for_block(R, N, B, template_rows, a_lo, a_hi, max_rows=9):
    """Binary search maximum feasible `a` for block (R, N, B)."""
    def feasible(a):
        u = 0.0
        out = []
        for pos in range(max_rows):
            tpl = dict(template_rows[min(pos, len(template_rows) - 1)])
            tpl['n'] = N
            tpl['keep'] = N
            r = optimize_row_m(tpl, R, pos, B, u, a, max_iters=35)
            if r is None:
                return None
            out.append(r)
            u += r['m']
            if u > 1.001:
                return out
        return None

    best_a, best_rows = None, None
    # First check a_lo
    res = feasible(a_lo)
    if res is None:
        return None, None
    best_a, best_rows = a_lo, res
    # Expand hi if feasible
    while feasible(a_hi) is not None:
        best_a = a_hi
        a_lo = a_hi
        a_hi += 0.002
    for _ in range(10):
        mid = 0.5 * (a_lo + a_hi)
        res = feasible(mid)
        if res is not None:
            best_a, best_rows = mid, res
            a_lo = mid
        else:
            a_hi = mid
    return best_a, best_rows


def main():
    raw_rows, sched = load_tables()
    rows = [parse_row_f(v) for v in raw_rows]
    # Test block 9 (N=12, the bottleneck!) at R=1760, 1750, 1740, 1730, 1720, 1700
    tpl_12a = rows[50:58]
    tpl_12b = rows[143:151]
    for R in [1760, 1750, 1740, 1730, 1720, 1700]:
        t0 = time.time()
        a1, _ = max_a_for_block(R, 12, 0.218, tpl_12a, 0.0365, 0.0400, max_rows=8)
        a2, _ = max_a_for_block(R, 12, 0.200, tpl_12b, 0.0380, 0.0420, max_rows=8)
        need1 = (0.564 - 0.218) / 9.0
        need2 = (0.564 - 0.200) / 9.0
        s1 = f'{a1:.6f} (gap={a1-need1:+.6f})' if a1 else 'FAIL'
        s2 = f'{a2:.6f} (gap={a2-need2:+.6f})' if a2 else 'FAIL'
        print(f'R={R}: B=0.218 -> {s1}; B=0.200 -> {s2} [{time.time()-t0:.1f}s]')


if __name__ == '__main__':
    main()
