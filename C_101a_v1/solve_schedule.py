#!/usr/bin/env python3
"""Full greedy schedule builder for LowNewArithmetic.lean (EXACT original inequalities, no changes)."""
import math
import time
from explore_schedule import load_tables, parse_row_f, eval_row_float
from scan_pinch import repair_row, KEYS


def build_template_bank(rows, sched):
    """Group Sne617k rows by (N, pos) so we have good warm starts for every (N, u)."""
    bank = {}
    for b, rec in enumerate(sched):
        N = int(rec[1])
        cnt = int(rec[5])
        first = int(rec[6])
        B = rec[3]
        bank.setdefault(N, []).append((B, rows[first:first + cnt]))
    return bank


def best_template(bank, N, B):
    cands = bank[N]
    return min(cands, key=lambda x: abs(x[0] - B))[1]


def opt_row_strong(seed_r, R, extra, tail, u, a, max_iters=60):
    """Maximize m for (R, extra, tail, u, a) using adaptive coordinate + pairwise search."""
    def check(mv, vv):
        if mv <= 0.01:
            return False, None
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

    vec = [seed_r[k] for k in KEYS]
    m = seed_r['m']
    ok, best_r = check(m, vec)
    if not ok:
        # Binary search down to find feasible m
        for sc in [0.97, 0.94, 0.90, 0.85, 0.80, 0.72, 0.64, 0.55, 0.45, 0.35, 0.25]:
            ok, best_r = check(m * sc, vec)
            if ok:
                m = m * sc
                vec = [best_r[k] for k in KEYS]
                break
    if not ok:
        return None

    steps = [0.0025, 0.005, 0.010, 0.003, 0.010, 0.004, 0.012, 0.20]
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
            if m_step < 1.5e-4:
                break
    return best_r


def solve_block(R, N, B, tpl_rows, a, max_rows=10, iters=55):
    """Try to build a valid block at (R, N, B, a) with sum(m) > 1.0005."""
    u = 0.0
    out = []
    for pos in range(max_rows):
        # Pick template row closest in cumulative u, or by pos
        tpl = dict(tpl_rows[min(pos, len(tpl_rows) - 1)])
        tpl['n'] = N
        tpl['keep'] = N
        r = opt_row_strong(tpl, R, pos, B, u, a, max_iters=iters)
        if r is None:
            return None
        out.append(r)
        u += r['m']
        if u > 1.0008:
            return out
    return None


def find_max_a(R, N, B, bank, a_hint, max_rows=10):
    tpl = best_template(bank, N, B)
    # Find feasible bracket around a_hint
    a_lo = a_hint
    res = solve_block(R, N, B, tpl, a_lo, max_rows=max_rows, iters=35)
    while res is None and a_lo > 0.030:
        a_lo -= 0.0005
        res = solve_block(R, N, B, tpl, a_lo, max_rows=max_rows, iters=35)
    if res is None:
        return None, None
    best_a, best_rows = a_lo, res
    a_hi = a_lo + 0.0005
    while True:
        res_hi = solve_block(R, N, B, tpl, a_hi, max_rows=max_rows, iters=35)
        if res_hi is not None:
            best_a, best_rows = a_hi, res_hi
            a_lo = a_hi
            a_hi += 0.0008
        else:
            break
    # Binary search
    for _ in range(9):
        mid = 0.5 * (a_lo + a_hi)
        res_m = solve_block(R, N, B, tpl, mid, max_rows=max_rows, iters=45)
        if res_m is not None:
            best_a, best_rows = mid, res_m
            a_lo = mid
        else:
            a_hi = mid
    # Slight safety backoff so exact Fraction / roots will pass cleanly
    safe_a = math.floor(best_a * 1e7) / 1e7
    return safe_a, best_rows


def run_schedule(R, origin=0.564, max_blocks=80, max_rows=10):
    raw_rows, sched = load_tables()
    rows = [parse_row_f(v) for v in raw_rows]
    bank = build_template_bank(rows, sched)

    N = 3
    B = 0.583
    a_hint = 0.03605
    t0 = time.time()
    blocks = []
    for b in range(max_blocks):
        a, brows = find_max_a(R, N, B, bank, a_hint, max_rows=max_rows)
        if a is None:
            print(f'  [R={R}] STALLED at block {b} N={N} B={B:.6f}')
            return None
        if b == 0 and a <= 0.036:
            print(f'  [R={R}] Block 0 a={a:.6f} <= 0.036!')
            return None
        # Decide keep = N or N+1
        if N < 12:
            k = N + 1
        elif N == 12:
            # Switch to N=13 when B_next with k=13 is <= 0.150 (or when N=12 progress slows? Actually switch when B_keep13 <= 0.149)
            B_12 = origin - (12 - 3) * a
            B_13 = origin - (13 - 3) * a
            k = 13 if B_13 <= 0.150 else 12
        else:
            B_14 = origin - (14 - 3) * a
            k = 14 if B_14 <= 0.0 else 13

        new_B = origin - (k - 3) * a
        for r in brows:
            r['keep'] = k
        blocks.append((b, N, k, B, a, len(brows), new_B, brows))
        print(f'  b={b:2d} N={N:2d}->{k:2d} B={B:.6f} a={a:.7f} rows={len(brows)} newB={new_B:.6f} ({time.time()-t0:.1f}s)', flush=True)
        if new_B <= -1e-5:
            print(f'SUCCESS for R={R} in {len(blocks)} blocks, {sum(x[5] for x in blocks)} rows! Final tail={new_B:.7f}')
            return blocks
        if new_B >= B - 1e-5 and k == N:
            print(f'  [R={R}] NO PROGRESS at block {b} N={N} B={B:.6f} -> newB={new_B:.6f}')
            return None
        N = k
        B = new_B
        a_hint = a
    print(f'  [R={R}] Hit max_blocks={max_blocks} at N={N} B={B:.6f}')
    return None


if __name__ == '__main__':
    for R in [1755, 1750]:
        print(f'=== Trying R={R} with EXACT original scheduleOK and origin=0.564 ===')
        run_schedule(R, origin=0.564, max_blocks=80, max_rows=10)
