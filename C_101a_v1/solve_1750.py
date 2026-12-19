#!/usr/bin/env python3
"""Close R = 1750 with full convex-endpoint refinement + warm-starting from previous block + t_denom=100."""
import json
import math
import time
from explore_schedule import load_tables, parse_row_f
from scan_pinch import repair_row, KEYS
from solve_schedule_v2 import build_u_bank, pick_templates
from test_full_ends import eval_row_full_ends


def opt_row_fe2(seed_r, R, extra, tail, u, a, max_iters=60, t_denom=100):
    def chk(mv, vv):
        if mv <= 0.01: return False, None
        rc = dict(seed_r); rc['a'] = a; rc['m'] = mv
        for k, val in zip(KEYS, vv): rc[k] = val
        rc = repair_row(rc, R)
        if rc is None: return False, None
        return eval_row_full_ends(rc, R, extra, tail, u, t_denom), rc

    vec = [seed_r[k] for k in KEYS]; m = seed_r['m']
    ok, br = chk(m, vec)
    if not ok:
        for sc in [0.98, 0.95, 0.92, 0.88, 0.82, 0.75, 0.65, 0.55, 0.45, 0.35]:
            ok, br = chk(m * sc, vec)
            if ok: m = m * sc; vec = [br[k] for k in KEYS]; break
    if not ok: return None
    steps = [0.002, 0.004, 0.008, 0.003, 0.008, 0.003, 0.010, 0.18]
    ms = 0.012
    for _ in range(max_iters):
        imp = False
        while True:
            ok2, r2 = chk(m + ms, vec)
            if ok2: m += ms; br = r2; vec = [r2[k] for k in KEYS]; imp = True
            else: break
        for i in range(len(KEYS)):
            for sgn in [1, -1]:
                cand = list(vec); cand[i] += sgn * steps[i]
                ok2, r2 = chk(m + ms, cand)
                if ok2: m += ms; br = r2; vec = [r2[k] for k in KEYS]; imp = True; break
        if not imp:
            ms *= 0.5; steps = [x * 0.6 for x in steps]
            if ms < 1e-4: break
    return br


def solve_block_fe2(R, N, B, bank, a, prev_rows=None, max_rows=9, iters=45, t_denom=50):
    u = 0.0; out = []
    for pos in range(max_rows):
        cands = list(pick_templates(bank, N, B, u, k=2))
        if prev_rows and pos < len(prev_rows):
            cands.insert(0, prev_rows[pos])
        best_r = None
        for tpl_raw in cands:
            tpl = dict(tpl_raw); tpl['n'] = N; tpl['keep'] = N
            r = opt_row_fe2(tpl, R, pos, B, u, a, max_iters=iters, t_denom=t_denom)
            if r is not None and (best_r is None or r['m'] > best_r['m']):
                best_r = r
        if best_r is None: return None
        out.append(best_r); u += best_r['m']
        if u > 1.0012: return out
    return None


def find_max_a_fe2(R, N, B, bank, a_hint, prev_rows=None, max_rows=9, t_denom=100):
    a_lo = a_hint
    res = solve_block_fe2(R, N, B, bank, a_lo, prev_rows=prev_rows, max_rows=max_rows, iters=30, t_denom=t_denom)
    while res is None and a_lo > 0.030:
        a_lo -= 0.0003
        res = solve_block_fe2(R, N, B, bank, a_lo, prev_rows=prev_rows, max_rows=max_rows, iters=30, t_denom=t_denom)
    if res is None: return None, None
    best_a, best_rows = a_lo, res
    a_hi = a_lo + 0.0004
    while True:
        res_hi = solve_block_fe2(R, N, B, bank, a_hi, prev_rows=best_rows, max_rows=max_rows, iters=30, t_denom=t_denom)
        if res_hi is not None:
            best_a, best_rows = a_hi, res_hi; a_lo = a_hi; a_hi += 0.0008
        else: break
    for _ in range(9):
        mid = 0.5 * (a_lo + a_hi)
        res_m = solve_block_fe2(R, N, B, bank, mid, prev_rows=best_rows, max_rows=max_rows, iters=45, t_denom=t_denom)
        if res_m is not None: best_a, best_rows = mid, res_m; a_lo = mid
        else: a_hi = mid
    safe_a = math.floor(best_a * 1e7) / 1e7
    res_s = solve_block_fe2(R, N, B, bank, safe_a, prev_rows=best_rows, max_rows=max_rows, iters=60, t_denom=t_denom)
    return (safe_a, res_s) if res_s is not None else (best_a, best_rows)


def run_R1750(R=1750, t_denom=100):
    raw_rows, sched = load_tables()
    rows = [parse_row_f(v) for v in raw_rows]
    bank = build_u_bank(rows, sched)
    N = 3; B = 0.583; a_hint = 0.03596; t0 = time.time(); blocks = []
    switched = False
    prev_rows = None
    for b in range(70):
        a, brows = find_max_a_fe2(R, N, B, bank, a_hint, prev_rows=prev_rows, max_rows=9, t_denom=t_denom)
        if a is None:
            print(f'  [R={R}] STALLED at block {b} N={N} B={B:.6f}', flush=True); return None
        if a > 0.036:
            switched = True
        cur_origin = 0.564 if switched else 0.583
        if N < 12: k = N + 1
        elif N == 12: k = 13 if (cur_origin - 10 * a) <= 0.149 else 12
        else: k = 14 if (cur_origin - 11 * a) <= 0.0 else 13
        new_B = cur_origin - (k - 3) * a
        for r in brows: r['keep'] = k
        blocks.append({'b': b, 'N': N, 'k': k, 'B': B, 'a': a, 'new_B': new_B, 'switched': switched, 'rows': brows})
        print(f'  b={b:2d} N={N:2d}->{k:2d} B={B:.6f} a={a:.7f} sw={int(switched)} rows={len(brows)} newB={new_B:.6f} ({time.time()-t0:.1f}s)', flush=True)
        if new_B <= -1e-5:
            out_path = f'/Users/ntiruviluamala/math-wave/C_101a_v1/sched_fe_R{R}.json'
            with open(out_path, 'w') as f:
                json.dump({'R': R, 'origin': 0.564, 't_denom': t_denom, 'blocks': blocks}, f)
            print(f'SUCCESS for R={R} in {len(blocks)} blocks, {sum(len(x["rows"]) for x in blocks)} rows! Final tail={new_B:.7f} -> {out_path}', flush=True)
            return blocks
        if new_B >= B - 1e-5 and k == N:
            print(f'  [R={R}] NO PROGRESS at block {b} N={N} B={B:.6f} -> newB={new_B:.6f}', flush=True); return None
        prev_rows = brows if k == N else None
        N = k; B = new_B; a_hint = a
    return None


if __name__ == '__main__':
    for R in [1750, 1752]:
        print(f'=== Running R={R} (t_denom=50, warm-start) ===', flush=True)
        res = run_R1750(R=R, t_denom=50)
        if res is not None:
            break
