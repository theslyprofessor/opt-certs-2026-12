#!/usr/bin/env python3
"""Check which constraint in `fixed` is the exact bottleneck at N=12, B=0.218, R=1750."""
import math
from explore_schedule import load_tables, parse_row_f, eval_row_float
from explore_sensitivity import recompute_p
from opt_block import optimize_row_m, test_row_params, KEYS

raw_rows, sched = load_tables()
rows = [parse_row_f(v) for v in raw_rows]

R = 1750
B = 0.218
a = 0.03846
u = 0.0
for pos in range(8):
    tpl = dict(rows[50 + pos])
    tpl['n'] = 12
    tpl['keep'] = 12
    best = optimize_row_m(tpl, R, pos, B, u, a, max_iters=50)
    if best is None:
        print(f'pos {pos} (u={u:.4f}): FAILED to find feasible row')
        break
    # Check what fails when we bump m by +0.002
    r_hi = dict(best)
    r_hi['m'] += 0.002
    r_hi = recompute_p(r_hi, R)
    _, reason = eval_row_float(r_hi, R, pos, B, u)
    print(f'pos {pos} (u={u:.4f}): max m={best["m"]:.5f} (orig={tpl["m"]:.5f}), bump +0.002 fails on: {reason}')
    u += best['m']
print(f'Total mass u = {u:.5f} (need > 1.00000)')
