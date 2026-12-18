"""Standalone pure-Python 3 stdlib zero-float verifier for C_94a v2 (online bin packing).

Certifies the exact rational upper bound
    C_94a <= 15691761174 / 10000000000 = 7845880587 / 5000000000 = 1.5691761174
with finite guarantee A(I) <= (15691761174 / 10^10) * OPT(I) + 7919
under the WU V6-C temporal Advanced Harmonic reduction (3,000 intervals).

Zero floating-point arithmetic, zero `math` module, self-AST audited,
and includes 7 planted-error negative controls.
"""
import ast
from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("assertions must be enabled (do not run with -O)")

TARGET = F(15691761174, 10000000000)
ONE = F(1)
HALF = F(1, 2)
THIRD = F(1, 3)
GAM = F(11, 20)
THREE_FIFTHS = F(3, 5)
X0 = F(31, 100)
X1 = F(349, 1000)
Q = 10**15

LAWS = (
    (F(49, 100), F(441, 50000)),
    (F(29, 60), F(819, 50000)),
    (F(4773, 10000), F(1197, 50000)),
    (F(47, 100), F(1512, 50000)),
    (F(7, 15), F(1701, 50000)),
    (F(11, 24), F(2500, 50000)),
    (F(9, 20), F(3100, 50000)),
    (F(69, 160), F(4400, 50000)),
    (F(41, 100), F(5750, 50000)),
    (F(753, 2000), F(7950, 50000)),
)
MAX_EPS = F(7950, 50000)
BANNED_MODS = frozenset(
    {"math", "cmath", "decimal", "numpy", "scipy", "mpmath", "ctypes", "subprocess"}
)
BANNED_CALLS = frozenset({"float", "eval", "exec", "__import__"})


def self_ast_check(script_path):
    """Verify this script contains zero float literals, zero float calls, and zero banned imports."""
    src = Path(script_path).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"float literal at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_MODS:
                    raise AssertionError(f"banned import {root} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in BANNED_MODS:
                raise AssertionError(f"banned import-from {root} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in BANNED_CALLS:
                raise AssertionError(f"banned call {node.func.id} at line {node.lineno}")


def igcd(a, b):
    while b:
        a, b = b, a % b
    return a


def ilcm(a, b):
    return (a // igcd(a, b)) * b


def ceil_mul(frac, scale):
    n = frac.numerator * scale
    d = frac.denominator
    return (n + d - 1) // d


def floor_mul(frac, scale):
    return (frac.numerator * scale) // frac.denominator


def read_tokens(path):
    return [line.split() for line in Path(path).read_text(encoding="utf-8").splitlines()]


def surcharge(reserve):
    ans = F(0)
    for cutoff, eps in LAWS:
        if reserve > ONE - cutoff and eps > ans:
            ans = eps
    return ans


def validate_dual(p, k, large, u, v, w):
    assert 0 <= u <= v <= ONE and 0 <= w <= ONE, "dual range"
    if large:
        a = p[k].get(1, F(0))
        d = p[k][2]
        assert u * (ONE + d) + w * a >= ONE, "regular singleton"
        assert u * d + v >= ONE, "convenient pair"
        assert a * v + 2 * d * u + (ONE - w) * d >= ONE, "matched pair"
    else:
        assert u == 0 and v == 0, "small dual must be zero"


def small_allowance(shares):
    largest = max(shares)
    mean = sum(count * share for count, share in shares.items())
    discrepancy = largest - 1 + sum(largest - count for count in shares)
    return len(shares) - 1 + discrepancy / mean


def audit_proportions(b, res, p):
    end = len(b)
    last = 342
    assert set(p) == set(range(2, end + 1)), "class coverage"
    assert len(p[end]) == 10 and set(p[end]) <= set(res), "tiny reserve support"
    cuts = {F(0), *b[1:]}
    for j, row in p.items():
        assert all(i > 0 and q > 0 for i, q in row.items()), "positive shares"
        assert sum(row.values()) == ONE, "probability simplex"
        if j <= last:
            assert 2 in row and set(row) <= {1, 2}, "large support"
        for i in row:
            vol = res[i] if j == end else i * b[j - 1]
            assert 0 < vol <= ONE, "reservation capacity"
            cuts.add(vol if vol < ONE - vol else ONE - vol)
    return cuts


def compute_tiny_fill(declared, res, p_tiny):
    avg = []
    for lo, hi in zip([F(0)] + declared, declared):
        loads = {}
        for i in p_tiny:
            cap = res[i]
            v1 = cap - hi
            v2 = (cap // hi) * lo
            loads[i] = v1 if v1 >= v2 else v2
        assert min(loads.values()) > 0, "positive band load"
        avg.append(sum(q * loads[i] for i, q in p_tiny.items()))
    B = min(avg)
    assert B >= HALF, "tiny fill lower bound"
    assert sum(res[i] * q for i, q in p_tiny.items()) >= F(121, 240), "tiny mean reserve"
    return B


def audit_duals(b, p, cuts, factors, rows):
    last = 342
    assert len(rows) == 3000 and rows[0][0] == 0 and rows[-1][1] == HALF, "dual endpoints"
    assert all(x < y and (i == 2999 or y == rows[i + 1][0]) for i, (x, y, *_) in enumerate(rows)), "contiguity"
    endpoints = {r[0] for r in rows} | {HALF}
    assert cuts <= endpoints, "cuts contained in dual endpoints"
    assert set(factors) <= {(x, y) for x, y, *_ in rows}, "tiny-weights in duals"
    nb = [-x for x in b]
    live = []
    for idx, (x, y, u, v, w) in enumerate(rows):
        k = bisect_left(nb, -x)
        validate_dual(p, k, k <= last, u, v, w)
        if x >= X0 and y <= X1:
            live.append(idx)
            assert THREE_FIFTHS <= w and w + MAX_EPS + v - u <= ONE, "active dual guard"
        elif y <= THIRD:
            aj = bisect_left(nb, -(ONE - y) / 2)
            if 2 <= aj <= last:
                split = ONE - y - b[aj - 1]
                if ONE - 2 * b[aj - 1] <= x and b[aj] < split < b[aj - 1]:
                    assert split - b[aj] <= ONE, "anchor domain"
    assert live == list(range(1342, 2098)), "active row range"


def load_and_audit(folder):
    """Load certificate tables and verify all WU V6-C structural, dual, and accounting guards."""
    folder = Path(folder)
    bound_rows = read_tokens(folder / "bounds")
    assert all(int(j) == i for i, (j, _) in enumerate(bound_rows)), "bound index"
    b = [F(v) for _, v in bound_rows]
    assert len(b) == 984 and b[:2] == [ONE, HALF] and b[342] == THIRD and b[983] == F(1, 240)
    assert all(hi > lo for hi, lo in zip(b, b[1:])), "bound order"

    res_rows = read_tokens(folder / "reserves")
    res = {int(i): F(q) for i, q in res_rows}
    assert list(res) == list(range(1, len(res_rows) + 1)) and len(res) >= 10
    assert all(0 < q <= ONE for q in res.values()), "reserve range"

    assert (folder / "closure").read_text(encoding="utf-8") == "hybrid-uniform\n"
    assert (folder / "global-anchors").read_text(encoding="utf-8") == "width-scaled\n"

    p = defaultdict(dict)
    for j_s, i_s, alpha_s in read_tokens(folder / "proportions"):
        j, i = int(j_s), int(i_s)
        assert i not in p[j], "duplicate share"
        p[j][i] = F(alpha_s)
    end = len(b)
    last = 342
    cuts = audit_proportions(b, res, p)

    band_tokens = read_tokens(folder / "bands")
    assert len(band_tokens) + 1 == 15, "band count"
    declared = [F(r[0]) for r in band_tokens] + [b[-1]]
    assert all(lo < hi for lo, hi in zip([F(0)] + declared, declared)), "band order"
    B = compute_tiny_fill(declared, res, p[end])

    small_count = 0
    for j in range(last + 1, end):
        S = p[j]
        J = max(S)
        assert all(i * b[j - 1] > X1 or 5 * i <= 2 * J for i in S), "pool geometry 1"
        assert THREE_FIFTHS * (len(S) - 1) * J <= J - 1 + sum(J - i for i in S), "pool geometry 2"
        small_count += len(S)
    assert small_count == 3422, "small support cardinality"

    base_small = sum(small_allowance(p[j]) for j in range(last + 1, end))
    base = 6 * (last - 1) + 3 * len(p[end]) * 15 + 14 - (-base_small // 1)
    assert base == 8779, f"unexpected base allowance {base}"
    savings = 4 * 341 + THREE_FIFTHS * (small_count - 641)
    allowance = F(709, 1000) * (small_count + 15 * 10) - GAM * (641 + 15)
    assert allowance + 860 <= savings and base - 4 * 341 + 4 <= 7919, "7919-bin allowance"

    tw_rows = [tuple(map(F, r)) for r in read_tokens(folder / "tiny-weights")]
    factors = {(x, y): q for x, y, q in tw_rows}
    assert len(factors) == len(tw_rows) and all(q >= ONE for q in factors.values())

    rows = [tuple(map(F, r)) for r in read_tokens(folder / "duals")]
    audit_duals(b, p, cuts, factors, rows)
    return b, res, p, B, factors, rows, cuts, declared


def price_int_ok(items_int, cap_f, rho_lo, budget_lo):
    """Exact sound integer upper-bound knapsack certification.

    Each item is (s_f, s_lo, cost_hi) with s_lo/Q <= s_f and cost <= cost_hi/Q.
    Since rho_lo/Q <= rho, profit_hi = cost_hi - (s_lo * rho_lo) // Q satisfies
    (cost - s_f * rho) * Q <= profit_hi. With exact s_scale = lcm of item denominators
    and strict capacity int(cap_f * s_scale) - 1, if max sum c_i * profit_hi <= budget_lo,
    then max_{sum c_i s_i < cap} (cap*rho + sum c_i*(cost_i - s_i*rho)) <= target holds EXACTLY.
    """
    if budget_lo < 0:
        return False
    cands = []
    for s_f, s_lo, cost_hi in items_int:
        if s_f < cap_f:
            prof = cost_hi - (s_lo * rho_lo) // Q
            if prof > 0:
                cands.append((s_f, prof))
    if not cands:
        return True
    cands.sort(key=lambda z: (z[0], -z[1]))
    best = 0
    kept = []
    for s_f, prof in cands:
        if prof > best:
            kept.append((s_f, prof))
            best = prof
    if not kept:
        return True

    s_scale = cap_f.denominator
    for s_f, _ in kept:
        s_scale = ilcm(s_scale, s_f.denominator)
    pairs = [(int(s_f * s_scale), prof) for s_f, prof in kept]
    pairs.sort(key=lambda z: F(z[1], z[0]), reverse=True)
    sizes = [z[0] for z in pairs]
    values = [z[1] for z in pairs]
    peak = budget_lo
    initial_room = int(cap_f * s_scale) - 1
    n = len(sizes)
    visits = [0] * n
    envelopes = {}
    exceeded = False

    def envelope(first):
        step = sizes[first]
        stop = first + 1
        while stop < n:
            finer = igcd(step, sizes[stop])
            if initial_room // finer > 3000:
                break
            step = finer
            stop += 1
        if initial_room // step > 3000:
            return None
        tv, ts = (values[stop], sizes[stop]) if stop < n else (0, 1)
        dp = [0] * (initial_room // step + 1)
        for i in range(first, stop):
            jump = sizes[i] // step
            gain = values[i] * ts - tv * sizes[i]
            if gain <= 0:
                continue
            for at in range(jump, len(dp)):
                opt = dp[at - jump] + gain
                if opt > dp[at]:
                    dp[at] = opt
        return step, tv, ts, dp

    def walk(j, room, earned):
        nonlocal exceeded
        if earned > peak:
            exceeded = True
            return
        while j < n:
            sz, val = sizes[j], values[j]
            if room * val <= (peak - earned) * sz:
                return
            visits[j] += 1
            if visits[j] == 64:
                envelopes[j] = envelope(j)
            env = envelopes.get(j)
            if env is not None:
                step, tv, ts, dp = env
                extra = dp[room // step]
                if not tv:
                    if earned + extra > peak:
                        exceeded = True
                    return
                if room * tv + extra <= (peak - earned) * ts:
                    return
            for c in range(room // sz, 0, -1):
                walk(j + 1, room - c * sz, earned + c * val)
                if exceeded:
                    return
            j += 1

    walk(0, initial_room, 0)
    return not exceeded


def build_pricing_tables(b, res, p, B):
    end = len(b)
    last = 342
    tables_int = {}
    for j in range(2, end):
        den = sum(i * share for i, share in p[j].items())
        ts = sorted((i * b[j - 1], share / den) for i, share in p[j].items())
        e = sorted(set(a if a < ONE - a else ONE - a for a, _ in ts))
        coeff = []
        for x in [F(-1)] + e:
            c = sum((z for a, z in ts if a <= HALF or a >= ONE - x), F(0))
            d = sum((z if HALF < a < ONE - x else -z if a <= x else F(0) for a, z in ts), F(0))
            bump = sum((z * surcharge(a) for a, z in ts if HALF < a < ONE - x), F(0))
            rebate = F(0)
            if j > last:
                X = sum((z for a, z in ts if a <= x), F(0))
                if X:
                    for y0, rate in LAWS:
                        Y = sum((z for a, z in ts if x < a <= y0), F(0))
                        cand = rate * X if rate * X < GAM * Y else GAM * Y
                        if cand > rebate:
                            rebate = cand
            coeff.append((ceil_mul(c, Q), ceil_mul(d, Q), ceil_mul(bump - rebate, Q)))
        tables_int[j] = (e, coeff)

    ts_t = sorted((res[i], share / B) for i, share in p[end].items())
    e_t = sorted(set(a if a < ONE - a else ONE - a for a, _ in ts_t))
    coeff_t = []
    for x in [F(-1)] + e_t:
        c = sum((z for a, z in ts_t if a <= HALF or a >= ONE - x), F(0))
        d = sum((z if HALF < a < ONE - x else -z if a <= x else F(0) for a, z in ts_t), F(0))
        bump = sum((z * surcharge(a) for a, z in ts_t if HALF < a < ONE - x), F(0))
        rebate = F(0)
        X = sum((z for a, z in ts_t if a <= x), F(0))
        if X:
            for y0, rate in LAWS:
                Y = sum((z for a, z in ts_t if x < a <= y0), F(0))
                cand = rate * X if rate * X < GAM * Y else GAM * Y
                if cand > rebate:
                    rebate = cand
        coeff_t.append((c, d, bump - rebate))
    return tables_int, e_t, coeff_t


def check_row(idx, row, b, b_lo, nb, p, factors, tables_int, e_t, coeff_t, laws_pre, half_lo, target, corrupt_w=F(0)):
    end = len(b)
    last = 342
    x, y, u, v, w = row
    w_eff = w + corrupt_w
    k = bisect_left(nb, -x)
    on = (x >= X0 and y <= X1)
    c_t, d_t, ex_t = coeff_t[bisect_right(e_t, x)]
    cost_t = c_t + d_t * w_eff + (ex_t if on else F(0))
    rho = cost_t * factors.get((x, y), ONE)
    rho_lo = floor_mul(rho, Q)
    w_hi = ceil_mul(w_eff, Q)
    w_lo = floor_mul(w_eff, Q)
    u_hi = ceil_mul(u, Q)
    v_hi = ceil_mul(v, Q)

    unit = [(HALF, half_lo, w_hi)]
    gap = []
    for j in range(2, end):
        if j == k and k <= last:
            unit.append((x, floor_mul(x, Q), v_hi))
            if b[j] < x:
                unit.append((b[j], b_lo[j], u_hi))
            gap.append((b[j], b_lo[j], u_hi))
            continue
        e, cfs = tables_int[j]
        c_hi, d_hi, ex_hi = cfs[bisect_right(e, x)]
        if d_hi > 0:
            cost_hi = c_hi + (d_hi * w_hi + Q - 1) // Q
        elif d_hi < 0:
            cost_hi = c_hi + (d_hi * w_lo + Q - 1) // Q
        else:
            cost_hi = c_hi
        if on and ex_hi:
            cost_hi += ex_hi
        z = (b[j], b_lo[j], cost_hi)
        unit.append(z)
        if j >= k:
            gap.append(z)
    if on:
        for sz_f, sz_lo, q_hi in laws_pre:
            unit.append((sz_f, sz_lo, w_hi + q_hi))
    elif y <= THIRD:
        aj = bisect_left(nb, -(ONE - y) / 2)
        if 2 <= aj <= last:
            split = ONE - y - b[aj - 1]
            if ONE - 2 * b[aj - 1] <= x and b[aj] < split < b[aj - 1]:
                d2 = p[aj][2]
                beta = (ONE - w_eff) * (split - b[aj])
                low = (ONE - d2 * beta) / (ONE + d2)
                unit[aj - 1] = (b[aj], b_lo[aj], ceil_mul(low, Q))
                unit.append((split, floor_mul(split, Q), ceil_mul(low + beta, Q)))

    ok_w = price_int_ok(unit, ONE, rho_lo, floor_mul(target - rho, Q))
    ok_g = price_int_ok(gap, y, rho_lo, floor_mul(target - ONE - y * rho, Q))
    return ok_w and ok_g


def must_reject(fn, name):
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError(f"{name} was not rejected")


def run_negative_controls(b, b_lo, nb, res, p, B, factors, rows, cuts, declared, tables_int, e_t, coeff_t, laws_pre, half_lo):
    """Run 7 planted-error negative controls through the actual audit/pricing paths."""
    passed = 0
    total = 7

    # 1. Impossible tighter target (1e-10 below certified bound) on tight row 2909
    bad_target = F(15691761173, 10000000000)
    assert not check_row(2909, rows[2909], b, b_lo, nb, p, factors, tables_int, e_t, coeff_t, laws_pre, half_lo, bad_target), "NC1 failed"
    passed += 1

    # 2. Corrupted charge (+1/100 on w) on tight row 2909
    assert not check_row(2909, rows[2909], b, b_lo, nb, p, factors, tables_int, e_t, coeff_t, laws_pre, half_lo, TARGET, corrupt_w=F(1, 100)), "NC2 failed"
    passed += 1

    # 3. Active-row w < 3/5 guard violation via audit_duals
    bad_rows_w = list(rows)
    x, y, u, v, _ = bad_rows_w[1342]
    bad_rows_w[1342] = (x, y, u, v, THREE_FIFTHS - F(1, 10000))
    must_reject(lambda: audit_duals(b, p, cuts, factors, bad_rows_w), "NC3")
    passed += 1

    # 4. Dual inequality violation on large row 0 via validate_dual
    x0, y0, u0, v0, w0 = rows[0]
    k0 = bisect_left(nb, -x0)
    must_reject(lambda: validate_dual(p, k0, True, u0 - F(1, 10), v0, w0), "NC4")
    passed += 1

    # 5. Probability simplex violation in class 612 via audit_proportions
    bad_p = dict(p)
    bad_612 = dict(p[612])
    first_key = next(iter(bad_612))
    bad_612[first_key] += F(1, 1000000)
    bad_p[612] = bad_612
    must_reject(lambda: audit_proportions(b, res, bad_p), "NC5")
    passed += 1

    # 6. Dual interval contiguity gap between row 10 and row 11 via audit_duals
    bad_rows_gap = list(rows)
    r10 = bad_rows_gap[10]
    bad_rows_gap[10] = (r10[0], r10[1] - F(1, 1000000), r10[2], r10[3], r10[4])
    must_reject(lambda: audit_duals(b, p, cuts, factors, bad_rows_gap), "NC6")
    passed += 1

    # 7. Tiny-fill lower bound violation (reserves halved -> B < 1/2) via compute_tiny_fill
    bad_res = {i: q * HALF for i, q in res.items()}
    must_reject(lambda: compute_tiny_fill(declared, bad_res, p[len(b)]), "NC7")
    passed += 1

    return passed, total


def main():
    t0 = time.monotonic_ns()
    self_ast_check(__file__)
    cert_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent / "certificate"
    b, res, p, B, factors, rows, cuts, declared = load_and_audit(cert_dir)
    tables_int, e_t, coeff_t = build_pricing_tables(b, res, p, B)
    b_lo = [floor_mul(x, Q) for x in b]
    nb = [-x for x in b]
    laws_pre = [(ONE - z, floor_mul(ONE - z, Q), ceil_mul(q, Q)) for z, q in LAWS]
    half_lo = floor_mul(HALF, Q)

    for idx, row in enumerate(rows):
        ok = check_row(idx, row, b, b_lo, nb, p, factors, tables_int, e_t, coeff_t, laws_pre, half_lo, TARGET)
        assert ok, f"FAIL pricing on row {idx}"

    nc_pass, nc_total = run_negative_controls(
        b, b_lo, nb, res, p, B, factors, rows, cuts, declared, tables_int, e_t, coeff_t, laws_pre, half_lo
    )
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"AST_AUDIT: PASS (zero float, zero math)")
    print(f"GUARDS: PASS (3000 contiguous rows, 756 active, tiny B={B} >= 1/2, additive <= 7919)")
    print(f"PRICING: PASS (3000/3000 whole + gap exact upper-bound certified <= {TARGET})")
    print(f"NEGATIVE_CONTROLS: {nc_pass}/{nc_total} rejected")
    print(f"ELAPSED_MS: {elapsed_ms}")


if __name__ == "__main__":
    main()
