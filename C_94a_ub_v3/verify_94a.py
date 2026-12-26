"""Standalone pure-Python 3 stdlib zero-float verifier for C_94a (online bin packing).

Certifies an exact rational asymptotic competitive ratio upper bound
    C_94a <= R < 15691350001 / 10^10 = 1.5691350001
with explicit finite additive guarantee
    A(I) <= R * OPT(I) + C_add
for every finite real input I subset (0, 1], under the formally verified
[Kir2026] + [WU2026-94a-v6] + [Du2026-94a] C94.Temporal.Plan / CertMaster framework.

Zero floating-point arithmetic, zero `math` module, zero `assert` statements,
strict JSON float/NaN/duplicate-key rejection, self-AST audited, and 13 planted-error
negative controls (each checked for its exact rejection reason).
"""
import ast
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys
import time

ONE = F(1)
ZERO = F(0)
HALF = F(1, 2)
THIRD = F(1, 3)
TWO = F(2)
PRIOR_RECORD = F(15691350001, 10000000000)
Q = 10**16
# Highly composite 47-bit integer size grid divisible by 2^12 * 3^3 * 5^5 * 7 * 11 * 13 * 17 * 19
# (exactly represents 859/984 class boundaries including 1/2, 1/3, 1/4, 1/6, 1/7, 1/8, 1/12, 1/240).
S_GRID = (2**12) * (3**3) * (5**5) * 7 * 11 * 13 * 17 * 19

BANNED_MODS = frozenset({
    "math",
    "cmath",
    "decimal",
    "numpy",
    "scipy",
    "mpmath",
    "statistics",
    "random",
    "torch",
    "jax",
    "tensorflow",
    "numba",
    "ctypes",
    "subprocess",
})
BANNED_CALLS = frozenset({"float", "complex", "round", "N", "eval", "exec", "__import__"})


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def _is_int_lit(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return True
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return _is_int_lit(node.operand)
    return False


def self_ast_check(script_path):
    """Verify zero float/complex literals, zero asserts, zero banned imports/calls, zero raw int-literal '/'."""
    src = Path(script_path).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError(f"assert statement forbidden at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise ValueError(f"non-exact numeric literal at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_MODS:
                    raise ValueError(f"banned import {root} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in BANNED_MODS:
                raise ValueError(f"banned import-from {root} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in BANNED_CALLS:
                raise ValueError(f"banned call {node.func.id} at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if _is_int_lit(node.left) or _is_int_lit(node.right):
                raise ValueError(f"raw int '/' at line {node.lineno}")


def reject_json_float(token):
    raise ValueError(f"floating-point or non-finite token forbidden in certificate JSON: {token}")


def reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        require(k not in out, f"duplicate JSON object key: {k}")
        out[k] = v
    return out


def parse_frac(val):
    require(isinstance(val, str), f"expected exact rational string, got {type(val).__name__}")
    require("." not in val and "e" not in val and "E" not in val, f"decimal/exp notation forbidden: {val}")
    return F(val)


def igcd(a, b):
    if a < 0:
        a = -a
    if b < 0:
        b = -b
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


def ceil_int(frac):
    return (frac.numerator + frac.denominator - 1) // frac.denominator


def format_decimal(frac, digits=12):
    """Exact decimal expansion truncated to `digits` places using pure integer division."""
    scale = 10**digits
    scaled = (frac.numerator * scale) // frac.denominator
    whole = scaled // scale
    rem = scaled % scale
    return f"{whole}.{rem:0{digits}d}"


def surcharge(reserve, laws):
    ans = ZERO
    for cutoff, eps in laws:
        if reserve > ONE - cutoff and eps > ans:
            ans = eps
    return ans


def validate_dual(p, k, large, u, v, w):
    require(ZERO <= u <= v <= ONE and ZERO <= w <= ONE, "dual range violation")
    if large:
        a = p[k].get(1, ZERO)
        d = p[k][2]
        require(u * (ONE + d) + w * a >= ONE, "regular singleton dual inequality failed")
        require(u * d + v >= ONE, "convenient pair dual inequality failed")
        require(a * v + 2 * d * u + (ONE - w) * d >= ONE, "matched pair dual inequality failed")
    else:
        require(u == ZERO and v == ZERO, "small dual u,v must be zero")


def small_allowance(shares):
    largest = max(shares)
    mean = sum((count * share for count, share in shares.items()), ZERO)
    require(mean > ZERO, "non-positive small mean")
    discrepancy = largest - 1 + sum(largest - count for count in shares)
    return F(len(shares) - 1) + F(discrepancy) / mean


def audit_laws(laws, x0, x1, plan_mode, global_gam):
    require(len(laws) >= 1, "laws must be nonempty")
    require(ZERO <= x0 < x1 < HALF, "active window [x0, x1] invalid")
    require(plan_mode in ("per_marker_min_w_1m2e", "global_gam"), f"unknown plan_mode {plan_mode}")
    max_eps = ZERO
    for q_m, eps_m in laws:
        require(THIRD < q_m <= HALF, "law cutoff q must lie in (1/3, 1/2]")
        require(x1 < q_m, "law cutoff q must strictly exceed x1 so t < q on active rows")
        require(ZERO < eps_m <= HALF, "law surcharge eps must lie in (0, 1/2]")
        if plan_mode == "global_gam":
            require(global_gam is not None and ZERO <= global_gam, "global_gam required")
            require(2 * eps_m + global_gam <= ONE, "2*eps + gam <= 1 violated")
        else:
            # With g_m(w) = min(w, 1 - 2*eps_m), 0 <= eps_m <= 1/2 implies 1 - 2*eps_m >= 0
            # and 2*eps_m + g_m(w) <= 1 for every w >= 0.
            require(2 * eps_m <= ONE, "2*eps <= 1 violated")
        if eps_m > max_eps:
            max_eps = eps_m
    return max_eps


def audit_proportions(b, res, p):
    end = len(b)
    require(THIRD in b, "1/3 must be in bounds")
    last = b.index(THIRD)
    require(set(p) == set(range(2, end + 1)), "class coverage mismatch")
    require(len(p[end]) >= 1 and set(p[end]) <= set(res), "tiny reserve support invalid")
    cuts = {ZERO}
    for v in b[1:]:
        cuts.add(v)
    for j, row in p.items():
        require(len(row) >= 1, f"empty proportion row {j}")
        require(all(type(i) is int and i > 0 and q > ZERO for i, q in row.items()), "non-positive share or key")
        require(sum(row.values(), ZERO) == ONE, f"probability simplex failed at class {j}")
        if j <= last:
            require(2 in row and set(row) <= {1, 2}, f"large support invalid at class {j}")
        for i in row:
            if j == end:
                vol = res[i]
                require(b[-1] <= vol <= ONE, f"tiny reserve {vol} outside [b_M, 1] for key {i}")
            else:
                vol = i * b[j - 1]
                require(ZERO < vol <= ONE, f"reservation capacity invalid at class {j} key {i}")
            cuts.add(vol if vol < ONE - vol else ONE - vol)
    return cuts, last


def compute_tiny_fill(declared, res, p_tiny, tiny_cutoff):
    require(len(declared) >= 1 and declared[-1] == tiny_cutoff, "band upper endpoint must equal tiny cutoff")
    prev = ZERO
    for hi in declared:
        require(prev < hi, "bands not strictly increasing")
        prev = hi
    avg = []
    for lo, hi in zip([ZERO] + declared, declared):
        loads = {}
        for i in p_tiny:
            cap = res[i]
            v1 = cap - hi
            v2 = (cap // hi) * lo
            loads[i] = v1 if v1 >= v2 else v2
        require(min(loads.values()) > ZERO, "non-positive tiny band load")
        avg.append(sum((q * loads[i] for i, q in p_tiny.items()), ZERO))
    B = min(avg)
    require(B >= HALF, f"tiny fill B={B} < 1/2")
    mean_res = sum((res[i] * q for i, q in p_tiny.items()), ZERO)
    require(mean_res >= HALF + tiny_cutoff, f"tiny mean reserve {mean_res} < 1/2 + tiny_cutoff")
    return B, mean_res


def audit_duals(b, last, p, cuts, factors, rows, laws, x0, x1, plan_mode, global_gam):
    max_eps = audit_laws(laws, x0, x1, plan_mode, global_gam)
    require(len(rows) >= 1 and rows[0][0] == ZERO and rows[-1][1] == HALF, "dual interval endpoints invalid")
    for idx, (x, y, _, _, _) in enumerate(rows):
        require(x < y, f"degenerate dual interval at row {idx}")
        if idx + 1 < len(rows):
            require(y == rows[idx + 1][0], f"dual contiguity gap after row {idx}")
    endpoints = {r[0] for r in rows} | {HALF}
    require(cuts <= endpoints, "critical cuts not contained in dual endpoints")
    row_intervals = {(r[0], r[1]) for r in rows}
    require(set(factors) <= row_intervals, "tiny-weights keys not in dual intervals")
    require(all(q >= ONE for q in factors.values()), "tiny-weights factor < 1")

    nb = [-v for v in b]
    active_count = 0
    for idx, (x, y, u, v, w) in enumerate(rows):
        k = bisect_left(nb, -x)
        require(k >= 2, f"invalid threshold class {k} at row {idx}")
        if k < len(b):
            require(b[k] <= x and y <= b[k - 1], f"row {idx} crosses class boundary {k}")
        else:
            require(y <= b[-1], f"tiny-threshold row {idx} crosses b_M")
        validate_dual(p, k, k <= last, u, v, w)
        if x >= x0 and y <= x1:
            active_count += 1
            require(w + max_eps + v - u <= ONE, f"active Plan.room violated at row {idx}")
            if plan_mode == "global_gam":
                require(global_gam <= w, f"active gw violated at row {idx}")
        elif y <= THIRD:
            aj = bisect_left(nb, -(ONE - y) * HALF)
            if 2 <= aj <= last:
                split = ONE - y - b[aj - 1]
                if ONE - 2 * b[aj - 1] <= x and b[aj] < split < b[aj - 1]:
                    require(split - b[aj] <= ONE, f"anchor domain violated at row {idx}")
    return active_count


def load_and_audit(cert_path):
    raw = json.loads(
        Path(cert_path).read_text(encoding="utf-8"),
        parse_float=reject_json_float,
        parse_constant=reject_json_float,
        object_pairs_hook=reject_dup_keys,
    )
    target = parse_frac(raw["target"])
    require(target < PRIOR_RECORD, f"target {target} does not strictly beat prior record {PRIOR_RECORD}")
    require(raw["closure"] == "hybrid-uniform", "unsupported closure mode")
    require(raw["global_anchors"] == "width-scaled", "unsupported global_anchors mode")

    b = [parse_frac(s) for s in raw["bounds"]]
    require(len(b) >= 3 and b[0] == ONE and b[1] == HALF and THIRD in b and b[-1] > ZERO, "bounds header invalid")
    for hi, lo in zip(b, b[1:]):
        require(hi > lo, "bounds not strictly decreasing")

    res = {i + 1: parse_frac(s) for i, s in enumerate(raw["reserves"])}
    require(len(res) >= 1 and all(ZERO < q <= ONE for q in res.values()), "reserves invalid")

    p = {}
    for j_s, entries in raw["proportions"].items():
        j = int(j_s)
        require(j not in p, f"duplicate integer class key {j}")
        row = {}
        for i_val, a_s in entries:
            require(type(i_val) is int and i_val not in row, f"duplicate or non-int key in class {j}")
            row[i_val] = parse_frac(a_s)
        p[j] = row

    cuts, last = audit_proportions(b, res, p)
    end = len(b)
    declared = [parse_frac(s) for s in raw["bands"]] + [b[-1]]
    B, mean_res = compute_tiny_fill(declared, res, p[end], b[-1])

    laws = [(parse_frac(qs), parse_frac(es)) for qs, es in raw["laws"]]
    x0 = parse_frac(raw["x0"])
    x1 = parse_frac(raw["x1"])
    plan_mode = raw["plan_mode"]
    global_gam = parse_frac(raw["gam"]) if raw.get("gam") is not None else None

    factors = {}
    for xs, ys, fs in raw["tiny_weights"]:
        key = (parse_frac(xs), parse_frac(ys))
        require(key not in factors, "duplicate tiny_weights interval")
        factors[key] = parse_frac(fs)

    rows = [
        (parse_frac(xs), parse_frac(ys), parse_frac(us), parse_frac(vs), parse_frac(ws))
        for xs, ys, us, vs, ws in raw["duals"]
    ]
    active_count = audit_duals(b, last, p, cuts, factors, rows, laws, x0, x1, plan_mode, global_gam)

    # Exact finite additive constant per C94/CertMaster.lean + C94/Reduction.lean:
    # Cconst = 14 + 6*(L - 1) + 3*|ttypes|*nb + ceil(sum_{j=L+1}^{M} L_j)
    # extra  = sum_{j=L+1}^{M} |stypes_j| + nb*|ttypes|
    nb_bands = len(declared)
    small_count = sum(len(p[j]) for j in range(last + 1, end))
    base_small = sum((small_allowance(p[j]) for j in range(last + 1, end)), ZERO)
    c_const = 14 + 6 * (last - 1) + 3 * len(p[end]) * nb_bands + ceil_int(base_small)
    extra = small_count + nb_bands * len(p[end])
    c_add = c_const + extra

    return {
        "target": target,
        "b": b,
        "last": last,
        "res": res,
        "p": p,
        "B": B,
        "mean_res": mean_res,
        "declared": declared,
        "laws": laws,
        "x0": x0,
        "x1": x1,
        "plan_mode": plan_mode,
        "global_gam": global_gam,
        "factors": factors,
        "rows": rows,
        "cuts": cuts,
        "active_count": active_count,
        "c_const": c_const,
        "extra": extra,
        "c_add": c_add,
        "small_count": small_count,
    }


def _sort_by_ratio_desc(pairs_int):
    """Sort (sz, val) pairs in exact descending val/sz order using pure integer arithmetic.

    First sorts by approximate 64-bit integer ratio, then enforces exact cross-multiply
    order val[i] * sz[i+1] >= val[i+1] * sz[i] via insertion fixup (zero Fraction overhead).
    """
    pairs_int.sort(key=lambda z: (z[1] << 64) // z[0], reverse=True)
    n = len(pairs_int)
    for i in range(1, n):
        item = pairs_int[i]
        sz_i, val_i = item
        j = i - 1
        while j >= 0 and pairs_int[j][1] * sz_i < val_i * pairs_int[j][0]:
            pairs_int[j + 1] = pairs_int[j]
            j -= 1
        pairs_int[j + 1] = item


def _knapsack_walk(pairs_int, initial_room, peak):
    """Exact integer branch-and-bound proving max_{sum c_i sz_i <= initial_room} sum c_i val_i <= peak."""
    require(peak >= 0, f"negative knapsack peak {peak}")
    require(initial_room >= 0, f"negative knapsack room {initial_room}")
    if not pairs_int:
        return True
    pairs = list(pairs_int)
    for sz, val in pairs:
        require(sz > 0 and val >= 0, f"invalid knapsack item ({sz}, {val})")
    _sort_by_ratio_desc(pairs)
    sizes = [z[0] for z in pairs]
    values = [z[1] for z in pairs]
    n = len(sizes)
    if initial_room * values[0] <= peak * sizes[0]:
        return True
    visits = [0] * n
    envelopes = {}
    exceeded = False

    def envelope(first):
        step = sizes[first]
        stop = first + 1
        while stop < n:
            finer = igcd(step, sizes[stop])
            if initial_room // finer > 2000:
                break
            step = finer
            stop += 1
        if initial_room // step > 2000:
            # Sound coarse step when denominators are coprime: cap at 16 items & 400 slots
            step = initial_room // 400
            if step < 1:
                step = 1
            stop = first
            while stop < n and stop < first + 16 and sizes[stop] >= step:
                stop += 1
            if stop <= first + 1:
                return None
            tv, ts = (values[stop], sizes[stop]) if stop < n else (0, 1)
            dp = [0] * (initial_room // step + 1)
            for i in range(first, stop):
                jump = sizes[i] // step
                gain = values[i] * ts - tv * (jump * step)
                if gain <= 0:
                    continue
                for at in range(jump, len(dp)):
                    opt = dp[at - jump] + gain
                    if opt > dp[at]:
                        dp[at] = opt
            for at in range(1, len(dp)):
                if dp[at - 1] > dp[at]:
                    dp[at] = dp[at - 1]
            return step, tv, ts, dp, False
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
        for at in range(1, len(dp)):
            if dp[at - 1] > dp[at]:
                dp[at] = dp[at - 1]
        return step, tv, ts, dp, True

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
            if visits[j] == 32:
                envelopes[j] = envelope(j)
            env = envelopes.get(j)
            if env is not None:
                step, tv, ts, dp, is_exact = env
                extra_val = dp[room // step]
                if not tv:
                    if earned + extra_val <= peak:
                        return
                    if is_exact:
                        exceeded = True
                        return
                elif room * tv + extra_val <= (peak - earned) * ts:
                    return
            for c in range(room // sz, 0, -1):
                walk(j + 1, room - c * sz, earned + c * val)
                if exceeded:
                    return
            j += 1

    walk(0, initial_room, 0)
    return not exceeded


def _compress_super_items_int(kept_sg, dp_tol, ds_tol):
    """Sound dominance compression on pure-integer (s_sg, prof) pairs sorted ascending.

    Merges contiguous [a..b] with (prof_b - prof_a <= dp_tol or s_b - s_a <= ds_tol)
    into (s_sg_a, prof_b). Since s_sg_a <= s_sg_i <= s_i * S_GRID and prof_b >= prof_i
    for all i in [a..b], every feasible original packing maps to a feasible super-item
    packing with >= profit.
    """
    out = []
    idx = 0
    klen = len(kept_sg)
    while idx < klen:
        s0, p0 = kept_sg[idx]
        if s0 <= 0:
            return None
        p_max = p0
        idx += 1
        while idx < klen and (kept_sg[idx][1] - p0 <= dp_tol or kept_sg[idx][0] - s0 <= ds_tol):
            p_max = kept_sg[idx][1]
            idx += 1
        out.append((s0, p_max))
    return out


def price_int_ok(base_desc, extra_items, cap_f, cap_lo, cap_sg_m1, rho_lo, budget_lo):
    """Exact sound integer upper-bound knapsack certification.

    `base_desc` holds (s_f, s_lo, s_sg, cost_hi) ALREADY sorted strictly descending by size;
    `extra_items` holds additional (s_f, s_lo, s_sg, cost_hi) items.
    Each item satisfies s_lo = floor(s_f * Q), s_sg = floor(s_f * S_GRID), cost <= cost_hi / Q.
    Since sum c_i s_i < cap_f strictly implies sum c_i s_sg_i <= ceil(cap_f * S_GRID) - 1 = cap_sg_m1,
    proving max sum c_i profit_hi <= budget_lo over integer sizes s_sg_i and capacity cap_sg_m1
    proves exact feasibility unconditionally (with exact rational lcm fallback if ever needed).
    """
    if budget_lo < 0:
        return False
    if cap_sg_m1 < 0:
        return True

    # Single O(n) reverse scan over already-sorted base_desc (ascending size) -> Pareto frontier!
    kept_sg = []
    best = 0
    lp_exceeded = False
    for s_f, s_lo, s_sg, cost_hi in reversed(base_desc):
        if s_lo < cap_lo or (s_lo == cap_lo and s_f < cap_f):
            prof = cost_hi - (s_lo * rho_lo) // Q
            if prof > best:
                kept_sg.append((s_sg, prof))
                best = prof
                if not lp_exceeded and (s_sg <= 0 or cap_sg_m1 * prof > budget_lo * s_sg):
                    lp_exceeded = True

    if extra_items:
        ex_cands = []
        for s_f, s_lo, s_sg, cost_hi in extra_items:
            if s_lo < cap_lo or (s_lo == cap_lo and s_f < cap_f):
                prof = cost_hi - (s_lo * rho_lo) // Q
                if prof > 0:
                    ex_cands.append((s_sg, prof))
                    if not lp_exceeded and (s_sg <= 0 or cap_sg_m1 * prof > budget_lo * s_sg):
                        lp_exceeded = True
        if ex_cands:
            if not lp_exceeded:
                return True
            merged = kept_sg + ex_cands
            merged.sort(key=lambda z: (z[0], -z[1]))
            kept_sg = []
            best = 0
            for s_sg, prof in merged:
                if prof > best:
                    kept_sg.append((s_sg, prof))
                    best = prof
    if not kept_sg or not lp_exceeded:
        return True

    # Fast sound path: super-item dominance compression on highly-composite 47-bit S_GRID
    for dp_tol, ds_tol in ((Q // 10000, S_GRID // 1000), (Q // 100000, S_GRID // 10000), (0, 0)):
        super_pairs = _compress_super_items_int(kept_sg, dp_tol, ds_tol)
        if super_pairs is not None and _knapsack_walk(super_pairs, cap_sg_m1, budget_lo):
            return True

    # Exact rational lcm fallback
    cands = []
    for s_f, s_lo, _, cost_hi in base_desc:
        if s_f < cap_f:
            prof = cost_hi - (s_lo * rho_lo) // Q
            if prof > 0:
                cands.append((s_f, prof))
    for s_f, s_lo, _, cost_hi in extra_items:
        if s_f < cap_f:
            prof = cost_hi - (s_lo * rho_lo) // Q
            if prof > 0:
                cands.append((s_f, prof))
    if not cands:
        return True
    cands.sort(key=lambda z: (z[0], -z[1]))
    kept_frac = []
    best = 0
    for s_f, prof in cands:
        if prof > best:
            kept_frac.append((s_f, prof))
            best = prof
    s_scale = cap_f.denominator
    for s_f, _ in kept_frac:
        s_scale = ilcm(s_scale, s_f.denominator)
    pairs = [(s_f.numerator * (s_scale // s_f.denominator), prof) for s_f, prof in kept_frac]
    initial_room = cap_f.numerator * (s_scale // cap_f.denominator) - 1
    return _knapsack_walk(pairs, initial_room, budget_lo)


def build_pricing_tables(b, last, res, p, B, laws, plan_mode, global_gam):
    """Precompute exact sound integer upper-bound tables for all classes and exact Fraction for tiny."""
    end = len(b)
    tables_int = {}
    for j in range(2, end):
        den = sum((i * share for i, share in p[j].items()), ZERO)
        ts = sorted((i * b[j - 1], share / den) for i, share in p[j].items())
        e = sorted({a if a < ONE - a else ONE - a for a, _ in ts})
        coeff = []
        for x in [F(-1)] + e:
            c = sum((z for a, z in ts if a <= HALF or a >= ONE - x), ZERO)
            d = sum((z if HALF < a < ONE - x else (-z if a <= x else ZERO) for a, z in ts), ZERO)
            bump = sum((z * surcharge(a, laws) for a, z in ts if HALF < a < ONE - x), ZERO)
            # Pareto-undominated (Y_lo, h_lo) frontier for sound rebate lower bound:
            # For per_marker_min_w_1m2e: min(eps*X, min(w, 1-2*eps)*Y) = min(w*Y, min(eps*X, (1-2*eps)*Y)).
            # For global_gam: rebate is independent of w (stored as bump - rebate directly).
            reb_frontier = ()
            const_reb_lo = 0
            if j > last:
                X_val = sum((z for a, z in ts if a <= x), ZERO)
                if X_val > ZERO:
                    if plan_mode == "global_gam":
                        best_r = ZERO
                        for q_m, eps_m in laws:
                            Y_val = sum((z for a, z in ts if x < a <= q_m), ZERO)
                            if Y_val > ZERO:
                                a1 = eps_m * X_val
                                a2 = global_gam * Y_val
                                r_cand = a1 if a1 <= a2 else a2
                                if r_cand > best_r:
                                    best_r = r_cand
                        const_reb_lo = floor_mul(best_r, Q)
                    else:
                        pairs_yh = []
                        for q_m, eps_m in laws:
                            Y_val = sum((z for a, z in ts if x < a <= q_m), ZERO)
                            if Y_val > ZERO:
                                a1 = eps_m * X_val
                                a2 = (ONE - 2 * eps_m) * Y_val
                                h_val = a1 if a1 <= a2 else a2
                                if h_val > ZERO:
                                    pairs_yh.append((floor_mul(Y_val, Q), floor_mul(h_val, Q)))
                        # Sort by Y_lo descending, h_lo descending; keep strictly increasing h_lo
                        pairs_yh.sort(key=lambda z: (-z[0], -z[1]))
                        front = []
                        best_h = 0
                        for y_lo, h_lo in pairs_yh:
                            if h_lo > best_h:
                                front.append((y_lo, h_lo))
                                best_h = h_lo
                        reb_frontier = tuple(front)
            coeff.append((ceil_mul(c, Q), ceil_mul(d, Q), ceil_mul(bump, Q) - const_reb_lo, reb_frontier))
        tables_int[j] = (e, coeff)

    # Exact Fraction table for tiny pool (class M+1 = len(b), only 1 class -> fast and exact)
    ts_t = sorted((res[i], share / B) for i, share in p[end].items())
    e_t = sorted({a if a < ONE - a else ONE - a for a, _ in ts_t})
    coeff_t = []
    for x in [F(-1)] + e_t:
        c = sum((z for a, z in ts_t if a <= HALF or a >= ONE - x), ZERO)
        d = sum((z if HALF < a < ONE - x else (-z if a <= x else ZERO) for a, z in ts_t), ZERO)
        bump = sum((z * surcharge(a, laws) for a, z in ts_t if HALF < a < ONE - x), ZERO)
        X_val = sum((z for a, z in ts_t if a <= x), ZERO)
        y_list = tuple(sum((z for a, z in ts_t if x < a <= q_m), ZERO) for q_m, _ in laws)
        coeff_t.append((c, d, bump, X_val, y_list))
    return tables_int, e_t, coeff_t


def check_row(idx, row, ctx, tables_int, e_t, coeff_t, laws_pre, b_lo, b_sg, nb, half_lo, half_sg, target, corrupt_w=ZERO, seg_ptr=None):
    b = ctx["b"]
    last = ctx["last"]
    end = len(b)
    p = ctx["p"]
    laws = ctx["laws"]
    x0 = ctx["x0"]
    x1 = ctx["x1"]
    plan_mode = ctx["plan_mode"]
    global_gam = ctx["global_gam"]
    factors = ctx["factors"]

    x, y, u, v, w = row
    w_eff = w + corrupt_w
    k = bisect_left(nb, -x)
    on = (x >= x0 and y <= x1)

    # Exact Fraction evaluation of tiny pool density rho = tinyD * factor
    pt_t = bisect_right(e_t, x)
    require((pt_t == 0 or e_t[pt_t - 1] <= x) and (pt_t == len(e_t) or e_t[pt_t] >= y), f"tiny cut strictly inside row {idx}")
    c_t, d_t, bump_t, X_t, y_t_list = coeff_t[pt_t]
    if on:
        reb_t = ZERO
        if X_t > ZERO:
            for (q_m, eps_m), Y_t in zip(laws, y_t_list):
                if Y_t > ZERO:
                    g_m = global_gam if plan_mode == "global_gam" else (w_eff if w_eff <= ONE - 2 * eps_m else ONE - 2 * eps_m)
                    a1 = eps_m * X_t
                    a2 = g_m * Y_t
                    cand = a1 if a1 <= a2 else a2
                    if cand > reb_t:
                        reb_t = cand
        cost_t = c_t + d_t * w_eff + bump_t - reb_t
    else:
        cost_t = c_t + d_t * w_eff
    require(ZERO <= cost_t <= TWO, f"tinyD out of [0, 2] at row {idx}: {cost_t}")
    rho = cost_t * factors.get((x, y), ONE)
    rho_lo = floor_mul(rho, Q)

    w_hi = ceil_mul(w_eff, Q)
    w_lo = floor_mul(w_eff, Q)
    u_hi = ceil_mul(u, Q)
    v_hi = ceil_mul(v, Q)

    # base_desc holds items at exact strictly-decreasing grid sizes b[2], b[3], ..., b[end-1]
    base_desc = []
    extra_unit = [(HALF, half_lo, half_sg, w_hi)]
    gap_start_idx = end - 2
    for j in range(2, end):
        if j == k and k <= last:
            extra_unit.append((x, floor_mul(x, Q), floor_mul(x, S_GRID), v_hi))
            z_u = (b[j], b_lo[j], b_sg[j], u_hi)
            gap_start_idx = len(base_desc)
            base_desc.append(z_u)
            continue
        e, cfs = tables_int[j]
        elen = len(e)
        if seg_ptr is not None:
            pt = seg_ptr[j]
            while pt < elen and e[pt] <= x:
                pt += 1
            seg_ptr[j] = pt
        else:
            pt = bisect_right(e, x)
        if not ((pt == 0 or e[pt - 1] <= x) and (pt == elen or e[pt] >= y)):
            raise ValueError(f"cut strictly inside row {idx} class {j}")
        c_hi, d_hi, ex_hi, reb_frontier = cfs[pt]
        if d_hi > 0:
            cost_hi = c_hi + (d_hi * w_hi + Q - 1) // Q
        elif d_hi < 0:
            cost_hi = c_hi + (d_hi * w_lo + Q - 1) // Q
        else:
            cost_hi = c_hi
        if on:
            if reb_frontier:
                reb_lo = 0
                for y_lo, h_lo in reb_frontier:
                    wy = (w_lo * y_lo) // Q
                    cand = wy if wy <= h_lo else h_lo
                    if cand > reb_lo:
                        reb_lo = cand
                cost_hi += ex_hi - reb_lo
            elif ex_hi:
                cost_hi += ex_hi
        z = (b[j], b_lo[j], b_sg[j], cost_hi)
        if j == k:
            gap_start_idx = len(base_desc)
        base_desc.append(z)

    if on:
        for sz_f, sz_lo, sz_sg, eps_hi in laws_pre:
            extra_unit.append((sz_f, sz_lo, sz_sg, w_hi + eps_hi))
    elif y <= THIRD:
        aj = bisect_left(nb, -(ONE - y) * HALF)
        if 2 <= aj <= last:
            split = ONE - y - b[aj - 1]
            if ONE - 2 * b[aj - 1] <= x and b[aj] < split < b[aj - 1]:
                require(aj != k, f"anchor class {aj} collided with threshold class {k} at row {idx}")
                d2 = p[aj][2]
                beta = (ONE - w_eff) * (split - b[aj])
                low = (ONE - d2 * beta) / (ONE + d2)
                base_desc[aj - 2] = (b[aj], b_lo[aj], b_sg[aj], ceil_mul(low, Q))
                extra_unit.append((split, floor_mul(split, Q), floor_mul(split, S_GRID), ceil_mul(low + beta, Q)))

    ok_w = price_int_ok(base_desc, extra_unit, ONE, Q, S_GRID - 1, rho_lo, floor_mul(target - rho, Q))
    if not ok_w:
        return False
    gap_desc = base_desc[gap_start_idx:]
    y_lo = floor_mul(y, Q)
    y_sg_m1 = ceil_mul(y, S_GRID) - 1
    return price_int_ok(gap_desc, (), y, y_lo, y_sg_m1, rho_lo, floor_mul(target - ONE - y * rho, Q))


def must_reject(fn, name, expected_sub):
    try:
        fn()
    except ValueError as exc:
        require(expected_sub in str(exc), f"negative control {name} rejected by wrong guard: {exc}")
        return
    raise ValueError(f"negative control {name} was NOT rejected")


def run_negative_controls(ctx, tables_int, e_t, coeff_t, laws_pre, b_lo, b_sg, nb, half_lo, half_sg, active_idx, last_idx):
    """Run 13 planted-error negative controls exercising guards, temporal/active pricing, and gap pricing."""
    b = ctx["b"]
    last = ctx["last"]
    res = ctx["res"]
    p = ctx["p"]
    cuts = ctx["cuts"]
    factors = ctx["factors"]
    rows = ctx["rows"]
    laws = ctx["laws"]
    x0 = ctx["x0"]
    x1 = ctx["x1"]
    plan_mode = ctx["plan_mode"]
    global_gam = ctx["global_gam"]
    declared = ctx["declared"]
    target = ctx["target"]

    passed = 0
    total = 13

    # NC1: Impossible tighter target (-1/10000 below certified target) on tight ACTIVE (temporal) row
    bad_target = target - F(1, 10000)
    ok_nc1 = check_row(active_idx, rows[active_idx], ctx, tables_int, e_t, coeff_t, laws_pre, b_lo, b_sg, nb, half_lo, half_sg, bad_target)
    require(not ok_nc1, "NC1 failed: impossible target on active row not rejected")
    passed += 1

    # NC2: Corrupted dual charge (-1/20 on w) on ACTIVE (temporal) row (still w in [0, 1] & Plan.room ok)
    ok_nc2 = check_row(active_idx, rows[active_idx], ctx, tables_int, e_t, coeff_t, laws_pre, b_lo, b_sg, nb, half_lo, half_sg, target, corrupt_w=-F(1, 20))
    require(not ok_nc2, "NC2 failed: corrupted w on active row not rejected")
    passed += 1

    # NC3: Active-row Plan.room violation (w + max_eps + v - u > 1) while keeping w in [0, 1]
    bad_rows_room = list(rows)
    rx, ry, ru, rv, rw = bad_rows_room[active_idx]
    bad_rows_room[active_idx] = (rx, ry, ru, rv, ONE)
    must_reject(lambda: audit_duals(b, last, p, cuts, factors, bad_rows_room, laws, x0, x1, plan_mode, global_gam), "NC3", "Plan.room")
    passed += 1

    # NC4: Law cutoff violation (q <= x1, breaking t < q on active rows)
    bad_laws_q = list(laws)
    bad_laws_q[0] = (x1, bad_laws_q[0][1])
    must_reject(lambda: audit_laws(bad_laws_q, x0, x1, plan_mode, global_gam), "NC4", "strictly exceed x1")
    passed += 1

    # NC5: Law surcharge violation (eps > 1/2, breaking 2*eps + g <= 1)
    bad_laws_e = list(laws)
    bad_laws_e[-1] = (bad_laws_e[-1][0], HALF + F(1, 1000))
    must_reject(lambda: audit_laws(bad_laws_e, x0, x1, plan_mode, global_gam), "NC5", "(0, 1/2]")
    passed += 1

    # NC6: Large-class dual inequality violation (u halved while staying >= 0)
    large_idx = next(i for i, (rx, _, _, _, _) in enumerate(rows) if bisect_left(nb, -rx) <= last)
    lx, _, lu, lv, lw = rows[large_idx]
    lk = bisect_left(nb, -lx)
    must_reject(lambda: validate_dual(p, lk, True, lu * HALF, lv, lw), "NC6", "dual inequality failed")
    passed += 1

    # NC7: Probability simplex violation in a small class
    bad_p = dict(p)
    sm_j = last + 1
    bad_row = dict(p[sm_j])
    fk = next(iter(bad_row))
    bad_row[fk] = bad_row[fk] + F(1, 1000000)
    bad_p[sm_j] = bad_row
    must_reject(lambda: audit_proportions(b, res, bad_p), "NC7", "probability simplex failed")
    passed += 1

    # NC8: Dual interval contiguity gap
    bad_rows_gap = list(rows)
    r10 = bad_rows_gap[10]
    bad_rows_gap[10] = (r10[0], r10[1] - F(1, 1000000), r10[2], r10[3], r10[4])
    must_reject(lambda: audit_duals(b, last, p, cuts, factors, bad_rows_gap, laws, x0, x1, plan_mode, global_gam), "NC8", "contiguity gap")
    passed += 1

    # NC9: Missing critical cut endpoint (phantom cut not in dual endpoints)
    bad_cuts = set(cuts) | {F(1, 999983)}
    must_reject(lambda: audit_duals(b, last, p, bad_cuts, factors, rows, laws, x0, x1, plan_mode, global_gam), "NC9", "critical cuts")
    passed += 1

    # NC10: Tiny-fill lower bound violation (reserves halved -> B < 1/2)
    bad_res = {i: q * HALF for i, q in res.items()}
    must_reject(lambda: compute_tiny_fill(declared, bad_res, p[len(b)], b[-1]), "NC10", "tiny fill B=")
    passed += 1

    # NC11: Tiny-weight factor < 1 violation
    bad_factors = dict(factors)
    bad_factors[(rows[0][0], rows[0][1])] = ONE - F(1, 1000000)
    must_reject(lambda: audit_duals(b, last, p, cuts, bad_factors, rows, laws, x0, x1, plan_mode, global_gam), "NC11", "factor < 1")
    passed += 1

    # NC12: Tiny reserve below cutoff b_M (violates Table.WF.T_ok)
    bad_res_small = dict(res)
    first_tiny_key = next(iter(p[len(b)]))
    bad_res_small[first_tiny_key] = b[-1] - F(1, 1000000)
    must_reject(lambda: audit_proportions(b, bad_res_small, p), "NC12", "outside [b_M, 1]")
    passed += 1

    # NC13: Impossible tighter target on last row (non-active static/gap pricing path)
    ok_nc13 = check_row(last_idx, rows[last_idx], ctx, tables_int, e_t, coeff_t, laws_pre, b_lo, b_sg, nb, half_lo, half_sg, target - F(1, 1000))
    require(not ok_nc13, "NC13 failed: impossible target on static row not rejected")
    passed += 1

    return passed, total


def main():
    t0 = time.monotonic_ns()
    self_ast_check(__file__)
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent / "certificate.json"
    ctx = load_and_audit(cert_path)
    b = ctx["b"]
    rows = ctx["rows"]
    laws = ctx["laws"]
    target = ctx["target"]

    tables_int, e_t, coeff_t = build_pricing_tables(
        b, ctx["last"], ctx["res"], ctx["p"], ctx["B"], laws, ctx["plan_mode"], ctx["global_gam"]
    )
    b_lo = [floor_mul(v, Q) for v in b]
    b_sg = [floor_mul(v, S_GRID) for v in b]
    nb = [-v for v in b]
    laws_pre = [
        (ONE - q_m, floor_mul(ONE - q_m, Q), floor_mul(ONE - q_m, S_GRID), ceil_mul(eps_m, Q))
        for q_m, eps_m in laws
    ]
    half_lo = floor_mul(HALF, Q)
    half_sg = floor_mul(HALF, S_GRID)

    seg_ptr = [0] * len(b)
    for idx, row in enumerate(rows):
        ok = check_row(idx, row, ctx, tables_int, e_t, coeff_t, laws_pre, b_lo, b_sg, nb, half_lo, half_sg, target, seg_ptr=seg_ptr)
        require(ok, f"FAIL pricing on row {idx}")

    # Pick an active temporal row near the upper edge of [x0, x1] (and last static row) for NCs
    active_indices = [i for i, (rx, ry, _, _, _) in enumerate(rows) if rx >= ctx["x0"] and ry <= ctx["x1"]]
    require(len(active_indices) >= 1, "no active rows found")
    active_idx = active_indices[-1]
    last_idx = len(rows) - 1
    nc_pass, nc_total = run_negative_controls(
        ctx, tables_int, e_t, coeff_t, laws_pre, b_lo, b_sg, nb, half_lo, half_sg, active_idx, last_idx
    )

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    require(target < PRIOR_RECORD, "certified target must strictly beat PRIOR_RECORD")
    improvement = PRIOR_RECORD - target
    cert_sha = hashlib.sha256(cert_path.read_bytes()).hexdigest()
    script_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print("AST_AUDIT: PASS (zero float, zero math, zero assert)")
    print(
        f"GUARDS: PASS ({len(rows)} contiguous rows, {ctx['active_count']} active, "
        f"{len(laws)} laws, plan={ctx['plan_mode']}, tiny_B={format_decimal(ctx['B'], 10)} >= 1/2, "
        f"additive_C={ctx['c_add']} = {ctx['c_const']} + {ctx['extra']})"
    )
    print(
        f"PRICING: PASS ({len(rows)}/{len(rows)} whole + gap exact upper-bound certified "
        f"<= {target} = {format_decimal(target, 12)})"
    )
    print(
        f"IMPROVEMENT_VS_DU2026: {improvement} ({format_decimal(improvement, 12)} strictly below "
        f"{PRIOR_RECORD} = {format_decimal(PRIOR_RECORD, 10)})"
    )
    print(f"NEGATIVE_CONTROLS: {nc_pass}/{nc_total} rejected")
    print(f"SHA256_VERIFY: {script_sha}")
    print(f"SHA256_CERT:   {cert_sha}")
    print(f"ELAPSED_MS: {elapsed_ms}")


if __name__ == "__main__":
    main()
