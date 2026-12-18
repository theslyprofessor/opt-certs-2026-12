"""Exact rational verifier for C_95a <= 24405/19604 (Schrijver-Seymour-Winkler ring loading).

Pure Python standard library only. Zero float literals, zero float() calls,
zero assert statements. All arithmetic uses exact fractions.Fraction.
"""

from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import re
import time


EXPECTED_KEYS = {
    "quarter",
    "radius",
    "eta",
    "junction",
    "short",
    "long",
    "c0",
    "c_rec",
    "h_neg",
    "h_pos",
    "split_run",
    "anchor",
    "odd",
    "steps",
    "bound",
    "gain_over_live",
    "gain_over_pr1140",
}


class VerificationError(Exception):
    """Raised when any certificate check or negative control fails."""


def require(counts, name, condition):
    if not condition:
        raise VerificationError(name)
    counts[name] += 1


def fm_impossible(counts, name, rows):
    """Exact rational Fourier-Motzkin elimination on (coeffs, bound, strict) rows.

    Each row encodes sum_i coeff[i] * x_i <= bound (or < bound when strict is True).
    Scales by positive rationals and adds, preserving strictness whenever either
    summand is strict. Succeeds iff a contradictory constant row is derived.
    """
    while True:
        reduced = {}
        for coeff, bound, strict in rows:
            scale = next((abs(c) for c in coeff if c), None)
            if scale is None:
                if bound < 0 or (strict and bound == 0):
                    require(counts, name, True)
                    return
                continue
            key = tuple(F(c, scale) for c in coeff)
            val = (F(bound, scale), not strict)
            if key not in reduced or val < reduced[key]:
                reduced[key] = val
        if not reduced:
            raise VerificationError(name + " admits a counterexample")
        nvars = len(next(iter(reduced)))
        best_idx = 0
        best_prod = 10**18
        for idx in range(nvars):
            p = sum(1 for k in reduced if k[idx] > 0)
            n = sum(1 for k in reduced if k[idx] < 0)
            if p * n < best_prod:
                best_prod = p * n
                best_idx = idx
        neg, pos, nxt = [], [], []
        for coeff, (bound, weak) in reduced.items():
            head = coeff[best_idx]
            tail = coeff[:best_idx] + coeff[best_idx + 1:]
            if head == 0:
                nxt.append((tail, bound, not weak))
            elif head > 0:
                pos.append((head, tail, bound, weak))
            else:
                neg.append((-head, tail, bound, weak))
        for (a, x, p, w), (b, y, q, v) in product(pos, neg):
            nxt.append(
                (
                    tuple(b * i + a * j for i, j in zip(x, y, strict=True)),
                    b * p + a * q,
                    not (w and v),
                )
            )
        rows = nxt


def fm_unsat_bool(constraints, vars_list):
    """Return True iff the conjunction of linear constraints is unsatisfiable."""
    rows = []
    for lf, strict in constraints:
        coeffs = tuple(lf.get(v, F(0)) for v in vars_list)
        bound = -lf.get(None, F(0))
        rows.append((coeffs, bound, strict))
    dummy = Counter()
    try:
        fm_impossible(dummy, "lra", rows)
        return True
    except VerificationError:
        return False


def verify_descent(counts, H, M, short, long_th):
    """Verify all 99 descent classification contradictions via exact FM elimination."""
    retained_margin = F(41, 10)
    for mode, j, sign, large in product(range(4), range(-3, 4), (-1, 1), (False, True)):
        if j == sign * int(large) - int(sign < 0):
            continue
        delta = (F(0), -short, long_th, long_th)[mode]
        lo, margin = (
            (F(0), F(0)),
            (-short, -short),
            (retained_margin, retained_margin),
            (-retained_margin, F(0)),
        )[mode]
        rows = [
            ((F(0), F(-1)), -H - (F(9) if mode == 1 else F(0)), mode == 1),
            ((F(-1), F(0)), -lo, mode != 3),
            ((F(1), F(-1)), -margin, True),
            ((-sign, -sign * j), -M, True),
            ((sign, sign * j), 2 * H - M, True),
        ]
        if mode == 3:
            rows.append(((F(1), F(0)), F(0), True))
            if j != -1:
                continue
        if large:
            rows.append(((-sign, 1 - sign * j), -delta, True))
        else:
            rows.append(((sign, sign * j - 1), delta, False))
        if mode == 1:
            options = (
                [((F(1), F(-1)), -short, True), ((F(1), F(j)), H, False)]
                if sign == 1
                else [((F(-1), F(0)), -short, True), ((F(-1), F(-j)), H, False)]
            )
            for option in options:
                fm_impossible(counts, "descent", rows + [option])
        else:
            fm_impossible(counts, "descent", rows)


def verify_antipodes(counts, Q, T, h_neg, h_pos):
    """Verify all 36 antipodal row-exit systems are infeasible via exact FM elimination."""
    H = 2 * Q
    gamma = Q - T / 2
    for ci, cj, chi, side in product(range(3), range(3), range(2), (-1, 1)):
        m = ci - cj - 2 * (1 - chi)
        sg = 2 * chi - 1
        h = h_neg if side < 0 else h_pos
        rows = [
            ((F(0), F(0), F(0), F(0), F(1)), F(20) if side < 0 else F(18), False),
            ((F(0), F(0), F(0), F(0), F(-1)), F(0), False),
            ((F(0), F(0), F(1), F(-1), F(-1)), H, False),
            ((F(0), F(0), F(-1), F(1), F(-1)), H, False),
            ((F(0), F(0), F(-1), F(1), F(-m)), m * H - Q + 8, False),
            ((F(0), F(0), F(1), F(-1), F(m - 1)), Q + 8 - m * H, False),
            ((F(sg), F(-sg), F(0), F(0), F(0)), 6 - Q, True),
            ((F(-sg), F(sg), F(0), F(0), F(0)), 4 * Q - gamma, True),
        ]
        for idx, count in enumerate((ci, cj)):
            for sign in (1, -1):
                row = [F(0)] * 5
                row[idx] = F(sign)
                rows.append((tuple(row), H, False))
            for low in (0, 1):
                sign = -1 if count + low >= 2 else 1
                row = [F(0)] * 5
                row[idx] = F(sign)
                row[idx + 2] = F(-sign)
                row[4] = F(sign * low * side)
                rows.append((tuple(row), -h - sign * low * H, True))
        if ci == 0 and cj == 0:
            rows.append(((F(0), F(1), F(0), F(0), F(0)), -Q - 6, True))
        if ci == 2 and cj == 2:
            rows.append(((F(-1), F(0), F(0), F(0), F(0)), -Q - 6, True))
        fm_impossible(counts, "antipodes", rows)


def replay_certificate(data):
    """Replay every finite arithmetic check in exact Fraction arithmetic."""
    counts = Counter()
    require(counts, "schema", set(data) == EXPECTED_KEYS)

    Q = F(data["quarter"])
    T = F(data["radius"])
    eta = F(data["eta"])
    junction = F(data["junction"])
    short = F(data["short"])
    long_th = F(data["long"])
    c0 = F(data["c0"])
    c_rec = F(data["c_rec"])
    h_neg = F(data["h_neg"])
    h_pos = F(data["h_pos"])
    split_run = data["split_run"]
    bound = F(data["bound"])
    gain_live = F(data["gain_over_live"])
    gain_pr1140 = F(data["gain_over_pr1140"])

    H = 2 * Q
    N = 4 * Q
    q = Q - 4
    M = Q - 12
    a = Q - 2
    gamma = Q - T / 2

    live_ub = F(249, 200)
    pr1140_ub = F(24895, 19996)

    require(counts, "ratio", (N + Q - 1) / N == bound < pr1140_ub < live_ub)
    require(counts, "ratio", live_ub - bound == gain_live > 0)
    require(counts, "ratio", pr1140_ub - bound == gain_pr1140 > 0)

    require(counts, "strip", T > 40 and T + 2 * gamma == H)
    require(counts, "strip", Q - 4 - T > 0 and H - (Q - 4 - T) <= H - T + q - 6)
    require(counts, "strip", (Q + 2) / 2 + 2 < Q - 10 and 4 + T < Q)
    require(counts, "strip", junction == 20 - eta and 0 < eta < 1)

    # Odd cycles (47 edges each, exact equal step delta = q / 23)
    n = data["odd"]
    require(counts, "cycles", type(n) is int and 2 * n + 1 == 47 and 0 < q / n <= 2)
    cycle = [F(2), a]
    for j in range(n):
        cycle.extend([a - (j + 1) * q / n - Q, a - (j + 1) * q / n])
    for path in (cycle, [-x for x in reversed(cycle)]):
        require(counts, "cycles", path[0] == path[-1] and all(2 <= abs(x) <= a for x in path))
        diffs = [y - x for x, y in zip(path, path[1:])]
        require(counts, "cycles", diffs.count(q) == 1 and sum(x % H for x in diffs) == 46 * Q)
        for x, y in zip(path, path[1:]):
            require(counts, "cycles", y - x == q or (x * y < 0 and Q <= abs(x - y) <= Q + 2))

    # Moving anchors with zero overrun: q + 4*A(T) < W(T)
    anchor_raw = data["anchor"]
    require(counts, "anchors", len(anchor_raw) == 3 and all(type(x) is int for x in anchor_raw))
    left_int, right_int, rad_int = anchor_raw
    left_edge = F(left_int, 100)
    right_edge = F(right_int, 100)
    rad = F(rad_int, 100)
    step = F(1, 100)
    d_max = rad - step / 2

    require(counts, "anchors", left_edge <= right_edge)
    require(counts, "anchors", 0 <= left_edge - 2 <= rad)
    require(counts, "anchors", 0 <= a + 1 - right_edge <= rad)
    require(counts, "anchors", 0 <= a - left_edge <= rad)
    require(counts, "anchors", 0 <= right_edge - 3 <= rad)
    require(counts, "anchors", 2 * rad + step + 2 * T + 12 < H + T)
    require(counts, "anchors", 2 * (rad - (d_max - 1)) + 6 < 16)
    require(counts, "anchors", 40 + 2 * T + 16 < H + T)

    el_fg = q - (d_max - 1)
    el_gf = q - (d_max + 1)
    outer_max = el_fg + (right_edge - left_edge) + 1

    for k in (F(0), T):
        W = H + k
        A = k / 2 + 3
        b = k / 2 + 8
        require(counts, "anchors", rad + A < W / 2)
        require(counts, "anchors", q + 4 * A < W)
        require(counts, "anchors", q + 2 * b == W - M)
        require(counts, "orientation", 2 * b < 2 * M and c0 + F(1, 10) < M)
        require(counts, "orientation", 2 * b < M + 21 and k + 8 < M + F(121, 10))
        require(counts, "orientation", W - 3 * Q + 12 < long_th)
        require(counts, "orientation", W / 2 - k - junction == M - b + eta)
        require(counts, "orientation", q + 1 + 3 * A - W / 2 <= k + 8)
        for v_val in (
            el_fg + 2 + 2 * b + k / 2,
            max(F(27), el_fg + 8) + k + b,
            el_gf + k + 10 + b,
            outer_max + 3 * A,
        ):
            require(counts, "rise", v_val - M < W / 2)

    # Junction sharpness and recovery threshold
    require(counts, "orientation", M + eta < q - 4 - 3 * eta)
    require(counts, "orientation", M - 4 + 5 * eta < c_rec < q - 4 - 3 * eta)
    require(counts, "orientation", c_rec < q - 6 and c_rec < Q + 2)
    require(counts, "orientation", 2 * (c0 - 8) > Q)
    require(counts, "orientation", 2 * (T + 8 + F(121, 10)) < H + (c0 - 8))
    require(counts, "orientation", 2 * q - F(121, 10) > (T + 8) + F(121, 10))
    require(counts, "orientation", 40 - M < short < 9)
    require(counts, "orientation", 38 - short + F(1, 10) < M and F(351, 10) < M)
    require(counts, "orientation", Q > T + 6 and long_th <= T + 6 and long_th < M)

    # Inset and intermediate heights (both classical Q-12 + Q-13 and sharper 2*(Q-12))
    require(counts, "inset", Q + 24 < (Q - 12) + (Q - 13) and 3 * Q - 27 > H + 20)
    for f_val in (F(2, 3), F(2)):
        r_val = 2 - f_val
        require(counts, "inset", 4 + 2 * max(f_val, r_val) <= 7 + f_val / 2)
        require(counts, "inset", 4 * f_val + r_val <= 8 and 2 * f_val <= 2 + f_val)
        require(counts, "inset", 17 + f_val / 2 <= 18 and 17 + f_val / 2 + r_val <= 21 - f_val)

    # Winding grid (48 labels, symmetric 23-step half-grid, step lengths in [1, 2])
    steps_raw = data["steps"]
    require(
        counts,
        "grid",
        len(steps_raw) == n and all(type(x) is int and 100 <= x <= 200 for x in steps_raw),
    )
    require(counts, "grid", type(split_run) is int and 1 <= split_run <= 23)
    half = [F(2)]
    for x in steps_raw:
        half.append(half[-1] + F(x, 100))
    require(counts, "grid", half[-1] == a and steps_raw == steps_raw[::-1])
    grid = [x - Q for x in half] + half

    def g(i):
        return grid[i % 48] + (i // 48) * H

    max_run = max(split_run, 24 - split_run)
    for i in range(48):
        require(counts, "grid", g(i + 24) - g(i) == Q and g(i + 48) - g(i) == H)
        require(counts, "grid", g(i + 23) - g(i) >= Q - 2 or g(i + 23) - g(i) == q)
        require(counts, "grid", g(i + max_run) - g(i) <= 2 * max_run + 2)
        for j in range(24, 46):
            require(counts, "grid", Q <= g(i + j) - g(i) <= H)
        t, v_pt = grid[i], grid[(i + 1) % 48]
        s, u_pt = grid[(i + 24) % 48], grid[(i + 25) % 48]
        if t * v_pt > 0:
            S = max(abs(s), abs(u_pt))
            require(counts, "grid", S == a or 4 <= S <= Q - 4)
            require(counts, "grid", min(abs(s), abs(u_pt)) >= 6 or max(abs(s), abs(u_pt)) <= 6)
            if 5 <= S <= Q - 4:
                require(
                    counts,
                    "grid",
                    4 <= min(abs(t), abs(v_pt)) <= max(abs(t), abs(v_pt)) <= a - 2,
                )
            if 19 < S < 21:
                require(counts, "grid", abs(v_pt - t) == 2)
        else:
            require(counts, "grid", abs(t) == abs(v_pt) and abs(t) in (2, a))

    # Row exit tests and boundary trials
    require(counts, "tests", T + 14 < 2 * gamma and T + junction < 2 * (Q - 19) and gamma > 27)
    require(counts, "tests", 20 + junction < Q - 10 and 18 + junction < M)
    require(counts, "tests", Q - 18 > h_neg > 30 and Q - 20 > h_pos > 28)

    min_d = F(1000)
    max_d = F(0)
    for f_val in (F(0), F(2)):
        r_val = 2 - f_val
        for B, P_cost, lo, hi in [
            (F(12), F(18), F(-4), F(4)),
            (18 + r_val, F(20), F(0), F(2)),
            (12 + r_val, F(19), F(-4), F(4)),
            (18 + r_val, F(21), F(2), F(4)),
        ]:
            require(counts, "tests", B + f_val - P_cost <= lo and hi <= P_cost - 4)
        require(counts, "tests", 34 + f_val <= 40 - 2 * f_val and 17 + f_val / 2 + r_val <= 19)
        require(counts, "tests", 21 - f_val - 17 >= f_val and 8 + f_val + 9 <= 19)
        for shift in (F(28), F(32)):
            for x in (F(-19), -17 - r_val, H - 17 - 2 * f_val, H - 17 - f_val):
                d_val = abs(x - shift)
                if d_val < min_d:
                    min_d = d_val
                if d_val > max_d:
                    max_d = d_val
    price = min(min_d - 2, H - 2 - max_d)
    require(counts, "trials", price >= 43 and H - price < 17 + price and 19 < price)

    # Terminal exit with symmetric split_run + (24 - split_run) partition
    half_spread = max_run + 1
    gap_run = Q - half_spread - 2
    require(counts, "terminal", Q - 20 > gamma and Q + 2 < 2 * gamma)
    require(counts, "terminal", 2 * gap_run > T + junction and T + junction < 60)
    require(counts, "terminal", gap_run > 30 and H + T < N - Q)

    # Exact Fourier-Motzkin infeasibility proofs
    verify_descent(counts, H, M, short, long_th)
    verify_antipodes(counts, Q, T, h_neg, h_pos)
    return counts, bound, gain_live, gain_pr1140


# --- Exact rational QF_LRA checker for lra_implications.smt2 ---

def _tokenize(text):
    text = re.sub(r";[^\n]*", "", text)
    return re.findall(r"\(|\)|[^\s()]+", text)


def _parse_sexprs(tokens):
    pos = 0

    def parse():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            lst = []
            while tokens[pos] != ")":
                lst.append(parse())
            pos += 1
            return lst
        return tok

    out = []
    while pos < len(tokens):
        out.append(parse())
    return out


def _lin_add(a, b, sign=1):
    res = dict(a)
    for k, v in b.items():
        res[k] = res.get(k, F(0)) + sign * v
    return {k: v for k, v in res.items() if v != 0 or k is None}


def _lin_scale(a, c):
    return {k: v * c for k, v in a.items() if v * c != 0 or k is None}


def _eval_expr(expr, env):
    if isinstance(expr, str):
        if expr in env:
            val = env[expr]
            if isinstance(val, tuple) and val[0] == "LET_AST":
                return _eval_expr(val[1], val[2])
            return val
        if re.fullmatch(r"\d+", expr):
            return [([], {None: F(int(expr))})]
        return [([], {expr: F(1), None: F(0)})]
    op = expr[0]
    if op == "let":
        new_env = dict(env)
        for name, val in expr[1]:
            new_env[name] = ("LET_AST", val, env)
        return _eval_expr(expr[2], new_env)
    if op == "+":
        acc = [([], {None: F(0)})]
        for arg in expr[1:]:
            sub = _eval_expr(arg, env)
            acc = [(c1 + c2, _lin_add(l1, l2, 1)) for c1, l1 in acc for c2, l2 in sub]
        return acc
    if op == "-":
        if len(expr) == 2:
            return [(c, _lin_scale(l, F(-1))) for c, l in _eval_expr(expr[1], env)]
        acc = _eval_expr(expr[1], env)
        for arg in expr[2:]:
            sub = _eval_expr(arg, env)
            acc = [(c1 + c2, _lin_add(l1, l2, -1)) for c1, l1 in acc for c2, l2 in sub]
        return acc
    if op == "*":
        acc = _eval_expr(expr[1], env)
        for arg in expr[2:]:
            sub = _eval_expr(arg, env)
            nxt = []
            for c1, l1 in acc:
                for c2, l2 in sub:
                    if len(l1) == 1 and None in l1:
                        nxt.append((c1 + c2, _lin_scale(l2, l1[None])))
                    elif len(l2) == 1 and None in l2:
                        nxt.append((c1 + c2, _lin_scale(l1, l2[None])))
                    else:
                        raise VerificationError("nonlinear multiplication in LRA")
            acc = nxt
        return acc
    if op == "/":
        num = _eval_expr(expr[1], env)
        den = _eval_expr(expr[2], env)
        res = []
        for c1, l1 in num:
            for c2, l2 in den:
                if len(l2) == 1 and None in l2:
                    res.append((c1 + c2, _lin_scale(l1, F(1) / l2[None])))
                else:
                    raise VerificationError("nonlinear division in LRA")
        return res
    if op == "ite":
        ct = _eval_bool(expr[1], env, negate=False)
        cf = _eval_bool(expr[1], env, negate=True)
        tb = _eval_expr(expr[2], env)
        eb = _eval_expr(expr[3], env)
        return [(a + c, l) for a in ct for c, l in tb] + [
            (a + c, l) for a in cf for c, l in eb
        ]
    raise VerificationError("unknown expr op: " + str(op))


def _eval_bool(expr, env, negate=False):
    if isinstance(expr, str) and expr in env:
        val = env[expr]
        if isinstance(val, tuple) and val[0] == "LET_AST":
            return _eval_bool(val[1], val[2], negate=negate)
    op = expr[0]
    if op == "let":
        new_env = dict(env)
        for name, val in expr[1]:
            new_env[name] = ("LET_AST", val, env)
        return _eval_bool(expr[2], new_env, negate=negate)
    if op == "not":
        return _eval_bool(expr[1], env, negate=not negate)
    if (op == "and" and not negate) or (op == "or" and negate):
        acc = [[]]
        for arg in expr[1:]:
            sub = _eval_bool(arg, env, negate=negate)
            acc = [a + b for a in acc for b in sub]
        return acc
    if (op == "or" and not negate) or (op == "and" and negate):
        res = []
        for arg in expr[1:]:
            res.extend(_eval_bool(arg, env, negate=negate))
        return res
    if op in ("<", "<=", ">", ">=", "="):
        lhs = _eval_expr(expr[1], env)
        rhs = _eval_expr(expr[2], env)
        res = []
        for c1, l1 in lhs:
            for c2, l2 in rhs:
                diff = _lin_add(l1, l2, -1)
                base = c1 + c2
                if op == "<":
                    res.append(
                        base + ([(diff, True)] if not negate else [(_lin_scale(diff, F(-1)), False)])
                    )
                elif op == "<=":
                    res.append(
                        base + ([(diff, False)] if not negate else [(_lin_scale(diff, F(-1)), True)])
                    )
                elif op == ">":
                    res.append(
                        base + ([(_lin_scale(diff, F(-1)), True)] if not negate else [(diff, False)])
                    )
                elif op == ">=":
                    res.append(
                        base + ([(_lin_scale(diff, F(-1)), False)] if not negate else [(diff, True)])
                    )
                elif op == "=":
                    if not negate:
                        res.append(base + [(diff, False), (_lin_scale(diff, F(-1)), False)])
                    else:
                        res.append(base + [(diff, True)])
                        res.append(base + [(_lin_scale(diff, F(-1)), True)])
        return res
    raise VerificationError("unknown bool op: " + str(op))


def verify_lra_file(smt_path):
    """Verify all 45 negated LRA proof implications in smt_path are UNSAT."""
    text = smt_path.read_text(encoding="utf-8")
    blocks = text.split("(pop 1)")
    verified = 0
    for idx, block in enumerate(blocks):
        block = block.strip()
        if not block or "(check-sat)" not in block:
            continue
        lines = [line for line in block.splitlines() if line.startswith("; ")]
        name = lines[-1][2:] if lines else f"block_{idx}"
        sexprs = _parse_sexprs(_tokenize(block))
        vars_list = []
        asserts = []
        for s in sexprs:
            if s[0] == "declare-fun":
                vars_list.append(s[1])
            elif s[0] == "assert":
                asserts.append(s[1])
        branches = [[]]
        for item in asserts:
            sub = _eval_bool(item, {}, negate=False)
            nxt = []
            for br in branches:
                for sb in sub:
                    cand = br + sb
                    if not fm_unsat_bool(cand, vars_list):
                        nxt.append(cand)
            branches = nxt
            if not branches:
                break
        if branches:
            raise VerificationError("LRA implication satisfiable: " + name)
        verified += 1
    if verified != 45:
        raise VerificationError(f"expected 45 LRA implications, found {verified}")
    return verified


def planted_mutants(data):
    """20 planted-error negative controls spanning every major proof subsystem."""
    mutations = [
        ("quarter", "4999/100"),
        ("quarter", "4899/100"),
        ("radius", "40"),
        ("radius", "42"),
        ("eta", "1"),
        ("eta", "1/5"),
        ("junction", "3803/200"),
        ("junction", "19"),
        ("short", "1"),
        ("short", "10"),
        ("long", "3"),
        ("long", "5"),
        ("c_rec", "37"),
        ("c_rec", "39"),
        ("split_run", 20),
        ("anchor", [2480, 2521, 2295]),
        ("anchor", [2481, 2521, 2280]),
        ("steps", [200] * 23),
        ("steps", [101] + [200] * 22),
        ("bound", "24404/19604"),
    ]
    for key, value in mutations:
        altered = deepcopy(data)
        altered[key] = value
        yield key, value, altered


def main():
    t0 = time.monotonic()
    here = Path(__file__).resolve().parent
    data = json.loads((here / "certificate.json").read_text(encoding="utf-8"))

    counts, bound, gain_live, gain_pr1140 = replay_certificate(data)
    lra_count = verify_lra_file(here / "lra_implications.smt2")

    rejected = []
    for key, value, mutant in planted_mutants(data):
        try:
            replay_certificate(mutant)
        except VerificationError as err:
            rejected.append((key, value, str(err)))
        else:
            raise VerificationError(f"undetected planted mutation: {key}={value}")

    if len(rejected) != 20:
        raise VerificationError(f"expected 20 rejected mutants, got {len(rejected)}")

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(f"VERIFIED: C_95a <= {bound}")
    print(f"  vs live 249/200:         gain = {gain_live}")
    print(f"  vs PR #1140 24895/19996: gain = {gain_pr1140}")
    print(f"  arithmetic checks:       {sum(counts.values())} ({dict(sorted(counts.items()))})")
    print(f"  LRA implications UNSAT:  {lra_count}/45")
    print(f"  negative controls:       {len(rejected)}/20 rejected")
    print(f"  elapsed_ms:              {elapsed_ms}")


if __name__ == "__main__":
    main()
