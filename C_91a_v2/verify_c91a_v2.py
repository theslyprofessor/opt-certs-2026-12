#!/usr/bin/env python3
"""
Standalone zero-float exact verifier for C_91a (Average edit distance between two random binary strings):
  C_91a > 2750379154630848 / 10^16 = 0.2750379154630848*

Pure Python 3 stdlib ONLY (int + Fraction; zero float literals, zero float() calls,
zero math/cmath/random/decimal/numpy imports, zero raw int-literal '/', zero assert statements).

Mathematical construction:
  - Inherits [Xu2026-91a]'s certified (W_x, W_y, H) = (6, 6, 6) finite alignment frontier
    automaton (986,095,236 states, 3,805,187,809 arcs, b = 48), with exact rational
    parameters x = 109503325911791 / 10^14, t = 51676780790085 / 10^14, and certified
    row-contraction factor
      theta = 1 - 426809861160027173 / (553133532799 * 2^48)
            = 155693247835671540548778971 / 155693248262481401708806144.
  - Certifies a new exact integer gap-rate inequality on the deeper complement-quotiented
    canonical alignment frontier automaton G_{(4,4,4)} (W_x = W_y = H = 4; 1,667,660
    normalized states, 6,442,417 directed arcs, 8 even Walsh supports per input stream,
    B_1 = 2^34, strictly positive 32-bit integer potential V^{(1)} loaded from cert_g444.zlib,
    0 row violations, full transition closure verified from root (0, 0)).
  - Eliminates E[g_n] exactly via two-variable Jensen elimination with rigorous exact
    rational atanh log enclosures, strictly beating:
      (a) [Xu2026-91a] published bound         : 0.27503791
      (b) [Xu2026-91a] contraction (L >= n)    : 0.275037915252524819...
      (c) [Xu2026-91a] longer paths (L>=65n/64): 0.275037915317408342...
      (d) [Tir2026-91a] G_(3,3,3) live record  : 0.2750379154435 (unrounded ...5443512943)
      (e) PR #1054 (tuned G_(3,3,3))           : 0.27503791544353459
"""

import ast
from collections import deque
from fractions import Fraction as Q
import hashlib
from pathlib import Path
import struct
import time
import zlib

# --- [Xu2026-91a] certified G_{(6,6,6)} parameters (certificate66.json) ---
XU_SCALE = 10**14
XU_X = Q(109503325911791, XU_SCALE)
XU_T = Q(51676780790085, XU_SCALE)
XU_B = 1 << 48
XU_MIN_RATIO_V = 553133532799
XU_MIN_RATIO_SLACK = 426809861160027173
XU_THETA = Q(1) - Q(XU_MIN_RATIO_SLACK, XU_B * XU_MIN_RATIO_V)
XU_THETA_EXACT_REF = Q(155693247835671540548778971, 155693248262481401708806144)

# --- Reference baselines and new claimed lower bound ---
XU_PUB_LB = Q(27503791, 10**8)
TIR_LIVE_LB = Q(2750379154435, 10**13)
PR1054_LB = Q(27503791544353459, 10**17)
CLAIMED_LB = Q(2750379154630848, 10**16)  # 0.2750379154630848

# --- G_{(4,4,4)} gap-rate certificate parameters ---
B1_BITS = 34
B1 = 1 << B1_BITS
GAP_SCALE = 10**8
GAP_X = Q(110733665, GAP_SCALE)
GAP_T = Q(52866850, GAP_SCALE)
GAP_Y = Q(75420172, GAP_SCALE)
GAP_U = Q(99730715, GAP_SCALE)
GAP_ZX = (
    Q(102702482, GAP_SCALE),
    Q(101409715, GAP_SCALE),
    Q(100619950, GAP_SCALE),
    Q(100180608, GAP_SCALE),
    Q(100366669, GAP_SCALE),
    Q(99941152, GAP_SCALE),
    Q(100134280, GAP_SCALE),
    Q(99937760, GAP_SCALE),
)
GAP_ZY = (
    Q(102694507, GAP_SCALE),
    Q(101393555, GAP_SCALE),
    Q(100619524, GAP_SCALE),
    Q(100177262, GAP_SCALE),
    Q(100370520, GAP_SCALE),
    Q(99939871, GAP_SCALE),
    Q(100133262, GAP_SCALE),
    Q(99936660, GAP_SCALE),
)

CERT_FILENAME = "cert_g444.zlib"
CERT_ZLIB_SHA256 = "39cc15b980e8253b59c376c0b326afc7cdcfd5f5a71d43724395a3a633f038b5"
CERT_RAW_SHA256 = "c5c3bfb33798dabcd28ecf005ad9e8e8324df73cd2a2e67ee7b6198139e2283d"
EXPECTED_STATES = 1667660
EXPECTED_EDGES = 6442417

INF = 1000000
ALL_COLS = (
    (0, 0, 0),
    (0, 1, 1),
    (1, 0, 1),
    (1, 1, 0),
    (2, 0, -1),
    (2, 1, -1),
    (3, -1, 0),
    (3, -1, 1),
)
MASKS_H4 = (3, 5, 9, 15, 17, 23, 27, 29)
MAXJ_H4 = (1, 2, 3, 3, 4, 4, 4, 4)

BANNED_MODULES = frozenset({
    "math", "cmath", "numpy", "scipy", "mpmath", "decimal",
    "statistics", "random", "torch", "jax", "tensorflow", "numba",
})
BANNED_CALLS = frozenset({"float", "complex", "round", "N"})
BANNED_ATTRS = frozenset({
    "evalf", "n", "as_float", "to_float", "float64", "float32", "float16",
    "log", "log2", "log10", "exp", "sqrt", "sin", "cos", "tan", "asin", "acos", "atan", "atan2",
})


def _is_int_lit(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return True
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return _is_int_lit(node.operand)
    return False


def check_self_ast():
    """Verify this script has zero floats, zero forbidden imports/calls, zero raw int '/', zero asserts."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError("AST audit failed: ast.Assert found")
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise RuntimeError(f"AST audit failed: non-exact numeric literal {node.value!r}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".", 1)[0]
                if root in BANNED_MODULES:
                    raise RuntimeError(f"AST audit failed: forbidden import {alias.name}")
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".", 1)[0]
            if root in BANNED_MODULES:
                raise RuntimeError(f"AST audit failed: forbidden import from {node.module}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in BANNED_CALLS:
                raise RuntimeError(f"AST audit failed: forbidden call {node.func.id}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in BANNED_ATTRS:
                raise RuntimeError(f"AST audit failed: forbidden method .{node.func.attr}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if _is_int_lit(node.left) or _is_int_lit(node.right):
                raise RuntimeError("AST audit failed: raw '/' with integer literal")


def log_interval(x, n_terms=40):
    """Rigorous exact Fraction enclosure [lo, hi] for ln(x), x > 0, via atanh."""
    if x <= 0:
        raise ValueError("log argument must be positive")
    one = Q(1)
    two = Q(2)
    v = (x - one) / (x + one)
    v2 = v * v
    s = Q(0)
    vp = v
    for j in range(n_terms):
        s += two * vp / Q(2 * j + 1)
        vp *= v2
    abs_vp = -vp if vp < 0 else vp
    rem = two * abs_vp / (Q(2 * n_terms + 1) * (one - v2))
    return s - rem, s + rem


def step_side_g4(st, side_id, op, bx, by):
    """Single-side transition of Xu's (4,4,4) frontier automaton (exact factorization)."""
    K, R, b, f0, f1, f2, f3 = st
    f = (f0, f1, f2, f3)
    own_b = bx if side_id == 0 else by
    opp_b = by if side_id == 0 else bx
    same_gap = (op == 2) if side_id == 0 else (op == 3)

    if op <= 1:
        e = op
        g = [INF, INF, INF, INF, INF]
        for r in (4, 3, 2, 1):
            if r <= K:
                mr = 0 if ((b >> (r - 1)) & 1) == opp_b else 1
                base = -1 if r <= R else f[r - 1]
                ar = INF if base >= INF else 2 * (mr - e) + base
            else:
                ar = INF
            if r == 1:
                br = 4 - 2 * e
            elif r == R + 1:
                br = (3 if side_id == 1 else 4) - 2 * e
            else:
                fm1 = f[r - 2]
                br = INF if fm1 >= INF else 4 - 2 * e + fm1
            v = ar if ar < br else br
            if g[r] < v:
                v = g[r]
            g[r - 1] = v
        if g[0] < 0:
            return None
        nK = K + 1 if K < 4 else 4
        nb = ((b << 1) | own_b) & 15
        return (nK, 0, nb, g[0], g[1], g[2], g[3])
    elif same_gap:
        nR = R + 1 if R < 4 else 4
        nK = K + 1 if K < 4 else 4
        nb = ((b << 1) | own_b) & 15
        nf0 = INF
        nf1 = f[0] if nR < 2 else INF
        nf2 = f[1] if nR < 3 else INF
        nf3 = f[2] if nR < 4 else INF
        return (nK, nR, nb, nf0, nf1, nf2, nf3)
    else:
        if R > 0:
            return None
        g = [INF, INF, INF, INF, INF, INF]
        for r in (4, 3, 2, 1, 0):
            t1 = INF if r == 0 else f[r - 1]
            if r + 1 <= K and f[r] < INF:
                mrp1 = 0 if ((b >> r) & 1) == opp_b else 1
                t2 = f[r] + 2 * mrp1 - 4
            else:
                t2 = INF
            v = t1 if t1 < t2 else t2
            if g[r + 1] < v:
                v = g[r + 1]
            g[r] = v
        if g[0] < 0:
            return None
        return (K, 0, b, g[1], g[2], g[3], g[4])


def _walsh_mask_h4(K, b, bit):
    if bit < 0:
        return 0
    bits = (b << 1) | bit
    mval = 0
    for k in range(8):
        if K >= MAXJ_H4[k]:
            sgn = 2 if ((bits & MASKS_H4[k]).bit_count() & 1) else 1
            mval |= sgn << (2 * k)
    return mval


def build_side_automaton(side_id):
    """Build exact single-side frontier automaton for W = H = 4 from root."""
    root = (0, 0, 0, INF, INF, INF, INF)
    idx = {root: 0}
    states = [root]
    trans = []
    wmasks = []
    q = deque([0])
    while q:
        u = q.popleft()
        st = states[u]
        K, _, b, _, _, _, _ = st
        row = [-1] * 8
        wrow = [0] * 8
        for c, (op, bx, by) in enumerate(ALL_COLS):
            ns = step_side_g4(st, side_id, op, bx, by)
            if ns is None:
                continue
            v = idx.get(ns)
            if v is None:
                v = len(states)
                idx[ns] = v
                states.append(ns)
                q.append(v)
            row[c] = v
            bit = bx if side_id == 0 else by
            wrow[c] = _walsh_mask_h4(K, b, bit)
        trans.append(tuple(row))
        wmasks.append(tuple(wrow))

    n = len(states)
    comp = [0] * n
    hb = [0] * n
    fb = [0] * n
    for i, (K, R, b, f0, f1, f2, f3) in enumerate(states):
        hb[i] = 1 if K > 0 else 0
        fb[i] = b & 1
        cb = b ^ ((1 << K) - 1)
        comp[i] = idx[(K, R, cb, f0, f1, f2, f3)]
    return states, trans, wmasks, comp, hb, fb


def build_factored_g4():
    """Construct factored G_{(4,4,4)} transition tables and Walsh mask indices from scratch."""
    s0, tr0, wm0, comp0, hb0, fb0 = build_side_automaton(0)
    s1, tr1, wm1, comp1, hb1, fb1 = build_side_automaton(1)

    norm0_map = [-1] * len(s0)
    norm0_states = []
    for i, st in enumerate(s0):
        if st[0] == 0 or (st[2] & 1) == 0:
            norm0_map[i] = len(norm0_states)
            norm0_states.append(i)
    n0_norm = len(norm0_states)
    n1 = len(s1)

    # Index distinct mx and my Walsh masks
    mx_map = {}
    mx_list = []
    for u0_raw in norm0_states:
        for c in range(8):
            if tr0[u0_raw][c] >= 0:
                m = wm0[u0_raw][c]
                if m not in mx_map:
                    mx_map[m] = len(mx_list)
                    mx_list.append(m)

    my_map = {0: 0}
    my_list = [0]
    for u1 in range(n1):
        for c in range(8):
            if tr1[u1][c] >= 0:
                m = wm1[u1][c]
                if m not in my_map:
                    my_map[m] = len(my_list)
                    my_list.append(m)

    # Per-u0_norm active column list: (c, op, nv0_norm, fl_mode, mx_id)
    act0 = []
    for u0_raw in norm0_states:
        row = tr0[u0_raw]
        wrow = wm0[u0_raw]
        items = []
        for c in range(8):
            v0 = row[c]
            if v0 >= 0:
                op = ALL_COLS[c][0]
                mx_id = mx_map[wrow[c]]
                if hb0[v0]:
                    fl = fb0[v0]
                    nv0 = comp0[v0] if fl else v0
                    items.append((c, op, norm0_map[nv0], fl, mx_id))
                else:
                    items.append((c, op, 0, 2, mx_id))
        act0.append(tuple(items))

    # Column-major side-1 transition tables for fl_mode in {0, 1, 2}
    tr1_0 = [tuple(tr1[u][c] for u in range(n1)) for c in range(8)]
    tr1_1 = [tuple(comp1[tr1[u][c]] if tr1[u][c] >= 0 else -1 for u in range(n1)) for c in range(8)]
    tr1_a = [
        tuple((comp1[tr1[u][c]] if fb1[tr1[u][c]] else tr1[u][c]) if tr1[u][c] >= 0 else -1 for u in range(n1))
        for c in range(8)
    ]
    my_id_by_c = [tuple(my_map[wm1[u][c]] if tr1[u][c] >= 0 else 0 for u in range(n1)) for c in range(8)]

    return {
        "s0": s0,
        "s1": s1,
        "norm0_states": norm0_states,
        "norm0_map": norm0_map,
        "n0_norm": n0_norm,
        "n1": n1,
        "act0": act0,
        "tr1_0": tr1_0,
        "tr1_1": tr1_1,
        "tr1_a": tr1_a,
        "mx_list": mx_list,
        "my_list": my_list,
        "my_id_by_c": my_id_by_c,
    }


def compute_exact_weight_table(mx_list, my_list, x1, t1, y1, u1, zx, zy):
    """Compute exact integer upper-rounded arc weights u_e = ceil(2^34 * w_e) using Fraction."""
    half = Q(1, 2)
    hx = x1 * half
    base = (
        hx * hx,
        hx * hx * t1,
        hx * t1 * y1 * u1,
        hx * t1 * y1 / u1,
    )
    # Precompute exact Fraction factor for each mx and my
    fx = []
    for m in mx_list:
        p = Q(1)
        for k in range(8):
            s = (m >> (2 * k)) & 3
            if s == 1:
                p *= zx[k]
            elif s == 2:
                p /= zx[k]
        fx.append(p)
    fy = []
    for m in my_list:
        p = Q(1)
        for k in range(8):
            s = (m >> (2 * k)) & 3
            if s == 1:
                p *= zy[k]
            elif s == 2:
                p /= zy[k]
        fy.append(p)

    # table[op][mx_id] = tuple of ceil(B1 * base[op] * fx[mx_id] * fy[my_id])
    # For op == 2 (del), my is always 0 -> store scalar int at index 0 as well
    table = []
    for op in range(4):
        bop = base[op]
        rows = []
        for fxi in fx:
            bx = bop * fxi
            if op == 2:
                # by = -1 -> my_id = 0 always
                w = bx * fy[0]
                ue = (B1 * w.numerator + w.denominator - 1) // w.denominator
                rows.append(ue)
            else:
                r = []
                for fyi in fy:
                    w = bx * fyi
                    r.append((B1 * w.numerator + w.denominator - 1) // w.denominator)
                rows.append(tuple(r))
        table.append(tuple(rows))
    return tuple(table)


def load_certificate(cert_path, expected_n0_norm, expected_n1):
    """Verify SHA-256 of cert_g444.zlib, decompress, and load strictly positive potential V_rows."""
    comp = Path(cert_path).read_bytes()
    h_comp = hashlib.sha256(comp).hexdigest()
    if h_comp != CERT_ZLIB_SHA256:
        raise RuntimeError(f"Certificate zlib SHA-256 mismatch: {h_comp}")
    raw = zlib.decompress(comp)
    h_raw = hashlib.sha256(raw).hexdigest()
    if h_raw != CERT_RAW_SHA256:
        raise RuntimeError(f"Certificate raw SHA-256 mismatch: {h_raw}")

    n_states, n0_norm, n1, bpv = struct.unpack_from("<IIII", raw, 0)
    if n0_norm != expected_n0_norm or n1 != expected_n1 or bpv != 4:
        raise RuntimeError(f"Certificate header mismatch: {(n_states, n0_norm, n1, bpv)}")

    V_rows = [[0] * n1 for _ in range(n0_norm)]
    groups = []
    offset = 16
    total = 0
    min_v = None
    max_v = 0
    for u0 in range(n0_norm):
        (cnt,) = struct.unpack_from("<H", raw, offset)
        offset += 2
        if cnt == 0:
            groups.append(())
            continue
        u1s = struct.unpack_from(f"<{cnt}H", raw, offset)
        offset += 2 * cnt
        vs = struct.unpack_from(f"<{cnt}I", raw, offset)
        offset += 4 * cnt
        row = V_rows[u0]
        prev_u1 = -1
        for u1, v in zip(u1s, vs):
            if u1 <= prev_u1 or u1 >= n1:
                raise RuntimeError(f"Certificate u1 ordering/bounds error at u0={u0}")
            if v <= 0:
                raise RuntimeError(f"Nonpositive potential V={v} at ({u0}, {u1})")
            prev_u1 = u1
            row[u1] = v
            if min_v is None or v < min_v:
                min_v = v
            if v > max_v:
                max_v = v
        groups.append(u1s)
        total += cnt

    if offset != len(raw) or total != n_states:
        raise RuntimeError(f"Certificate size/count mismatch: offset={offset}/{len(raw)}, total={total}/{n_states}")
    return V_rows, groups, total, min_v, max_v


def verify_gap_certificate(graph, V_rows, groups, x1, t1, y1, u1, zx, zy):
    """
    Verify:
      1. Root (0, 0) is in S (V_rows[0][0] > 0).
      2. Every state in S has V > 0.
      3. S is CLOSED under every surviving transition of G_{(4,4,4)} (V_rows[nv0][v1] > 0).
      4. Every state i in S satisfies strict integer inequality B1 * V_i - sum_{e: i->j} u_e V_j > 0.
    By induction on path length from (0, 0), every reachable state of G_{(4,4,4)} lies in S
    and satisfies T^{(1)} V^{(1)} < V^{(1)}.
    """
    if not (x1 > 1 and 0 < t1 < 1 and 0 < y1 < 1 and u1 > 0):
        return False, "gap parameters out of domain"
    if V_rows[0][0] <= 0:
        return False, "root (0, 0) has nonpositive potential"

    wtab = compute_exact_weight_table(graph["mx_list"], graph["my_list"], x1, t1, y1, u1, zx, zy)
    act0 = graph["act0"]
    tr1_0 = graph["tr1_0"]
    tr1_1 = graph["tr1_1"]
    tr1_a = graph["tr1_a"]
    my_id_by_c = graph["my_id_by_c"]

    edges_checked = 0
    states_checked = 0
    min_slack = None
    min_v = None
    max_v = 0

    for u0, u1_list in enumerate(groups):
        m = len(u1_list)
        if m == 0:
            continue
        v_self = V_rows[u0]
        rhs = [0] * m
        for c, op, nv0, fl, mx_id in act0[u0]:
            t1_arr = tr1_0[c] if fl == 0 else (tr1_1[c] if fl == 1 else tr1_a[c])
            v_dst = V_rows[nv0]
            if op == 2:
                w_const = wtab[2][mx_id]
                for idx_i, u1 in enumerate(u1_list):
                    v1 = t1_arr[u1]
                    if v1 >= 0:
                        vj = v_dst[v1]
                        if vj <= 0:
                            return False, f"closure/positivity failed from ({u0},{u1}) -> ({nv0},{v1})"
                        rhs[idx_i] += w_const * vj
                        edges_checked += 1
            else:
                w_lut = wtab[op][mx_id]
                my_arr = my_id_by_c[c]
                for idx_i, u1 in enumerate(u1_list):
                    v1 = t1_arr[u1]
                    if v1 >= 0:
                        vj = v_dst[v1]
                        if vj <= 0:
                            return False, f"closure/positivity failed from ({u0},{u1}) -> ({nv0},{v1})"
                        rhs[idx_i] += w_lut[my_arr[u1]] * vj
                        edges_checked += 1
        for idx_i, u1 in enumerate(u1_list):
            vi = v_self[u1]
            if vi <= 0:
                return False, f"nonpositive potential at ({u0},{u1})"
            if min_v is None or vi < min_v:
                min_v = vi
            if vi > max_v:
                max_v = vi
            sl = (vi << B1_BITS) - rhs[idx_i]
            if sl <= 0:
                return False, f"row inequality failed at ({u0},{u1}): slack={sl}"
            if min_slack is None or sl < min_slack:
                min_slack = sl
        states_checked += m

    return True, (states_checked, edges_checked, min_v, max_v, V_rows[0][0], min_slack)


def certify_bound(xu_x, xu_t, xu_theta, x1, t1, y1, claimed_lb, use_gap=True, fixed_gamma=None):
    """Certify C_91a > claimed_lb via exact rational atanh enclosures and Jensen elimination."""
    if not (xu_x > 1 and 0 < xu_t < 1 and 0 < xu_theta <= 1):
        return False, "Xu parameters out of domain"
    if use_gap and not (x1 > 1 and 0 < t1 < 1 and 0 < y1 < 1):
        return False, "gap parameters out of domain"

    lx_lo, lx_hi = log_interval(xu_x, 40)
    lt_lo, lt_hi = log_interval(xu_t, 40)
    lth_lo, lth_hi = log_interval(xu_theta, 40) if xu_theta < 1 else (Q(0), Q(0))

    two = Q(2)
    A_lo, A_hi = two * lx_lo, two * lx_hi
    B_lo, B_hi = -lt_hi, -lt_lo
    E_lo, E_hi = -lth_hi, -lth_lo

    if fixed_gamma is not None:
        one = Q(1)
        lb_lo = (A_lo + (one + fixed_gamma) * E_lo) / B_hi
        lb_hi = (A_hi + (one + fixed_gamma) * E_hi) / B_lo
    elif not use_gap:
        lb_lo = (A_lo + E_lo) / B_hi
        lb_hi = (A_hi + E_hi) / B_lo
    else:
        lx1_lo, lx1_hi = log_interval(x1, 40)
        lt1_lo, lt1_hi = log_interval(t1, 40)
        ly1_lo, ly1_hi = log_interval(y1, 40)
        A1_lo, A1_hi = two * lx1_lo, two * lx1_hi
        B1_lo, B1_hi = -lt1_hi, -lt1_lo
        D1_lo, D1_hi = -two * ly1_hi, -two * ly1_lo
        if not (A1_lo > 0 and B1_lo > 0 and D1_lo > 0 and E_lo > 0):
            return False, "sign check failed"

        # Exact weakened two-variable Jensen elimination:
        #   E[d_n] * B_hi  - E[g_n] * E_lo  >= n * (A_lo + E_lo) - C_0
        #   E[d_n] * B1_hi + E[g_n] * D1_hi >= n * A1_lo - C_1
        # Multiply second by alpha_lo = E_lo / D1_hi > 0 and add to cancel E[g_n] identically:
        alpha_lo = E_lo / D1_hi
        lb_lo = (A_lo + E_lo + alpha_lo * A1_lo) / (B_hi + alpha_lo * B1_hi)

        # Upper enclosure for diagnostic display only:
        alpha_hi = E_hi / D1_lo
        lb_hi = (A_hi + E_hi + alpha_hi * A1_hi) / (B_lo + alpha_hi * B1_lo)

    if lb_lo <= claimed_lb:
        return False, "certified lower bound does not strictly beat claimed_lb"
    return True, (lb_lo, lb_hi)


# --- Independent direct unfactored G_{(4,4,4)} step + Wagner-Fischer soundness audit ---

def step_g4_coupled(state, op, bx, by):
    """Independent unfactored transition of G_{(4,4,4)} directly matching [Xu2026-91a, Sec. 2]."""
    K0, K1, R0, R1, b0, b1, f00, f01, f02, f03, f10, f11, f12, f13 = state
    f0 = (f00, f01, f02, f03)
    f1 = (f10, f11, f12, f13)

    mx = _walsh_mask_h4(K0, b0, bx)
    my = _walsh_mask_h4(K1, b1, by)

    if op <= 1:
        e = op
        g0 = [INF, INF, INF, INF, INF]
        for r in (4, 3, 2, 1):
            if r <= K0:
                mr = 0 if ((b0 >> (r - 1)) & 1) == by else 1
                base = -1 if r <= R0 else f0[r - 1]
                ar = INF if base >= INF else 2 * (mr - e) + base
            else:
                ar = INF
            if r == 1 or r == R0 + 1:
                br = 4 - 2 * e
            else:
                fm1 = f0[r - 2]
                br = INF if fm1 >= INF else 4 - 2 * e + fm1
            v = ar if ar < br else br
            if g0[r] < v:
                v = g0[r]
            g0[r - 1] = v
        if g0[0] < 0:
            return None

        g1 = [INF, INF, INF, INF, INF]
        for r in (4, 3, 2, 1):
            if r <= K1:
                mr = 0 if ((b1 >> (r - 1)) & 1) == bx else 1
                base = -1 if r <= R1 else f1[r - 1]
                ar = INF if base >= INF else 2 * (mr - e) + base
            else:
                ar = INF
            if r == 1:
                br = 4 - 2 * e
            elif r == R1 + 1:
                br = 3 - 2 * e
            else:
                fm1 = f1[r - 2]
                br = INF if fm1 >= INF else 4 - 2 * e + fm1
            v = ar if ar < br else br
            if g1[r] < v:
                v = g1[r]
            g1[r - 1] = v
        if g1[0] < 0:
            return None

        nK0 = K0 + 1 if K0 < 4 else 4
        nK1 = K1 + 1 if K1 < 4 else 4
        nb0 = ((b0 << 1) | bx) & 15
        nb1 = ((b1 << 1) | by) & 15
        nR0 = 0
        nR1 = 0
        nf0 = (g0[0], g0[1], g0[2], g0[3])
        nf1 = (g1[0], g1[1], g1[2], g1[3])
    elif op == 2:
        if R1 > 0:
            return None
        g1 = [INF, INF, INF, INF, INF, INF]
        for r in (4, 3, 2, 1, 0):
            t1 = INF if r == 0 else f1[r - 1]
            if r + 1 <= K1 and f1[r] < INF:
                mrp1 = 0 if ((b1 >> r) & 1) == bx else 1
                t2 = f1[r] + 2 * mrp1 - 4
            else:
                t2 = INF
            v = t1 if t1 < t2 else t2
            if g1[r + 1] < v:
                v = g1[r + 1]
            g1[r] = v
        if g1[0] < 0:
            return None
        nR0 = R0 + 1 if R0 < 4 else 4
        nR1 = 0
        nK0 = K0 + 1 if K0 < 4 else 4
        nK1 = K1
        nb0 = ((b0 << 1) | bx) & 15
        nb1 = b1
        nf0 = (INF, f0[0] if nR0 < 2 else INF, f0[1] if nR0 < 3 else INF, f0[2] if nR0 < 4 else INF)
        nf1 = (g1[1], g1[2], g1[3], g1[4])
    else:
        if R0 > 0:
            return None
        g0 = [INF, INF, INF, INF, INF, INF]
        for r in (4, 3, 2, 1, 0):
            t1 = INF if r == 0 else f0[r - 1]
            if r + 1 <= K0 and f0[r] < INF:
                mrp1 = 0 if ((b0 >> r) & 1) == by else 1
                t2 = f0[r] + 2 * mrp1 - 4
            else:
                t2 = INF
            v = t1 if t1 < t2 else t2
            if g0[r + 1] < v:
                v = g0[r + 1]
            g0[r] = v
        if g0[0] < 0:
            return None
        nR0 = 0
        nR1 = R1 + 1 if R1 < 4 else 4
        nK0 = K0
        nK1 = K1 + 1 if K1 < 4 else 4
        nb0 = b0
        nb1 = ((b1 << 1) | by) & 15
        nf0 = (g0[1], g0[2], g0[3], g0[4])
        nf1 = (INF, f1[0] if nR1 < 2 else INF, f1[1] if nR1 < 3 else INF, f1[2] if nR1 < 4 else INF)

    flip = (nb0 & 1) if nK0 > 0 else ((nb1 & 1) if nK1 > 0 else 0)
    if flip:
        nb0 ^= (1 << nK0) - 1
        nb1 ^= (1 << nK1) - 1
    ns = (nK0, nK1, nR0, nR1, nb0, nb1, nf0[0], nf0[1], nf0[2], nf0[3], nf1[0], nf1[1], nf1[2], nf1[3])
    return ns, flip, mx, my


def _lcg(st):
    st = (1103515245 * st + 12345) & 0x7FFFFFFF
    return st, st


def _canonical_align(X, Y):
    n, m = len(X), len(Y)
    cost = [[0] * (m + 1) for _ in range(n + 1)]
    ch = [[0] * (m + 1) for _ in range(n + 1)]
    for i in range(n - 1, -1, -1):
        cost[i][m] = n - i
        ch[i][m] = 1
    for j in range(m - 1, -1, -1):
        cost[n][j] = m - j
        ch[n][j] = 2
    for i in range(n - 1, -1, -1):
        xi = X[i]
        ci, ci1, chi = cost[i], cost[i + 1], ch[i]
        for j in range(m - 1, -1, -1):
            cd = ci1[j + 1] + (0 if xi == Y[j] else 1)
            cl = ci1[j] + 1
            cr = ci[j + 1] + 1
            best, c = cd, 0
            if cl < best:
                best, c = cl, 1
            if cr < best:
                best, c = cr, 2
            ci[j] = best
            chi[j] = c
    cols = []
    i = j = 0
    while i < n or j < m:
        c = ch[i][j]
        if c == 0:
            cols.append((0 if X[i] == Y[j] else 1, X[i], Y[j]))
            i += 1
            j += 1
        elif c == 1:
            cols.append((2, X[i], -1))
            i += 1
        else:
            cols.append((3, -1, Y[j]))
            j += 1
    return cols, cost[0][0]


def _walsh_total_h4(word, zvec):
    """Exact product prod_{S in supp_4} z_S^{F_S(word)} directly from definition."""
    prod = Q(1)
    n = len(word)
    for k, mask in enumerate(MASKS_H4):
        mj = MAXJ_H4[k]
        acc = 0
        for pos in range(mj, n):
            parity = 0
            for j in range(5):
                if (mask >> j) & 1:
                    parity ^= word[pos - j]
            acc += -1 if parity else 1
        if acc > 0:
            prod *= zvec[k] ** acc
        elif acc < 0:
            prod /= zvec[k] ** (-acc)
    return prod


def run_soundness_audit(graph, V_rows):
    """
    Verify canonical optimal alignments survive BOTH direct coupled G_{(4,4,4)} and factored
    (Side 0, Side 1) automata identically, stay inside the certified closed set S (V > 0),
    and satisfy the exact Fraction weight-product identity.
    Includes boundary cases (n=0..4, constant, alternating, identical, complementary) plus 100 LCG pairs.
    """
    half = Q(1, 2)
    hx = GAP_X * half
    base = (hx * hx, hx * hx * GAP_T, hx * GAP_T * GAP_Y * GAP_U, hx * GAP_T * GAP_Y / GAP_U)
    col_to_c = {col: c for c, col in enumerate(ALL_COLS)}

    s0 = graph["s0"]
    s1 = graph["s1"]
    norm0_states = graph["norm0_states"]
    act0 = graph["act0"]
    tr1_0 = graph["tr1_0"]
    tr1_1 = graph["tr1_1"]
    tr1_a = graph["tr1_a"]
    mx_list = graph["mx_list"]
    my_list = graph["my_list"]
    my_id_by_c = graph["my_id_by_c"]

    # Boundary and edge-case pairs
    cases = [
        ([], []),
        ([0], [0]),
        ([0], [1]),
        ([0, 0], [1, 1]),
        ([0, 1, 0], [1, 0, 1]),
        ([0, 0, 0, 0], [0, 0, 0, 0]),
        ([0, 0, 0, 0], [1, 1, 1, 1]),
        ([0, 1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 1, 0]),
        ([0, 0, 1, 0, 0, 1, 1], [1, 0, 0, 1, 1, 0, 0]),  # Xu Sec 2 example
        ([0, 1, 1, 1, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 1, 0]),
    ]
    st_rng = 20261218
    for trial in range(100):
        n = 14 + (trial % 7)
        X, Y = [], []
        for _ in range(n):
            st_rng, v = _lcg(st_rng)
            X.append((v >> 16) & 1)
            st_rng, v = _lcg(st_rng)
            Y.append((v >> 16) & 1)
        cases.append((X, Y))

    root_coupled = (0, 0, 0, 0, 0, 0, INF, INF, INF, INF, INF, INF, INF, INF)
    total_gaps = 0
    for idx_case, (X, Y) in enumerate(cases):
        n = len(X)
        cols, dist = _canonical_align(X, Y)
        cur_c = root_coupled
        u0, u1 = 0, 0
        flip_acc = 0
        path_w = Q(1)
        g_cnt = 0
        for op, bx, by in cols:
            if op == 2:
                g_cnt += 1
            obx = (bx ^ flip_acc) if bx >= 0 else -1
            oby = (by ^ flip_acc) if by >= 0 else -1
            res = step_g4_coupled(cur_c, op, obx, oby)
            if res is None:
                raise RuntimeError(f"Soundness audit failed: coupled G_(4,4,4) rejected case {idx_case}")
            cur_c, fl_c, mx_c, my_c = res

            # Match factored automaton transition
            c_idx = col_to_c[(op, obx, oby)]
            matched = None
            for cc, cop, nv0, fl_mode, mx_id in act0[u0]:
                if cc == c_idx:
                    matched = (nv0, fl_mode, mx_id)
                    break
            if matched is None:
                raise RuntimeError(f"Factored side0 rejected surviving col at case {idx_case}")
            nv0, fl_mode, mx_id = matched
            v1 = tr1_0[c_idx][u1] if fl_mode == 0 else (tr1_1[c_idx][u1] if fl_mode == 1 else tr1_a[c_idx][u1])
            if v1 < 0:
                raise RuntimeError(f"Factored side1 rejected surviving col at case {idx_case}")
            if V_rows[nv0][v1] <= 0:
                raise RuntimeError(f"Canonical path left certified set S at case {idx_case}")

            # Check exact state and Walsh mask agreement between coupled and factored views
            r0 = s0[norm0_states[nv0]]
            r1 = s1[v1]
            reconstructed = (r0[0], r1[0], r0[1], r1[1], r0[2], r1[2], r0[3], r0[4], r0[5], r0[6], r1[3], r1[4], r1[5], r1[6])
            if reconstructed != cur_c:
                raise RuntimeError(f"Coupled vs factored state mismatch at case {idx_case}")
            if mx_list[mx_id] != mx_c or my_list[my_id_by_c[c_idx][u1]] != my_c:
                raise RuntimeError(f"Coupled vs factored Walsh mask mismatch at case {idx_case}")

            u0, u1 = nv0, v1
            flip_acc ^= fl_c

            ew = base[op]
            for k in range(8):
                sx = (mx_c >> (2 * k)) & 3
                if sx == 1:
                    ew *= GAP_ZX[k]
                elif sx == 2:
                    ew /= GAP_ZX[k]
                sy = (my_c >> (2 * k)) & 3
                if sy == 1:
                    ew *= GAP_ZY[k]
                elif sy == 2:
                    ew /= GAP_ZY[k]
            path_w *= ew

        total_gaps += g_cnt
        expected_w = (
            (GAP_X * half) ** (2 * n)
            * (GAP_T ** dist)
            * (GAP_Y ** (2 * g_cnt))
            * _walsh_total_h4(X, GAP_ZX)
            * _walsh_total_h4(Y, GAP_ZY)
        )
        if path_w != expected_w:
            raise RuntimeError(f"Exact Fraction weight product mismatch at case {idx_case}")
    return len(cases), total_gaps


def frac_str_floor(fr, digits=18):
    neg = fr < 0
    a = -fr if neg else fr
    scale = 10**digits
    if neg:
        val = (a.numerator * scale + a.denominator - 1) // a.denominator
        return f"-{val // scale}.{val % scale:0{digits}d}"
    val = (a.numerator * scale) // a.denominator
    return f"{val // scale}.{val % scale:0{digits}d}"


def frac_str_ceil(fr, digits=18):
    neg = fr < 0
    a = -fr if neg else fr
    scale = 10**digits
    if neg:
        val = (a.numerator * scale) // a.denominator
        return f"-{val // scale}.{val % scale:0{digits}d}"
    val = (a.numerator * scale + a.denominator - 1) // a.denominator
    return f"{val // scale}.{val % scale:0{digits}d}"


def run_negative_controls(graph, V_rows, groups):
    """Run 8 planted-error negative controls; every single one MUST fail."""
    rejected = 0

    # NC1: Overstated claim (CLAIMED_LB + 10^-16)
    ok, _ = certify_bound(XU_X, XU_T, XU_THETA, GAP_X, GAP_T, GAP_Y, CLAIMED_LB + Q(1, 10**16))
    if not ok:
        rejected += 1

    # NC2: Xu contraction alone (use_gap=False) fails CLAIMED_LB
    ok, _ = certify_bound(XU_X, XU_T, XU_THETA, GAP_X, GAP_T, GAP_Y, CLAIMED_LB, use_gap=False)
    if not ok:
        rejected += 1

    # NC3: Xu longer paths (gamma = 1/64) fails CLAIMED_LB
    ok, _ = certify_bound(XU_X, XU_T, XU_THETA, GAP_X, GAP_T, GAP_Y, CLAIMED_LB, fixed_gamma=Q(1, 64))
    if not ok:
        rejected += 1

    # NC4: Overstated GAP_X (GAP_X + 10^-5) fails integer row inequality on G_{(4,4,4)}
    ok, _ = verify_gap_certificate(graph, V_rows, groups, GAP_X + Q(1, 10**5), GAP_T, GAP_Y, GAP_U, GAP_ZX, GAP_ZY)
    if not ok:
        rejected += 1

    # NC5: Corrupted root potential V[0][0] = 0 rejected
    orig_v0 = V_rows[0][0]
    V_rows[0][0] = 0
    try:
        ok, _ = verify_gap_certificate(graph, V_rows, groups, GAP_X, GAP_T, GAP_Y, GAP_U, GAP_ZX, GAP_ZY)
        if not ok:
            rejected += 1
    finally:
        V_rows[0][0] = orig_v0

    # NC6: Closure break (zero out one reachable non-root state reached from root)
    # Find first transition out of root (0, 0)
    _, _, dst_u0, fl_m, _ = graph["act0"][0][0]
    dst_u1 = graph["tr1_0"][0][0] if fl_m == 0 else (graph["tr1_1"][0][0] if fl_m == 1 else graph["tr1_a"][0][0])
    orig_vd = V_rows[dst_u0][dst_u1]
    V_rows[dst_u0][dst_u1] = 0
    try:
        ok, _ = verify_gap_certificate(graph, V_rows, groups, GAP_X, GAP_T, GAP_Y, GAP_U, GAP_ZX, GAP_ZY)
        if not ok:
            rejected += 1
    finally:
        V_rows[dst_u0][dst_u1] = orig_vd

    # NC7: Mutated Walsh weight (GAP_ZX[0] + 1/100) fails integer row check
    bad_zx = (GAP_ZX[0] + Q(1, 100),) + GAP_ZX[1:]
    ok, _ = verify_gap_certificate(graph, V_rows, groups, GAP_X, GAP_T, GAP_Y, GAP_U, bad_zx, GAP_ZY)
    if not ok:
        rejected += 1

    # NC8: Out-of-domain GAP_Y = 1 rejected
    ok, _ = certify_bound(XU_X, XU_T, XU_THETA, GAP_X, GAP_T, Q(1), CLAIMED_LB)
    if not ok:
        rejected += 1

    if rejected != 8:
        raise RuntimeError(f"Expected 8/8 negative controls rejected, got {rejected}")
    return rejected


def main():
    t_start_ns = time.monotonic_ns()
    check_self_ast()

    if XU_THETA != XU_THETA_EXACT_REF:
        raise RuntimeError("XU_THETA exact rational identity failed")

    # 1. Calibrate [Xu2026-91a] baselines
    ok_d, (d_lo, d_hi) = certify_bound(XU_X, XU_T, Q(1), GAP_X, GAP_T, GAP_Y, XU_PUB_LB, use_gap=False)
    ok_c, (c_lo, c_hi) = certify_bound(XU_X, XU_T, XU_THETA, GAP_X, GAP_T, GAP_Y, XU_PUB_LB, use_gap=False)
    ok_l, (l_lo, l_hi) = certify_bound(XU_X, XU_T, XU_THETA, GAP_X, GAP_T, GAP_Y, XU_PUB_LB, fixed_gamma=Q(1, 64))
    if not (ok_d and ok_c and ok_l):
        raise RuntimeError("Xu2026-91a baseline calibration failed")

    # 2. Build factored G_{(4,4,4)} automaton from scratch and load verified integer potential
    graph = build_factored_g4()
    cert_path = Path(__file__).resolve().parent / CERT_FILENAME
    V_rows, groups, n_loaded, _, _ = load_certificate(cert_path, graph["n0_norm"], graph["n1"])
    if n_loaded != EXPECTED_STATES:
        raise RuntimeError(f"Unexpected state count: {n_loaded} != {EXPECTED_STATES}")

    # 3. Verify closure, strict positivity, and all 1,667,660 exact integer row inequalities
    ok_g, res_g = verify_gap_certificate(graph, V_rows, groups, GAP_X, GAP_T, GAP_Y, GAP_U, GAP_ZX, GAP_ZY)
    if not ok_g:
        raise RuntimeError(f"G_(4,4,4) certification failed: {res_g}")
    n_states, n_edges, min_v, max_v, root_v, min_slack = res_g
    if n_states != EXPECTED_STATES or n_edges != EXPECTED_EDGES:
        raise RuntimeError(f"Unexpected graph counts: states={n_states}, edges={n_edges}")

    # 4. Certify new strict lower bound via exact rational atanh + Jensen elimination
    ok_new, res_new = certify_bound(XU_X, XU_T, XU_THETA, GAP_X, GAP_T, GAP_Y, CLAIMED_LB, use_gap=True)
    if not ok_new:
        raise RuntimeError(f"New bound certification failed: {res_new}")
    new_lo, new_hi = res_new
    if not (XU_PUB_LB < d_hi < c_hi < l_hi < TIR_LIVE_LB < PR1054_LB < CLAIMED_LB < new_lo):
        raise RuntimeError("Strict ordering over all prior records failed")

    # 5. Soundness + coupled/factored equivalence + exact Fraction weight-product audit
    n_aud, tot_gaps = run_soundness_audit(graph, V_rows)

    # 6. Planted-error negative controls (8/8)
    nc = run_negative_controls(graph, V_rows, groups)

    elapsed_ms = (time.monotonic_ns() - t_start_ns) // 1000000
    print("=== C_91a v2 EXACT ZERO-FLOAT CERTIFICATE (G_(6,6,6) + G_(4,4,4) Jensen Elimination) ===")
    print("  AST audit         : 0 floats, 0 asserts, 0 forbidden imports/calls [PASS]")
    print(f"  Cert SHA-256      : {CERT_ZLIB_SHA256} [PASS]")
    print(f"  Xu2026-91a direct : [{frac_str_floor(d_lo)}, {frac_str_ceil(d_hi)}]")
    print(f"  Xu2026-91a contr. : [{frac_str_floor(c_lo)}, {frac_str_ceil(c_hi)}]")
    print(f"  Xu2026-91a L>=65/64:[{frac_str_floor(l_lo)}, {frac_str_ceil(l_hi)}]")
    print(f"  G_(4,4,4) sides   : Side0={len(graph['s0'])} ({graph['n0_norm']} norm), Side1={graph['n1']}")
    print(f"  G_(4,4,4) graph   : {n_states} states, {n_edges} arcs, 8 Walsh supports/side")
    print(f"  G_(4,4,4) int cert: B1=2^{B1_BITS}, V in [{min_v}, {max_v}], V_root={root_v}, min_slack={min_slack} (> 0) [PASS]")
    print(f"  New C_91a bound   : [{frac_str_floor(new_lo, 20)}, {frac_str_ceil(new_hi, 20)}]")
    print("  Claimed LB        : 0.2750379154630848 (2750379154630848 / 10^16) [STRICTLY CERTIFIED]")
    print(f"  Gain vs PR #1054  : >= +{frac_str_floor(new_lo - PR1054_LB, 18)}")
    print(f"  Gain vs Tir2026   : >= +{frac_str_floor(new_lo - TIR_LIVE_LB, 18)}")
    print(f"  Gain vs Xu contr. : >= +{frac_str_floor(new_lo - c_hi, 18)}")
    print(f"  Soundness audit   : {n_aud}/{n_aud} exact Wagner-Fischer + coupled/factored + Fraction weights (gaps={tot_gaps}) [PASS]")
    print(f"  Negative controls : {nc}/8 planted-error controls rejected [PASS]")
    print(f"  Elapsed time      : {elapsed_ms // 1000}.{elapsed_ms % 1000:03d}s")
    print("ALL C_91a v2 ZERO-FLOAT CHECKS PASSED.")


if __name__ == "__main__":
    main()
