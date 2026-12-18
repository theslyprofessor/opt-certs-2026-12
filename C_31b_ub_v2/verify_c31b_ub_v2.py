#!/usr/bin/env python3
"""
Standalone zero-float exact verifier for C_31b (Four-Letter Chvatal-Sankoff constant):
  C_31b < 677442958670554 / 10^15 = 0.677442958670554*

Pure Python 3 stdlib only (ast, json, fractions, pathlib, sys).
Zero float literals, zero float() calls, zero assert statements, zero external deps.

Builds directly on [NW2026-31b]'s certified positive integer witness on [Son2026h]'s
prefix-padded bisimulation-reduced automaton S**^{red}_{7,7} (h = 7, b = 13,
z = 1617/10000, lambda = 2762742772/10^10), introducing two simultaneous refinements
over [Tir2026-31b-v2] (0.677442958690899*):
  1. Four-letter longest-common-suffix (lcsuf) gap-shortened Covering Lemma on S**_{7,7}:
     Operation 2 shortens p >= b = 13 down to any p' in {h, ..., p - 1} = {7, ..., p - 1}
     by replacing each gap v'_i (p' - h + 2 <= i <= h) with lcsuf(v'_i, v'_{i+w}),
     yielding exact per-gap preimage factor kappa = (1 - 3z^2)/(1 - 3z) and column
     ratio v_* = q / kappa, lowering the run threshold from k = 15 to k = b = 13
     (a 16x larger prefactor 3 * 4^{-13} vs 3 * 4^{-15}) with full columns d = -1..-5.
  2. Fractional single-point column splitting on d = -6 (p' = 7 = h):
     share beta = 14/25 of the single point (d = -6, s = 6) (t = 0) enters the
     max-flow domain D, while its tail s >= 7 (t >= 1) and the remaining share
     1 - beta = 11/25 of column d = -6 (s >= 6, t >= 0) are handled by Operation 1
     alone (valid because Z(0) < 0, Z(1) < 0, and f_0, f_1 < 0 < f_2 < ...).

Certifies:
  1. Self-AST audit (0 float literals, 0 float() calls, 0 assert, 0 forbidden imports).
  2. Exact calibrations of [Son2026h] (< 0.677448147183), [NW2026-31b] (< 0.677442958697),
     and [Tir2026-31b-v2] (< 0.677442958690899).
  3. Exact zero-float proof of all parameter inequalities, slice-mass identities,
     sign-change and prefix-growth bounds, rigorous tail enclosures for Z(m) and B(m),
     all lower-set max-flow inequalities B(m) - C(m) > 0 (m = 1..6; exact 0 at m = 0;
     trivially > 0 for m >= 7), atanh logarithm enclosures, and C_31b < 677442958670554/10^15.
  4. Deterministic zero-float Covering Lemma audit on S**_{3,3} and S**_{7,7} testing
     simultaneous Operation 1 + Operation 2 with lcsuf across all p' in [h, p - 1].
  5. 8/8 planted-error negative controls strictly rejected.
"""

import ast
import json
from fractions import Fraction as Q
from pathlib import Path
import sys


CERT_PATH = Path(__file__).resolve().parent / "c31b_ub_v2_cert.json"


def audit_self_ast():
    """Verify zero float literals, zero float() calls, zero assert, zero forbidden imports."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(__file__))
    forbidden_mods = {"math", "cmath", "decimal", "numpy", "scipy", "random", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError(f"AST audit failed: float literal {node.value!r}")
        if isinstance(node, ast.Assert):
            raise RuntimeError("AST audit failed: assert statement forbidden")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_mods:
                    raise RuntimeError(f"AST audit failed: forbidden import {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in forbidden_mods:
                raise RuntimeError(f"AST audit failed: forbidden import from {node.module}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise RuntimeError("AST audit failed: float() call forbidden")


def dyadic_floor(fr, bits=100):
    """Exact dyadic rational <= fr with denominator 2^bits."""
    return Q((fr.numerator << bits) // fr.denominator, 1 << bits)


def dyadic_ceil(fr, bits=100):
    """Exact dyadic rational >= fr with denominator 2^bits."""
    num = fr.numerator << bits
    den = fr.denominator
    return Q((num + den - 1) // den, 1 << bits)


def log_interval(x, n_terms=45):
    """Rigorous exact Fraction enclosure [lo, hi] for ln(x), x > 0, via atanh."""
    if x <= 0:
        raise ValueError("log argument must be positive")
    v = (x - 1) / (x + 1)
    v2 = v * v
    s = Q(0)
    vp = v
    for j in range(n_terms):
        s += 2 * vp / (2 * j + 1)
        vp *= v2
    abs_vp = -vp if vp < 0 else vp
    rem = 2 * abs_vp / ((2 * n_terms + 1) * (1 - v2))
    return s - rem, s + rem


def frac_str(fr, digits=16, round_up=True):
    """Exact decimal string rounded up (UB) or down (LB) using integer arithmetic only."""
    scale = 10**digits
    if fr < 0:
        return "-" + frac_str(-fr, digits=digits, round_up=not round_up)
    num = fr.numerator * scale
    den = fr.denominator
    val = (num + den - 1) // den if round_up else num // den
    return f"{val // scale}.{val % scale:0{digits}d}"


def verify_base_and_v1_calibration(z, lam, claimed_ub, include_v1_delta=False):
    """Calibrate direct automaton bound and [Tir2026-31b-v2] (k=15, j_max=0)."""
    l4z_lo, l4z_hi = log_interval(4 * z, 45)
    llam_lo, llam_hi = log_interval(lam, 45)
    if not (l4z_hi < 0 and llam_hi < 0):
        return False, "log sign check failed"
    delta_lo = Q(0)
    if include_v1_delta:
        r = (z * z) / (lam * (1 - 3 * z))
        q = z / r
        theta = q**3
        H = Q(1) / (1 - r) - theta / (1 - z)
        l_3h4_lo, _ = log_interval(Q(3, 4) * H, 45)
        _, l_4r_hi = log_interval(4 * r, 45)
        s_lo = sum(3 * (theta**d) / (d * (4 - q**d)) for d in range(1, 55))
        delta_lo = l_3h4_lo - Q(1, 3) * l_4r_hi + s_lo
        if delta_lo <= 0:
            return False, "calibration Delta <= 0"
    coeff = Q(3, 4**15) if include_v1_delta else Q(0)
    gamma_hi = (2 * l4z_lo + coeff * delta_lo) / llam_hi
    if gamma_hi >= claimed_ub:
        return False, "calibration bound failed"
    return True, gamma_hi


def verify_c31b_lcsuf_split(h, z, lam, j_full, beta, claimed_ub):
    """
    Certify the four-letter lcsuf gap-shortened run-shortening bound at k = b = 2h - 1
    with full negative columns d = -1 .. -j_full and fractional single-point split beta
    at (d = -(j_full + 1), s = j_full + 1) (t = 0).
    """
    b = 2 * h - 1
    k_run = b  # a = 1, k = b = 13
    j_split = j_full + 1

    if not (0 <= beta <= 1):
        return False, "beta outside [0, 1]"
    if not (1 <= j_full <= b - h):
        return False, "j_full outside Covering Lemma range [1, h - 1]"
    if beta > 0 and j_split > b - h:
        return False, "j_split exceeds Covering Lemma limit h - 1"

    if not (0 < z < Q(1, 4) and 0 < lam < 1):
        return False, "z or lam out of range"

    r = (z * z) / (lam * (1 - 3 * z))
    q = z / r
    if not (0 < z < r < Q(1, 4) and 0 < q < 1):
        return False, "parameter ordering 0 < z < r < 1/4 failed"

    kappa = (1 - 3 * z * z) / (1 - 3 * z)
    if not (kappa > 1):
        return False, "kappa <= 1"
    v_star = q / kappa
    if not (0 < v_star < 1):
        return False, "v_star not in (0, 1)"

    sv_full = sum(v_star**j for j in range(1, j_full + 1))
    sv_single = beta * (v_star**j_split)
    theta = q - (1 - q) * sv_full
    if not (0 < theta < 1):
        return False, "theta not in (0, 1)"

    H = Q(1) / (1 - r) - theta / (1 - z)
    if H <= 0:
        return False, "H <= 0"

    M_tot = H / (1 - q) + sv_single
    M_0 = (1 - theta) / (1 - q) + sv_single

    # 1. Exact slice-mass identities for t = 0..15
    #    mu(d, s) = r^d z^s (d >= 0), (r * kappa)^{-j} z^s (d = -j < 0).
    #    At k = b = 13, d + s = t.
    for t in range(16):
        slice_d_nonneg = sum((r**d) * (z ** (t - d)) for d in range(t + 1))
        slice_d_neg = sum(((r * kappa) ** (-j)) * (z ** (t + j)) for j in range(1, j_full + 1))
        extra = beta * ((r * kappa) ** (-j_split)) * (z**j_split) if t == 0 else Q(0)
        lhs = slice_d_nonneg + slice_d_neg + extra
        rhs = M_0 if t == 0 else (r**t) * (1 - theta * (q**t)) / (1 - q)
        if lhs != rhs:
            return False, f"slice-mass identity failed at t={t}"

    def Q_of(t):
        if t == 0:
            return M_0 / M_tot
        return (r**t) * (1 - theta * (q**t)) / ((1 - q) * M_tot)

    def g_of(t):
        return Q(3, 4 ** (t + 1)) / Q_of(t)

    def f_of(t):
        return g_of(t) - 1

    # 2. Sign structure: f_0 < 0, f_1 < 0, f_2 > 0, and g_2 / g_1 > 1.
    #    For t >= 2: g_{t+1}/g_t = (1/(4r)) * (1 - theta*q^t)/(1 - theta*q^{t+1}).
    #    Because 0 < theta < 1 and 0 < q < 1, (1 - theta*q^t)/(1 - theta*q^{t+1}) is
    #    strictly increasing in t, so g_{t+1}/g_t > g_2/g_1 > 1 for all t >= 2,
    #    proving f_t > 0 for all t >= 2 (single sign change between t=1 and t=2).
    g0, g1, g2 = g_of(0), g_of(1), g_of(2)
    f0, f1, f2 = g0 - 1, g1 - 1, g2 - 1
    if not (f0 < 0 and f1 < 0 and f2 > 0):
        return False, "sign structure f_0 < 0, f_1 < 0, f_2 > 0 failed"
    if not (g2 / g1 > 1):
        return False, "g_2 / g_1 <= 1"

    # 3. Prefix-extension growth bound g_t / g_{t-1} < 1/(4r) < 1/(4z) for all t >= 1
    #    and g_0 < 1 < 1/(4r) < 1/(4z).
    #    For t >= 2: g_t / g_{t-1} = (1/(4r)) * (1 - theta*q^{t-1})/(1 - theta*q^t) < 1/(4r).
    inv_4r = Q(1) / (4 * r)
    inv_4z = Q(1) / (4 * z)
    if not (g0 < 1 and 1 < inv_4r < inv_4z and g1 / g0 < inv_4r):
        return False, "prefix growth bound failed"

    # 4. Rigorous exact rational enclosures for Z(m) (m = 0..10) and B(m) (m = 1..6).
    #    For t >= 2: 0 < f_t < g_t <= C_g * (4r)^{-t}, where
    #    C_g = 3 * (1 - q) * M_tot / (4 * (1 - theta)).
    #    Tail sum_{u >= N} z^u f_{m+u} (with m + N >= 2) is strictly in (0, tail_Z(m, N))
    #    where tail_Z(m, N) = C_g * (4r)^{-m} * (q/4)^N / (1 - q/4).
    C_g = Q(3, 4) * (1 - q) * M_tot / (1 - theta)
    q_over_4 = q / 4

    def Z_interval(m, N=28):
        if m + N < 2:
            N = 2 - m
        s_lo = Q(0)
        s_hi = Q(0)
        zu = Q(1)
        for u in range(N):
            term = zu * f_of(m + u)
            s_lo += dyadic_floor(term, 100)
            s_hi += dyadic_ceil(term, 100)
            zu *= z
        tail = C_g * ((4 * r) ** (-m)) * (q_over_4**N) / (1 - q_over_4)
        # Since all omitted terms u >= N have m + u >= 2 => f_{m+u} > 0:
        return s_lo, s_hi + dyadic_ceil(tail, 100)

    Z_lo = {}
    Z_hi = {}
    for m in range(18):
        lo, hi = Z_interval(m, 28)
        Z_lo[m] = lo
        Z_hi[m] = hi

    if not (Z_hi[0] < 0 and Z_hi[1] < 0 and Z_lo[2] > 0):
        return False, "Z(0) < 0, Z(1) < 0, Z(2) > 0 check failed"

    # For B(m) = sum_{d >= 0} r^d Z(m + d): since Z(m + d) > 0 for all m + d >= 2,
    # truncating at D >= 12 (with m + D >= 2) gives a rigorous lower bound B_lo(m) < B(m).
    def B_lower(m, D=12):
        s_lo = Q(0)
        rd = Q(1)
        for d in range(D):
            s_lo += dyadic_floor(rd * Z_lo[m + d], 100)
            rd *= r
        return s_lo

    # 5. Lower-set max-flow inequalities for m = 1 .. j_split (m = 0 is identically 0;
    #    for m >= j_split + 1, m - j >= 2 for all j <= j_full and single point is excluded).
    min_margin = None
    worst_m = -1
    for m in range(1, j_split + 1):
        b_lo = B_lower(m, 12)
        c_hi = Q(0)
        for j in range(1, j_full + 1):
            idx = m - j if m >= j else 0
            if Z_lo[idx] < 0:
                p_min = j if j <= m else m
                c_hi += (v_star**j) * (z ** (-p_min)) * (-Z_lo[idx])
        if beta > 0 and m <= j_split:
            c_hi += beta * (v_star**j_split) * (z ** (-m)) * (-f0)
        margin = b_lo - c_hi
        if margin <= 0:
            return False, f"max-flow inequality B({m}) - C({m}) <= 0"
        if min_margin is None or margin < min_margin:
            min_margin = margin
            worst_m = m

    # 6. Rigorous closed-form KL divergence Delta:
    #    Delta = (3/4)*ln(3*M_tot/(4*M_0)) + (1/4)*ln(3*(1-q)*M_tot/4) - (1/3)*ln(4*r)
    #            + sum_{d >= 1} 3 * (theta * q)^d / (4 * d * (4 - q^d)).
    l_t0_lo, l_t0_hi = log_interval(Q(3, 4) * M_tot / M_0, 45)
    l_t1_lo, l_t1_hi = log_interval(Q(3, 4) * (1 - q) * M_tot, 45)
    l_4r_lo, l_4r_hi = log_interval(4 * r, 45)

    N_ser = 55
    s_lo = Q(0)
    tq = theta * q
    tq_d = tq
    q_d = q
    for d in range(1, N_ser + 1):
        s_lo += Q(3, 4) * tq_d / (d * (4 - q_d))
        tq_d *= tq
        q_d *= q
    # Upper bound on tail d >= N_ser + 1: 4 - q^d >= 3, d >= N_ser + 1
    s_tail_hi = Q(3, 4) * tq_d / ((N_ser + 1) * 3 * (1 - tq))
    s_hi = s_lo + s_tail_hi

    delta_lo = Q(3, 4) * l_t0_lo + Q(1, 4) * l_t1_lo - Q(1, 3) * l_4r_hi + s_lo
    delta_hi = Q(3, 4) * l_t0_hi + Q(1, 4) * l_t1_hi - Q(1, 3) * l_4r_lo + s_hi
    if delta_lo <= 0:
        return False, "Delta_lo <= 0"

    l4z_lo, l4z_hi = log_interval(4 * z, 45)
    llam_lo, llam_hi = log_interval(lam, 45)
    if not (l4z_hi < 0 and llam_hi < 0):
        return False, "log sign check failed"

    coeff = Q(3, 4**k_run)
    num_min = 2 * l4z_lo + coeff * delta_lo
    num_max = 2 * l4z_hi + coeff * delta_hi
    # Both numerator and denominator are negative, so num_min / llam_hi is a rigorous UB.
    gamma_hi = num_min / llam_hi
    gamma_lo = num_max / llam_lo

    if gamma_hi >= claimed_ub:
        return False, "gamma_hi does not strictly beat claimed_ub"

    return True, {
        "gamma_lo": gamma_lo,
        "gamma_hi": gamma_hi,
        "delta_lo": delta_lo,
        "delta_hi": delta_hi,
        "f0": f0,
        "f1": f1,
        "f2": f2,
        "Z0_hi": Z_hi[0],
        "Z1_hi": Z_hi[1],
        "min_margin": min_margin,
        "worst_m": worst_m,
    }


# --- Zero-float deterministic Covering Lemma audit on S**_{h,h} ---

def _lcg(state):
    state = (1103515245 * state + 12345) & 0x7FFFFFFF
    return state, state


def _canonical_path(X, Y, h):
    Xp = [0] * h + X
    Yp = [0] * h + Y
    nx, ny = len(Xp), len(Yp)
    L = [[0] * (ny + 1) for _ in range(nx + 1)]
    for i in range(1, nx + 1):
        xi = Xp[i - 1]
        row = L[i]
        prev = L[i - 1]
        for j in range(1, ny + 1):
            if xi == Yp[j - 1]:
                row[j] = prev[j - 1] + 1
            else:
                a, b = prev[j], row[j - 1]
                row[j] = a if a >= b else b
    steps = []
    i, j = nx, ny
    started = False
    while i > h or j > h:
        if i > 0 and L[i][j] == L[i - 1][j]:
            if started:
                steps.append(("D", Xp[i - 1]))
            i -= 1
        elif j > 0 and L[i][j] == L[i][j - 1]:
            if started:
                steps.append(("R", Yp[j - 1]))
            j -= 1
        else:
            started = True
            steps.append(("M", Xp[i - 1]))
            i -= 1
            j -= 1
    steps.reverse()
    return steps


def _run_s2(steps, h):
    x = [0] * h
    y = [0] * h
    dx = [1] * h
    dy = [1] * h
    V = 0
    U = 0

    def row_ext(y_cur, dy_cur, d):
        dr = [0] * (h + 1)
        for s in range(h, 0, -1):
            dr[s - 1] = dr[s] - dy_cur[s - 1]
        row = [0] * (h + 1)
        row[0] = dr[0]
        for s in range(1, h + 1):
            if y_cur[s - 1] == d:
                row[s] = dr[s - 1] + 1
            else:
                row[s] = dr[s] if dr[s] >= row[s - 1] else row[s - 1]
        return row

    def col_ext(x_cur, dx_cur, d):
        dc = [0] * (h + 1)
        for r in range(h, 0, -1):
            dc[r - 1] = dc[r] - dx_cur[r - 1]
        col = [0] * (h + 1)
        col[0] = dc[0]
        for r in range(1, h + 1):
            if x_cur[r - 1] == d:
                col[r] = dc[r - 1] + 1
            else:
                col[r] = dc[r] if dc[r] >= col[r - 1] else col[r - 1]
        return col

    def rf_cf(x_cur, y_cur, dx_cur, dy_cur):
        rf = 0
        cf = 0
        for d in range(4):
            if row_ext(y_cur, dy_cur, d)[h] >= 1:
                rf |= 1 << d
            if col_ext(x_cur, dx_cur, d)[h] >= 1:
                cf |= 1 << d
        return rf, cf

    def close_masks(x_cur, y_cur, dx_cur, dy_cur, Vp, Up):
        rf, cf = rf_cf(x_cur, y_cur, dx_cur, dy_cur)
        Vpp = Vp | rf
        Upp = (Up | cf) if Up != 0 else 0
        if (Vpp | Upp | cf) == 15:
            return None
        return Vpp, Upp

    for typ, d in steps:
        rf, cf = rf_cf(x, y, dx, dy)
        Veff = V | rf
        bit = 1 << d
        if typ == "D":
            row = row_ext(y, dy, d)
            if (Veff & bit) or row[h] != 0:
                return False
            nx = x[1:] + [d]
            ndx = dx[1:] + [0]
            ndy = [row[s] - row[s - 1] for s in range(1, h + 1)]
            res = close_masks(nx, y, ndx, ndy, Veff, U | cf | bit)
            if res is None:
                return False
            x, dx, dy = nx, ndx, ndy
            V, U = res
        elif typ == "R":
            col = col_ext(x, dx, d)
            if U != 0 or col[h] != 0 or col[h - 1] >= 0:
                return False
            ny = y[1:] + [d]
            ndy = dy[1:] + [0]
            ndx = [col[r] - col[r - 1] for r in range(1, h + 1)]
            res = close_masks(x, ny, ndx, ndy, Veff | bit, 0)
            if res is None:
                return False
            y, dx, dy = ny, ndx, ndy
            V, U = res
        else:
            row = row_ext(y, dy, d)
            col = col_ext(x, dx, d)
            if ((Veff | U | cf) & bit) or row[h] != 0 or col[h] != 0:
                return False
            nx = x[1:] + [d]
            ny = y[1:] + [d]
            ndx = [col[r + 1] - col[r] for r in range(1, h)] + [1]
            ndy = [row[s + 1] - row[s] for s in range(1, h)] + [1]
            res = close_masks(nx, ny, ndx, ndy, 0, 0)
            if res is None:
                return False
            x, y, dx, dy = nx, ny, ndx, ndy
            V, U = res
    return True


def _lcsuf(a, b):
    k = 0
    la, lb = len(a), len(b)
    while k < la and k < lb and a[la - 1 - k] == b[lb - 1 - k]:
        k += 1
    return a[la - k :] if k > 0 else []


def _parse_segments(steps):
    segs = []
    cur_r = []
    cur_d = []
    for typ, ch in steps:
        if typ == "R":
            cur_r.append(ch)
        elif typ == "D":
            cur_d.append(ch)
        else:
            segs.append([cur_r, cur_d, ch])
            cur_r = []
            cur_d = []
    return segs


def _segs_to_steps(segs):
    out = []
    for r_list, d_list, ch in segs:
        for c in r_list:
            out.append(("R", c))
        for c in d_list:
            out.append(("D", c))
        out.append(("M", ch))
    return out


def run_covering_audit():
    """Deterministic zero-float Covering Lemma audit on S**_{3,3} and S**_{7,7}."""
    total_tests = 0
    neg_d_tests = 0
    p_eq_h_tests = 0
    nonempty_lcsuf_hits = 0
    op1_and_op2_hits = 0

    for h, trials in ((3, 45), (7, 45)):
        b = 2 * h - 1
        st = 20261218 + 101 * h
        for _ in range(trials):
            st, r0 = _lcg(st)
            c = r0 & 3
            st, r1 = _lcg(st)
            pref_len = 2 + (r1 % 7)
            pref_x = []
            pref_y = []
            for _ in range(pref_len):
                st, v = _lcg(st)
                pref_x.append(v & 3)
                st, v = _lcg(st)
                pref_y.append(v & 3)
            st, r2 = _lcg(st)
            run_p = b + 2 + (r2 % 4)
            st, r3 = _lcg(st)
            run_s = 1 + (r3 % 3)
            run_x = [c] * (run_p + run_s)
            run_y = []
            for _ in range(run_p):
                st, rg = _lcg(st)
                gap_len = rg % 3
                for _ in range(gap_len):
                    st, rd = _lcg(st)
                    run_y.append((c + 1 + (rd % 3)) & 3)
                run_y.append(c)
            st, r4 = _lcg(st)
            suf_len = 4 + (r4 % 8)
            suf_x = []
            suf_y = []
            for _ in range(suf_len):
                st, v = _lcg(st)
                suf_x.append(v & 3)
                st, v = _lcg(st)
                suf_y.append(v & 3)

            X = pref_x + run_x + suf_x
            Y = pref_y + run_y + suf_y
            steps = _canonical_path(X, Y, h)
            if not _run_s2(steps, h):
                raise RuntimeError(f"Base canonical path rejected on S**_{{{h},{h}}}")

            segs = _parse_segments(steps)
            i = 0
            while i < len(segs):
                ch = segs[i][2]
                j = i + 1
                while j < len(segs) and segs[j][2] == ch and len(segs[j][1]) == 0:
                    j += 1
                p = j - i
                if p >= b:
                    for p_prime in range(h, p):
                        w = p - p_prime
                        new_segs = [[list(r), list(d), m] for r, d, m in segs]
                        for idx_1based in range(p_prime - h + 2, h + 1):
                            pos1 = i + idx_1based - 1
                            pos2 = pos1 + w
                            u = _lcsuf(segs[pos1][0], segs[pos2][0])
                            if u:
                                nonempty_lcsuf_hits += 1
                            new_segs[pos1][0] = u
                        # Also apply Operation 1 (skip shortening) on following DOWN(ch) if present
                        if j < len(new_segs):
                            d_next = new_segs[j][1]
                            s_cnt = 0
                            while s_cnt < len(d_next) and d_next[s_cnt] == ch:
                                s_cnt += 1
                            if s_cnt >= 1:
                                new_segs[j][1] = d_next[1:]
                                op1_and_op2_hits += 1
                        del new_segs[i + h : i + h + w]
                        if not _run_s2(_segs_to_steps(new_segs), h):
                            raise RuntimeError(
                                f"Covering audit failed: h={h}, p={p}, p'={p_prime}, w={w}"
                            )
                        total_tests += 1
                        if p_prime < b:
                            neg_d_tests += 1
                        if p_prime == h:
                            p_eq_h_tests += 1
                i = j

    if total_tests < 500 or neg_d_tests < 250 or p_eq_h_tests < 50 or nonempty_lcsuf_hits < 50:
        raise RuntimeError("Covering audit coverage too low")
    return total_tests, neg_d_tests, p_eq_h_tests, nonempty_lcsuf_hits, op1_and_op2_hits


def test_negative_control_omit_lcsuf():
    """
    NC8: Verify that omitting lcsuf gap shortening when shortening to p' = h
    with non-matching gaps is actually rejected by S**_{3,3}.
    """
    h = 3
    # Crafted pair where p >= 5 for c = 1, gaps at positions 2..3 vs 2+w..3+w mismatch,
    # and the following match uses the mismatched gap letter.
    X = [1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0]
    Y = [3, 3, 1, 3, 0, 1, 0, 2, 1, 1, 1, 2, 2, 1, 1, 3, 1, 3, 1]
    steps = _canonical_path(X, Y, h)
    if not _run_s2(steps, h):
        return False
    segs = _parse_segments(steps)
    # Find the c=1 run (p = 6, b = 5), shorten to p' = h = 3 WITHOUT lcsuf
    for i in range(len(segs)):
        if segs[i][2] == 1:
            j = i + 1
            while j < len(segs) and segs[j][2] == 1 and len(segs[j][1]) == 0:
                j += 1
            p = j - i
            if p >= 2 * h - 1:
                w = p - h
                # With lcsuf: must be ACCEPTED
                good = [[list(r), list(d), m] for r, d, m in segs]
                for idx_1based in range(2, h + 1):
                    pos1 = i + idx_1based - 1
                    good[pos1][0] = _lcsuf(segs[pos1][0], segs[pos1 + w][0])
                del good[i + h : i + h + w]
                if not _run_s2(_segs_to_steps(good), h):
                    return False
                # Without lcsuf: must be REJECTED
                bad = [[list(r), list(d), m] for r, d, m in segs]
                del bad[i + h : i + h + w]
                if _run_s2(_segs_to_steps(bad), h):
                    return False
                return True
    return False


def main():
    audit_self_ast()
    print("[PASS] Self-AST audit: 0 float literals, 0 float() calls, 0 assert, 0 forbidden imports")

    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    up = cert["upstream_automaton"]
    red = cert["redistribution"]
    bnds = cert["bounds"]

    h = up["h"]
    z = Q(up["z_num"], up["z_den"])
    lam = Q(up["lam_num"], up["lam_den"])
    j_full = red["j_full"]
    beta = Q(red["beta_split_num"], red["beta_split_den"])
    claimed_ub = Q(bnds["claimed_ub_num"], bnds["claimed_ub_den"])
    live_v2_ub = Q(bnds["live_tir2026_v2_ub_num"], bnds["live_tir2026_v2_ub_den"])
    nw_ub = Q(bnds["nw2026_ub_num"], bnds["nw2026_ub_den"])
    son_ub = Q(bnds["son2026h_ub_num"], bnds["son2026h_ub_den"])

    # Calibrations
    ok_son, g_son = verify_base_and_v1_calibration(Q(161, 1000), Q(2727609887, 10**10), son_ub, False)
    if not ok_son:
        raise RuntimeError(f"[Son2026h] calibration failed: {g_son}")
    ok_nw, g_nw = verify_base_and_v1_calibration(z, lam, nw_ub, False)
    if not ok_nw:
        raise RuntimeError(f"[NW2026-31b] calibration failed: {g_nw}")
    ok_v1, g_v1 = verify_base_and_v1_calibration(z, lam, live_v2_ub, True)
    if not ok_v1:
        raise RuntimeError(f"[Tir2026-31b-v2] calibration failed: {g_v1}")
    print(f"[PASS] Calibrations: [Son2026h] <= {frac_str(g_son, 15)}, [NW2026-31b] <= {frac_str(g_nw, 15)}, [Tir2026-31b-v2] <= {frac_str(g_v1, 15)}")

    # Main theorem verification
    ok, res = verify_c31b_lcsuf_split(h, z, lam, j_full, beta, claimed_ub)
    if not ok:
        raise RuntimeError(f"Main verification failed: {res}")

    margin_live = live_v2_ub - res["gamma_hi"]
    margin_nw = g_nw - res["gamma_hi"]
    print(f"[PASS] New record certified: C_31b <= {frac_str(res['gamma_hi'], 16, True)} < {frac_str(claimed_ub, 15, True)}")
    print(f"       Exact enclosure: [{frac_str(res['gamma_lo'], 16, False)}, {frac_str(res['gamma_hi'], 16, True)}]")
    print(f"       Delta enclosure: [{frac_str(res['delta_lo'], 16, False)}, {frac_str(res['delta_hi'], 16, True)}]")
    print(f"       Min max-flow margin (m={res['worst_m']}): >= {frac_str(res['min_margin'], 8, False)}")
    print(f"       Strict improvement over live [Tir2026-31b-v2]: >= {frac_str(margin_live, 16, False)}")
    print(f"       Strict improvement over [NW2026-31b] base:     >= {frac_str(margin_nw, 16, False)}")

    # Covering Lemma audit
    tot, neg_d, peqh, lcsuf_hits, op12_hits = run_covering_audit()
    print(
        f"[PASS] Covering Lemma audit on S**_{{3,3}} & S**_{{7,7}}: {tot} tests, "
        f"{neg_d} negative-d tests, {peqh} p'=h tests, {lcsuf_hits} nonempty-lcsuf hits, "
        f"{op12_hits} simultaneous Op1+Op2 hits, 0 rejections"
    )

    # 8/8 Planted-error negative controls
    nc_cases = [
        ("NC1: 1-ULP overclaimed UB (677442958670553/10^15)", h, z, lam, j_full, beta, Q(677442958670553, 10**15)),
        ("NC2: over-aggressive beta = 3/5 (violates m=6)", h, z, lam, j_full, Q(3, 5), claimed_ub),
        ("NC3: full j_full = 6, beta = 0 (violates m=6)", h, z, lam, 6, Q(0), claimed_ub),
        ("NC4: invalid j_full = 7 (p' = 6 < h = 7)", h, z, lam, 7, Q(0), claimed_ub),
        ("NC5: too small j_full = 4 (violates f_0 < 0)", h, z, lam, 4, Q(0), claimed_ub),
        ("NC6: corrupted z (-10^-6)", h, z - Q(1, 10**6), lam, j_full, beta, claimed_ub),
        ("NC7: corrupted lambda (+10^-6)", h, z, lam + Q(1, 10**6), j_full, beta, claimed_ub),
    ]
    nc_passed = 0
    for label, ch, cz, clam, cj, cbeta, cub in nc_cases:
        ok_nc, reason = verify_c31b_lcsuf_split(ch, cz, clam, cj, cbeta, cub)
        if ok_nc:
            raise RuntimeError(f"Negative control FAILED to reject: {label}")
        nc_passed += 1
        print(f"  [PASS] {label} -> rejected ({reason})")

    if not test_negative_control_omit_lcsuf():
        raise RuntimeError("Negative control NC8 (omitting lcsuf) failed")
    nc_passed += 1
    print("  [PASS] NC8: omitting lcsuf on p' = h with mismatched gaps -> rejected by S**_{3,3}")

    print(f"[PASS] All {nc_passed}/8 planted-error negative controls strictly rejected")
    print("VERDICT: CERTIFIED (C_31b < 677442958670554 / 10^15 = 0.677442958670554)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
