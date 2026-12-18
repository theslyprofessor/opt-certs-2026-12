#!/usr/bin/env python3
"""Zero-float exact integer verifier for the C_3a upper bound certificate.

Verifies:
1. Self-AST audit: zero float literals, zero float() calls, zero assert statements.
2. Exact integer subspace-containment witnesses in Z^6 for 3-copy random variables
   (X1, Y1, X2, Y2, X3, Y3) with unlock rule (X_c - Y_c determines (X_c, Y_c)).
3. Exact algebraic soundness of all 3-copy cone rows:
   - zero, S_3 copy-permutation symmetry, disjoint-block independence
   - support bounds H(X_a + Y_b) <= S (a, b in {0, 1, 2})
   - monotonicity, submodularity
   - 5-variable non-Shannon inequalities: Matus M5/M5Sw and Csirmaz-Csirmaz C5/C5Sw
   - 4-variable non-Shannon inequality: DFZ_7
   - drops (-H(u) <= 0) and absorbs (H(u) <= 3*L)
4. Exact algebraic soundness of all unsymmetrized convolution grid rows on h(i, j):
   - h(0, 0) = 0, h(1, 1) <= S, h(i, j) <= (i + j)*S
   - monotonicity, concavity, 2D Madiman submodularity, unlock link
   - universal shifted 2-copy + U family M5_new(k) and its (X <-> Y)-mirror M5_new_sw(k)
     (derived directly inside this verifier from M5(k) + 1 unlock-submodularity)
   - exact anchor coupling between the 3-copy cone and unsymmetrized grid h(i, j)
5. Exact integer cancellation: every grid variable h(i, j) and every 3-copy subspace
   variable H(u) cancels identically to 0, leaving P_int * L <= Q_int * S.
6. Exact rational multiscale transfer C_3a <= 2 - P_int / Q_int = (2*Q_int - P_int) / Q_int,
   strictly beating both Du2026-3a (4687684450769913/3593842235630380) and
   NW2026-3a-UB / PR #1124 (16304563/12500000).
7. 8 planted-error negative controls that must all be rejected.
"""

import ast
import copy
import json
import os
import sys
import time
from fractions import Fraction


class VerificationError(Exception):
    pass


def fail(msg):
    raise VerificationError(msg)


def frac_to_decimal_str(frac, digits=15):
    """Exact decimal expansion of a nonnegative Fraction using integer arithmetic only."""
    if frac < 0:
        return "-" + frac_to_decimal_str(-frac, digits)
    num = frac.numerator
    den = frac.denominator
    whole = num // den
    rem = num % den
    scale = 10 ** digits
    frac_part = (rem * scale) // den
    return f"{whole}.{frac_part:0{digits}d}"


def check_ast_zero_float_zero_assert(script_path):
    with open(script_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=script_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            fail(f"AST audit failed: assert statement at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            fail(f"AST audit failed: float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                fail(f"AST audit failed: float() call at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                fail(f"AST audit failed: .float() call at line {node.lineno}")


DIM = 6

CANONICAL_ANCHORS = [
    [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]],  # 0: (X1, Y1) -> L
    [[1, 0, 0, 0, 0, 0]],                      # 1: X1 -> h(1,0)
    [[0, 1, 0, 0, 0, 0]],                      # 2: Y1 -> h(0,1)
    [[1, 0, 1, 0, 0, 0]],                      # 3: X1+X2 -> h(2,0)
    [[1, 0, 0, 1, 0, 0]],                      # 4: X1+Y2 -> h(1,1)
    [[0, 1, 0, 1, 0, 0]],                      # 5: Y1+Y2 -> h(0,2)
    [[1, 0, 1, 0, 1, 0]],                      # 6: X1+X2+X3 -> h(3,0)
    [[1, 0, 1, 0, 0, 1]],                      # 7: X1+X2+Y3 -> h(2,1)
    [[1, 0, 0, 1, 0, 1]],                      # 8: X1+Y2+Y3 -> h(1,2)
    [[0, 1, 0, 1, 0, 1]],                      # 9: Y1+Y2+Y3 -> h(0,3)
]

ANCHOR_GRID_TARGETS = [
    (True, 0, 0),   # L
    (False, 1, 0),
    (False, 0, 1),
    (False, 2, 0),
    (False, 1, 1),
    (False, 0, 2),
    (False, 3, 0),
    (False, 2, 1),
    (False, 1, 2),
    (False, 0, 3),
]

SUPPORT_TARGETS = []
for _a in range(3):
    for _b in range(3):
        _v = [0, 0, 0, 0, 0, 0]
        _v[2 * _a] = 1
        _v[2 * _b + 1] = 1
        SUPPORT_TARGETS.append([_v])

UNLOCK_DEFS = [
    ([1, -1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]),
    ([0, 0, 1, -1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]),
    ([0, 0, 0, 0, 1, -1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]),
]

VALID_S3_PERMS = {
    (0, 1, 2, 3, 4, 5),
    (0, 1, 4, 5, 2, 3),
    (2, 3, 0, 1, 4, 5),
    (2, 3, 4, 5, 0, 1),
    (4, 5, 0, 1, 2, 3),
    (4, 5, 2, 3, 0, 1),
}


def is_exact_int(x):
    return type(x) is int


def lin_comb_vec6(coeffs, rows):
    if len(coeffs) != len(rows):
        fail(f"lin_comb length mismatch: {len(coeffs)} vs {len(rows)}")
    out = [0, 0, 0, 0, 0, 0]
    for c, r in zip(coeffs, rows):
        if not is_exact_int(c):
            fail("Non-integer witness coefficient")
        if c == 0:
            continue
        for j in range(DIM):
            out[j] += c * r[j]
    return out


def check_witness(target_rows, source_rows, wit, max_allowed_scale):
    if not isinstance(wit, dict):
        fail("Witness must be a dict")
    unlocks = wit.get("unlocks")
    exprs = wit.get("exprs")
    if not isinstance(unlocks, list) or not isinstance(exprs, list):
        fail("Witness missing unlocks/exprs lists")
    cur = [list(r) for r in source_rows]
    for step in unlocks:
        if not isinstance(step, list) or len(step) != 3:
            fail("Malformed unlock step")
        cid, scale, coeffs = step
        if not is_exact_int(cid) or cid not in (0, 1, 2):
            fail(f"Invalid unlock copy id: {cid}")
        if not is_exact_int(scale) or scale < 1 or scale > max_allowed_scale:
            fail(f"Invalid unlock scale: {scale} (max {max_allowed_scale})")
        dvec, xvec, yvec = UNLOCK_DEFS[cid]
        lc = lin_comb_vec6(coeffs, cur)
        rhs = [scale * x for x in dvec]
        if lc != rhs:
            fail(f"Unlock check failed: {lc} != {rhs}")
        cur.append(list(xvec))
        cur.append(list(yvec))
    if len(exprs) != len(target_rows):
        fail(f"Witness exprs length mismatch: {len(exprs)} vs {len(target_rows)}")
    for tv, ex in zip(target_rows, exprs):
        if not isinstance(ex, list) or len(ex) != 2:
            fail("Malformed expr entry")
        scale, coeffs = ex
        if not is_exact_int(scale) or scale < 1 or scale > max_allowed_scale:
            fail(f"Invalid expr scale: {scale} (max {max_allowed_scale})")
        lc = lin_comb_vec6(coeffs, cur)
        rhs = [scale * x for x in tv]
        if lc != rhs:
            fail(f"Expr check failed: {lc} != {rhs}")


def block_mask(rows):
    m = 0
    for r in rows:
        if r[0] != 0 or r[1] != 0:
            m |= 1
        if r[2] != 0 or r[3] != 0:
            m |= 2
        if r[4] != 0 or r[5] != 0:
            m |= 4
    return m


def expected_ns5_masks(fam, k):
    """Exact mask -> integer coefficient map for M5, M5Sw, C5, C5Sw >= 0."""
    if not is_exact_int(k) or k < 1:
        fail(f"Invalid ns5 parameter k={k}")
    if fam not in ("M5", "M5Sw", "C5", "C5Sw"):
        fail(f"Unknown ns5 family: {fam}")
    mc = {}

    def add_cmi(xm, ym, wm, mult):
        for mk, c in ((xm | wm, mult), (ym | wm, mult), (xm | ym | wm, -mult)):
            mc[mk] = mc.get(mk, 0) + c
        if wm:
            mc[wm] = mc.get(wm, 0) - mult

    c2 = (k * (k - 1)) // 2
    if fam in ("M5", "C5"):
        add_cmi(1, 2, 0, -k)
        add_cmi(1, 2, 4, k)
        add_cmi(1, 2, 8, k)
        add_cmi(4, 8, 0, k)
    else:
        add_cmi(1, 4, 0, -k)
        add_cmi(1, 4, 2, k)
        add_cmi(1, 4, 8, k)
        add_cmi(2, 8, 0, k)

    if fam in ("M5", "M5Sw"):
        add_cmi(2, 16, 1, 1)
        add_cmi(1, 16, 2, k)
        add_cmi(1, 2, 16, k)
        if c2:
            add_cmi(1, 4, 2, c2)
            add_cmi(1, 2, 4, c2)
    else:
        add_cmi(1, 2, 16, 1)
        add_cmi(1, 16, 2, k)
        add_cmi(2, 16, 1, k)
        if c2:
            add_cmi(1, 4, 2, c2)
            add_cmi(2, 4, 1, c2)

    return {mk: c for mk, c in mc.items() if c != 0}


DFZ7_MASKS = {
    1: -3, 2: -4, 3: 5, 4: -3, 5: 6, 6: 7, 7: -8,
    9: 2, 10: 2, 11: -2, 12: -2,
}


def derive_m5_new_coeffs(k):
    """Derive exact 12-anchor integer coefficients for -M5_new(k) <= 0 directly from
    M5(k)(a=X1+Y2+U, b=(X1,Y1), c=X1+X2+U, d=X1+Y2, z=X1+X2+U) >= 0
    plus the 1-step unlock-submodularity H(X1+X2+U, X1+Y2) >= L + h(1,0) + h(si+2,sj) - h(2,0).

    Anchor slots:
      0:L, 1:h(1,0), 2:h(0,1), 3:h(2,0), 4:h(1,1), 5:h(0,2),
      6:h(si,sj), 7:h(si+1,sj), 8:h(si,sj+1), 9:h(si+2,sj), 10:h(si+1,sj+1), 11:h(si,sj+2).
    """
    mc = expected_ns5_masks("M5", k)
    # Map each 5-bit mask (with z=c, so bit 4 merges into bit 2) to anchor decomposition:
    # Base 4-bit mask over {a=1, b=2, c=4, d=8}:
    mask4_to_anc = {
        1:  {10: 1},                # a = X1+Y2+U
        2:  {0: 1},                 # b = (X1,Y1)
        3:  {0: 1, 8: 1},           # ab = (X1,Y1, Y2+U)
        4:  {9: 1},                 # c = X1+X2+U
        5:  {0: 1, 7: 1},           # ac -> X2-Y2 unlocks (X2,Y2), plus X1+U
        6:  {0: 1, 7: 1},           # bc = (X1,Y1, X2+U)
        7:  {0: 2, 6: 1},           # abc = (X1,Y1,X2,Y2,U)
        8:  {4: 1},                 # d = X1+Y2
        9:  {4: 1, 6: 1},           # ad = (X1+Y2, U)
        10: {0: 1, 2: 1},           # bd = (X1,Y1, Y2)
        11: {0: 1, 2: 1, 6: 1},     # abd = (X1,Y1,Y2,U)
        12: {0: 1, 1: 1, 9: 1, 3: -1},  # cd lower bound (valid since coeff of mask 12 in M5(k) is -k < 0!)
    }
    if mc.get(12, 0) >= 0:
        fail("Internal check: mask 12 must have negative coeff in M5(k) to apply lower bound on H(cd)")
    y = [0] * 12
    for mk, coeff in mc.items():
        # Merge bit 4 (z) into bit 2 (c) since z = c
        m4 = (mk & 15) | (4 if (mk & 16) else 0)
        if m4 not in mask4_to_anc:
            fail(f"Unexpected mask {m4} in M5_new derivation")
        # -M5(k) <= 0 => multiply by -coeff
        for slot, s_c in mask4_to_anc[m4].items():
            y[slot] += (-coeff) * s_c
    return y


def verify_certificate(cert):
    if not isinstance(cert, dict):
        fail("Certificate must be a JSON object")
    N_grid = cert.get("grid_N")
    max_scale = cert.get("max_witness_scale")
    P_int = cert.get("P_int")
    Q_int = cert.get("Q_int")
    subs = cert.get("subs")
    anchor_wits = cert.get("anchor_wits")

    if not is_exact_int(N_grid) or N_grid < 3 or N_grid > 100:
        fail(f"Invalid grid_N: {N_grid}")
    if not is_exact_int(max_scale) or max_scale not in (1, 2):
        fail(f"Invalid max_witness_scale (must be 1 or 2 for 2-torsion-free / all abelian): {max_scale}")
    if not is_exact_int(P_int) or P_int <= 0:
        fail(f"Invalid P_int: {P_int}")
    if not is_exact_int(Q_int) or Q_int <= 0:
        fail(f"Invalid Q_int: {Q_int}")
    if not isinstance(subs, list) or len(subs) < 10:
        fail("Invalid subs table")
    for u, rows in enumerate(subs):
        if not isinstance(rows, list):
            fail(f"Malformed subspace {u}")
        for r in rows:
            if not isinstance(r, list) or len(r) != DIM or not all(is_exact_int(x) for x in r):
                fail(f"Malformed Vec6 in subspace {u}")

    n_sub = len(subs)
    if not isinstance(anchor_wits, list) or len(anchor_wits) != 10:
        fail("anchor_wits must have length 10")
    for k in range(10):
        pair = anchor_wits[k]
        if not isinstance(pair, list) or len(pair) != 2:
            fail(f"Malformed anchor_wits[{k}]")
        check_witness(subs[k], CANONICAL_ANCHORS[k], pair[0], max_scale)
        check_witness(CANONICAL_ANCHORS[k], subs[k], pair[1], max_scale)

    M = N_grid + 1

    def g_slot(i, j):
        if not (is_exact_int(i) and is_exact_int(j) and 0 <= i < M and 0 <= j < M):
            fail(f"Grid index out of range: ({i}, {j})")
        return 1 + i * M + j

    n_gvar = 1 + M * M

    def h_slot(u):
        if not (is_exact_int(u) and 0 <= u < n_sub):
            fail(f"Subspace index out of range: {u}")
        return n_gvar + u

    lin = [0] * (n_gvar + n_sub)
    rhs_total = 0

    # Cache derived M5_new(k) vectors
    m5_new_cache = {}

    def get_m5_new(k_m):
        if k_m not in m5_new_cache:
            m5_new_cache[k_m] = derive_m5_new_coeffs(k_m)
        return m5_new_cache[k_m]

    # 1. Grid inequality rows
    for row in cert.get("grid_ub_rows", []):
        if not isinstance(row, list) or len(row) < 2:
            fail("Malformed grid_ub_row")
        tag, w = row[0], row[1]
        if not is_exact_int(w) or w <= 0:
            fail(f"Non-positive weight in grid_ub_row {tag}: {w}")
        if tag == "g11_le_S":
            if len(row) != 2:
                fail("Malformed g11_le_S")
            lin[g_slot(1, 1)] += w
            rhs_total += w
        elif tag == "g_absorb":
            if len(row) != 4:
                fail("Malformed g_absorb")
            i, j = row[2], row[3]
            lin[g_slot(i, j)] += w
            rhs_total += w * (i + j)
        elif tag == "mono_i":
            if len(row) != 4:
                fail("Malformed mono_i")
            i, j = row[2], row[3]
            lin[g_slot(i, j)] += w
            lin[g_slot(i + 1, j)] -= w
        elif tag == "mono_j":
            if len(row) != 4:
                fail("Malformed mono_j")
            i, j = row[2], row[3]
            lin[g_slot(i, j)] += w
            lin[g_slot(i, j + 1)] -= w
        elif tag == "conc_i":
            if len(row) != 4:
                fail("Malformed conc_i")
            i, j = row[2], row[3]
            lin[g_slot(i + 2, j)] += w
            lin[g_slot(i, j)] += w
            lin[g_slot(i + 1, j)] -= 2 * w
        elif tag == "conc_j":
            if len(row) != 4:
                fail("Malformed conc_j")
            i, j = row[2], row[3]
            lin[g_slot(i, j + 2)] += w
            lin[g_slot(i, j)] += w
            lin[g_slot(i, j + 1)] -= 2 * w
        elif tag == "madiman2d":
            if len(row) != 4:
                fail("Malformed madiman2d")
            i, j = row[2], row[3]
            lin[g_slot(i + 1, j + 1)] += w
            lin[g_slot(i, j)] += w
            lin[g_slot(i + 1, j)] -= w
            lin[g_slot(i, j + 1)] -= w
        elif tag == "link":
            if len(row) != 4:
                fail("Malformed link")
            i, j = row[2], row[3]
            lin[0] += w
            lin[g_slot(i, j)] += w
            lin[g_slot(i + 1, j)] -= w
            lin[g_slot(i, j + 1)] -= w
        elif tag in ("m5_new", "m5_new_sw"):
            if len(row) != 5:
                fail(f"Malformed {tag}")
            k_m, si, sj = row[2], row[3], row[4]
            y12 = get_m5_new(k_m)
            if tag == "m5_new":
                slots = [
                    0, g_slot(1, 0), g_slot(0, 1), g_slot(2, 0), g_slot(1, 1), g_slot(0, 2),
                    g_slot(si, sj), g_slot(si + 1, sj), g_slot(si, sj + 1),
                    g_slot(si + 2, sj), g_slot(si + 1, sj + 1), g_slot(si, sj + 2),
                ]
            else:
                slots = [
                    0, g_slot(0, 1), g_slot(1, 0), g_slot(0, 2), g_slot(1, 1), g_slot(2, 0),
                    g_slot(si, sj), g_slot(si, sj + 1), g_slot(si + 1, sj),
                    g_slot(si, sj + 2), g_slot(si + 1, sj + 1), g_slot(si + 2, sj),
                ]
            for idx_k in range(12):
                if y12[idx_k]:
                    lin[slots[idx_k]] += w * y12[idx_k]
        else:
            fail(f"Unknown grid_ub_row tag: {tag}")

    # 2. Grid equality rows
    for row in cert.get("grid_eq_rows", []):
        if not isinstance(row, list) or len(row) < 2:
            fail("Malformed grid_eq_row")
        tag, w = row[0], row[1]
        if not is_exact_int(w):
            fail("Non-integer weight in grid_eq_row")
        if tag == "g00":
            if len(row) != 2:
                fail("Malformed g00")
            lin[g_slot(0, 0)] += w
        elif tag == "anchor_link":
            if len(row) != 6:
                fail("Malformed anchor_link")
            k, is_L, gi, gj = row[2], row[3], row[4], row[5]
            if not is_exact_int(k) or not (0 <= k < 10):
                fail(f"Invalid anchor_link k={k}")
            exp_is_L, exp_gi, exp_gj = ANCHOR_GRID_TARGETS[k]
            if (is_L, gi, gj) != (exp_is_L, exp_gi, exp_gj):
                fail(f"Invalid anchor_link target for anchor {k}: {(is_L, gi, gj)}")
            lin[h_slot(k)] += w
            if is_L:
                lin[0] -= w
            else:
                lin[g_slot(gi, gj)] -= w
        else:
            fail(f"Unknown grid_eq_row tag: {tag}")

    # 3. Grid drops and absorbs
    for item in cert.get("grid_drops", []):
        if not isinstance(item, list) or len(item) != 3:
            fail("Malformed grid_drop")
        i, j, w = item
        if not is_exact_int(w) or w <= 0:
            fail(f"Non-positive grid_drop weight: {w}")
        lin[g_slot(i, j)] -= w

    for item in cert.get("grid_absorbs", []):
        if not isinstance(item, list) or len(item) != 3:
            fail("Malformed grid_absorb")
        i, j, w = item
        if not is_exact_int(w) or w <= 0:
            fail(f"Non-positive grid_absorb weight: {w}")
        lin[g_slot(i, j)] += w
        rhs_total += w * (i + j)

    # 4. 3-copy cone inequality rows
    for row in cert.get("cone_ub_rows", []):
        if not isinstance(row, list) or len(row) < 2:
            fail("Malformed cone_ub_row")
        tag, w = row[0], row[1]
        if not is_exact_int(w) or w <= 0:
            fail(f"Non-positive weight in cone_ub_row {tag}: {w}")
        if tag == "support":
            if len(row) != 5:
                fail("Malformed support row")
            u, sid_idx, wit = row[2], row[3], row[4]
            if not is_exact_int(sid_idx) or not (0 <= sid_idx < 9):
                fail(f"Invalid support index: {sid_idx}")
            check_witness(subs[u], SUPPORT_TARGETS[sid_idx], wit, max_scale)
            lin[h_slot(u)] += w
            rhs_total += w
        elif tag == "mono":
            if len(row) != 5:
                fail("Malformed mono row")
            ui, uj, wit = row[2], row[3], row[4]
            check_witness(subs[ui], subs[uj], wit, max_scale)
            lin[h_slot(ui)] += w
            lin[h_slot(uj)] -= w
        elif tag == "submod":
            if len(row) != 9:
                fail("Malformed submod row")
            ui, uj, ujn, umt, wj, wmi, wmj = row[2:]
            check_witness(subs[ujn], subs[ui] + subs[uj], wj, max_scale)
            check_witness(subs[umt], subs[ui], wmi, max_scale)
            check_witness(subs[umt], subs[uj], wmj, max_scale)
            lin[h_slot(ujn)] += w
            lin[h_slot(umt)] += w
            lin[h_slot(ui)] -= w
            lin[h_slot(uj)] -= w
        elif tag == "ns4_dfz7":
            if len(row) != 4:
                fail("Malformed ns4_dfz7 row")
            vs, masks_data = row[2], row[3]
            if not isinstance(vs, list) or len(vs) != 4:
                fail("ns4_dfz7 requires 4 variables")
            for v in vs:
                h_slot(v)
            seen_masks = {}
            for entry in masks_data:
                if not isinstance(entry, list) or len(entry) != 5:
                    fail("Malformed ns4_dfz7 mask entry")
                mk, coeff, u_m, wf, wb = entry
                if not is_exact_int(mk) or not (1 <= mk < 16) or not is_exact_int(coeff):
                    fail("Invalid ns4_dfz7 mask/coeff")
                joined = []
                for bit in range(4):
                    if (mk >> bit) & 1:
                        joined.extend(subs[vs[bit]])
                check_witness(subs[u_m], joined, wf, max_scale)
                check_witness(joined, subs[u_m], wb, max_scale)
                seen_masks[mk] = seen_masks.get(mk, 0) + coeff
                lin[h_slot(u_m)] -= w * coeff
            if {mk: c for mk, c in seen_masks.items() if c != 0} != DFZ7_MASKS:
                fail("ns4_dfz7 mask coefficients do not match DFZ_7 identity")
        elif tag == "ns5":
            if len(row) != 6:
                fail("Malformed ns5 row")
            fam, k, vs, masks_data = row[2], row[3], row[4], row[5]
            if not isinstance(vs, list) or len(vs) != 5:
                fail("ns5 requires 5 variables")
            for v in vs:
                h_slot(v)
            expected = expected_ns5_masks(fam, k)
            seen_masks = {}
            for entry in masks_data:
                if not isinstance(entry, list) or len(entry) != 5:
                    fail("Malformed ns5 mask entry")
                mk, coeff, u_m, wf, wb = entry
                if not is_exact_int(mk) or not (1 <= mk < 32) or not is_exact_int(coeff):
                    fail("Invalid ns5 mask/coeff")
                joined = []
                for bit in range(5):
                    if (mk >> bit) & 1:
                        joined.extend(subs[vs[bit]])
                check_witness(subs[u_m], joined, wf, max_scale)
                check_witness(joined, subs[u_m], wb, max_scale)
                seen_masks[mk] = seen_masks.get(mk, 0) + coeff
                lin[h_slot(u_m)] -= w * coeff
            if {mk: c for mk, c in seen_masks.items() if c != 0} != expected:
                fail(f"ns5 mask coefficients do not match {fam}({k})")
        else:
            fail(f"Unknown cone_ub_row tag: {tag}")

    # 5. 3-copy cone equality rows
    for row in cert.get("cone_eq_rows", []):
        if not isinstance(row, list) or len(row) < 2:
            fail("Malformed cone_eq_row")
        tag, w = row[0], row[1]
        if not is_exact_int(w):
            fail("Non-integer weight in cone_eq_row")
        if tag == "zero":
            if len(row) != 3:
                fail("Malformed zero row")
            u = row[2]
            if len(subs[u]) != 0:
                fail(f"zero row subspace {u} is not empty")
            lin[h_slot(u)] += w
        elif tag == "perm":
            if len(row) != 7:
                fail("Malformed perm row")
            ui, uj, p, wf, wb = row[2:]
            if not isinstance(p, list) or tuple(p) not in VALID_S3_PERMS:
                fail(f"Invalid S_3 copy permutation: {p}")
            perm_rows = [[r[p[c]] for c in range(DIM)] for r in subs[ui]]
            check_witness(subs[uj], perm_rows, wf, max_scale)
            check_witness(perm_rows, subs[uj], wb, max_scale)
            lin[h_slot(ui)] += w
            lin[h_slot(uj)] -= w
        elif tag == "indep":
            if len(row) != 7:
                fail("Malformed indep row")
            ujid, ui, uj, wf, wb = row[2:]
            if (block_mask(subs[ui]) & block_mask(subs[uj])) != 0:
                fail(f"indep row subspaces {ui} and {uj} do not have disjoint copy blocks")
            joined = subs[ui] + subs[uj]
            check_witness(subs[ujid], joined, wf, max_scale)
            check_witness(joined, subs[ujid], wb, max_scale)
            lin[h_slot(ujid)] += w
            lin[h_slot(ui)] -= w
            lin[h_slot(uj)] -= w
        else:
            fail(f"Unknown cone_eq_row tag: {tag}")

    # 6. 3-copy cone drops and absorbs (H(u) >= 0 and H(u) <= H(X1,Y1,X2,Y2,X3,Y3) = 3*L)
    for item in cert.get("cone_drops", []):
        if not isinstance(item, list) or len(item) != 2:
            fail("Malformed cone_drop")
        u, w = item
        if not is_exact_int(w) or w <= 0:
            fail(f"Non-positive cone_drop weight: {w}")
        lin[h_slot(u)] -= w

    for item in cert.get("cone_absorbs", []):
        if not isinstance(item, list) or len(item) != 2:
            fail("Malformed cone_absorb")
        u, w = item
        if not is_exact_int(w) or w <= 0:
            fail(f"Non-positive cone_absorb weight: {w}")
        lin[h_slot(u)] += w
        lin[0] -= 3 * w

    # 7. Exact cancellation check!
    if rhs_total != Q_int:
        fail(f"RHS mismatch: rhs_total={rhs_total} != Q_int={Q_int}")
    if lin[0] != P_int:
        fail(f"L-coefficient mismatch: lin[0]={lin[0]} != P_int={P_int}")
    for idx_v in range(1, len(lin)):
        if lin[idx_v] != 0:
            fail(f"Nonzero residual at variable {idx_v}: {lin[idx_v]}")

    lam = Fraction(Q_int, P_int)
    c3a = Fraction(2 * Q_int - P_int, Q_int)
    return lam, c3a


def run_negative_controls(cert):
    controls = []

    # NC1: Decrement Q_int by 1
    c1 = copy.deepcopy(cert)
    c1["Q_int"] -= 1
    controls.append(("NC1_Q_minus_1", c1))

    # NC2: Increment P_int by 1
    c2 = copy.deepcopy(cert)
    c2["P_int"] += 1
    controls.append(("NC2_P_plus_1", c2))

    # NC3: Corrupt a witness coefficient
    c3 = copy.deepcopy(cert)
    c3["anchor_wits"][1][0]["exprs"][0][1][0] += 1
    controls.append(("NC3_corrupt_witness", c3))

    # NC4: Flip a grid inequality multiplier negative
    c4 = copy.deepcopy(cert)
    c4["grid_ub_rows"][0][1] = -c4["grid_ub_rows"][0][1]
    controls.append(("NC4_negative_weight", c4))

    # NC5: Corrupt an ns5 mask coefficient
    c5 = copy.deepcopy(cert)
    found_ns5 = False
    for row in c5["cone_ub_rows"]:
        if row[0] == "ns5":
            row[5][0][1] += 1
            found_ns5 = True
            break
    if not found_ns5:
        fail("No ns5 row found for NC5")
    controls.append(("NC5_corrupt_ns5_mask", c5))

    # NC6: Break disjoint-block independence in an indep row
    c6 = copy.deepcopy(cert)
    found_ind = False
    for row in c6["cone_eq_rows"]:
        if row[0] == "indep":
            row[3] = 0  # anchor 0 uses block 1; pair with itself or another block-1 sub
            row[4] = 1
            found_ind = True
            break
    if not found_ind:
        fail("No indep row found for NC6")
    controls.append(("NC6_non_disjoint_indep", c6))

    # NC7: Corrupt an S_3 permutation row to an invalid permutation
    c7 = copy.deepcopy(cert)
    found_perm = False
    for row in c7["cone_eq_rows"]:
        if row[0] == "perm":
            row[4] = [1, 0, 2, 3, 4, 5]  # swaps X1 <-> Y1 (not an S_3 copy perm!)
            found_perm = True
            break
    if not found_perm:
        fail("No perm row found for NC7")
    controls.append(("NC7_invalid_perm", c7))

    # NC8: Drop one grid_drops or cone_drops entry (breaks exact cancellation)
    c8 = copy.deepcopy(cert)
    if c8["grid_drops"]:
        c8["grid_drops"].pop()
    elif c8["cone_drops"]:
        c8["cone_drops"].pop()
    else:
        fail("No drop entry found for NC8")
    controls.append(("NC8_missing_drop", c8))

    passed = 0
    for name, mutated in controls:
        try:
            verify_certificate(mutated)
        except VerificationError as exc:
            passed += 1
            print(f"  [PASS NC] {name}: rejected ({exc})")
        else:
            fail(f"Negative control {name} was UNEXPECTEDLY ACCEPTED!")
    return passed, len(controls)


def main():
    t0 = time.monotonic_ns()
    script_path = os.path.abspath(__file__)
    check_ast_zero_float_zero_assert(script_path)
    print("[PASS] AST self-audit: zero float literals, zero float() calls, zero assert statements.")

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(script_path), "cert_c3a_ub_v2.json"
    )
    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    lam, c3a = verify_certificate(cert)

    # Compare against Du2026-3a and NW2026-3a-UB (PR #1124) in exact Fractions
    du_c3a = Fraction(4687684450769913, 3593842235630380)
    nw_c3a = Fraction(16304563, 12500000)
    du_lam_all = Fraction(7194822468622638, 4999999966830215)
    nw_lam_tf = Fraction(12500000, 8695437)

    if not (c3a < nw_c3a and c3a < du_c3a):
        fail("Certificate bound does not strictly beat live records")

    margin_du = du_c3a - c3a
    margin_nw = nw_c3a - c3a
    margin_lam_tf = nw_lam_tf - lam
    margin_lam_all = du_lam_all - lam

    print("[PASS] Certificate verified in exact integer arithmetic!")
    print(f"  max_witness_scale = {cert['max_witness_scale']} "
          f"({'ALL abelian groups' if cert['max_witness_scale'] == 1 else '2-torsion-free abelian groups'})")
    print(f"  P_int   = {cert['P_int']}")
    print(f"  Q_int   = {cert['Q_int']}")
    print(f"  lambda <= {lam.numerator}/{lam.denominator} = {frac_to_decimal_str(lam, 12)}")
    print(f"  C_3a   <= {c3a.numerator}/{c3a.denominator} = {frac_to_decimal_str(c3a, 12)}")
    print(f"  Margin vs Du2026-3a (live)       : {frac_to_decimal_str(margin_du, 12)}")
    print(f"  Margin vs NW2026-3a-UB (PR #1124): {frac_to_decimal_str(margin_nw, 12)}")
    print(f"  Lambda margin vs PR #1124 (TF)   : {frac_to_decimal_str(margin_lam_tf, 12)}")
    print(f"  Lambda margin vs Du2026-3a (All) : {frac_to_decimal_str(margin_lam_all, 12)}")

    nc_pass, nc_total = run_negative_controls(cert)
    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"[PASS] Negative controls: {nc_pass}/{nc_total} rejected. Total runtime: {elapsed_ms} ms.")


if __name__ == "__main__":
    main()
