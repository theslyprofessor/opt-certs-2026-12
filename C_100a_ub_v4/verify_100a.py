#!/usr/bin/env python3
"""Standalone, zero-dependency, zero-float Python 3 stdlib verifier for C_100a.

Certifies an exact rational upper bound on the upper Banach density C_100a of
Lebesgue-measurable planar sets avoiding a unit equilateral triangle, strictly
improving the live main record [Tir2026-100a-v3] (54628664977 / 10^11).

Zero third-party packages. Zero math import. Zero float literals, float
operators, or float JSON scalars (AST-audited + strict JSON parser). Zero
assert statements. All probe geometry in (1/36) Z[sqrt(33), i*sqrt(3)], all
auxiliary hypermetric geometries realized explicitly in (1/(2*den)) Z[1, i*sqrt(3)]
or (1/den) Z^2, all combinatorial probe maxima certified in exact Python integer
arithmetic via overflow-guarded 64-bit SWAR radix packing and wing-symmetric DFS,
and global Bochner-Bessel positivity on [0, inf) certified in 64-bit scaled
integer interval arithmetic via self-certified Sonine-Lyapunov bounds (E(1) < 1
and E(16) < 16/25), exact alternating Taylor + DLMF Sec. 10.17(iii) / Watson
Sec. 7.32 Hankel J_0 enclosures, 3-point Cauchy quadratic interpolation with
blockwise M_3(a), and analytic tail bound.
"""

import array
import ast
import concurrent.futures
import gc
import gzip
import hashlib
import json
import multiprocessing
import operator
import os
import struct
import sys
import time
from collections import defaultdict
from itertools import combinations

itemgetter = operator.itemgetter

LIVE_RECORD_NUM = 54628664977
LIVE_RECORD_DEN = 100000000000


class VerificationError(Exception):
    """Raised whenever any certificate check fails."""


def fail(msg):
    raise VerificationError(msg)


def exact_isqrt(n):
    """Pure-integer floor(sqrt(n)) via Newton iteration (zero floats, no math import)."""
    if type(n) is not int or n < 0:
        fail(f"exact_isqrt called on invalid integer {n!r}")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def exact_gcd(a, b):
    """Pure-integer Euclidean GCD (zero floats, no math import)."""
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def iter_transfer_entries(tr):
    """Yield (pat, val) pairs from compact entries_flat or legacy entries format (mutually exclusive)."""
    has_flat = "entries_flat" in tr
    has_legacy = "entries" in tr
    if has_flat and has_legacy:
        fail("Transfer must not contain both entries_flat and entries")
    if has_flat:
        flat = tr["entries_flat"]
        if not isinstance(flat, list) or len(flat) % 2 != 0:
            fail("Transfer entries_flat must be an even-length list")
        for i in range(0, len(flat), 2):
            yield flat[i], flat[i + 1]
        return
    entries = tr.get("entries", [])
    if not isinstance(entries, list):
        fail("Transfer entries must be a list")
    for pair in entries:
        if not isinstance(pair, list) or len(pair) != 2:
            fail("Transfer entry must be a 2-element list")
        yield pair[0], pair[1]


def count_transfer_entries(tr):
    has_flat = "entries_flat" in tr
    has_legacy = "entries" in tr
    if has_flat and has_legacy:
        fail("Transfer must not contain both entries_flat and entries")
    if has_flat:
        flat = tr["entries_flat"]
        if not isinstance(flat, list) or len(flat) % 2 != 0:
            fail("Transfer entries_flat must be an even-length list")
        return len(flat) >> 1
    entries = tr.get("entries", [])
    if not isinstance(entries, list):
        fail("Transfer entries must be a list")
    return len(entries)


# =============================================================================
# 0. Self zero-float / zero-assert AST audit
# =============================================================================

BANNED_MODULES = frozenset({
    "math", "cmath", "numpy", "scipy", "mpmath", "decimal",
    "statistics", "random", "torch", "jax", "tensorflow", "numba", "importlib",
})
BANNED_NAMES = frozenset({"float", "complex", "round", "N", "__import__", "eval", "exec", "compile"})
BANNED_ATTR_CALLS = frozenset({
    "evalf", "n", "as_float", "to_float", "float64", "float32", "float16",
    "truediv", "__truediv__", "log", "log2", "log10", "exp", "sqrt", "sin", "cos", "tan",
    "asin", "acos", "atan", "atan2", "time",
})


def check_ast_zero_floats():
    """Self-audit: zero asserts, zero float/complex literals, zero ast.Div, zero banned names/imports."""
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            fail(f"AST audit failed: assert statement at line {node.lineno}")
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            fail(f"AST audit failed: non-exact literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".", 1)[0] in BANNED_MODULES:
                    fail(f"AST audit failed: banned import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".", 1)[0] in BANNED_MODULES:
                fail(f"AST audit failed: banned import from {node.module} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            fail(f"AST audit failed: banned identifier {node.id} at line {node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr in BANNED_ATTR_CALLS:
            fail(f"AST audit failed: banned attribute .{node.attr} at line {node.lineno}")
        if isinstance(node, ast.Div):
            fail(f"AST audit failed: true division '/' or '/=' forbidden at line {node.lineno}")


# =============================================================================
# 1. Exact Q(sqrt(33)) geometry and E(2) congruence transfer verification
# =============================================================================

def dist2_q33(p, q):
    """Exact squared distance in (1/1296) Z[sqrt(33)] for points in (1/36) Z[sqrt(33), i*sqrt(3)]."""
    a = p[0] - q[0]
    b = p[1] - q[1]
    c = p[2] - q[2]
    d = p[3] - q[3]
    return (a * a + 33 * b * b + 3 * c * c + 99 * d * d, 2 * (a * b + 3 * c * d))


def find_unit_triangles(coords):
    """Return exact sorted list of unit equilateral triangles (i, j, k), i < j < k."""
    n = len(coords)
    eset = set()
    for i in range(n):
        pi = coords[i]
        for j in range(i + 1, n):
            if dist2_q33(pi, coords[j]) == (1296, 0):
                eset.add((i, j))
    tris = []
    for i, j, k in combinations(range(n), 3):
        if (i, j) in eset and (i, k) in eset and (j, k) in eset:
            tris.append((i, j, k))
    return tris


def check_geometry_and_transfers(cert):
    """Check 1: distinct coordinates, unit-triangle counts, and E(2) congruence transfers."""
    probes = cert["probes"]
    transfers = cert["transfers"]
    if not probes:
        fail("Certificate has no probes")
    dmats = []
    total_tris = 0
    for p in probes:
        coords = p["coords"]
        n = p["n"]
        nC, nL, nR = p["nC"], p["nL"], p["nR"]
        if not all(type(x) is int for x in (n, nC, nL, nR)):
            fail(f"Probe {p.get('name')} has non-integer dimension field")
        if n <= 0 or len(coords) != n:
            fail(f"Probe {p.get('name')} has inconsistent vertex count")
        if nC + nL + nR != n or nC < 0 or nL < 0 or nR < 0:
            fail(f"Probe {p['name']} has invalid core/wing partition")
        sing = p.get("sing")
        if not isinstance(sing, list) or len(sing) != n or not all(type(x) is int for x in sing):
            fail(f"Probe {p['name']} has invalid singleton weights")
        pairs = p.get("pairs")
        if not isinstance(pairs, list):
            fail(f"Probe {p['name']} has invalid pairs list")
        seen_pairs = set()
        for entry in pairs:
            if not isinstance(entry, list) or len(entry) != 3:
                fail(f"Probe {p['name']} has malformed pair entry {entry!r}")
            pi_idx, pj_idx, pw = entry
            if not (type(pi_idx) is int and type(pj_idx) is int and type(pw) is int):
                fail(f"Probe {p['name']} has non-integer pair entry {entry!r}")
            if not (0 <= pi_idx < pj_idx < n):
                fail(f"Probe {p['name']} has invalid pair indices ({pi_idx}, {pj_idx})")
            if (pi_idx, pj_idx) in seen_pairs:
                fail(f"Probe {p['name']} has duplicate pair ({pi_idx}, {pj_idx})")
            seen_pairs.add((pi_idx, pj_idx))
        for pt in coords:
            if len(pt) != 4 or not all(type(x) is int for x in pt):
                fail(f"Probe {p['name']} has non-integer algebraic coordinate")
        dmat = [[dist2_q33(coords[i], coords[j]) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if dmat[i][j] == (0, 0):
                    fail(f"Probe {p['name']} has coincident vertices {i} and {j}")
        dmats.append(dmat)
        tris = find_unit_triangles(coords)
        total_tris += len(tris)

    total_entries = 0
    for tidx, tr in enumerate(transfers):
        pa = tr["pa"]
        pb = tr["pb"]
        w_u = tr["w_u"]
        w_v = tr["w_v"]
        u_list = tr["u_list"]
        v_list = tr["v_list"]
        if type(pa) is not int or type(pb) is not int or not (0 <= pa < len(probes) and 0 <= pb < len(probes)):
            fail(f"Transfer {tidx}: probe index out of range")
        if type(w_u) is not int or type(w_v) is not int or w_u <= 0 or w_v <= 0:
            fail(f"Transfer {tidx}: invalid multiplicities")
        if not u_list or not v_list:
            fail(f"Transfer {tidx}: empty vertex list")
        if len(u_list) * w_u != len(v_list) * w_v:
            fail(f"Transfer {tidx}: E(2) multiplicity imbalance {len(u_list)}*{w_u} != {len(v_list)}*{w_v}")

        k = len(u_list[0])
        if k <= 0:
            fail(f"Transfer {tidx}: zero arity")
        ref_u = u_list[0]
        ref_dmat = dmats[pa]
        for side_name, pid, vlist in (("u", pa, u_list), ("v", pb, v_list)):
            dm = dmats[pid]
            n_p = probes[pid]["n"]
            for copy_idx, verts in enumerate(vlist):
                if len(verts) != k or len(set(verts)) != k:
                    fail(f"Transfer {tidx} {side_name}[{copy_idx}]: bad arity or duplicate vertices")
                for vi in verts:
                    if type(vi) is not int or not (0 <= vi < n_p):
                        fail(f"Transfer {tidx} {side_name}[{copy_idx}]: vertex index out of range")
                for i in range(k):
                    vi = verts[i]
                    ru_i = ref_u[i]
                    for j in range(i + 1, k):
                        if dm[vi][verts[j]] != ref_dmat[ru_i][ref_u[j]]:
                            fail(f"Transfer {tidx} {side_name}[{copy_idx}]: Q(sqrt(33)) distance mismatch at ({i},{j})")

        seen_pats = set()
        nz_entries = 0
        limit_pat = 1 << k
        for pat, val in iter_transfer_entries(tr):
            if type(pat) is not int or type(val) is not int or not (0 <= pat < limit_pat):
                fail(f"Transfer {tidx}: invalid entry {(pat, val)}")
            if pat in seen_pats:
                fail(f"Transfer {tidx}: duplicate pattern {pat}")
            seen_pats.add(pat)
            if val != 0:
                nz_entries += 1
        total_entries += nz_entries

    return total_tris, len(transfers), total_entries


# =============================================================================
# 2. Exact auxiliary hypermetric inequalities (explicit planar coords + 2^m)
# =============================================================================

def _reduce_dist2_key(num, den2):
    """Canonical key ('rat', a, b) or ('sqrt_rat', num, den2) for sqrt(num / den2)."""
    if num <= 0 or den2 <= 0:
        fail(f"Non-positive squared distance {num}/{den2}")
    sn = exact_isqrt(num)
    sd = exact_isqrt(den2)
    if sn * sn == num and sd * sd == den2:
        g = exact_gcd(sn, sd)
        return ("rat", sn // g, sd // g)
    g = exact_gcd(num, den2)
    return ("sqrt_rat", num // g, den2 // g)


def aux_exact_coeffs(a):
    """Verify S(S-1) >= 0 exhaustively on {0,1}^m and derive pair coeffs from explicit R^2 coords."""
    kind = a["kind"]
    b_vec = a["b_vec"]
    lam = a["lam"]
    name = a.get("name", "<unnamed>")
    if type(lam) is not int or lam <= 0:
        fail(f"Aux {name}: non-positive integer multiplier {lam!r}")
    if not b_vec or not all(type(x) is int and x in (-1, 1) for x in b_vec):
        fail(f"Aux {name}: b_vec must be non-empty with entries in {{-1, +1}}")

    m_pts = len(b_vec)
    if m_pts > 16:
        fail(f"Aux {name}: m_pts={m_pts} exceeds exhaustive verification cap")

    # Exhaustive 2^m hypermetric identity check: S(S-1)/2 = sum_{b_i=-1} x_i + sum_{i<j} b_i b_j x_i x_j >= 0
    pos_mask = 0
    neg_mask = 0
    for i, bi in enumerate(b_vec):
        if bi == 1:
            pos_mask |= (1 << i)
        else:
            neg_mask |= (1 << i)
    m_neg = neg_mask.bit_count()
    for mask in range(1 << m_pts):
        p_cnt = (mask & pos_mask).bit_count()
        q_cnt = (mask & neg_mask).bit_count()
        s_val = p_cnt - q_cnt
        lhs_pair = q_cnt + ((p_cnt * (p_cnt - 1)) >> 1) + ((q_cnt * (q_cnt - 1)) >> 1) - p_cnt * q_cnt
        if s_val * (s_val - 1) != 2 * lhs_pair or lhs_pair < 0:
            fail(f"Aux {name}: hypermetric identity failed at mask {mask}")

    coeffs = defaultdict(int)
    if kind == "grid2d_hm":
        den = a["den"]
        pts = a["pts"]
        if type(den) is not int or den <= 0 or len(pts) != m_pts:
            fail(f"Aux {name}: invalid grid2d_hm spec")
        for pt in pts:
            if len(pt) != 2 or type(pt[0]) is not int or type(pt[1]) is not int:
                fail(f"Aux {name}: non-integer grid point {pt!r}")
        den2 = den * den
        for i in range(m_pts):
            for j in range(i + 1, m_pts):
                dx = pts[i][0] - pts[j][0]
                dy = pts[i][1] - pts[j][1]
                d2 = dx * dx + dy * dy
                if d2 <= 0:
                    fail(f"Aux {name}: coincident points {i}, {j}")
                dk = _reduce_dist2_key(d2, den2)
                coeffs[dk] += -b_vec[i] * b_vec[j]
    elif kind in ("tri7_hm", "tri7_rot_hm", "hex13_hm"):
        r1 = a["r1"]
        r2 = a["r2"]
        den = a["den"]
        if not (type(r1) is int and type(r2) is int and type(den) is int and 0 < r1 < r2 and den > 0):
            fail(f"Aux {name}: invalid radial spec {(r1, r2, den)!r}")
        # Explicit exact coordinates (u, v) representing (u + v*i*sqrt(3)) / (2*den) in R^2
        if kind == "tri7_hm":
            if m_pts != 7:
                fail(f"Aux {name}: tri7_hm requires 7 points")
            eisen_pts = [
                (0, 0),
                (2 * r1, 0), (-r1, r1), (-r1, -r1),
                (2 * r2, 0), (-r2, r2), (-r2, -r2),
            ]
        elif kind == "tri7_rot_hm":
            if m_pts != 7:
                fail(f"Aux {name}: tri7_rot_hm requires 7 points")
            eisen_pts = [
                (0, 0),
                (2 * r1, 0), (-r1, r1), (-r1, -r1),
                (-2 * r2, 0), (r2, r2), (r2, -r2),
            ]
        else:
            if m_pts != 13:
                fail(f"Aux {name}: hex13_hm requires 13 points")
            eisen_pts = [
                (0, 0),
                (2 * r1, 0), (r1, r1), (-r1, r1), (-2 * r1, 0), (-r1, -r1), (r1, -r1),
                (2 * r2, 0), (r2, r2), (-r2, r2), (-2 * r2, 0), (-r2, -r2), (r2, -r2),
            ]
        den2 = 4 * den * den
        for i in range(m_pts):
            ui, vi = eisen_pts[i]
            for j in range(i + 1, m_pts):
                du = ui - eisen_pts[j][0]
                dv = vi - eisen_pts[j][1]
                d2 = du * du + 3 * dv * dv
                if d2 <= 0:
                    fail(f"Aux {name}: coincident Eisenstein points {i}, {j}")
                dk = _reduce_dist2_key(d2, den2)
                coeffs[dk] += -b_vec[i] * b_vec[j]
    else:
        fail(f"Aux {name}: unsupported kind {kind!r}")

    return -m_neg, {k: v for k, v in coeffs.items() if v != 0}


def check_auxiliary_inequalities(cert):
    """Check 2: exhaustively verify all auxiliary hypermetric inequalities."""
    results = []
    for a in cert["aux_ineqs"]:
        d_coeff, coeffs = aux_exact_coeffs(a)
        results.append((a["lam"], d_coeff, coeffs))
    return results


# =============================================================================
# 3. Exact pure-stdlib zero-float probe maximization (64-bit SWAR radix DFS)
# =============================================================================

SWAR_OFFSET = 1 << 62
SWAR_BOUND_LIMIT = 1 << 61


def find_sym_perm(coords, nC, nL, nR):
    if nL != nR:
        return None
    n = len(coords)
    dmat = [[dist2_q33(coords[i], coords[j]) for j in range(n)] for i in range(n)]
    perm = list(range(n))
    for i in range(nL):
        perm[nC + i] = nC + nL + i
        perm[nC + nL + i] = nC + i
    for i in range(nC):
        cands = [j for j in range(nC) if all(dmat[i][nC + w] == dmat[j][nC + nL + w] for w in range(nL))]
        if len(cands) != 1:
            return None
        perm[i] = cands[0]
    for i in range(n):
        for j in range(n):
            if dmat[i][j] != dmat[perm[i]][perm[j]]:
                return None
    return perm


def evaluate_witness_mask(p, probe_transfers, pid, mask):
    """Independently check mask admissibility and exact integer score."""
    coords = p["coords"]
    n = p["n"]
    if type(mask) is not int or not (0 <= mask < (1 << n)):
        fail(f"Probe {p['name']}: invalid witness mask {mask!r}")
    tris = find_unit_triangles(coords)
    for a, b, c in tris:
        if ((mask >> a) & 1) and ((mask >> b) & 1) and ((mask >> c) & 1):
            fail(f"Probe {p['name']}: witness mask contains forbidden unit triangle {(a, b, c)}")

    sing = p["sing"]
    pair_mat = [[0] * n for _ in range(n)]
    for i, j, w in p["pairs"]:
        pair_mat[i][j] = w
        pair_mat[j][i] = w

    score = 0
    for i in range(n):
        if (mask >> i) & 1:
            score += sing[i]
            for j in range(i + 1, n):
                if (mask >> j) & 1:
                    score += pair_mat[i][j]

    for tr in probe_transfers:
        if count_transfer_entries(tr) == 0:
            continue
        emap = dict(iter_transfer_entries(tr))
        for side, plist, mult in (("pa", tr["u_list"], tr["w_u"]), ("pb", tr["v_list"], -tr["w_v"])):
            if tr[side] != pid:
                continue
            for verts in plist:
                pat = 0
                for bi, v in enumerate(verts):
                    if (mask >> v) & 1:
                        pat |= (1 << bi)
                v_w = emap.get(pat)
                if v_w:
                    score += mult * v_w
    return score


def _pack_signed_swar(vec, packer):
    """Exact base-2^64 integer sum_{j=0}^{n-1} vec[j] * 2^(64*j) for |vec[j]| < 2^61."""
    for v in vec:
        if type(v) is not int or abs(v) >= SWAR_BOUND_LIMIT:
            fail(f"_pack_signed_swar precondition violated: {v!r}")
    pos = [v if v > 0 else 0 for v in vec]
    neg = [-v if v < 0 else 0 for v in vec]
    return int.from_bytes(packer.pack(*pos), "little") - int.from_bytes(packer.pack(*neg), "little")


def _pack_biased_swar(vec, packer):
    """Exact base-2^64 integer sum_{j=0}^{n-1} (SWAR_OFFSET + vec[j]) * 2^(64*j)."""
    for v in vec:
        if type(v) is not int or abs(v) >= SWAR_BOUND_LIMIT:
            fail(f"_pack_biased_swar precondition violated: {v!r}")
    biased = [SWAR_OFFSET + v for v in vec]
    return int.from_bytes(packer.pack(*biased), "little")


def _finalize_probe_max(p_name, nC, sym, cross_tris, core_results, claimed_B):
    """Combine left/right wing maxima across symmetric core mask pairs and assert exact equality."""
    NEG_INF = -(1 << 100)
    global_max = NEG_INF
    csym = sym[:nC]
    for cm, (cs, ordL) in core_results.items():
        if not ordL:
            continue
        scm = 0
        for i in range(nC):
            if (cm >> i) & 1:
                scm |= (1 << csym[i])
        if scm < cm:
            continue
        if scm not in core_results:
            fail(f"Probe {p_name}: missing symmetric core mask {scm} for {cm}")
        _, ordR = core_results[scm]
        if not ordR:
            continue
        maxR = ordR[0]
        if cs + ordL[0] + maxR <= global_max:
            continue
        act_x = [(mL, mR) for cbit, mL, mR in cross_tris if cbit < 0 or ((cm >> cbit) & 1)]
        n_ordL = len(ordL)
        n_ordR = len(ordR)
        for iL in range(0, n_ordL, 2):
            vL = ordL[iL]
            if cs + vL + maxR <= global_max:
                break
            bLi = ordL[iL + 1]
            for iR in range(0, n_ordR, 2):
                vt = cs + vL + ordR[iR]
                if vt <= global_max:
                    break
                bRi = ordR[iR + 1]
                ok = True
                for mL, mR in act_x:
                    if ((bLi & mL) == mL) and ((bRi & mR) == mR):
                        ok = False
                        break
                if ok:
                    global_max = vt
                    break
    if global_max != claimed_B:
        fail(f"Probe {p_name}: exact global_max {global_max} != claimed_B {claimed_B}")
    return global_max


def verify_single_probe_task(args):
    """Top-level spawn worker for exact probe maximum via 64-bit SWAR radix DFS.

    Optional 6th tuple element root_bit (None, 0, or 1): when 0 or 1, evaluates
    only the corresponding root branch at depth 0 and returns partial core_results
    for exact merging in the coordinator (cutting wall time in half and RSS further).
    """
    if len(args) == 6:
        pid, p, probe_transfers, claimed_B, claimed_mask, root_bit = args
    elif len(args) == 5:
        pid, p, probe_transfers, claimed_B, claimed_mask = args
        root_bit = None
    else:
        fail(f"Malformed probe task tuple of length {len(args)}")
    args = None
    if root_bit not in (None, 0, 1):
        fail(f"Probe {p.get('name')}: invalid root_bit {root_bit!r}")
    t0 = time.monotonic_ns()

    coords = p["coords"]
    n, nC, nL, nR = p["n"], p["nC"], p["nL"], p["nR"]
    if not all(type(x) is int for x in (n, nC, nL, nR)):
        fail(f"Probe {p['name']}: non-integer probe dimensions")
    if n <= 0 or len(coords) != n or nC < 0 or nL < 0 or nR < 0 or n != nC + nL + nR:
        fail(f"Probe {p['name']}: inconsistent dimensions n={n}, len(coords)={len(coords)}, partition={(nC, nL, nR)}")
    if root_bit is not None and nC <= 0:
        fail(f"Probe {p['name']}: root_bit split requires nC > 0")
    sing = p["sing"]
    if len(sing) != n or not all(type(x) is int for x in sing):
        fail(f"Probe {p['name']}: invalid singleton weights")
    pair_mat = [[0] * n for _ in range(n)]
    seen_pairs = set()
    for entry in p["pairs"]:
        if len(entry) != 3:
            fail(f"Probe {p['name']}: malformed pair {entry!r}")
        i, j, w = entry
        if not (type(i) is int and type(j) is int and type(w) is int):
            fail(f"Probe {p['name']}: non-integer pair entry {entry!r}")
        if not (0 <= i < j < n):
            fail(f"Probe {p['name']}: pair indices out of range ({i}, {j})")
        if (i, j) in seen_pairs:
            fail(f"Probe {p['name']}: duplicate pair ({i}, {j})")
        seen_pairs.add((i, j))
        if (nC <= i < nC + nL and j >= nC + nL) or (nC <= j < nC + nL and i >= nC + nL):
            fail(f"Probe {p['name']}: unexpected cross-wing pair ({i}, {j})")
        pair_mat[i][j] = w
        pair_mat[j][i] = w

    sym = find_sym_perm(coords, nC, nL, nR)
    if sym is None or len(sym) != n or nL != nR:
        fail(f"Probe {p['name']}: expected wing symmetry")
    # Explicit structural verification of wing involution: sym^2 = id, sym(C)=C, sym(nC+v)=nC+nL+v
    for i in range(n):
        if sym[sym[i]] != i:
            fail(f"Probe {p['name']}: symmetry permutation is not an involution")
    for i in range(nC):
        if not (0 <= sym[i] < nC):
            fail(f"Probe {p['name']}: symmetry does not preserve core vertices")
    for v in range(nL):
        if sym[nC + v] != nC + nL + v or sym[nC + nL + v] != nC + v:
            fail(f"Probe {p['name']}: symmetry does not pair wings identically")
    for i in range(n):
        if sing[i] != sing[sym[i]]:
            fail(f"Probe {p['name']}: singleton weights not wing-symmetric")
        for j in range(i + 1, n):
            if pair_mat[i][j] != pair_mat[sym[i]][sym[j]]:
                fail(f"Probe {p['name']}: pair weights not wing-symmetric")

    if root_bit is None or root_bit == 0:
        w_score = evaluate_witness_mask(p, probe_transfers, pid, claimed_mask)
        if w_score != claimed_B:
            fail(f"Probe {p['name']}: witness score {w_score} != claimed_B {claimed_B}")

    tris = find_unit_triangles(coords)
    if {frozenset((sym[a], sym[b], sym[d])) for a, b, d in tris} != {frozenset(t) for t in tris}:
        fail(f"Probe {p['name']}: unit triangle set not invariant under wing symmetry")
    c_tris, l_tris, l_2c1w, l_1c2w, cross_tris_raw = [], [], [], [], []
    bL_set, bR_set = set(), set()
    for a, b, d in tris:
        vs = (a, b, d)
        cs = sorted(v for v in vs if v < nC)
        ls = [v - nC for v in vs if nC <= v < nC + nL]
        rs = [v - nC - nL for v in vs if v >= nC + nL]
        if len(cs) == 3:
            c_tris.append((cs[0], cs[1], cs[2]))
        elif len(ls) == 3:
            l_tris.append((ls[0], ls[1], ls[2]))
        elif len(rs) == 3:
            pass
        elif len(cs) == 2 and len(ls) == 1:
            l_2c1w.append((cs[0], cs[1], ls[0]))
        elif len(cs) == 1 and len(ls) == 2:
            l_1c2w.append((cs[0], ls[0], ls[1]))
        elif len(cs) == 2 and len(rs) == 1:
            pass
        elif len(cs) == 1 and len(rs) == 2:
            pass
        else:
            cross_tris_raw.append((cs, ls, rs))
            bL_set.update(ls)
            bR_set.update(rs)

    bL = sorted(bL_set)
    bR = sorted(bR_set)
    if bL != bR:
        fail(f"Probe {p['name']}: asymmetric cross-wing boundaries")
    bL_idx = {v: i for i, v in enumerate(bL)}
    bR_idx = {v: i for i, v in enumerate(bR)}
    cross_tris = []
    for cs, ls, rs in cross_tris_raw:
        cbit = cs[0] if cs else -1
        mL = sum(1 << bL_idx[v] for v in ls)
        mR = sum(1 << bR_idx[v] for v in rs)
        cross_tris.append((cbit, mL, mR))

    wL_adm = [
        m for m in range(1 << nL)
        if all(not (((m >> a) & 1) and ((m >> b) & 1) and ((m >> d) & 1)) for a, b, d in l_tris)
    ]
    nWL = len(wL_adm)
    if nWL >= 65536:
        fail(f"Probe {p['name']}: nWL={nWL} exceeds uint16 index capacity")
    packer = struct.Struct(f"<{nWL}Q")
    nWL_bytes = 8 * nWL
    swar_limit = 1 << (64 * nWL)

    wL_base = [0] * nWL
    wL_bm = [0] * nWL
    for wi, m in enumerate(wL_adm):
        sc = 0
        for i in range(nL):
            if (m >> i) & 1:
                sc += sing[nC + i]
                for j in range(i + 1, nL):
                    if (m >> j) & 1:
                        sc += pair_mat[nC + i][nC + j]
        wL_base[wi] = sc
        bm = 0
        for bi, v in enumerate(bL):
            if (m >> v) & 1:
                bm |= (1 << bi)
        wL_bm[wi] = bm

    linL_raw = [[0] * nWL for _ in range(nC)]
    lin_abs_bound = 0
    for c_v in range(nC):
        vec = linL_raw[c_v]
        for i in range(nL):
            w = pair_mat[c_v][nC + i]
            if w != 0:
                bit = 1 << i
                for wi, m in enumerate(wL_adm):
                    if m & bit:
                        vec[wi] += w
        if vec:
            lin_abs_bound += max(abs(v) for v in vec)

    # Stream transfers one by one: verify BOTH core and wing symmetry, build compact canonical evalL / trC_at
    trC_at = [[] for _ in range(nC)]
    raw_evalL = {}
    wset_used_cwp = {}
    trC_sigs = []
    trC_sym_sigs = []
    trL_sigs = []
    trR_sym_sigs = []
    ent_intern = {}
    trL_abs_bound = 0
    sides_consumed = 0

    work_trs = list(probe_transfers)
    probe_transfers = None
    while work_trs:
        tr = work_trs.pop()
        raw_entries = list(iter_transfer_entries(tr))
        u_list_tr = tr["u_list"]
        v_list_tr = tr["v_list"]
        if not u_list_tr or not v_list_tr or not u_list_tr[0]:
            fail(f"Probe {p['name']}: empty transfer vertex list")
        k_tr = len(u_list_tr[0])
        pat_limit = 1 << k_tr
        for pat, w in raw_entries:
            if type(pat) is not int or type(w) is not int or not (0 <= pat < pat_limit):
                fail(f"Probe {p['name']}: invalid transfer entry {(pat, w)!r} for arity {k_tr}")
        entries = sorted(raw_entries)
        for idx_e in range(1, len(entries)):
            if entries[idx_e][0] == entries[idx_e - 1][0]:
                fail(f"Probe {p['name']}: duplicate transfer pattern {entries[idx_e][0]}")
        w_u_val = tr["w_u"]
        w_v_val = tr["w_v"]
        if type(w_u_val) is not int or type(w_v_val) is not int or w_u_val <= 0 or w_v_val <= 0:
            fail(f"Probe {p['name']}: invalid transfer multiplicities")
        ent_key = ";".join(f"{pat}:{w}" for pat, w in entries).encode("ascii") if entries else b""
        ent_id = ent_intern.setdefault(ent_key, len(ent_intern))
        max_ent_abs = max((abs(w) for _, w in entries), default=0)
        for side, plist, mult in (("pa", u_list_tr, w_u_val), ("pb", v_list_tr, -w_v_val)):
            tr_pid = tr[side]
            if type(tr_pid) is not int:
                fail(f"Probe {p['name']}: non-integer transfer probe index {tr_pid!r}")
            if tr_pid != pid:
                continue
            sides_consumed += 1
            if not entries:
                continue
            for verts in plist:
                if (len(verts) != k_tr or len(set(verts)) != k_tr or
                        not all(type(v) is int and 0 <= v < n for v in verts)):
                    fail(f"Probe {p['name']}: invalid transfer vertex list {verts!r}")
                c_pos = [(bi, v) for bi, v in enumerate(verts) if v < nC]
                l_pos = [(bi, v - nC) for bi, v in enumerate(verts) if nC <= v < nC + nL]
                r_pos = [(bi, v - nC - nL) for bi, v in enumerate(verts) if v >= nC + nL]
                if not l_pos and not r_pos:
                    d_c = max(v for _, v in c_pos)
                    trC_at[d_c].append((c_pos, {pat: w * mult for pat, w in entries}))
                    trC_sigs.append((tuple(verts), mult, ent_id))
                    trC_sym_sigs.append((tuple(sym[v] for v in verts), mult, ent_id))
                elif l_pos and not r_pos:
                    trL_sigs.append((tuple(verts), mult, ent_id))
                    trL_abs_bound += abs(mult) * max_ent_abs
                    cset = tuple(sorted(v for _, v in c_pos))
                    if not cset:
                        emap = {pat: w * mult for pat, w in entries}
                        for wi, m in enumerate(wL_adm):
                            pat = 0
                            for bi, v in l_pos:
                                if (m >> v) & 1:
                                    pat |= (1 << bi)
                            wL_base[wi] += emap.get(pat, 0)
                    else:
                        wk = tuple(sorted(v for _, v in l_pos))
                        bi_map = [(bi, wk.index(v)) for bi, v in l_pos]
                        c_mask_in_pat = sum(1 << bi for bi, _ in c_pos)
                        by_cpat = {}
                        used_s = wset_used_cwp.setdefault(wk, set())
                        for pat, w in entries:
                            cp = pat & c_mask_in_pat
                            cwp = 0
                            for bi, j in bi_map:
                                if (pat >> bi) & 1:
                                    cwp |= (1 << j)
                            cp_bucket = by_cpat.setdefault(cp, {})
                            if cwp in cp_bucket:
                                fail(f"Probe {p['name']}: aliased core+wing transfer pattern {pat}")
                            cp_bucket[cwp] = w * mult
                            used_s.add(cwp)
                        raw_evalL.setdefault(cset, []).append((c_pos, wk, by_cpat))
                elif r_pos and not l_pos:
                    trR_sym_sigs.append((tuple(sym[v] for v in verts), mult, ent_id))
                else:
                    fail(f"Probe {p['name']}: unexpected cross-wing transfer")

    trC_sigs.sort()
    trC_sym_sigs.sort()
    if trC_sigs != trC_sym_sigs:
        fail(f"Probe {p['name']}: core-only transfer tables not wing-symmetric")
    trL_sigs.sort()
    trR_sym_sigs.sort()
    if trL_sigs != trR_sym_sigs:
        fail(f"Probe {p['name']}: wing transfer tables not wing-symmetric")
    del trC_sigs, trC_sym_sigs, trL_sigs, trR_sym_sigs, ent_intern, work_trs

    # Choose fast SWAR-indicator mode when canonical wing indicators fit in <= 26 MB (e.g. X36),
    # otherwise use exact arbitrary-precision list DFS with compact uint16 indices (D36, D19_refl33).
    tot_used_cwp = sum(len(s) for s in wset_used_cwp.values())
    use_ind_mode = (tot_used_cwp * nWL_bytes) <= (26 * 1024 * 1024)

    # Strict provable SWAR lane non-overflow guard: every intermediate and leaf lane stays in (2^61, 3*2^61)
    base_abs_bound = max((abs(v) for v in wL_base), default=0)
    worst_lane_abs = base_abs_bound + lin_abs_bound + trL_abs_bound
    if worst_lane_abs >= SWAR_BOUND_LIMIT:
        fail(f"Probe {p['name']}: SWAR lane overflow risk ({worst_lane_abs} >= 2^61)")

    offset_list = [SWAR_OFFSET] * nWL
    all_offset_pk = int.from_bytes(packer.pack(*offset_list), "little")
    wL_base_pk = _pack_biased_swar(wL_base, packer)
    linL_pk = [_pack_signed_swar(vec, packer) for vec in linL_raw]
    del linL_raw, wL_base

    wset_map = {}
    for wk, used_s in wset_used_cwp.items():
        tmp = {}
        for wi, m in enumerate(wL_adm):
            cwp = 0
            for j, v in enumerate(wk):
                if (m >> v) & 1:
                    cwp |= (1 << j)
            if cwp in used_s:
                tmp.setdefault(cwp, []).append(wi)
        if use_ind_mode:
            ind_d = {}
            for cwp, wis in tmp.items():
                buf = bytearray(nWL_bytes)
                for wi in wis:
                    buf[wi << 3] = 1
                ind_d[cwp] = int.from_bytes(buf, "little")
            wset_map[wk] = ind_d
        else:
            wset_map[wk] = {cwp: array.array("H", wis) for cwp, wis in tmp.items()}
    del wset_used_cwp

    evalL = [[] for _ in range(nC)]
    for cset, items in raw_evalL.items():
        prepared = [(c_pos, wset_map[wk], by_cpat) for c_pos, wk, by_cpat in items]
        evalL[cset[-1]].append((cset, prepared, {}))
    del raw_evalL, wset_map
    gc.collect()

    c_tris_at = [[] for _ in range(nC)]
    for a, b, d in c_tris:
        c_tris_at[d].append((a, b))

    bucket_cache = {}
    def get_buckets(forbL, act_1c2w):
        key = (forbL, act_1c2w)
        res = bucket_cache.get(key)
        if res is not None:
            return res
        by_bm = {}
        for wi, m in enumerate(wL_adm):
            if m & forbL:
                continue
            ok = True
            for pm in act_1c2w:
                if (m & pm) == pm:
                    ok = False
                    break
            if ok:
                by_bm.setdefault(wL_bm[wi], []).append(wi)
        res = []
        for bm, idxs in by_bm.items():
            if len(idxs) == 1:
                res.append((bm, 0, idxs[0]))
            else:
                res.append((bm, 1, itemgetter(*idxs)))
        bucket_cache[key] = res
        return res

    NEG_INF = -(1 << 100)
    core_results = {}
    unpack_lanes = packer.unpack
    pack_lanes = packer.pack

    # Strict byte-bounded SWAR cache (<= 3 MB in indicator mode for X36, <= 4 MB for D36/D19_refl33)
    nz_cached = [0]
    cache_mb = 3 if use_ind_mode else 4
    GLOBAL_NZ_CAP = max(64, (cache_mb * 1024 * 1024) // nWL_bytes)
    lc_cache_max = (nC - 2) if use_ind_mode else min(6, nC - 2)

    def get_vec_pk(cset, prepared, cache, cm):
        lc = len(cset)
        if lc <= lc_cache_max:
            key = 0
            for i, v in enumerate(cset):
                if (cm >> v) & 1:
                    key |= (1 << i)
            if key in cache:
                return cache[key]
        else:
            key = -1
        if use_ind_mode:
            pk = 0
            for c_pos, cwp_ind, by_cpat in prepared:
                cp = 0
                for bi, v in c_pos:
                    if (cm >> v) & 1:
                        cp |= (1 << bi)
                wmap = by_cpat.get(cp)
                if wmap:
                    for cwp, val in wmap.items():
                        ind = cwp_ind.get(cwp)
                        if ind:
                            pk += val * ind
        else:
            vec = None
            for c_pos, wp_to_wis, by_cpat in prepared:
                cp = 0
                for bi, v in c_pos:
                    if (cm >> v) & 1:
                        cp |= (1 << bi)
                wmap = by_cpat.get(cp)
                if wmap:
                    if vec is None:
                        vec = offset_list.copy()
                    for wp, val in wmap.items():
                        wis = wp_to_wis.get(wp)
                        if wis is not None:
                            for wi in wis:
                                vec[wi] += val
            pk = (int.from_bytes(pack_lanes(*vec), "little") - all_offset_pk) if vec is not None else 0
        if key >= 0:
            cap = 32 if lc <= 5 else 16
            if pk == 0:
                if len(cache) < cap:
                    cache[key] = 0
            elif len(cache) >= cap:
                old_k = next(iter(cache))
                old_v = cache.pop(old_k)
                if old_v != 0:
                    nz_cached[0] -= 1
                cache[key] = pk
                nz_cached[0] += 1
            elif nz_cached[0] < GLOBAL_NZ_CAP:
                cache[key] = pk
                nz_cached[0] += 1
            elif cache:
                old_k = next(iter(cache))
                old_v = cache.pop(old_k)
                if old_v != 0:
                    nz_cached[0] -= 1
                    cache[key] = pk
                    nz_cached[0] += 1
        return pk

    def dfs_swar(d, cm, cs, sL_pk):
        if d == nC:
            if sL_pk < 0 or sL_pk >= swar_limit:
                fail(f"Probe {p['name']}: SWAR leaf range violation at cm={cm}")
            lanes = unpack_lanes(sL_pk.to_bytes(nWL_bytes, "little"))
            forbL = 0
            for c1, c2, w in l_2c1w:
                if ((cm >> c1) & 1) and ((cm >> c2) & 1):
                    forbL |= (1 << w)
            act_1c2w = tuple((1 << w1) | (1 << w2) for c1, w1, w2 in l_1c2w if (cm >> c1) & 1)
            buckets = get_buckets(forbL, act_1c2w)
            b_vals = []
            for bm, mode, g in buckets:
                v_biased = lanes[g] if mode == 0 else max(g(lanes))
                b_vals.append((v_biased - SWAR_OFFSET, bm))
            b_vals.sort(reverse=True)
            flat_b = array.array("q")
            for bv, bm in b_vals:
                flat_b.append(bv)
                flat_b.append(bm)
            core_results[cm] = (cs, flat_b)
            return

        bit_choices = (root_bit,) if (d == 0 and root_bit is not None) else (0, 1)
        for bit in bit_choices:
            if bit == 1:
                ok = True
                for a, b in c_tris_at[d]:
                    if ((cm >> a) & 1) and ((cm >> b) & 1):
                        ok = False
                        break
                if not ok:
                    continue
                cm1 = cm | (1 << d)
                cs1 = cs + sing[d]
                for i in range(d):
                    if (cm >> i) & 1:
                        cs1 += pair_mat[i][d]
                sL1 = sL_pk + linL_pk[d]
            else:
                cm1 = cm
                cs1 = cs
                sL1 = sL_pk

            for c_pos, emap in trC_at[d]:
                cp = 0
                for bi, v in c_pos:
                    if (cm1 >> v) & 1:
                        cp |= (1 << bi)
                cs1 += emap.get(cp, 0)

            for cset, prepared, cache in evalL[d]:
                pk = get_vec_pk(cset, prepared, cache, cm1)
                if pk:
                    sL1 += pk

            dfs_swar(d + 1, cm1, cs1, sL1)

    dfs_swar(0, 0, 0, wL_base_pk)
    del evalL, bucket_cache, linL_pk, offset_list, trC_at, wL_adm, wL_bm
    gc.collect()

    dt_ms = (time.monotonic_ns() - t0) // 1000000
    if root_bit is not None:
        return (p["name"], len(tris), root_bit, core_results, sym, cross_tris, worst_lane_abs, dt_ms, sides_consumed)

    global_max = _finalize_probe_max(p["name"], nC, sym, cross_tris, core_results, claimed_B)
    return (p["name"], len(tris), global_max, worst_lane_abs, dt_ms, sides_consumed)


# =============================================================================
# 4. Exact integer aggregation (zero floats)
# =============================================================================

def check_aggregation(cert, aux_parsed):
    """Check 4: independently recompute K, G, B, and active Bessel weights."""
    K = 0
    W = defaultdict(int)
    probes = cert["probes"]
    for p in probes:
        coords = p["coords"]
        n = p["n"]
        sing = p["sing"]
        if len(sing) != n or not all(type(x) is int for x in sing):
            fail(f"Probe {p['name']}: non-integer singleton weight in aggregation")
        K += sum(sing)
        seen_pairs = set()
        for entry in p["pairs"]:
            if len(entry) != 3:
                fail(f"Probe {p['name']}: malformed pair in aggregation")
            i, j, w = entry
            if not (type(i) is int and type(j) is int and type(w) is int and 0 <= i < j < n):
                fail(f"Probe {p['name']}: invalid pair {(i, j, w)!r} in aggregation")
            if (i, j) in seen_pairs:
                fail(f"Probe {p['name']}: duplicate pair ({i}, {j}) in aggregation")
            seen_pairs.add((i, j))
            d2 = dist2_q33(coords[i], coords[j])
            W[("q33", d2[0], d2[1])] += w

    for lam, d_coeff, coeffs in aux_parsed:
        if type(lam) is not int or lam <= 0 or type(d_coeff) is not int:
            fail(f"Invalid aux multiplier/d_coeff {(lam, d_coeff)!r} in aggregation")
        K += lam * d_coeff
        for dk, c_val in coeffs.items():
            if type(c_val) is not int:
                fail(f"Non-integer aux pair coefficient {c_val!r} in aggregation")
            W[dk] += lam * c_val

    et = cert["exact_totals"]
    if type(et.get("K")) is not int or K != et["K"]:
        fail(f"K mismatch: computed {K} != claimed {et.get('K')}")
    b_per = et.get("B_per_probe")
    if not isinstance(b_per, list) or len(b_per) != len(probes) or not all(type(x) is int for x in b_per):
        fail("B_per_probe must be an integer list matching probe count")
    masks = et.get("argmax_masks")
    if not isinstance(masks, list) or len(masks) != len(probes) or not all(type(x) is int for x in masks):
        fail("argmax_masks must be an integer list matching probe count")
    for p_idx, m_val in enumerate(masks):
        if not (0 <= m_val < (1 << probes[p_idx]["n"])):
            fail(f"argmax_masks[{p_idx}]={m_val} out of range")
    B_sum = sum(b_per)
    if type(et.get("B")) is not int or B_sum != et["B"]:
        fail(f"B mismatch: sum(B_per_probe) {B_sum} != claimed {et.get('B')}")

    radii_list = cert["bessel_radii"]
    weights_list = cert["bessel_weights"]
    if len(radii_list) != len(weights_list):
        fail(f"Bessel radii/weights length mismatch: {len(radii_list)} != {len(weights_list)}")

    claimed_W = {}
    for r, w in zip(radii_list, weights_list):
        if type(w) is not int or w == 0:
            fail(f"Invalid Bessel weight {w!r} (must be nonzero int)")
        if (not isinstance(r, list) or len(r) != 3 or
                not isinstance(r[0], str) or type(r[1]) is not int or type(r[2]) is not int):
            fail(f"Invalid Bessel radius tuple {r!r}")
        rk = (r[0], r[1], r[2])
        if rk in claimed_W:
            fail(f"Duplicate Bessel radius {rk}")
        claimed_W[rk] = w

    nz_W = {k: v for k, v in W.items() if v != 0}
    if nz_W != claimed_W:
        fail(f"Bessel weight table mismatch: {len(nz_W)} computed vs {len(claimed_W)} claimed")

    G = sum(nz_W.values())
    if type(et.get("G")) is not int or G != et["G"] or G != sum(weights_list):
        fail(f"G mismatch: computed {G} != claimed {et.get('G')}")
    return K, G, B_sum, len(nz_W)


# =============================================================================
# 5. Pure-stdlib 64-bit zero-float global Bessel positivity on [0, inf)
# =============================================================================

BITS = 64
S = 1 << BITS


def isqrt_floor(n):
    return exact_isqrt(n)


def isqrt_ceil(n):
    if type(n) is not int or n < 0:
        fail(f"isqrt_ceil called on invalid integer {n!r}")
    if n == 0:
        return 0
    s = exact_isqrt(n)
    return s if s * s == n else s + 1


def atan_inv_iv(m):
    G = 24
    SG = S << G
    m2 = m * m
    lo = 0
    hi = 0
    den = m
    last_hi = 0
    last_k = 0
    for k in range(60):
        q_den = den * (2 * k + 1)
        t_lo = SG // q_den
        t_hi = (SG + q_den - 1) // q_den
        if k % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        last_hi = t_hi
        last_k = k
        if t_hi == 0:
            break
        den *= m2
    if last_k % 2 == 0:
        lo -= last_hi + 1
    else:
        hi += last_hi + 1
    return (lo >> G, (hi + (1 << G) - 1) >> G)


def _init_constants():
    a5_lo, a5_hi = atan_inv_iv(5)
    a239_lo, a239_hi = atan_inv_iv(239)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    return (
        pi_lo, pi_hi,
        pi_lo >> 1, (pi_hi + 1) >> 1,
        pi_lo >> 2, (pi_hi + 3) >> 2,
        (2 * S * S) // pi_hi, (2 * S * S + pi_lo - 1) // pi_lo,
    )


(
    PI_LO, PI_HI,
    PI_HALF_LO, PI_HALF_HI,
    PI_QTR_LO, PI_QTR_HI,
    TWO_OVER_PI_LO, TWO_OVER_PI_HI,
) = _init_constants()


def sqrt_scaled_iv(x_lo, x_hi):
    if x_lo < 0 or x_hi < x_lo:
        fail(f"Invalid sqrt interval [{x_lo}, {x_hi}]")
    return (isqrt_floor(x_lo * S), isqrt_ceil(x_hi * S))


def mul_iv(a_lo, a_hi, b_lo, b_hi):
    p1 = a_lo * b_lo
    p2 = a_lo * b_hi
    p3 = a_hi * b_lo
    p4 = a_hi * b_hi
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return (lo >> BITS, (hi + S - 1) >> BITS)


def sin_cos_small_iv(u_mid, u_rad):
    """Exact interval enclosure of (sin(u), cos(u)) for |u_mid| < 1 via alternating Taylor."""
    if abs(u_mid) >= S:
        fail(f"sin_cos_small_iv argument out of range: |u_mid| >= 1")
    G = 16
    SG = S << G
    au_g = abs(u_mid) << G
    u2_lo = (au_g * au_g) // SG
    u2_hi = u2_lo + 1

    c_lo = SG
    c_hi = SG
    s_lo = au_g
    s_hi = au_g
    tc_lo = SG
    tc_hi = SG
    ts_lo = au_g
    ts_hi = au_g
    last_k = 0
    for k in range(1, 18):
        d_c = (2 * k - 1) * (2 * k) * SG
        d_s = (2 * k) * (2 * k + 1) * SG
        tc_lo = (tc_lo * u2_lo) // d_c
        tc_hi = (tc_hi * u2_hi + d_c - 1) // d_c
        ts_lo = (ts_lo * u2_lo) // d_s
        ts_hi = (ts_hi * u2_hi + d_s - 1) // d_s
        if k % 2 == 1:
            c_lo -= tc_hi
            c_hi -= tc_lo
            s_lo -= ts_hi
            s_hi -= ts_lo
        else:
            c_lo += tc_lo
            c_hi += tc_hi
            s_lo += ts_lo
            s_hi += ts_hi
        last_k = k
        if tc_hi <= 1 and ts_hi <= 1:
            break
    # Alternating series remainder (strictly decreasing for |u| < 1 from k >= 1)
    if last_k % 2 == 1:
        c_hi += tc_hi
        s_hi += ts_hi
    else:
        c_lo -= tc_hi
        s_lo -= ts_hi

    if u_mid < 0:
        s_lo, s_hi = -s_hi, -s_lo

    res_c_lo = (c_lo >> G) - u_rad - 1
    res_c_hi = ((c_hi + (1 << G) - 1) >> G) + u_rad + 1
    res_s_lo = (s_lo >> G) - u_rad - 1
    res_s_hi = ((s_hi + (1 << G) - 1) >> G) + u_rad + 1
    return (res_s_lo, res_s_hi, res_c_lo, res_c_hi)


def sin_cos_iv(x_lo, x_hi):
    if x_lo > x_hi:
        fail(f"sin_cos_iv called with reversed interval [{x_lo}, {x_hi}]")
    x_mid = (x_lo + x_hi) >> 1
    ph_mid = (PI_HALF_LO + PI_HALF_HI) >> 1
    if x_mid >= 0:
        q = (x_mid + (ph_mid >> 1)) // ph_mid
    else:
        q = -((-x_mid + (ph_mid >> 1)) // ph_mid)
    if q >= 0:
        u_lo = x_lo - q * PI_HALF_HI
        u_hi = x_hi - q * PI_HALF_LO
    else:
        u_lo = x_lo - q * PI_HALF_LO
        u_hi = x_hi - q * PI_HALF_HI
    u_mid = (u_lo + u_hi) >> 1
    u_rad = ((u_hi - u_lo + 1) >> 1) + 1
    s_lo, s_hi, c_lo, c_hi = sin_cos_small_iv(u_mid, u_rad)
    r = q & 3
    if r == 0:
        return (s_lo, s_hi, c_lo, c_hi)
    if r == 1:
        return (c_lo, c_hi, -s_hi, -s_lo)
    if r == 2:
        return (-s_hi, -s_lo, -c_hi, -c_lo)
    return (-c_hi, -c_lo, s_lo, s_hi)


def j0_taylor_point_iv(x_pt):
    """Exact alternating-series interval for J_0(x_pt / S), 0 <= x_pt <= 32 * S."""
    if type(x_pt) is not int or x_pt < 0 or x_pt > 32 * S:
        fail(f"j0_taylor_point_iv argument out of domain [0, 32*S]: {x_pt!r}")
    if x_pt == 0:
        return (S, S)
    G = 64
    SG = S << G
    z_g = x_pt << (G - 1)
    z2_lo = (z_g * z_g) // SG
    z2_hi = z2_lo + 1
    acc_lo = SG
    acc_hi = SG
    m_lo = SG
    m_hi = SG
    last_k = 0
    for k in range(1, 96):
        den = SG * k * k
        m_lo = (m_lo * z2_lo) // den
        m_hi = (m_hi * z2_hi + den - 1) // den
        if k % 2 == 1:
            acc_lo -= m_hi
            acc_hi -= m_lo
        else:
            acc_lo += m_lo
            acc_hi += m_hi
        last_k = k
        # For x_pt <= 32*S, z <= 16, so for k >= 17 we have z^2 / (k+1)^2 <= 256/324 < 1
        if k >= 17 and m_hi <= (1 << (G - 8)):
            break
    if last_k < 17:
        fail("j0_taylor_point_iv did not reach alternating decreasing tail")
    if last_k % 2 == 1:
        acc_hi += m_hi
    else:
        acc_lo -= m_hi
    return (acc_lo >> G, (acc_hi + (1 << G) - 1) >> G)


def j1_taylor_point_iv(x_pt):
    """Exact alternating-series interval for J_1(x_pt / S), 0 <= x_pt <= 32 * S."""
    if type(x_pt) is not int or x_pt < 0 or x_pt > 32 * S:
        fail(f"j1_taylor_point_iv argument out of domain [0, 32*S]: {x_pt!r}")
    if x_pt == 0:
        return (0, 0)
    G = 64
    SG = S << G
    z_g = x_pt << (G - 1)
    z2_lo = (z_g * z_g) // SG
    z2_hi = z2_lo + 1
    acc_lo = z_g
    acc_hi = z_g
    m_lo = z_g
    m_hi = z_g
    last_k = 0
    for k in range(1, 96):
        den = SG * k * (k + 1)
        m_lo = (m_lo * z2_lo) // den
        m_hi = (m_hi * z2_hi + den - 1) // den
        if k % 2 == 1:
            acc_lo -= m_hi
            acc_hi -= m_lo
        else:
            acc_lo += m_lo
            acc_hi += m_hi
        last_k = k
        if k >= 17 and m_hi <= (1 << (G - 8)):
            break
    if last_k < 17:
        fail("j1_taylor_point_iv did not reach alternating decreasing tail")
    if last_k % 2 == 1:
        acc_hi += m_hi
    else:
        acc_lo -= m_hi
    return (acc_lo >> G, (acc_hi + (1 << G) - 1) >> G)


def verify_sonine_lyapunov_constants():
    """Self-certify E(x) = u'(x)^2 + (1 + 1/(4x^2)) u(x)^2 (E'(x) = -u(x)^2/(2x^3) <= 0).

    Verifies exact inequalities:
      1) 4*1*E(1) < 4*1*1^2  => |J_0(x)| <= x^(-1/2), |J_1(x)| <= x^(-1/2) + (1/2)x^(-3/2) for x >= 1
      2) 4*16*E(16) < 4*16*(4/5)^2 => |J_0(x)| <= (4/5)x^(-1/2), |J_1(x)| <= (4/5)(x^(-1/2) + (1/2)x^(-3/2)) for x >= 16
      3) 124^2 < 72^2 * 3 => 1 / (72*sqrt(3)) < 1 / 124 for 3-point Cauchy remainder.
    """
    if not (124 * 124 < 72 * 72 * 3):
        fail("Cauchy denominator inequality failed")
    # Global bound |J_0'''(x)| <= 4/(3*pi) < 1/2 from Bessel's integral DLMF 10.9.1:
    # J_0(x) = (1/pi) int_0^pi cos(x sin t) dt => |J_0'''(x)| <= (1/pi) int_0^pi sin^3(t) dt = 4/(3*pi).
    if not (8 * S < 3 * PI_LO):
        fail("Global Bessel third-derivative bound 4/(3*pi) < 1/2 failed")

    for x0, c_num, c_den in ((1, 1, 1), (16, 4, 5)):
        j0_lo, j0_hi = j0_taylor_point_iv(x0 * S)
        j1_lo, j1_hi = j1_taylor_point_iv(x0 * S)
        # d = J_0(x0) - 2*x0*J_1(x0)
        d_lo = j0_lo - 2 * x0 * j1_hi
        d_hi = j0_hi - 2 * x0 * j1_lo
        d_abs_hi = max(abs(d_lo), abs(d_hi))
        j0_abs_hi = max(abs(j0_lo), abs(j0_hi))
        # 4*x0*E(x0)*S^2 <= d_abs_hi^2 + (4*x0^2 + 1)*j0_abs_hi^2
        lhs_hi = d_abs_hi * d_abs_hi + (4 * x0 * x0 + 1) * j0_abs_hi * j0_abs_hi
        # Compare lhs_hi / S^2 < 4*x0*(c_num / c_den)^2  <=>  lhs_hi * c_den^2 < 4*x0*c_num^2 * S^2
        if not (lhs_hi * c_den * c_den < 4 * x0 * c_num * c_num * S * S):
            fail(f"Sonine-Lyapunov check failed at x0={x0}, C={c_num}/{c_den}")
    return True


def j0_iv(x_lo, x_hi):
    """Rigorous interval [lo, hi] for J_0(x) scaled by S, for x >= 0."""
    if type(x_lo) is not int or type(x_hi) is not int or x_lo < 0 or x_lo > x_hi:
        fail(f"j0_iv called with invalid interval [{x_lo!r}, {x_hi!r}]")
    if x_hi == 0:
        return (S, S)
    x_mid = (x_lo + x_hi) >> 1
    x_rad = ((x_hi - x_lo + 1) >> 1) + 1
    if x_mid <= 32 * S:
        lo, hi = j0_taylor_point_iv(x_mid)
        return (lo - x_rad, hi + x_rad)

    # Hankel asymptotic expansion for nu = 0 with DLMF 10.17(iii) / Watson Sec 7.32 symmetric remainder bound
    if x_mid <= 80 * S:
        n_terms = 10
    elif x_mid <= 256 * S:
        n_terms = 6
    elif x_mid <= 1024 * S:
        n_terms = 4
    else:
        n_terms = 3
    inv_x_lo = (S * S) // x_mid
    inv_x_hi = (S * S + x_mid - 1) // x_mid
    t_lo = S
    t_hi = S
    P_lo = S
    P_hi = S
    Q_lo = 0
    Q_hi = 0
    for m in range(1, 2 * n_terms + 2):
        num_fac = (2 * m - 1) * (2 * m - 1) * S
        den_fac = 8 * m * x_mid
        t_lo = (t_lo * num_fac) // den_fac
        t_hi = (t_hi * num_fac + den_fac - 1) // den_fac
        if m == 2 * n_terms:
            P_lo -= t_hi
            P_hi += t_hi
        elif m == 2 * n_terms + 1:
            Q_lo -= t_hi
            Q_hi += t_hi
        elif m % 2 == 0:
            if (m // 2) % 2 == 0:
                P_lo += t_lo
                P_hi += t_hi
            else:
                P_lo -= t_hi
                P_hi -= t_lo
        else:
            if (m // 2) % 2 == 0:
                Q_lo -= t_hi
                Q_hi -= t_lo
            else:
                Q_lo += t_lo
                Q_hi += t_hi
    th_lo = x_mid - PI_QTR_HI
    th_hi = x_mid - PI_QTR_LO
    s_lo, s_hi, c_lo, c_hi = sin_cos_iv(th_lo, th_hi)
    pc_lo, pc_hi = mul_iv(P_lo, P_hi, c_lo, c_hi)
    qs_lo, qs_hi = mul_iv(Q_lo, Q_hi, s_lo, s_hi)
    diff_lo = pc_lo - qs_hi
    diff_hi = pc_hi - qs_lo
    arg_lo, arg_hi = mul_iv(TWO_OVER_PI_LO, TWO_OVER_PI_HI, inv_x_lo, inv_x_hi)
    pref_lo, pref_hi = sqrt_scaled_iv(arg_lo, arg_hi)
    res_lo, res_hi = mul_iv(pref_lo, pref_hi, diff_lo, diff_hi)
    return (res_lo - x_rad, res_hi + x_rad)


def radius_iv(v):
    if not isinstance(v, (list, tuple)) or len(v) != 3:
        fail(f"Malformed radius key {v!r}")
    k, x, y = v
    if type(x) is not int or type(y) is not int:
        fail(f"Non-integer radius parameters {v!r}")
    if k == "q33":
        s33_lo = isqrt_floor(33 * S * S)
        s33_hi = isqrt_ceil(33 * S * S)
        if y >= 0:
            r2_lo = (x * S + y * s33_lo) // 1296
            r2_hi = (x * S + y * s33_hi + 1295) // 1296
        else:
            r2_lo = (x * S + y * s33_hi) // 1296
            r2_hi = (x * S + y * s33_lo + 1295) // 1296
        if r2_lo <= 0:
            fail(f"Non-positive q33 squared radius {v!r}")
        return sqrt_scaled_iv(r2_lo, r2_hi)
    if k == "rat":
        if x <= 0 or y <= 0:
            fail(f"Non-positive rational radius {v!r}")
        return ((x * S) // y, (x * S + y - 1) // y)
    if k == "sqrt_rat":
        if x <= 0 or y <= 0:
            fail(f"Non-positive sqrt_rat radius {v!r}")
        return (isqrt_floor((x * S * S) // y), isqrt_ceil((x * S * S + y - 1) // y))
    fail(f"Unknown radius key {v!r}")


def compute_M3_hi(ws, a_int):
    """Upper bound M_3(a_int) * S on sup_{t >= a_int} |H'''(t)| using self-certified Sonine bounds."""
    total = 0
    for (r_lo, r_hi), w in ws:
        aw = abs(w)
        r2_hi = (r_hi * r_hi + S - 1) >> BITS
        r3_hi = (r2_hi * r_hi + S - 1) >> BITS
        # Global bound |J_0'''(x)| <= 4/(3*pi) < 1/2 (DLMF 10.9.1; 8*S < 3*PI_LO self-certified)
        j3_ub = S >> 1
        if a_int > 0:
            x_lo = r_lo * a_int
            if x_lo >= 16 * S:
                # |J_0'''(x)| <= (4/5)*(x^(-1/2) + 2*x^(-3/2))
                sq_lo = isqrt_floor(x_lo * S)
                inv_sq_hi = (S * S + sq_lo - 1) // sq_lo
                inv_x_hi = (S * S + x_lo - 1) // x_lo
                inv_x32_hi = (inv_sq_hi * inv_x_hi + S - 1) >> BITS
                cand = (4 * (inv_sq_hi + 2 * inv_x32_hi) + 4) // 5
                if cand < j3_ub:
                    j3_ub = cand
            elif x_lo >= S:
                # |J_0'''(x)| <= x^(-1/2) + 5*x^(-3/2)
                sq_lo = isqrt_floor(x_lo * S)
                inv_sq_hi = (S * S + sq_lo - 1) // sq_lo
                inv_x_hi = (S * S + x_lo - 1) // x_lo
                inv_x32_hi = (inv_sq_hi * inv_x_hi + S - 1) >> BITS
                cand = inv_sq_hi + 5 * inv_x32_hi
                if cand < j3_ub:
                    j3_ub = cand
        term = (r3_hi * j3_ub + S - 1) >> BITS
        total += aw * term
    return total


def verify_bessel_positivity_task(args):
    """Spawn worker for 3-point Cauchy quadratic-interpolation Bessel certification on [t_lo, t_hi]."""
    bessel_radii, bessel_weights, A0, T0, t_lo, t_hi, check_tail = args
    t0 = time.monotonic_ns()
    if S != (1 << BITS):
        fail("Internal scaling invariant S == 1 << BITS violated")
    if not all(type(x) is int for x in (A0, T0, t_lo, t_hi)):
        fail("Bessel task bounds must be exact integers")
    if T0 <= 0 or t_lo < 0 or t_hi > T0:
        fail(f"Invalid Bessel domain [{t_lo}, {t_hi}] for T0={T0}")
    if len(bessel_radii) != len(bessel_weights):
        fail("Bessel radii/weights length mismatch in worker")
    verify_sonine_lyapunov_constants()

    A0_S = A0 * S
    ws = []
    for r, w in zip(bessel_radii, bessel_weights):
        if type(w) is not int or w == 0:
            fail(f"Invalid Bessel weight {w!r} in worker")
        ws.append((radius_iv(r), w))

    tail_lo = None
    if check_tail:
        tail_hi_sum = 0
        for (r_lo, _r_hi), w in ws:
            if r_lo * T0 < 16 * S:
                fail(f"Bessel tail requires r*T0 >= 16 for C=4/5 Sonine bound (got r_lo*T0 < 16*S)")
            sq_lo = isqrt_floor(r_lo * T0 * S)
            # |w| * (4/5) / sqrt(r*T0) <= ceil(4 * |w| * S^2 / (5 * sq_lo))
            tail_hi_sum += (4 * abs(w) * S * S + 5 * sq_lo - 1) // (5 * sq_lo)
        tail_lo = -tail_hi_sum
        if not (tail_lo > A0_S):
            fail(f"Bessel tail failed: {tail_lo // S} <= {A0}")

    if t_lo >= t_hi:
        dt_ms = (time.monotonic_ns() - t0) // 1000000
        return (0, 0, 0, None, tail_lo // S if tail_lo is not None else None, dt_ms, t_lo, t_hi)

    def eval_sum_node(ws_active, cache_dict, num, den):
        g = exact_gcd(num, den)
        key = (num // g, den // g)
        res = cache_dict.get(key)
        if res is not None:
            return res
        kn, kd = key
        h_lo = 0
        h_hi = 0
        for (r_lo, r_hi), w in ws_active:
            x_lo = (r_lo * kn) // kd
            x_hi = (r_hi * kn + kd - 1) // kd
            j_lo, j_hi = j0_iv(x_lo, x_hi)
            if w >= 0:
                h_lo += w * j_lo
                h_hi += w * j_hi
            else:
                h_lo += w * j_hi
                h_hi += w * j_lo
        y_hat = (h_lo + h_hi) >> 1
        delta = h_hi - y_hat
        if y_hat - delta > h_lo:
            delta += 1
        res = (y_hat, delta, h_hi)
        cache_dict[key] = res
        return res

    def check_interval_full(an, ad, bn, bd, d, M3_full, full_cache):
        """Rigorous full-radius fallback verification of a single subinterval [an/ad, bn/bd]."""
        stk = [(an, ad, bn, bd, d)]
        local_n = 0
        local_max_d = d
        local_worst = None
        while stk:
            a_n, a_d, b_n, b_d, dep = stk.pop()
            m_n = a_n + b_n
            m_d = a_d * 2
            y0, del0, h0_hi = eval_sum_node(ws, full_cache, a_n, a_d)
            if h0_hi <= A0_S:
                fail(f"Spectral floor rejected at t = {a_n}/{a_d}: H_hi={h0_hi // S} <= {A0}")
            y1, del1, h1_hi = eval_sum_node(ws, full_cache, m_n, m_d)
            if h1_hi <= A0_S:
                fail(f"Spectral floor rejected at t = {m_n}/{m_d}: H_hi={h1_hi // S} <= {A0}")
            y2, del2, h2_hi = eval_sum_node(ws, full_cache, b_n, b_d)
            if h2_hi <= A0_S:
                fail(f"Spectral floor rejected at t = {b_n}/{b_d}: H_hi={h2_hi // S} <= {A0}")
            delta = del0 if del0 >= del1 else del1
            if del2 > delta:
                delta = del2
            A2 = y0 - 2 * y1 + y2
            B2 = y2 - y0
            if A2 > 0 and abs(B2) < 2 * A2:
                q_min_lo = y1 - (B2 * B2 + 8 * A2 - 1) // (8 * A2)
            else:
                q_min_lo = y0 if y0 < y2 else y2
            leb_err = (5 * delta + 3) >> 2
            if dep >= 0:
                den_c = 124 << (3 * dep)
                cauchy_err = (M3_full + den_c - 1) // den_c
            else:
                cauchy_err = ((M3_full << (3 * (-dep))) + 123) // 124
            lb = q_min_lo - leb_err - cauchy_err
            if lb > A0_S:
                if local_worst is None or lb < local_worst:
                    local_worst = lb
                local_n += 1
                if dep > local_max_d:
                    local_max_d = dep
            elif dep >= 24:
                fail(f"Unresolved Bessel interval [{a_n}/{a_d}, {b_n}/{b_d}]")
            else:
                if dep < 0:
                    mid_int = (a_n + b_n) // 2
                    stk.append((mid_int, 1, b_n, 1, dep + 1))
                    stk.append((a_n, 1, mid_int, 1, dep + 1))
                else:
                    stk.append((m_n, m_d, b_n * 2, m_d, dep + 1))
                    stk.append((a_n * 2, m_d, m_n, m_d, dep + 1))
        return local_n, local_max_d, local_worst

    # Partition [t_lo, t_hi] into fine dyadic blocks for sharp M_3(a) and exact partial-tail decomposition
    dyadic_cuts = [0, 1, 4, 16, 64, 256, 512, 1024, 2048, 4096, 8192, 16384, 24576, T0]
    blocks = []
    for i in range(len(dyadic_cuts) - 1):
        b0 = max(t_lo, dyadic_cuts[i])
        b1 = min(t_hi, dyadic_cuts[i + 1])
        if b0 < b1:
            blocks.append((b0, b1))

    n_iv = 0
    max_d = 0
    worst = None
    full_cache = {}

    for b0, b1 in blocks:
        # Exact partial-tail Sonine-Lyapunov decomposition on blocks with b0 >= 256 and A0 < 0:
        # H(t) = H_eval(t) + H_tail(t) >= H_eval(t) - E_tail(b0) for all t >= b0.
        ws_eval = ws
        E_tail = 0
        if b0 >= 256 and A0_S < 0:
            if b0 >= 16384:
                budget = ((-A0_S) * 7) // 10
            elif b0 >= 4096:
                budget = ((-A0_S) * 6) // 10
            elif b0 >= 1024:
                budget = ((-A0_S) * 5) // 10
            else:
                budget = ((-A0_S) * 4) // 10
            elig = []
            for idx_r, ((r_lo, _r_hi), w) in enumerate(ws):
                if r_lo * b0 >= 16 * S:
                    sq_lo = isqrt_floor(r_lo * b0 * S)
                    tc_hi = (4 * abs(w) * S * S + 5 * sq_lo - 1) // (5 * sq_lo)
                    elig.append((tc_hi, idx_r))
            elig.sort()
            dropped_idx = set()
            for tc_hi, idx_r in elig:
                if E_tail + tc_hi <= budget:
                    E_tail += tc_hi
                    dropped_idx.add(idx_r)
                else:
                    break
            if dropped_idx:
                ws_eval = [item for idx_r, item in enumerate(ws) if idx_r not in dropped_idx]

        use_partial = (E_tail > 0)
        A_eff = A0_S + E_tail
        M3_eval = compute_M3_hi(ws_eval, b0)
        M3_full_lazy = [None]
        block_cache = {} if use_partial else full_cache

        if b0 >= 16384:
            step = 32
            init_d = -5
        elif b0 >= 8192:
            step = 16
            init_d = -4
        elif b0 >= 4096:
            step = 8
            init_d = -3
        elif b0 >= 1024:
            step = 4
            init_d = -2
        elif b0 >= 256:
            step = 2
            init_d = -1
        else:
            step = 1
            init_d = 0

        cur = b0
        while cur < b1:
            nxt = cur + step
            if nxt > b1:
                stk = [(cur, 1, cur + 1, 1, 0)]
                cur += 1
            else:
                stk = [(cur, 1, nxt, 1, init_d)]
                cur = nxt

            while stk:
                an, ad, bn, bd, d = stk.pop()
                mn = an + bn
                md = ad * 2
                y0, del0, h0_hi = eval_sum_node(ws_eval, block_cache, an, ad)
                y1, del1, h1_hi = eval_sum_node(ws_eval, block_cache, mn, md)
                y2, del2, h2_hi = eval_sum_node(ws_eval, block_cache, bn, bd)
                if not use_partial:
                    if h0_hi <= A0_S:
                        fail(f"Spectral floor rejected at t = {an}/{ad}: H_hi={h0_hi // S} <= {A0}")
                    if h1_hi <= A0_S:
                        fail(f"Spectral floor rejected at t = {mn}/{md}: H_hi={h1_hi // S} <= {A0}")
                    if h2_hi <= A0_S:
                        fail(f"Spectral floor rejected at t = {bn}/{bd}: H_hi={h2_hi // S} <= {A0}")
                elif h0_hi <= A_eff or h1_hi <= A_eff or h2_hi <= A_eff:
                    if M3_full_lazy[0] is None:
                        M3_full_lazy[0] = compute_M3_hi(ws, b0)
                    ln, lmd, lw = check_interval_full(an, ad, bn, bd, d, M3_full_lazy[0], full_cache)
                    n_iv += ln
                    if lmd > max_d:
                        max_d = lmd
                    if lw is not None and (worst is None or lw < worst):
                        worst = lw
                    continue

                delta = del0 if del0 >= del1 else del1
                if del2 > delta:
                    delta = del2
                A2 = y0 - 2 * y1 + y2
                B2 = y2 - y0
                if A2 > 0 and abs(B2) < 2 * A2:
                    q_min_lo = y1 - (B2 * B2 + 8 * A2 - 1) // (8 * A2)
                else:
                    q_min_lo = y0 if y0 < y2 else y2
                leb_err = (5 * delta + 3) >> 2
                if d >= 0:
                    den_c = 124 << (3 * d)
                    cauchy_err = (M3_eval + den_c - 1) // den_c
                else:
                    cauchy_err = ((M3_eval << (3 * (-d))) + 123) // 124

                lb = q_min_lo - leb_err - cauchy_err
                if lb > A_eff:
                    lb_true = lb - E_tail
                    if worst is None or lb_true < worst:
                        worst = lb_true
                    n_iv += 1
                    if d > max_d:
                        max_d = d
                elif use_partial and d >= 4:
                    if M3_full_lazy[0] is None:
                        M3_full_lazy[0] = compute_M3_hi(ws, b0)
                    ln, lmd, lw = check_interval_full(an, ad, bn, bd, d, M3_full_lazy[0], full_cache)
                    n_iv += ln
                    if lmd > max_d:
                        max_d = lmd
                    if lw is not None and (worst is None or lw < worst):
                        worst = lw
                elif d >= 24:
                    fail(f"Unresolved Bessel interval [{an}/{ad}, {bn}/{bd}]")
                else:
                    if d < 0:
                        mid_int = (an + bn) // 2
                        stk.append((mid_int, 1, bn, 1, d + 1))
                        stk.append((an, 1, mid_int, 1, d + 1))
                    else:
                        stk.append((mn, md, bn * 2, md, d + 1))
                        stk.append((an * 2, md, mn, md, d + 1))
        if len(full_cache) > 65536:
            full_cache.clear()

    dt_ms = (time.monotonic_ns() - t0) // 1000000
    return (n_iv, max_d, len(full_cache), (worst // S) if worst is not None else None,
            (tail_lo // S) if tail_lo is not None else None, dt_ms, t_lo, t_hi)


# =============================================================================
# 6. Exact integer clearing inequality
# =============================================================================

def check_exact_clearing(cert):
    """Check 6: (G - A) p^2 + (K + A) p q - B q^2 > 0, tight at p - 1, beats live main record."""
    et = cert["exact_totals"]
    K, G, A, B = et["K"], et["G"], et["A"], et["B"]
    p, q = cert["bound_num"], cert["bound_den"]
    if not all(type(x) is int for x in (K, G, A, B, p, q)):
        fail("Clearing parameters must all be exact integers")
    a = G - A
    b = K + A
    if not (a > 0 and b > 0 and B > 0 and p > 0 and q > 0):
        fail(f"Clearing requires a, b, B, p, q > 0: got {(a, b, B, p, q)}")
    margin = a * p * p + b * p * q - B * q * q
    if margin <= 0:
        fail(f"Clearing margin not positive: {margin}")
    prev_margin = a * (p - 1) * (p - 1) + b * (p - 1) * q - B * q * q
    if prev_margin > 0:
        fail(f"Bound numerator {p}/{q} is not tight: p-1 also clears with margin {prev_margin}")
    if not (p * LIVE_RECORD_DEN < LIVE_RECORD_NUM * q):
        fail(f"Bound {p}/{q} does not strictly beat live main [Tir2026-100a-v3] {LIVE_RECORD_NUM}/{LIVE_RECORD_DEN}")
    return a, b, B, margin, prev_margin


# =============================================================================
# 7. Sixteen planted-error negative controls (zero deepcopy bloat, all reject)
# =============================================================================

EXPECTED_NC_NAMES = frozenset({
    "NC1_bad_transfer_geometry",
    "NC2_bad_transfer_multiplicity",
    "NC3_negative_aux_multiplier",
    "NC4_broken_aux_bvec",
    "NC5a_underclaimed_probe_B",
    "NC5b_forged_low_witness_dfs",
    "NC6_forbidden_triangle_mask",
    "NC7_broken_wing_symmetry",
    "NC8a_overclaimed_floor_t0",
    "NC8b_overclaimed_floor_nonzero_t",
    "NC9_insufficient_tail_T0",
    "NC10_overclaimed_bound_clearing",
    "NC11_perturbed_bessel_weight",
    "NC12_asymmetric_core_transfer",
    "NC13_bessel_length_mismatch",
    "NC14_duplicate_probe_pair",
})


def run_negative_controls(cert, aux_parsed):
    """Run 16 planted-error negative controls; every single one MUST raise VerificationError."""
    controls = []

    def expect_reject(name, fn, expected_substr=""):
        try:
            fn()
        except VerificationError as exc:
            msg = str(exc)
            if expected_substr and expected_substr not in msg:
                fail(f"NEGATIVE CONTROL {name} rejected for unexpected reason: {msg}")
            controls.append((name, msg))
            return
        fail(f"NEGATIVE CONTROL {name} WAS NOT REJECTED!")

    # NC1: Swap two vertices in transfers[0]["v_list"][0] -> geometry mismatch
    def nc1():
        tr0 = dict(cert["transfers"][0])
        vl = [list(g) for g in tr0["v_list"]]
        if not vl or len(vl[0]) < 2:
            fail("NC1 precondition failed: transfers[0] arity < 2")
        vl[0][0], vl[0][1] = vl[0][1], vl[0][0]
        tr0["v_list"] = vl
        bad = {"probes": cert["probes"], "transfers": [tr0]}
        check_geometry_and_transfers(bad)
    expect_reject("NC1_bad_transfer_geometry", nc1, "distance mismatch")

    # NC2: Increment transfers[0]["w_u"] -> multiplicity imbalance
    def nc2():
        tr0 = dict(cert["transfers"][0])
        tr0["w_u"] = tr0["w_u"] + 1
        bad = {"probes": cert["probes"], "transfers": [tr0]}
        check_geometry_and_transfers(bad)
    expect_reject("NC2_bad_transfer_multiplicity", nc2, "multiplicity imbalance")

    # NC3: Negate aux_ineqs[0]["lam"] -> non-positive multiplier
    def nc3():
        a0 = dict(cert["aux_ineqs"][0])
        a0["lam"] = -a0["lam"]
        check_auxiliary_inequalities({"aux_ineqs": [a0]})
    expect_reject("NC3_negative_aux_multiplier", nc3, "non-positive integer multiplier")

    # NC4: Corrupt aux_ineqs[0]["b_vec"] entry to 2 -> invalid hypermetric vector
    def nc4():
        a0 = dict(cert["aux_ineqs"][0])
        bv = list(a0["b_vec"])
        bv[0] = 2
        a0["b_vec"] = bv
        check_auxiliary_inequalities({"aux_ineqs": [a0]})
    expect_reject("NC4_broken_aux_bvec", nc4, "b_vec must be")

    # NC5a: Underclaim probe 2 maximum B_2 by 1 -> rejected directly by verify_single_probe_task
    def nc5a():
        p2 = cert["probes"][2]
        b2 = cert["exact_totals"]["B_per_probe"][2]
        m2 = cert["exact_totals"]["argmax_masks"][2]
        trs2 = [tr for tr in cert["transfers"] if tr["pa"] == 2 or tr["pb"] == 2]
        verify_single_probe_task((2, p2, trs2, b2 - 1, m2))
    expect_reject("NC5a_underclaimed_probe_B", nc5a, "witness score")

    # NC5b: Valid low-scoring witness (mask=0, score=0) on a genuine unit equilateral triangle probe
    # where true max is 20 -> exercises the REAL exhaustive SWAR DFS rejection branch!
    def nc5b():
        tri_probe = {
            "name": "NC_Tri3",
            "n": 3, "nC": 1, "nL": 1, "nR": 1,
            "coords": [[0, 0, 18, 0], [-18, 0, 0, 0], [18, 0, 0, 0]],
            "sing": [10, 10, 10],
            "pairs": [],
        }
        verify_single_probe_task((0, tri_probe, [], 0, 0))
    expect_reject("NC5b_forged_low_witness_dfs", nc5b, "exact global_max 20 != claimed_B 0")

    # NC6: Pass mask containing probe 2's first unit equilateral triangle -> forbidden mask
    def nc6():
        p2 = cert["probes"][2]
        tris = find_unit_triangles(p2["coords"])
        if not tris:
            fail("Probe 2 unexpectedly has no unit triangles")
        a, b, c = tris[0]
        bad_mask = (1 << a) | (1 << b) | (1 << c)
        trs2 = [tr for tr in cert["transfers"] if tr["pa"] == 2 or tr["pb"] == 2]
        evaluate_witness_mask(p2, trs2, 2, bad_mask)
    expect_reject("NC6_forbidden_triangle_mask", nc6, "forbidden unit triangle")

    # NC7: Break wing symmetry on probe 2 singleton -> rejected by verify_single_probe_task
    def nc7():
        p2 = dict(cert["probes"][2])
        s2 = list(p2["sing"])
        s2[p2["nC"]] += 1
        p2["sing"] = s2
        trs2 = [tr for tr in cert["transfers"] if tr["pa"] == 2 or tr["pb"] == 2]
        m2 = cert["exact_totals"]["argmax_masks"][2]
        w_sc = evaluate_witness_mask(p2, trs2, 2, m2)
        verify_single_probe_task((2, p2, trs2, w_sc, m2))
    expect_reject("NC7_broken_wing_symmetry", nc7, "not wing-symmetric")

    # NC8a: Overclaim spectral floor A = G + 1 at t = 0
    def nc8a():
        verify_bessel_positivity_task((
            cert["bessel_radii"],
            cert["bessel_weights"],
            cert["exact_totals"]["G"] + 1,
            cert["exact_totals"]["T0"],
            0,
            1,
            False,
        ))
    expect_reject("NC8a_overclaimed_floor_t0", nc8a, "Spectral floor rejected")

    # NC8b: Overclaim spectral floor A = sum(|W_r|) + 1 > sup H on strictly positive window [2, 6]
    def nc8b():
        a_above_sup = sum(abs(w) for w in cert["bessel_weights"]) + 1
        verify_bessel_positivity_task((
            cert["bessel_radii"],
            cert["bessel_weights"],
            a_above_sup,
            cert["exact_totals"]["T0"],
            2,
            6,
            False,
        ))
    expect_reject("NC8b_overclaimed_floor_nonzero_t", nc8b, "Spectral floor rejected")

    # NC9: Claim tiny tail cutoff T0 = 16 -> rejected by Sonine tail guard
    def nc9():
        verify_bessel_positivity_task((
            cert["bessel_radii"],
            cert["bessel_weights"],
            cert["exact_totals"]["A"],
            16,
            0,
            0,
            True,
        ))
    expect_reject("NC9_insufficient_tail_T0", nc9, "Bessel tail requires")

    # NC10: Overclaim clearing bound numerator p - 1 -> non-positive clearing margin
    def nc10():
        bad = {
            "exact_totals": cert["exact_totals"],
            "bound_num": cert["bound_num"] - 1,
            "bound_den": cert["bound_den"],
        }
        check_exact_clearing(bad)
    expect_reject("NC10_overclaimed_bound_clearing", nc10, "Clearing margin not positive")

    # NC11: Perturb bessel_weights[0] by +1 -> rejected by aggregation check
    def nc11():
        bw = list(cert["bessel_weights"])
        bw[0] = bw[0] + 1
        bad = {
            "probes": cert["probes"],
            "exact_totals": cert["exact_totals"],
            "bessel_radii": cert["bessel_radii"],
            "bessel_weights": bw,
        }
        check_aggregation(bad, aux_parsed)
    expect_reject("NC11_perturbed_bessel_weight", nc11, "Bessel weight table mismatch")

    # NC12: Plant an asymmetric core-only transfer (F1 regression guard) -> rejected by core symmetry check
    def nc12():
        p0 = cert["probes"][0]
        sym0 = find_sym_perm(p0["coords"], p0["nC"], p0["nL"], p0["nR"])
        asym_vs = [i for i in range(p0["nC"]) if sym0 is not None and sym0[i] != i]
        if not asym_vs:
            fail("NC12 precondition failed: no asymmetric core vertex in probe 0")
        asym_v = asym_vs[0]
        bad_tr = {
            "pa": 0, "pb": 1, "w_u": 1, "w_v": 1,
            "u_list": [[asym_v]], "v_list": [[0]],
            "entries_flat": [1, 100],
        }
        verify_single_probe_task((0, p0, [bad_tr], evaluate_witness_mask(p0, [bad_tr], 0, 0), 0))
    expect_reject("NC12_asymmetric_core_transfer", nc12, "core-only transfer tables not wing-symmetric")

    # NC13: Append an extra unmatched Bessel weight (F2 regression guard) -> rejected by length check
    def nc13():
        bad = {
            "probes": cert["probes"],
            "exact_totals": cert["exact_totals"],
            "bessel_radii": cert["bessel_radii"],
            "bessel_weights": list(cert["bessel_weights"]) + [1],
        }
        check_aggregation(bad, aux_parsed)
    expect_reject("NC13_bessel_length_mismatch", nc13, "length mismatch")

    # NC14: Duplicate a pair in probe 0 (F3 regression guard) -> rejected by pair uniqueness check
    def nc14():
        p0 = dict(cert["probes"][0])
        p0["pairs"] = list(p0["pairs"]) + [list(p0["pairs"][0])]
        bad = {"probes": [p0] + cert["probes"][1:], "transfers": []}
        check_geometry_and_transfers(bad)
    expect_reject("NC14_duplicate_probe_pair", nc14, "duplicate pair")

    return controls


# =============================================================================
# 8. Strict zero-float JSON loader and main orchestration
# =============================================================================

def _reject_json_float(s):
    fail(f"Certificate JSON contains floating-point literal: {s!r}")


def _reject_json_const(s):
    fail(f"Certificate JSON contains non-finite constant: {s!r}")


def _reject_dup_json_keys(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            fail(f"Certificate JSON contains duplicate key: {k!r}")
        d[k] = v
    return d


def _strict_json_loads_bytes(raw_bytes):
    return json.loads(
        raw_bytes.decode("utf-8"),
        parse_float=_reject_json_float,
        parse_constant=_reject_json_const,
        object_pairs_hook=_reject_dup_json_keys,
    )


def load_certificate(cert_path):
    """Single-buffer hash + strict zero-float / no-duplicate-key JSON parse (zero TOCTOU)."""
    with open(cert_path, "rb") as fh:
        raw_bytes = fh.read()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    if cert_path.endswith(".gz"):
        raw_json = gzip.decompress(raw_bytes)
        del raw_bytes
        cert = _strict_json_loads_bytes(raw_json)
        del raw_json
        return cert, sha256, None, None
    doc = _strict_json_loads_bytes(raw_bytes)
    del raw_bytes
    if "payload_file" in doc:
        p_name = doc["payload_file"]
        if not isinstance(p_name, str) or "/" in p_name or "\\" in p_name or ".." in p_name or not p_name:
            fail(f"Invalid payload_file path: {p_name!r}")
        p_path = os.path.join(os.path.dirname(os.path.abspath(cert_path)), p_name)
        with open(p_path, "rb") as fh:
            p_bytes = fh.read()
        p_sha = hashlib.sha256(p_bytes).hexdigest()
        if p_sha != doc.get("payload_sha256"):
            fail(f"Payload SHA-256 mismatch: {p_sha} != {doc.get('payload_sha256')}")
        raw_json = gzip.decompress(p_bytes)
        del p_bytes
        cert = _strict_json_loads_bytes(raw_json)
        del raw_json
        for key in ("bound_num", "bound_den", "scale", "exact_totals"):
            if key not in doc or doc[key] != cert.get(key):
                fail(f"Manifest mismatch on {key}")
        return cert, sha256, p_name, p_sha
    return doc, sha256, None, None


def main():
    t_start = time.monotonic_ns()
    check_ast_zero_floats()

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "certificate.json"
    )
    cert, sha256, payload_file, payload_sha = load_certificate(cert_path)

    print(f"Certificate: {cert_path}")
    print(f"SHA-256:     {sha256}")
    if payload_file is not None:
        print(f"Payload:     {payload_file} (SHA-256: {payload_sha})")

    t1 = time.monotonic_ns()
    n_tris, n_trs, n_ent = check_geometry_and_transfers(cert)
    print(f"[PASS] 1_geometry_and_transfers: {len(cert['probes'])} probes, {n_tris} unit triangles, "
          f"{n_trs} E(2) transfers ({n_ent} nonzero int entries) [{(time.monotonic_ns()-t1)//1000000} ms]")

    t2 = time.monotonic_ns()
    aux_parsed = check_auxiliary_inequalities(cert)
    print(f"[PASS] 2_auxiliary_inequalities: {len(aux_parsed)} hypermetric inequalities exhaustively verified "
          f"[{(time.monotonic_ns()-t2)//1000000} ms]")

    t4 = time.monotonic_ns()
    K, G, B, n_rad = check_aggregation(cert, aux_parsed)
    print(f"[PASS] 4_exact_aggregation: K={K}, G={G}, B={B}, active_radii={n_rad} "
          f"[{(time.monotonic_ns()-t4)//1000000} ms]")

    et = cert["exact_totals"]
    if (K, G, B) != (et["K"], et["G"], et["B"]):
        fail("Aggregated (K, G, B) does not match exact_totals")
    T0 = et.get("T0")
    A0 = et.get("A")
    if type(T0) is not int or T0 < 16 or type(A0) is not int:
        fail(f"Invalid exact_totals T0={T0!r}, A={A0!r}")

    t7 = time.monotonic_ns()
    controls = run_negative_controls(cert, aux_parsed)
    if len(controls) != len(EXPECTED_NC_NAMES) or {n for n, _ in controls} != EXPECTED_NC_NAMES:
        fail(f"Negative control suite mismatch: got {len(controls)} controls")
    print(f"[PASS] 7_planted_negative_controls: {len(controls)}/{len(EXPECTED_NC_NAMES)} rejected "
          f"[{(time.monotonic_ns()-t7)//1000000} ms]")
    for cname, reason in controls:
        print(f"       - {cname}: REJECTED ({reason})")

    # Extract minimal per-worker payloads from verified locals and release full cert BEFORE spawning workers
    bessel_radii = cert["bessel_radii"]
    bessel_weights = cert["bessel_weights"]
    claimed_B_per_probe = list(et["B_per_probe"])
    clearing_cert = {
        "exact_totals": {"K": K, "G": G, "A": A0, "B": B},
        "bound_num": cert["bound_num"],
        "bound_den": cert["bound_den"],
    }

    probe_tasks = []
    for pid, p in enumerate(cert["probes"]):
        p_trs = []
        for tr in cert["transfers"]:
            if tr["pa"] == pid or tr["pb"] == pid:
                if "entries_flat" in tr and "entries" not in tr:
                    p_trs.append(tr)
                else:
                    flat = []
                    for pat, w in iter_transfer_entries(tr):
                        flat.append(pat)
                        flat.append(w)
                    p_trs.append({
                        "pa": tr["pa"], "pb": tr["pb"],
                        "w_u": tr["w_u"], "w_v": tr["w_v"],
                        "u_list": tr["u_list"], "v_list": tr["v_list"],
                        "entries_flat": flat,
                    })
        probe_tasks.append((pid, p, p_trs, claimed_B_per_probe[pid], et["argmax_masks"][pid]))

    # Fine-grained balanced Bessel chunks covering [0, T0] contiguously
    raw_cuts = [
        0, 16, 48, 96, 160, 256, 384, 512, 768, 1024,
        1536, 2048, 3072, 4096, 6144, 8192, 12288, 16384, 24576, T0,
    ]
    cuts = []
    for c in raw_cuts:
        cc = min(c, T0)
        if not cuts or cc > cuts[-1]:
            cuts.append(cc)
    if len(cuts) < 2 or cuts[0] != 0 or cuts[-1] != T0:
        fail(f"Bessel cut partition failed to cover [0, {T0}]")
    bessel_tasks = []
    for i in range(len(cuts) - 1):
        bessel_tasks.append((
            bessel_radii, bessel_weights, A0, T0,
            cuts[i], cuts[i + 1], (i == len(cuts) - 2),
        ))

    del cert, aux_parsed
    gc.collect()

    # Split medium-core probes (8 <= nC <= 12, tiny <1 MB core_results IPC) across root_bit in {0, 1}
    mp_ctx = multiprocessing.get_context("spawn")
    max_w = min(9, os.cpu_count() or 4)
    split_flags = [8 <= task[1]["nC"] <= 12 for task in probe_tasks]
    probe_nC = [task[1]["nC"] for task in probe_tasks]
    with concurrent.futures.ProcessPoolExecutor(max_workers=max_w, mp_context=mp_ctx) as pool:
        f_probes = []
        for pid, task in enumerate(probe_tasks):
            if split_flags[pid]:
                f0 = pool.submit(verify_single_probe_task, task + (0,))
                f1 = pool.submit(verify_single_probe_task, task + (1,))
                f_probes.append((f0, f1))
            else:
                f_probes.append((pool.submit(verify_single_probe_task, task),))
        f_bessels = [pool.submit(verify_bessel_positivity_task, task) for task in bessel_tasks]
        del probe_tasks, bessel_tasks
        gc.collect()

        probe_res = []
        for pid, futs in enumerate(f_probes):
            if len(futs) == 2:
                r0 = futs[0].result()
                r1 = futs[1].result()
                nm0, nt0, rb0, cr0, sym0, xt0, lub0, ms0, sc0 = r0
                nm1, nt1, rb1, cr1, sym1, xt1, lub1, ms1, sc1 = r1
                if rb0 != 0 or rb1 != 1 or nm0 != nm1 or nt0 != nt1 or sc0 != sc1 or sym0 != sym1 or xt0 != xt1:
                    fail(f"Probe {pid}: split worker metadata mismatch")
                if not cr0.keys().isdisjoint(cr1.keys()):
                    fail(f"Probe {nm0}: overlapping split core masks")
                if not all((cm & 1) == 0 for cm in cr0) or not all((cm & 1) == 1 for cm in cr1):
                    fail(f"Probe {nm0}: split core masks violate root_bit partition")
                cr0.update(cr1)
                del cr1
                gmax = _finalize_probe_max(nm0, probe_nC[pid], sym0, xt0, cr0, claimed_B_per_probe[pid])
                del cr0
                probe_res.append((nm0, nt0, gmax, max(lub0, lub1), max(ms0, ms1), sc0))
            else:
                probe_res.append(futs[0].result())
        bessel_res_list = [f.result() for f in f_bessels]

    # Cross-check probe totals and transfer-side consumption ledger
    total_sides_consumed = sum(r[5] for r in probe_res)
    if total_sides_consumed != 2 * n_trs:
        fail(f"Transfer side ledger mismatch: {total_sides_consumed} != {2 * n_trs}")
    for pid, res_p in enumerate(probe_res):
        if res_p[2] != claimed_B_per_probe[pid]:
            fail(f"Probe {pid} B mismatch: {res_p[2]} != {claimed_B_per_probe[pid]}")
    if sum(r[2] for r in probe_res) != B:
        fail("Sum of verified probe maxima != B")

    probe_summary = "; ".join(
        f"{nm}(tris={nt}, B={bm}, lane_ub_bits={lub.bit_length()}, {ms}ms)"
        for nm, nt, bm, lub, ms, _sc in probe_res
    )
    print(f"[PASS] 3_exact_probe_maxima: {probe_summary}")

    # Cross-check global Bessel coverage, floor, and tail results across every contiguous chunk
    if len(bessel_res_list) != len(cuts) - 1:
        fail(f"Bessel result count mismatch: {len(bessel_res_list)} != {len(cuts) - 1}")
    for i, r in enumerate(bessel_res_list):
        if r[0] < 1 or r[3] is None or (r[6], r[7]) != (cuts[i], cuts[i + 1]):
            fail(f"Bessel chunk {i} failed coverage check: got {(r[0], r[3], r[6], r[7])} for [{cuts[i]}, {cuts[i + 1]}]")
    n_iv = sum(r[0] for r in bessel_res_list)
    max_d = max(r[1] for r in bessel_res_list)
    worst_iv = min(r[3] for r in bessel_res_list)
    tail_lo = bessel_res_list[-1][4]
    if worst_iv <= A0 or tail_lo is None or tail_lo <= A0:
        fail(f"Bessel summary cross-check failed: worst_iv={worst_iv}, tail_lo={tail_lo}, A0={A0}")
    b_ms = max(r[5] for r in bessel_res_list)
    print(f"[PASS] 5_global_bessel_positivity: Sonine E(1)<1 & E(16)<16/25 self-certified; "
          f"{n_iv} Cauchy-3pt intervals on [0,{T0}] (max_depth={max_d}), "
          f"worst_lb={worst_iv} > A={A0}, tail_lb={tail_lo} > A [{b_ms} ms]")

    # Final clearing inequality check AFTER Checks 1-5 have certified K, G, A, and B
    a_q, b_q, B_q, margin, prev_margin = check_exact_clearing(clearing_cert)
    p_num, q_den = clearing_cert["bound_num"], clearing_cert["bound_den"]
    print(f"[PASS] 6_exact_clearing: {a_q}*d^2 + {b_q}*d <= {B_q}, u={p_num}/{q_den}, "
          f"margin={margin} > 0, prev_margin={prev_margin} <= 0")

    total_ms = (time.monotonic_ns() - t_start) // 1000000
    print(f"ALL CHECKS PASSED (AST zero-float & zero-assert clean) in {total_ms} ms.")
    width = len(str(q_den)) - 1
    if q_den == (10 ** width) and 0 < p_num < q_den:
        print(f"CERTIFIED UPPER BOUND: C_100a <= {p_num}/{q_den} = 0.{p_num:0{width}d}")
    else:
        print(f"CERTIFIED UPPER BOUND: C_100a <= {p_num}/{q_den}")


if __name__ == "__main__":
    main()
