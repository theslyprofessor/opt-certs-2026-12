#!/usr/bin/env python3
"""Zero-float pure-stdlib verifier for the C_3b upper bound record.

Certifies:
    10015618667 * H(X - Y) <= 6875961093 * H(X) + 6875961093 * H(Y) + 4485398178 * H(X + Y)
for every finitely supported difference-injective pair (X, Y) in every discrete
abelian group G (no 2-torsion assumption, purely unimodular Z-HNF), yielding:
    C_3b <= C_all <= 18237320364 / 10015618667 = 1.820888051987173295...
strictly beating the live teorth/optimizationproblems record 5435582 / 2985125
by exact rational margin 35593623694 / 29897873673328375 > 1.1905e-6.

Verification scope:
  1. Self-AST zero-float audit (no floats, no true division, no pow, no assert).
  2. Complete Copy-Lemma proof of E_3 (DFZ #109, 94 exact rational terms on 8 vars).
  3. Exact symbolic quadratic-polynomial proof of the 15-term inductive step
     E_k(A,B,C,D) - E_{k-1}((A,V),(B,V),(C,V),D) >= 0 for ALL integers k >= 4
     (including shifted nonnegative polynomial proof in m = k - 4 >= 0).
  4. Explicit concrete step-by-step exact Fraction replay of E_k for EVERY
     integer k = 4, 5, ..., 1409 (1406 steps, 21090 terms, zero residual).
  5. Exact 6D unimodular Z-HNF, difference closure on all 10 DiffInj vertices
     of the 4-copy coupling Q8_4A_not, 5 verified equal-law symmetries with
     strict w=0 and t=0 guards, flat containment, sign checks, exact zero
     residual on all 66 nonempty orbits, and exact symmetrized reduction.
  6. 15 planted-error and 2-torsion negative controls, each verified to fail
     with its exact expected diagnostic message.
"""

import ast
import copy
import itertools
import json
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREV_RECORD = Fraction(5435582, 2985125)
CLAIMED_D = 30046856001
CLAIMED_U = 54711961092
CLAIMED_BOUNDS = [20628235529, 20627531029, 13456194534]
CLAIMED_REDUCED_D = 10015618667
CLAIMED_REDUCED_U = 18237320364
CLAIMED_REDUCED_WX = 6875961093
CLAIMED_REDUCED_WS = 4485398178
CLAIMED_BOUND = Fraction(CLAIMED_REDUCED_U, CLAIMED_REDUCED_D)
CLAIMED_GAP = PREV_RECORD - CLAIMED_BOUND


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def igcd(x, y):
    x = abs(x)
    y = abs(y)
    while y:
        x, y = y, x % y
    return x


def decimal_str(frac, digits=18):
    num = frac.numerator
    den = frac.denominator
    sign = '-' if num < 0 else ''
    num = abs(num)
    whole = num // den
    rem = num % den
    scale = 1
    for _ in range(digits):
        scale *= 10
    frac_part = (rem * scale) // den
    return sign + str(whole) + '.' + str(frac_part).zfill(digits)


def audit_self(path):
    allowed = {
        'ast', 'copy', 'itertools', 'json', 'sys',
        'collections', 'fractions', 'functools', 'pathlib',
    }
    blocked = {
        'float', 'complex', 'round', 'math', 'cmath', 'numpy', 'scipy',
        'mpmath', 'decimal', 'statistics', 'random', '__import__', 'eval', 'exec',
    }
    tree = ast.parse(path.read_text(encoding='utf-8'))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            require(type(node.value) in (int, str, bool, type(None)), 'nonintegral literal')
        elif isinstance(node, ast.Import):
            require(all(a.name in allowed for a in node.names), 'banned import')
        elif isinstance(node, ast.ImportFrom):
            require(node.module in allowed and not node.level, 'banned from import')
        elif isinstance(node, ast.Name):
            require(node.id not in blocked, 'banned name')
        elif isinstance(node, ast.Attribute):
            require(node.attr not in blocked, 'banned attribute')
        require(not isinstance(node, (ast.Div, ast.Pow, ast.Assert)), 'banned operator or assert')


def reject_json_float(token):
    raise ValueError('not a JSON integer: ' + token)


def unique_keys(items):
    result = dict(items)
    require(len(result) == len(items), 'duplicate key')
    return result


def load_strict_json(path):
    return json.loads(
        path.read_bytes(),
        parse_float=reject_json_float,
        parse_constant=reject_json_float,
        object_pairs_hook=unique_keys,
    )


# ---------------------------------------------------------------------------
# Boolean-lattice Copy-Lemma engine (bit-mask coordinates, 0 = empty set)
# ---------------------------------------------------------------------------

def bits(mask):
    return [1 << j for j in range(mask.bit_length()) if mask & (1 << j)]


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask
    yield 0


def cmi(x, y, z=0):
    row = Counter([x | z, y | z])
    row.subtract([z, x | y | z])
    return row


def combine(terms):
    result = Counter()
    for weight, row in terms:
        for mask, value in row.items():
            result[mask] += weight * value
    return {mask: v for mask, v in result.items() if mask and v}


def copy_basis(recipe):
    old = 15
    rows = []
    for sources, z in recipe:
        fresh = ((1 << len(sources)) - 1) << old.bit_length()
        rows.append(cmi(fresh, old, z))
        for t in subsets(fresh):
            if t:
                original = 0
                for bit, src in zip(bits(fresh), sources):
                    if bit & t:
                        original |= src
                for p in subsets(z):
                    rows.append({t | p: 1, original | p: -1})
        old |= fresh
    equalities = len(rows)
    rows.extend({old: 1, old ^ x: -1} for x in bits(old))
    for x, y in itertools.combinations(bits(old), 2):
        rows.extend(cmi(x, y, z) for z in subsets(old ^ x ^ y))
    return rows, equalities


def ek_coefficients(k):
    ell = k * (k + 1) // 2 - 1
    return [-k, k + ell, ell, 1, k, 0, 0, k, 0, 0]


def ek_cut(k, a=1, b=2, c=4, d=8):
    return combine(zip(ek_coefficients(k), (
        cmi(a, b), cmi(a, b, c), cmi(a, c, b), cmi(b, c, a), cmi(a, b, d),
        cmi(a, d, b), cmi(b, d, a), cmi(c, d), cmi(c, d, a), cmi(c, d, b),
    )))


def poly_add(p, q):
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2])


def poly_scale(p, scalar):
    return (p[0] * scalar, p[1] * scalar, p[2] * scalar)


def verify_copy_proofs(cp, max_needed_k, step_override=None):
    require(type(cp) is dict, 'copy_proofs schema')
    expected_keys = {'E3_recipe', 'E3_terms', 'Ek_step_recipe', 'Ek_step_formula', 'Ek_max_k'}
    require(set(cp.keys()) == expected_keys, 'copy_proofs keys')
    require(cp['E3_recipe'] == [[[1, 8], 6], [[2], 21], [[64], 19]], 'E3 recipe')
    require(cp['Ek_step_recipe'] == [[[1], 6]], 'Ek step recipe')
    max_k = cp['Ek_max_k']
    require(type(max_k) is int and max_k >= max_needed_k and max_k >= 4, 'Ek_max_k')

    # 1. Verify base proof E_3 (DFZ #109) on 8-variable copy basis
    base_rows, base_eq = copy_basis([([1, 8], 6), ([2], 21), ([64], 19)])
    e3_terms = cp['E3_terms']
    require(type(e3_terms) is list and len(e3_terms) == 94, 'E3 term count')
    e3_weights = {}
    for entry in e3_terms:
        require(type(entry) is list and len(entry) == 2, 'E3 term syntax')
        idx, token = entry
        require(type(idx) is int and 0 <= idx < len(base_rows) and idx not in e3_weights, 'copy index')
        require(type(token) is str, 'copy weight encoding')
        w = Fraction(token)
        require(str(w) == token and w != 0 and (idx < base_eq or w > 0), 'copy sign or encoding')
        e3_weights[idx] = w
    require(
        combine((w, base_rows[idx]) for idx, w in e3_weights.items()) == ek_cut(3),
        'copy residual E_3',
    )

    # 2. Verify symbolic quadratic identity for ALL integers k >= 4 on 5-variable copy basis
    step_rows, step_eq = copy_basis([([1], 6)])
    formula = cp['Ek_step_formula']
    require(type(formula) is list and len(formula) == 15, 'Ek step formula length')
    seen_step_idx = set()
    parsed_formula = []
    for entry in formula:
        require(type(entry) is list and len(entry) == 3, 'Ek step entry syntax')
        idx, den, coeffs = entry
        require(type(idx) is int and 0 <= idx < len(step_rows) and idx not in seen_step_idx, 'step index')
        require(type(den) is int and den > 0, 'step denom')
        require(type(coeffs) is list and len(coeffs) == 3 and all(type(c) is int for c in coeffs), 'step poly')
        seen_step_idx.add(idx)
        p2 = Fraction(coeffs[0], den)
        p1 = Fraction(coeffs[1], den)
        p0 = Fraction(coeffs[2], den)
        if idx >= step_eq:
            # Shift k = m + 4 (m >= 0): p2*(m+4)^2 + p1*(m+4) + p0 = p2*m^2 + (8*p2+p1)*m + (16*p2+4*p1+p0)
            s2 = p2
            s1 = 8 * p2 + p1
            s0 = 16 * p2 + 4 * p1 + p0
            require(s2 >= 0 and s1 >= 0 and s0 > 0, 'step nonnegativity for k>=4')
        parsed_formula.append((idx, den, coeffs, (p2, p1, p0)))

    # Build symbolic target polynomial for E_k(1,2,4,8) - E_{k-1}(17,18,20,8)
    # E_k coeffs: [-k, (k^2+3k-2)/2, (k^2+k-2)/2, 1, k, 0, 0, k, 0, 0]
    # E_{k-1} coeffs: [-(k-1), (k^2+k-4)/2, (k^2-k-2)/2, 1, k-1, 0, 0, k-1, 0, 0]
    p_zero = (Fraction(0), Fraction(0), Fraction(0))
    co_k = (
        (Fraction(0), Fraction(-1), Fraction(0)),
        (Fraction(1, 2), Fraction(3, 2), Fraction(-1)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(-1)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(0)),
        p_zero,
        p_zero,
        (Fraction(0), Fraction(1), Fraction(0)),
        p_zero,
        p_zero,
    )
    co_km1 = (
        (Fraction(0), Fraction(-1), Fraction(1)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(-2)),
        (Fraction(1, 2), Fraction(-1, 2), Fraction(-1)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(-1)),
        p_zero,
        p_zero,
        (Fraction(0), Fraction(1), Fraction(-1)),
        p_zero,
        p_zero,
    )

    def make_cmis(a_m, b_m, c_m, d_m):
        return (
            cmi(a_m, b_m), cmi(a_m, b_m, c_m), cmi(a_m, c_m, b_m), cmi(b_m, c_m, a_m),
            cmi(a_m, b_m, d_m), cmi(a_m, d_m, b_m), cmi(b_m, d_m, a_m),
            cmi(c_m, d_m), cmi(c_m, d_m, a_m), cmi(c_m, d_m, b_m),
        )

    sym_target = {}
    for p_co, row in zip(co_k, make_cmis(1, 2, 4, 8)):
        if p_co == p_zero:
            continue
        for mask, val in row.items():
            if mask:
                sym_target[mask] = poly_add(sym_target.get(mask, p_zero), poly_scale(p_co, val))
    for p_co, row in zip(co_km1, make_cmis(17, 18, 20, 8)):
        if p_co == p_zero:
            continue
        for mask, val in row.items():
            if mask:
                sym_target[mask] = poly_add(sym_target.get(mask, p_zero), poly_scale(p_co, -val))

    sym_lhs = {}
    for idx, _, _, poly_w in parsed_formula:
        for mask, val in step_rows[idx].items():
            if mask:
                sym_lhs[mask] = poly_add(sym_lhs.get(mask, p_zero), poly_scale(poly_w, val))

    all_masks = set(sym_target.keys()) | set(sym_lhs.keys())
    for mask in all_masks:
        require(sym_lhs.get(mask, p_zero) == sym_target.get(mask, p_zero), 'copy symbolic residual')

    # 3. Explicitly replay every concrete step k = 4..max_k
    concrete_terms = len(e3_weights)
    for k in range(4, max_k + 1):
        step_weights = {}
        for idx, den, (c2, c1, c0), _ in parsed_formula:
            w = Fraction(c2 * k * k + c1 * k + c0, den)
            if step_override is not None and step_override[0] == k and step_override[1] == idx:
                w = step_override[2]
            require(w != 0 and (idx < step_eq or w > 0), 'copy concrete sign E_' + str(k))
            step_weights[idx] = w
        target_k = combine([(1, ek_cut(k)), (-1, ek_cut(k - 1, 17, 18, 20, 8))])
        require(
            combine((w, step_rows[idx]) for idx, w in step_weights.items()) == target_k,
            'copy residual E_' + str(k),
        )
        concrete_terms += len(step_weights)

    return len(e3_weights), max_k - 3, concrete_terms


# ---------------------------------------------------------------------------
# 6D Q8_4A_not abelian-group coupling: unimodular Z-HNF, closure, symmetries
# ---------------------------------------------------------------------------

def vec_add(x, y, mult=1):
    return tuple(s + mult * t for s, t in zip(x, y))


E6 = tuple(tuple(1 if i == j else 0 for j in range(6)) for i in range(6))
A, B, C, D_V, T, W = E6
U_V = vec_add(A, T, 1)
V_V = vec_add(B, T, -1)
S_AB = vec_add(A, B, 1)
DP_V = vec_add(D_V, W, 1)
CP_V = vec_add(C, W, -1)
S_CD = vec_add(C, D_V, 1)

# 10 DiffInj vertices of Q8_4A_not (every pair has marginal law P_0)
VERTICES = (
    (A, B), (A, C), (D_V, B), (D_V, C),
    (U_V, V_V), (U_V, C), (D_V, V_V),
    (A, CP_V), (DP_V, B), (DP_V, CP_V),
)

# 4 exact conditional independences of the 4-step copy construction
CI = (
    ((A, B), (A, C), (A,)),
    ((A, B, C), (B, C, D_V), (B, C)),
    ((A, B, C, D_V), (U_V, V_V, C, D_V), (S_AB, C, D_V)),
    ((A, B, C, D_V, T), (A, B, CP_V, DP_V), (S_CD, A, B)),
)


@lru_cache(None)
def hnf(rows):
    """Exact unimodular Z-Hermite normal form (no division in abelian group)."""
    h = []
    cur = list(rows)
    for j in range(6):
        nz = [r for r in cur if r[j]]
        cur = [r for r in cur if not r[j]]
        if not nz:
            continue
        pivot = nz.pop()
        for x in nz:
            while x[j]:
                q = pivot[j] // x[j]
                pivot, x = x, vec_add(pivot, x, -q)
            cur.append(x)
        if pivot[j] < 0:
            pivot = tuple(-v for v in pivot)
        h = [vec_add(r, pivot, -(r[j] // pivot[j])) for r in h]
        h.append(pivot)
    return tuple(h)


@lru_cache(None)
def flat(rows):
    """Smallest DiffInj-closed flat containing rows over Z."""
    h = hnf(rows)
    for x, y in VERTICES:
        if hnf(h + (vec_add(x, y, -1),)) == h and hnf(h + (x,)) != h:
            return flat(h + (x,))
    return h


@lru_cache(None)
def orbit(h):
    """Canonical representative under the 5 exact equal-law symmetries of Q8_4A_not."""
    seen = {h}
    stack = [h]
    while stack:
        f = stack.pop()
        # 1. Global symmetry (a,b,c,d,t,w) <-> (d,c,b,a,w,t)
        images = [tuple((r[3], r[2], r[1], r[0], r[5], r[4]) for r in f)]
        w_zero = all(r[5] == 0 for r in f)
        t_zero = all(r[4] == 0 for r in f)
        # 2. Page-1 copy swap (valid ONLY on flats independent of w, i.e. r[5] == 0)
        if w_zero:
            images.append(tuple((r[0], r[1], r[2], r[3], r[0] - r[1] - r[4], 0) for r in f))
        # 3. Page-2 copy swap (valid ONLY on flats independent of t, i.e. r[4] == 0)
        if t_zero:
            images.append(tuple((r[0], r[1], r[2], r[3], 0, r[3] - r[2] - r[5]) for r in f))
        # 4-5. Base P_2 symmetries a<->d and b<->c (valid ONLY when r[4] == r[5] == 0)
        if w_zero and t_zero:
            images.append(tuple((r[3], r[1], r[2], r[0], 0, 0) for r in f))
            images.append(tuple((r[0], r[2], r[1], r[3], 0, 0) for r in f))
        for img in images:
            dest = flat(img)
            if dest not in seen:
                seen.add(dest)
                stack.append(dest)
    return min(seen)


def parse_forms(rows):
    require(
        type(rows) is list and all(
            type(r) is list and len(r) == 6 and all(type(x) is int for x in r)
            for r in rows
        ),
        'form',
    )
    return tuple(tuple(r) for r in rows)


def verify(cert, step_override=None):
    expected_top = {
        'schema_version', 'coupling', 'lattice_mode', 'dim',
        'D', 'U', 'bounds', 'reduced_symmetric', 'empty_residual',
        'rows', 'copy_proofs',
    }
    require(type(cert) is dict and set(cert.keys()) == expected_top, 'schema')
    require(cert['schema_version'] == 'c3b-q8-4a-not-v1', 'schema version')
    require(cert['coupling'] == 'Q8_4A_not', 'coupling name')
    require(cert['lattice_mode'] == 'Z-unimodular', 'lattice mode')
    require(type(cert['dim']) is int and cert['dim'] == 6, 'dimension')
    require(
        type(cert['D']) is int and type(cert['U']) is int
        and (cert['D'], cert['U']) == (CLAIMED_D, CLAIMED_U),
        'claimed bound',
    )

    residual = Counter()
    bounds = [0, 0, 0]
    cuts = []
    used_ci = []
    max_cut_k = 3

    def entropy(weight, x):
        residual[orbit(flat(x))] += weight

    def info(weight, x, y, z):
        entropy(weight, x + z)
        entropy(weight, y + z)
        entropy(-weight, z)
        entropy(-weight, x + y + z)

    rows = cert['rows']
    require(type(rows) is list and len(rows) == 65, 'row count')
    for entry in rows:
        require(type(entry) is list and len(entry) == 2, 'row syntax')
        w, spec = entry
        require(type(spec) is list and len(spec) >= 2 and type(spec[0]) is str, 'row spec')
        kind = spec[0]
        args = spec[1:]
        require(type(w) is int and (w > 0 or (kind == 'CI' and w != 0)), 'row sign or type')

        if kind == 'CI':
            require(len(args) == 1 and type(args[0]) is int and 0 <= args[0] < 4, 'ci index')
            info(w, *CI[args[0]])
            used_ci.append(args[0])
        elif kind == 'BOUND':
            require(len(args) == 1 and type(args[0]) is int and 0 <= args[0] < 3, 'bound index')
            j = args[0]
            entropy(-w, ((A, B, S_AB)[j],))
            bounds[j] += w
        elif kind in ('SUB', 'MONO'):
            require(len(args) == 3, 'shannon arity')
            z, x, y = map(parse_forms, args)
            require(flat(x + z) == flat(x) and flat(y + z) == flat(y), 'flat containment')
            if kind == 'SUB':
                info(w, x, y, z)
            else:
                require(y == z, 'monotonicity syntax')
                entropy(w, x)
                entropy(-w, z)
        elif kind == 'CUT':
            require(len(args) == 2, 'cut arity')
            raw_blocks, co = args
            require(type(raw_blocks) is list and len(raw_blocks) == 4, 'cut blocks')
            blocks = [parse_forms(blk) for blk in raw_blocks]
            require(type(co) is list and len(co) == 10 and all(type(v) is int for v in co), 'cut coefficients')
            k = -co[0]
            require(k >= 3 and co == ek_coefficients(k), 'cut coefficients')
            if k > max_cut_k:
                max_cut_k = k
            cuts.append((k, w))
            for mask, val in ek_cut(k).items():
                joined = tuple(
                    r for bit, blk in enumerate(blocks)
                    if mask & (1 << bit)
                    for r in blk
                )
                entropy(w * val, joined)
        else:
            raise ValueError('unauthorized row')

    # Verify all Copy-Lemma proofs up to max_cut_k (both symbolic + concrete replay)
    e3_count, step_count, total_copy_terms = verify_copy_proofs(
        cert['copy_proofs'], max_cut_k, step_override=step_override,
    )

    require(sorted(used_ci) == [0, 1, 2, 3], 'ci inventory')
    require(sorted(cuts) == [(3, 70450), (3, 1563306), (38, 577456), (1409, 450)], 'required cuts')
    require(bounds == CLAIMED_BOUNDS and sum(bounds) == cert['U'], 'weights')
    require(cert['bounds'] == bounds, 'bounds metadata')

    # Add +D * H(X - Y) = +D * H(a, b) (by DiffInj of (a, b))
    entropy(cert['D'], (A, B))

    # Every nonempty orbit MUST cancel to exact zero
    require(all((not h) or (val == 0) for h, val in residual.items()), 'nonzero residual')
    require(
        type(cert['empty_residual']) is int
        and residual[()] == cert['empty_residual']
        and residual[()] == cert['D'] - cert['U'],
        'empty residual',
    )

    # Exact symmetrization (X, Y) <-> (Y, X) in every abelian group (no division in G)
    require((bounds[0] + bounds[1]) % 2 == 0, 'symmetric parity')
    sym_wx = (bounds[0] + bounds[1]) // 2
    sym_ws = bounds[2]
    g_common = igcd(cert['D'], igcd(sym_wx, sym_ws))
    d_red = cert['D'] // g_common
    wx_red = sym_wx // g_common
    ws_red = sym_ws // g_common
    u_red = 2 * wx_red + ws_red
    require(igcd(u_red, d_red) == 1, 'reduced coprimality')
    require(
        cert['reduced_symmetric'] == {
            'D': d_red, 'U': u_red, 'w_X': wx_red, 'w_Y': wx_red,
            'w_S': ws_red, 'common_factor': g_common,
        },
        'reduced symmetric metadata',
    )
    require(
        (d_red, u_red, wx_red, ws_red)
        == (CLAIMED_REDUCED_D, CLAIMED_REDUCED_U, CLAIMED_REDUCED_WX, CLAIMED_REDUCED_WS),
        'reduced values',
    )

    bound = Fraction(u_red, d_red)
    require(bound == Fraction(cert['U'], cert['D']), 'bound consistency')
    require(bound < PREV_RECORD, 'beats previous record')
    require(PREV_RECORD - bound == Fraction(35593623694, 29897873673328375), 'exact gap')

    return {
        'e3_terms': e3_count,
        'ek_steps': step_count,
        'total_copy_terms': total_copy_terms,
        'rows': len(rows),
        'orbits_total': len(residual),
        'orbits_nonempty': len(residual) - (1 if () in residual else 0),
        'cuts': cuts,
        'bounds': bounds,
        'bound': bound,
        'gap': PREV_RECORD - bound,
    }


def run_negative_controls(cert):
    """Run 15 planted-error and 2-torsion negative controls; every one must fail as expected."""
    baseline = copy.deepcopy(cert)
    passed = 0

    def expect_fail(label, expected_reason, mutated, step_override=None):
        nonlocal passed
        try:
            verify(mutated, step_override=step_override)
        except ValueError as exc:
            require(
                str(exc) == expected_reason,
                'control ' + label + ' failed with ' + str(exc) + ' instead of ' + expected_reason,
            )
            passed += 1
            return
        raise RuntimeError('negative control was accepted: ' + label)

    # Find indices of each row kind dynamically
    rows = cert['rows']
    sub_idx = next(i for i, (_, r) in enumerate(rows) if r[0] == 'SUB')
    ci3_idx = next(i for i, (_, r) in enumerate(rows) if r[0] == 'CI' and r[1] == 3)
    bound_idx = next(i for i, (_, r) in enumerate(rows) if r[0] == 'BOUND')
    e3_idx = next(i for i, (_, r) in enumerate(rows) if r[0] == 'CUT' and r[2][0] == -3)
    e1409_idx = next(i for i, (_, r) in enumerate(rows) if r[0] == 'CUT' and r[2][0] == -1409)

    # 1. Corrupted SUB weight -> nonzero residual
    m = copy.deepcopy(cert)
    m['rows'][sub_idx][0] += 1
    expect_fail('corrupted_sub_weight', 'nonzero residual', m)

    # 2. Flipped sign on Shannon SUB row -> row sign or type
    m = copy.deepcopy(cert)
    m['rows'][sub_idx][0] = -m['rows'][sub_idx][0]
    expect_fail('flipped_sub_sign', 'row sign or type', m)

    # 3. Corrupted CI3 weight -> nonzero residual
    m = copy.deepcopy(cert)
    m['rows'][ci3_idx][0] += 1
    expect_fail('corrupted_ci3_weight', 'nonzero residual', m)

    # 4. Dropped CI3 (replaced with duplicate CI0) -> ci inventory
    m = copy.deepcopy(cert)
    m['rows'][ci3_idx][1][1] = 0
    expect_fail('missing_ci3', 'ci inventory', m)

    # 5. Lowered target bound U -> claimed bound
    m = copy.deepcopy(cert)
    m['U'] -= 1
    expect_fail('lowered_target_bound', 'claimed bound', m)

    # 6. Wrong k in E_1409 cut -> cut coefficients
    m = copy.deepcopy(cert)
    m['rows'][e1409_idx][1][2][0] = -1408
    expect_fail('wrong_cut_k', 'cut coefficients', m)

    # 7. Matus substitution corruption on E_3 -> cut coefficients
    m = copy.deepcopy(cert)
    m['rows'][e3_idx][1][2][1] += 1
    m['rows'][e3_idx][1][2][2] += 1
    expect_fail('matus_substitution', 'cut coefficients', m)

    # 8. Unclosed conditioning flat on SUB -> flat containment
    m = copy.deepcopy(cert)
    # Inject a vector not in flat(x) into z
    m['rows'][sub_idx][1][1] = [[1, 1, 1, 1, 1, 1]]
    expect_fail('unclosed_conditioning_flat', 'flat containment', m)

    # 9. Non-unimodular rational-span lattice mode -> lattice mode
    m = copy.deepcopy(cert)
    m['lattice_mode'] = 'Q-span'
    expect_fail('non_unimodular_mode', 'lattice mode', m)

    # 10. Boolean masquerading as integer in linear form -> form
    m = copy.deepcopy(cert)
    m['rows'][sub_idx][1][2][0][0] = True
    expect_fail('boolean_as_integer', 'form', m)

    # 11. Unauthorized row kind -> unauthorized row
    m = copy.deepcopy(cert)
    m['rows'][sub_idx][1][0] = 'SYM'
    expect_fail('unauthorized_row', 'unauthorized row', m)

    # 12. Corrupted BOUND weight -> weights
    m = copy.deepcopy(cert)
    m['rows'][bound_idx][0] += 1
    expect_fail('corrupted_bound_weight', 'weights', m)

    # 13. Corrupted E_3 Copy-Lemma base proof -> copy residual E_3
    m = copy.deepcopy(cert)
    m['copy_proofs']['E3_terms'][0][1] = '-11'
    expect_fail('corrupted_E3_copy_proof', 'copy residual E_3', m)

    # 14. Corrupted E_k inductive step formula -> copy symbolic residual
    m = copy.deepcopy(cert)
    m['copy_proofs']['Ek_step_formula'][0][2][2] += 1
    expect_fail('corrupted_Ek_step_formula', 'copy symbolic residual', m)

    # 15. Corrupted single concrete intermediate step E_500 -> copy residual E_500
    m = copy.deepcopy(cert)
    expect_fail('corrupted_concrete_E500', 'copy residual E_500', m, step_override=(500, 0, Fraction(-1)))

    # Algebraic invariants: 2-torsion HNF non-division and w != 0 guard on PAGE1_w0
    require(hnf(((2, 0, 0, 0, 0, 0),)) == ((2, 0, 0, 0, 0, 0),), '2-torsion HNF failed')
    require(hnf(((2, 0, 0, 0, 0, 0),)) != ((1, 0, 0, 0, 0, 0),), '2-torsion division leak')
    require(
        orbit(flat(((1, 0, 0, 0, 1, 1),))) != orbit(flat(((1, 0, 0, 0, 0, 1),))),
        'PAGE1_w0 guard leaked to w != 0',
    )
    require(
        orbit(flat(((1, 0, 0, 0, 1, 0),))) == orbit(flat(((1, 0, 0, 0, 0, 0),))),
        'PAGE1_w0 failed on valid w == 0',
    )
    require(cert == baseline, 'certificate mutated during negative controls')
    return passed


def main():
    self_path = Path(__file__).resolve()
    audit_self(self_path)
    print('PASS AST self-audit:', self_path.name, '(zero floats, no div/pow/assert, stdlib only)')

    require(len(sys.argv) <= 2, 'usage: verify_c3b_ub.py [certificate.json]')
    cert_path = Path(sys.argv[1]) if len(sys.argv) == 2 else HERE.joinpath('certificate.json')
    cert = load_strict_json(cert_path)
    info = verify(cert)
    print(
        'PASS Copy-Lemma proofs: E_3 (' + str(info['e3_terms']) + ' terms) + '
        'symbolic E_k (k>=4) + concrete E_4..E_1409 (' + str(info['ek_steps']) + ' steps, '
        + str(info['total_copy_terms']) + ' total terms, exact zero residual)'
    )
    print(
        'PASS Q8_4A_not certificate:', info['rows'], 'rows,',
        info['orbits_nonempty'], 'nonempty orbits (exact zero residual),',
        'cuts (k, w) =', info['cuts'],
    )
    print(
        'PASS Symmetric inequality: '
        + str(CLAIMED_REDUCED_D) + ' H(X-Y) <= '
        + str(CLAIMED_REDUCED_WX) + ' H(X) + '
        + str(CLAIMED_REDUCED_WX) + ' H(Y) + '
        + str(CLAIMED_REDUCED_WS) + ' H(X+Y)'
    )
    print(
        'PASS World-record bound: C_3b <= C_all <= '
        + str(info['bound']) + ' = ' + decimal_str(info['bound'], 18) + '...'
    )
    print(
        'PASS Beats Dim2026 (' + str(PREV_RECORD) + ' = ' + decimal_str(PREV_RECORD, 18)
        + '...) by exact margin ' + str(info['gap'])
        + ' = ' + decimal_str(info['gap'], 18) + '...'
    )

    n_ctrl = run_negative_controls(cert)
    print('PASS Negative controls:', n_ctrl, 'of', n_ctrl, 'planted faults rejected + 2-torsion & w!=0 guards verified')


if __name__ == '__main__':
    main()
