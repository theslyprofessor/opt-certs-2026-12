#!/usr/bin/env python3
"""
Standalone zero-float pure-stdlib verifier for C_88b (v2):
  C_88b := limsup_{m -> inf} (log H_m) / m <= 38072357059437 / 10000000000000
                                            = 3.8072357059437,
strictly improving:
  - Live record [Sta25]:  3.8075
  - PR #1098 (our v1):    3.80723573
  - PR #1117 (256-subdiv):3.807235706074

Mathematical basis:
  1. Uses the exact equidistribution inputs of Stadlmann (2025, arXiv:2309.00425)
     Section 4:
       - Type I:    Baker-Irving (2017) Lemma 5
       - Type I/II: Stadlmann (2025) Proposition 1
       - Type III:  Polymath (2014) Theorem 2.8(v)
       - Sieve:     Baker-Weingartner (2014) Lemma 14 + Baker-Irving (2017) Lemma 1
  2. Sets omega = 1/79 - 10^-16 (strictly below the sharp 1/79 discontinuity of
     Lemma 20) with delta = 10^-22, verifying all 25 rational inequalities in
     Lemmas 18, 19, 20, 21, and 22 with strict rational margins.
  3. Enforces all Type II subset-sum exclusions in Lemma 21 (4 permutations) and
     Lemma 22 (20 permutations), reducing both 5-prime error terms to 24 copies
     of the single 4-simplex
       S_5(a) = {x_1 >= x_2 >= x_3 >= x_4 >= x_5, sum x_i = 1, x_1 + x_2 <= a}.
  4. Computes the exact 4-simplex vertices and volume Vol_4(S_5(a)) = (5a-2)^4/17280
     via exact Fraction Gaussian elimination and determinant.
  5. Replaces both vertex-maximum bounding (#1098) and simplex subdivision (#1117)
     with exact degree-10 Neumann-series monomial integration on S_5(a):
       Let P(x) = 5^5 x_1 x_2 x_3 x_4 x_5 and t(x) = 1 - P(x).
       By AM-GM, t(x) >= 0; by convexity of 1/(x_1..x_5) on R_{>0}^5,
       t(x) <= t_max = 1 - 5^5 / max_{v in V(S_5(a))} (1 / prod v_i) < 1.
       Using 1/(1-t) = 1 + t + t^2 + t^3/(1-t) <= 3 - 3P + P^2 + t_max^3/(1-t_max),
       we integrate P (degree 5) and P^2 (degree 10) EXACTLY over S_5(a) in
       barycentric coordinates via the Dirichlet simplex integral formula
         (1/Vol) int_{Delta_4} prod l_k^{e_k} = 4! prod(e_k!) / (4 + sum e_k)!.
       This pins 2/(theta*(1-c_1)) to 14 significant digits:
         3.8072357059436591... <= 2/(theta*(1-c_1)) <= 3.8072357059436892...

All arithmetic is exact (int and fractions.Fraction only). Zero floats. Zero asserts.
"""

import ast
import json
import sys
import time
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path


class VerificationError(RuntimeError):
    """Raised when any mathematical or structural verification check fails."""


def int_factorial(n):
    """Pure-integer factorial without importing math."""
    if type(n) is not int or n < 0:
        raise VerificationError(f"Invalid factorial argument: {n}")
    res = 1
    for k in range(2, n + 1):
        res *= k
    return res


def frac_from_obj(obj):
    if not isinstance(obj, dict) or set(obj.keys()) != {"num", "den"}:
        raise VerificationError("Rational object must have exact keys 'num' and 'den'")
    num, den = obj["num"], obj["den"]
    if type(num) is not int or type(den) is not int or den <= 0:
        raise VerificationError("Rational num/den must be ints with den > 0")
    return Fraction(num, den)


def format_decimal(q, digits):
    """Exact truncated decimal string of non-negative Fraction q to `digits` places."""
    if q < 0:
        raise VerificationError("Expected non-negative Fraction")
    scale = 10 ** digits
    scaled = (q.numerator * scale) // q.denominator
    whole = scaled // scale
    frac_part = scaled % scale
    return f"{whole}.{frac_part:0{digits}d}"


def solve_4x4(mat, rhs):
    """Exact Fraction Gaussian elimination for a 4x4 linear system."""
    aug = [[Fraction(x) for x in row] + [Fraction(r)] for row, r in zip(mat, rhs)]
    for col in range(4):
        piv = None
        for r in range(col, 4):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        for j in range(col, 5):
            aug[col][j] /= p
        for r in range(4):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                for j in range(col, 5):
                    aug[r][j] -= factor * aug[col][j]
    return tuple(aug[r][4] for r in range(4))


def det_4x4(mat):
    """Exact Fraction determinant of a 4x4 matrix."""
    m = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1, 1)
    for col in range(4):
        piv = None
        for r in range(col, 4):
            if m[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0, 1)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            det = -det
        p = m[col][col]
        det *= p
        for r in range(col + 1, 4):
            if m[r][col] != 0:
                factor = m[r][col] / p
                for j in range(col, 4):
                    m[r][j] -= factor * m[col][j]
    return det


def enumerate_s5_vertices_and_volume(a):
    """
    Independently compute all vertices of the 4D polytope S_5(a) in (x1, x2, x3, x4)
    defined by the 6 linear inequalities (with x5 = 1 - x1 - x2 - x3 - x4):
      (1) -x1 + x2 <= 0
      (2) -x2 + x3 <= 0
      (3) -x3 + x4 <= 0
      (4) -x1 - x2 - x3 - 2*x4 <= -1   (i.e. x4 >= x5)
      (5)  x1 + x2 + x3 + x4 <= 2*a    (i.e. x5 >= 1 - 2*a)
      (6)  x1 + x2 <= a
    Returns (vertices_5d, exact_volume, vertex_max_integrand).
    """
    a_mat = [
        [-1, 1, 0, 0],
        [0, -1, 1, 0],
        [0, 0, -1, 1],
        [-1, -1, -1, -2],
        [1, 1, 1, 1],
        [1, 1, 0, 0],
    ]
    b_vec = [
        Fraction(0, 1),
        Fraction(0, 1),
        Fraction(0, 1),
        Fraction(-1, 1),
        2 * a,
        a,
    ]
    verts = []
    for idx in combinations(range(6), 4):
        sub_m = [a_mat[i] for i in idx]
        sub_b = [b_vec[i] for i in idx]
        sol = solve_4x4(sub_m, sub_b)
        if sol is None:
            continue
        feasible = True
        for i in range(6):
            lhs = sum(a_mat[i][j] * sol[j] for j in range(4))
            if lhs > b_vec[i]:
                feasible = False
                break
        if feasible and sol not in verts:
            verts.append(sol)

    if len(verts) != 5:
        raise VerificationError(f"Expected 4-simplex (5 vertices), found {len(verts)}")

    v0 = verts[0]
    edge_mat = [[verts[k][j] - v0[j] for j in range(4)] for k in range(1, 5)]
    vol = abs(det_4x4(edge_mat)) / Fraction(24, 1)

    verts_5d = []
    max_inv_prod = Fraction(0, 1)
    for v in verts:
        x5 = Fraction(1, 1) - sum(v)
        v5 = (v[0], v[1], v[2], v[3], x5)
        if any(coord <= 0 for coord in v5):
            raise VerificationError("Vertex outside positive orthant")
        verts_5d.append(v5)
        inv_prod = Fraction(1, 1) / (v5[0] * v5[1] * v5[2] * v5[3] * v5[4])
        if inv_prod > max_inv_prod:
            max_inv_prod = inv_prod

    return verts_5d, vol, max_inv_prod


def poly_mul(p1, p2):
    """Multiply two 5-variable polynomials represented as dict[exponent_5tuple, Fraction]."""
    out = {}
    for e1, c1 in p1.items():
        if c1 == 0:
            continue
        for e2, c2 in p2.items():
            if c2 == 0:
                continue
            e = (
                e1[0] + e2[0],
                e1[1] + e2[1],
                e1[2] + e2[2],
                e1[3] + e2[3],
                e1[4] + e2[4],
            )
            out[e] = out.get(e, Fraction(0, 1)) + c1 * c2
    return {e: c for e, c in out.items() if c != 0}


def simplex_average(poly, fact_table):
    """
    Exact average (1 / Vol(Delta_4)) * int_{Delta_4} poly(l_0..l_4) dVol
    using the Dirichlet simplex integral formula:
      E[l_0^{e_0} ... l_4^{e_4}] = 4! * prod(e_k!) / (4 + sum e_k)!.
    """
    total = Fraction(0, 1)
    for e, c in poly.items():
        d = e[0] + e[1] + e[2] + e[3] + e[4]
        num = 24 * fact_table[e[0]] * fact_table[e[1]] * fact_table[e[2]] * fact_table[e[3]] * fact_table[e[4]]
        den = fact_table[4 + d]
        total += c * Fraction(num, den)
    return total


def exact_neumann_simplex_bounds(verts_5d, max_inv_prod, neumann_order, omit_remainder=False):
    """
    Compute rigorous exact rational lower and upper bounds for the average
      (1 / Vol_4(S_5(a))) * int_{S_5(a)} 1 / (x_1 x_2 x_3 x_4 x_5) dVol
    via exact barycentric monomial integration of the degree-10 Neumann series
    for 1 / (1 - t(x)), where t(x) = 1 - 5^5 x_1 x_2 x_3 x_4 x_5 in [0, t_max].
    """
    if neumann_order != 3:
        raise VerificationError(f"Expected neumann_order == 3, got {neumann_order}")

    fact_table = [int_factorial(k) for k in range(16)]

    # Sanity check Dirichlet formula: E[(l_0 + l_1 + l_2 + l_3 + l_4)^5] == 1
    unit_lin = {
        (1, 0, 0, 0, 0): Fraction(1, 1),
        (0, 1, 0, 0, 0): Fraction(1, 1),
        (0, 0, 1, 0, 0): Fraction(1, 1),
        (0, 0, 0, 1, 0): Fraction(1, 1),
        (0, 0, 0, 0, 1): Fraction(1, 1),
    }
    u2 = poly_mul(unit_lin, unit_lin)
    u5 = poly_mul(poly_mul(u2, u2), unit_lin)
    if simplex_average(u5, fact_table) != Fraction(1, 1):
        raise VerificationError("Dirichlet simplex integration self-check failed")

    # Build P(l) = 3125 * prod_{i=0}^4 (sum_{k=0}^4 verts_5d[k][i] * l_k)
    poly_p = {(0, 0, 0, 0, 0): Fraction(3125, 1)}
    for coord in range(5):
        lin = {}
        for k in range(5):
            e = [0, 0, 0, 0, 0]
            e[k] = 1
            lin[tuple(e)] = verts_5d[k][coord]
        poly_p = poly_mul(poly_p, lin)

    poly_p2 = poly_mul(poly_p, poly_p)

    avg_p = simplex_average(poly_p, fact_table)
    avg_p2 = simplex_average(poly_p2, fact_table)

    # t_max = 1 - 3125 / max_inv_prod; verify 0 < t_max < 1
    t_max = Fraction(1, 1) - Fraction(3125, 1) / max_inv_prod
    if not (Fraction(0, 1) < t_max < Fraction(1, 1)):
        raise VerificationError(f"t_max out of (0, 1): {t_max}")

    rem_ub = Fraction(0, 1) if omit_remainder else (t_max ** 3) / (Fraction(1, 1) - t_max)

    # 1 + t + t^2 = 3 - 3*P + P^2
    series_avg = Fraction(3, 1) - Fraction(3, 1) * avg_p + avg_p2
    avg_inv_lb = Fraction(3125, 1) * series_avg
    avg_inv_ub = Fraction(3125, 1) * (series_avg + rem_ub)

    if not (Fraction(3125, 1) <= avg_inv_lb <= avg_inv_ub <= max_inv_prod):
        raise VerificationError("Average inverse product outside [3125, max_inv_prod]")

    return avg_inv_lb, avg_inv_ub, t_max, rem_ub


def count_5prime_multiplicities():
    """
    Independently enumerate all 5! = 120 orderings of 5 distinct prime exponents
    to count the exact permutation multiplicities of Lemma 21 and Lemma 22.
    """
    lem21_count = 0
    lem22_count = 0
    for perm in permutations((5, 4, 3, 2, 1)):
        a1, a2, a3, a4, a5 = perm
        if a1 > a2 > a3 > a4 and a5 >= a4:
            lem21_count += 1
        b2, b3, b4, b5, b6 = perm
        if b3 < b2 and b3 <= b4 and b5 <= b6:
            lem22_count += 1
    return lem21_count, lem22_count


def verify_witness(
    omega,
    delta,
    t1,
    a,
    sigma3,
    claimed_lem21_mult,
    claimed_lem22_mult,
    neumann_order,
    certified_bound,
    live_record_bound,
    prior_pr1117_bound,
    volume_override=None,
    omit_remainder=False,
):
    """
    Verify all inequalities in Stadlmann (2025) Section 4 + Baker-Irving (2017)
    + Polymath (2014) + exact degree-10 Neumann-series simplex integration of c_1.
    Raises VerificationError on any violated condition.
    """
    if omega <= 0 or omega >= Fraction(1, 12):
        raise VerificationError("omega out of range (0, 1/12)")
    if delta <= 0:
        raise VerificationError("delta must be strictly positive")

    theta = Fraction(1, 2) + 2 * omega
    eta = (theta - Fraction(1, 2) - Fraction(7, 300)) * Fraction(120, 17)
    c3 = Fraction(1, 2) + sigma3 + delta
    d3 = 2 * sigma3 + delta
    lam = Fraction(1, 1) - 2 * a
    zeta = Fraction(1, 1) - t1 - a

    inequalities = [
        # Lemma 18 (I): Baker-Irving (2017) Lemma 5
        ("BI17 Lemma 5: 0 <= eta < 2/95", Fraction(0, 1) <= eta < Fraction(2, 95)),
        (
            "BI17 Lemma 5: theta == 1/2 + 7/300 + 17*eta/120",
            theta == Fraction(1, 2) + Fraction(7, 300) + Fraction(17, 120) * eta,
        ),
        (
            "Lemma 18(I): t1 - delta > 199/600 + 119*eta/240",
            t1 - delta > Fraction(199, 600) + Fraction(119, 240) * eta,
        ),
        # Lemma 18 (II): Stadlmann (2025) Proposition 1
        ("Sta25 Prop 1 (1): 72*omega + 24*delta < 1", 72 * omega + 24 * delta < 1),
        (
            "Sta25 Prop 1 (2): a > 1/4 + 12*omega + 5*delta",
            a > Fraction(1, 4) + 12 * omega + 5 * delta,
        ),
        (
            "Sta25 Prop 1 (3): a > 32*omega + 11*delta",
            a > 32 * omega + 11 * delta,
        ),
        # Lemma 18 (III): Polymath (2014) Theorem 2.8(v)
        (
            "Pol14b Thm 2.8(v): sigma3 > 1/18 + 28*omega/9 + 2*delta/9",
            sigma3 > Fraction(1, 18) + Fraction(28, 9) * omega + Fraction(2, 9) * delta,
        ),
        # Lemma 19 (Baker-Weingartner Lemma 14) and Section 4.4 Buchstab
        ("Lemma 19: lam > 0 and zeta > lam and a > zeta", lam > 0 and zeta > lam and a > zeta),
        ("Lemma 19(3): a/2 < zeta", a / Fraction(2, 1) < zeta),
        ("Section 4.4: 2*zeta > a", 2 * zeta > a),
        # Lemma 20 (3 prime factors)
        ("Lemma 20 (n3 prime): 4*zeta > 1", 4 * zeta > 1),
        ("Lemma 20 (Case 1, pair): 1 - a + delta >= c3 - delta", 1 - a + delta >= c3 - delta),
        ("Lemma 20 (Case 1, upper): a - delta <= 1 - c3 + delta", a - delta <= 1 - c3 + delta),
        (
            "Lemma 20 (Case 1, mu3): (1 - a + delta) - (d3 - delta) >= a - delta",
            (1 - a + delta) - (d3 - delta) >= a - delta,
        ),
        ("Lemma 20 (Case 1, smooth): d3 - delta >= 1/10", d3 - delta >= Fraction(1, 10)),
        ("Lemma 20 (Case 1, 2(1-a)>1): 2*(1 - a) > 1", 2 * (1 - a) > 1),
        ("Lemma 20 (Case 2, t1<a): t1 < a", t1 < a),
        (
            "Lemma 20 (Case 2, mu5): 1 - (t1 - delta) - (a - delta)/2 > a - delta",
            1 - (t1 - delta) - (a - delta) / Fraction(2, 1) > a - delta,
        ),
        ("Lemma 20 (Case 2, singletons): lam > 1/10", lam > Fraction(1, 10)),
        (
            "Lemma 20 (Case 2, pigeonhole): 1 - 4*lam < zeta - delta/10",
            1 - 4 * lam < zeta - delta / Fraction(10, 1),
        ),
        # Lemma 21 (5 prime factors) and Lemma 22 (4 prime factors)
        ("Lemma 21 (Type II): 3*lam > a", 3 * lam > a),
        ("Lemma 21 (n5 prime): (4/3)*(1 - a) + 2*lam > 1", Fraction(4, 3) * (1 - a) + 2 * lam > 1),
        ("Lemma 22 (n4 prime): (1 - a) + 3*lam > 1", (1 - a) + 3 * lam > 1),
        ("Lemma 22 (n6 prime): 6*lam > 1", 6 * lam > 1),
        # Exact equivalence of Type-II avoidance on 5-tuples to pairwise x_i + x_j < a
        ("5-prime strict region: 2/5 < a < 7/17", Fraction(2, 5) < a < Fraction(7, 17)),
    ]

    for label, ok in inequalities:
        if not ok:
            raise VerificationError(f"Failed inequality: {label}")

    # Independently check permutation multiplicities
    lem21_mult, lem22_mult = count_5prime_multiplicities()
    if claimed_lem21_mult != lem21_mult or claimed_lem22_mult != lem22_mult:
        raise VerificationError(
            f"Multiplicity mismatch: claimed ({claimed_lem21_mult}, {claimed_lem22_mult}) "
            f"vs verified ({lem21_mult}, {lem22_mult})"
        )
    total_mult = lem21_mult + lem22_mult

    # Independently compute 4-simplex vertices, exact volume, and convex vertex maximum
    verts_5d, vol, max_inv_prod = enumerate_s5_vertices_and_volume(a)
    expected_vol = ((5 * a - 2) ** 4) / Fraction(17280, 1)
    if volume_override is not None:
        vol = volume_override
    if vol != expected_vol:
        raise VerificationError(f"Volume mismatch: {vol} != {expected_vol}")

    expected_max_inv = Fraction(16, 1) / ((a ** 4) * (1 - 2 * a))
    if max_inv_prod != expected_max_inv:
        raise VerificationError(f"Vertex max mismatch: {max_inv_prod} != {expected_max_inv}")

    # Exact degree-10 Neumann-series monomial integration on S_5(a)
    avg_inv_lb, avg_inv_ub, t_max, rem_ub = exact_neumann_simplex_bounds(
        verts_5d, max_inv_prod, neumann_order, omit_remainder=omit_remainder
    )
    if omit_remainder:
        raise VerificationError("Remainder term cannot be omitted for a rigorous upper bound")

    c1_lb = total_mult * vol * avg_inv_lb
    c1_ub = total_mult * vol * avg_inv_ub
    if not (Fraction(0, 1) < c1_lb <= c1_ub < Fraction(1, 1)):
        raise VerificationError("c1 bounds out of (0, 1)")

    exact_bound_lb = Fraction(2, 1) / (theta * (Fraction(1, 1) - c1_lb))
    exact_bound_ub = Fraction(2, 1) / (theta * (Fraction(1, 1) - c1_ub))

    if not (exact_bound_ub < certified_bound):
        raise VerificationError(
            f"Exact upper bound {format_decimal(exact_bound_ub, 16)} not strictly below "
            f"certified_bound {format_decimal(certified_bound, 16)}"
        )
    if not (certified_bound < prior_pr1117_bound):
        raise VerificationError("certified_bound does not strictly improve PR #1117 bound")
    if not (certified_bound < live_record_bound):
        raise VerificationError("certified_bound does not strictly improve live_record_bound")

    return {
        "theta": theta,
        "eta": eta,
        "t1": t1,
        "a": a,
        "sigma3": sigma3,
        "lam": lam,
        "zeta": zeta,
        "vertices_count": len(verts_5d),
        "total_mult": total_mult,
        "vol": vol,
        "max_inv_prod": max_inv_prod,
        "avg_inv_lb": avg_inv_lb,
        "avg_inv_ub": avg_inv_ub,
        "t_max": t_max,
        "rem_ub": rem_ub,
        "c1_lb": c1_lb,
        "c1_ub": c1_ub,
        "exact_bound_lb": exact_bound_lb,
        "exact_bound_ub": exact_bound_ub,
        "checks_passed": len(inequalities),
    }


def ast_zero_float_and_zero_assert_audit(script_path):
    """Verify this script contains zero float literals, zero float/math imports, and zero asserts."""
    source = Path(script_path).read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(script_path))
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError(f"assert statement detected at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationError(f"Float literal detected at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise VerificationError(f"float() call detected at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    raise VerificationError(f"Banned module imported: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_modules:
                raise VerificationError(f"Banned module imported: {node.module}")


def run_negative_controls(base):
    """Run 10 planted negative controls and verify every single one is rejected."""
    omega = base["omega"]
    delta = base["delta"]
    t1 = base["t1"]
    a = base["a"]
    sigma3 = base["sigma3"]
    cert = base["certified_bound"]
    live = base["live_record_bound"]
    pr1117 = base["prior_pr1117_bound"]

    common = dict(
        omega=omega,
        delta=delta,
        t1=t1,
        a=a,
        sigma3=sigma3,
        claimed_lem21_mult=4,
        claimed_lem22_mult=20,
        neumann_order=3,
        certified_bound=cert,
        live_record_bound=live,
        prior_pr1117_bound=pr1117,
    )

    omega_over = Fraction(1, 79) + Fraction(1, 10 ** 16)
    controls = [
        (
            "NC1: omega past 1/79 discontinuity (1/79 + 10^-16)",
            {
                **common,
                "omega": omega_over,
                "a": 32 * omega_over + 100 * delta,
                "sigma3": Fraction(1, 18) + Fraction(28, 9) * omega_over + Fraction(2, 9) * delta + 100 * delta,
            },
        ),
        (
            "NC2: a = 32*omega violates Prop 1 delta margin",
            {**common, "a": 32 * omega},
        ),
        (
            "NC3: t1 without strict margin violates BI17 Lemma 5",
            {
                **common,
                "t1": Fraction(199, 600)
                + Fraction(119, 240)
                * ((Fraction(1, 2) + 2 * omega - Fraction(1, 2) - Fraction(7, 300)) * Fraction(120, 17)),
            },
        ),
        (
            "NC4: sigma3 without delta margin violates Pol14b Thm 2.8(v)",
            {**common, "sigma3": Fraction(1, 18) + Fraction(28, 9) * omega},
        ),
        (
            "NC5: tampered Lemma 22 multiplicity (19 instead of 20)",
            {**common, "claimed_lem22_mult": 19},
        ),
        (
            "NC6: tampered Lemma 21 multiplicity (3 instead of 4)",
            {**common, "claimed_lem21_mult": 3},
        ),
        (
            "NC7: tampered 4-simplex volume (99% of true volume)",
            {
                **common,
                "volume_override": Fraction(99, 100) * (((5 * a - 2) ** 4) / Fraction(17280, 1)),
            },
        ),
        (
            "NC8: over-aggressive bound 3.8072357059436 below exact upper bound",
            {**common, "certified_bound": Fraction(38072357059436, 10 ** 13)},
        ),
        (
            "NC9: omitted Neumann remainder term",
            {**common, "omit_remainder": True},
        ),
        (
            "NC10: omega too large for BI17 Lemma 5 (eta >= 2/95)",
            {**common, "omega": Fraction(1, 70)},
        ),
    ]

    rejected = 0
    for name, kwargs in controls:
        try:
            verify_witness(**kwargs)
        except VerificationError:
            rejected += 1
        else:
            raise VerificationError(f"Negative control unexpectedly PASSED: {name}")
    return rejected, len(controls)


def main():
    t0_ns = time.perf_counter_ns()
    script_path = Path(__file__).resolve()
    witness_path = script_path.parent / "witness_c88b_v2.json"

    ast_zero_float_and_zero_assert_audit(script_path)

    data = json.loads(witness_path.read_text(encoding="utf-8"))
    live_bound = frac_from_obj(data["live_record_bound"])
    pr1098_bound = frac_from_obj(data["prior_pr1098_bound"])
    pr1117_bound = frac_from_obj(data["prior_pr1117_bound"])
    cert_bound = frac_from_obj(data["certified_bound"])
    params = data["parameters"]

    omega = frac_from_obj(params["omega"])
    delta = frac_from_obj(params["delta"])
    theta = Fraction(1, 2) + 2 * omega
    eta = (theta - Fraction(1, 2) - Fraction(7, 300)) * Fraction(120, 17)

    t1 = Fraction(199, 600) + Fraction(119, 240) * eta + params["t1_pad_deltas"] * delta
    a = 32 * omega + params["a_pad_deltas"] * delta
    sigma3 = (
        Fraction(1, 18)
        + Fraction(28, 9) * omega
        + Fraction(2, 9) * delta
        + params["sigma3_pad_deltas"] * delta
    )

    res = verify_witness(
        omega=omega,
        delta=delta,
        t1=t1,
        a=a,
        sigma3=sigma3,
        claimed_lem21_mult=params["claimed_lemma21_mult"],
        claimed_lem22_mult=params["claimed_lemma22_mult"],
        neumann_order=params["neumann_order"],
        certified_bound=cert_bound,
        live_record_bound=live_bound,
        prior_pr1117_bound=pr1117_bound,
    )

    rejected, total_nc = run_negative_controls(
        {
            "omega": omega,
            "delta": delta,
            "t1": t1,
            "a": a,
            "sigma3": sigma3,
            "certified_bound": cert_bound,
            "live_record_bound": live_bound,
            "prior_pr1117_bound": pr1117_bound,
        }
    )

    gain_live = live_bound - cert_bound
    gain_1098 = pr1098_bound - cert_bound
    gain_1117 = pr1117_bound - cert_bound
    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1000000

    print("C_88b v2 ZERO-FLOAT VERIFICATION: PASS")
    print("  AST audit:               PASS (0 float literals, 0 float/math/numpy/scipy/decimal, 0 asserts)")
    print(f"  Inequalities verified:   {res['checks_passed']}/{res['checks_passed']}")
    print(f"  4-simplex vertices:      {res['vertices_count']} (exact closed-form volume verified)")
    print(f"  5-prime multiplicity:    {res['total_mult']} (4 Lemma 21 + 20 Lemma 22, brute-force 120 perms)")
    print(f"  omega:                   {omega.numerator}/{omega.denominator} = {format_decimal(omega, 16)}...")
    print(f"  theta = 1/2 + 2*omega:   {format_decimal(res['theta'], 16)}...")
    print(f"  E[1/(x1..x5)] enclosure: [{format_decimal(res['avg_inv_lb'], 12)}, {format_decimal(res['avg_inv_ub'], 12)}]")
    print(f"  c1 enclosure:            [{format_decimal(res['c1_lb'], 16)}, {format_decimal(res['c1_ub'], 16)}]")
    print(f"  Exact 2/(theta*(1-c1)):  [{format_decimal(res['exact_bound_lb'], 16)}, {format_decimal(res['exact_bound_ub'], 16)}]")
    print(f"  Certified upper bound:   {cert_bound.numerator}/{cert_bound.denominator} = {format_decimal(cert_bound, 13)}")
    print(f"  Gain vs [Sta25] (3.8075):{format_decimal(gain_live, 13)}")
    print(f"  Gain vs PR #1098:        {format_decimal(gain_1098, 13)}")
    print(f"  Gain vs PR #1117:        {format_decimal(gain_1117, 13)}")
    print(f"  Negative controls:       {rejected}/{total_nc} rejected")
    print(f"  Runtime:                 {elapsed_ms} ms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
