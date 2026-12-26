#!/usr/bin/env python3
"""Standalone zero-float exact verifier for C_{102f} (3D translative packing density of regular tetrahedra).

Pure Python 3 standard library only (no math, numpy, scipy, decimal, or floating-point arithmetic).
Verifies an exact B_3-invariant even-Hermite Cohn-Elkies test function certificate:
  1. Structural parity, degree <= D, and S_3-symmetry of all 10 B_3 irreducible representation bases.
  2. Positive semidefiniteness of all 10 integer Gram matrices W_rho via exact integer Cholesky
     (Newton isqrt) plus exact symmetric residual diagonal dominance (K^2 W_rho - L_rho L_rho^T).
  3. Exact polynomial identity Q_Gram(w) == Q_Hermite(w) over R^3 via simplicial interpolation on the
     D+1 pairwise distinct squared integer nodes {0^2, 1^2, ..., D^2} with S_3-symmetry reduction.
  4. Origin positivity Q(0) > 0, P(0) >= 0 and exact integer monomial expansion of P(z).
  5. Exact integer Chart 2 negativity (0 <= z_2 <= z_1 <= z_0 <= 2s, z_0 + z_1 + z_2 >= 4s) via
     exact 3D-simplex barycentric expansion, optional Polya degree elevation (sum lambda_i)^k, and
     exact integer 3D-simplex edge-bisection binary partition tree with exact volume coverage == 1.
  6. Exact integer Chart 1 negativity (z_0 >= 2s, 0 <= z_2 <= z_1 <= z_0) via exact degree-D tensor
     Bernstein subdivision tree in (T, U_1, U_2) = (t^2, u_1^2, u_2^2) on [0, 1]^3 with explicit
     exact rational partition coverage sum(vol) == 1.
  7. Exact Machin-formula rational lower bound on pi^(3/2) and strict Cohn-Elkies bound comparison
     against the prior Palomar Lean 4 world record 367565074 / 1000000000 ([Hou2026-102f]).
  8. 15 planted-error negative controls proving every verification gate actively rejects tampering.
"""

from fractions import Fraction
import ast
import hashlib
import json
import os
import sys
import time


PRIOR_RECORD_NUM = 367565074
PRIOR_RECORD_DEN = 1000000000
B3_ORDER = ("A1g", "A2g", "Eg", "A1u", "A2u", "Eu", "T1u", "T2u", "T2g", "T1g")


class VerificationError(Exception):
    """Raised when any mathematical or structural certification gate fails."""

    def __init__(self, code, message):
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def fail(code, message):
    raise VerificationError(code, message)


def reject_json_float(token):
    fail("JSON_FLOAT", f"Floating-point or non-finite JSON token forbidden: {token!r}")


def isqrt(n):
    """Exact integer square root floor(sqrt(n)) via Newton iteration with post-verification."""
    if type(n) is not int or n < 0:
        fail("ISQRT_DOMAIN", f"isqrt requires non-negative int, got {n!r}")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    if x * x > n or (x + 1) * (x + 1) <= n:
        fail("ISQRT_POSTCHECK", "Newton isqrt post-condition failed")
    return x


def igcd(a, b):
    """Exact non-negative greatest common divisor."""
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b != 0:
        a, b = b, a % b
    return a


def ilcm(a, b):
    """Exact non-negative least common multiple."""
    if a == 0 or b == 0:
        return 0
    return (a // igcd(a, b)) * b


def make_fact_table(n_max):
    fact = [1] * (n_max + 1)
    for k in range(1, n_max + 1):
        fact[k] = fact[k - 1] * k
    return fact


def make_comb_table(n_max):
    comb = [[0] * (n_max + 1) for _ in range(n_max + 1)]
    for n in range(n_max + 1):
        comb[n][0] = 1
        for k in range(1, n + 1):
            comb[n][k] = comb[n - 1][k - 1] + comb[n - 1][k]
    return comb


def machin_pi_three_halves_lower():
    """Exact proved rational lower bounds pi_lo < pi and p_lo < pi^(3/2).

    Uses Machin's identity pi = 16*arctan(1/5) - 4*arctan(1/239).
    For 0 < x < 1, the alternating Taylor series sum_{k>=0} (-1)^k x^(2k+1)/(2k+1) has
    strictly decreasing positive term magnitudes:
      - truncating after odd k = 2*m + 1 gives a strict LOWER bound on arctan(x),
      - truncating after even k = 2*m gives a strict UPPER bound on arctan(x).
    Thus pi_lo = 16 * arctan_lo(1/5) - 4 * arctan_hi(1/239) < pi strictly.
    """
    # arctan_lo(1/5): k = 0..31 (last term k=31 is negative -> strict lower bound)
    atan5_lo = Fraction(0, 1)
    p5 = 5
    for k in range(32):
        term = Fraction(1, (2 * k + 1) * p5)
        if k % 2 == 0:
            atan5_lo += term
        else:
            atan5_lo -= term
        p5 *= 25

    # arctan_hi(1/239): k = 0..10 (last term k=10 is positive -> strict upper bound)
    atan239_hi = Fraction(0, 1)
    p239 = 239
    for k in range(11):
        term = Fraction(1, (2 * k + 1) * p239)
        if k % 2 == 0:
            atan239_hi += term
        else:
            atan239_hi -= term
        p239 *= 239 * 239

    pi_lo = Fraction(16, 1) * atan5_lo - Fraction(4, 1) * atan239_hi
    if pi_lo <= Fraction(314159265358979323846264338327, 10 ** 29) or pi_lo >= Fraction(355, 113):
        fail("PI_BOUND", "Machin lower bound on pi outside expected rational bracket")

    pi_lo_cube = pi_lo * pi_lo * pi_lo
    scale = 10 ** 30
    scale_sq = scale * scale
    scaled_floor = (pi_lo_cube.numerator * scale_sq) // pi_lo_cube.denominator
    m = isqrt(scaled_floor)
    p_lo = Fraction(m, scale)
    if p_lo <= Fraction(0, 1) or p_lo * p_lo > pi_lo_cube:
        fail("PI_32_BOUND", "Rational lower bound p_lo failed p_lo^2 <= pi_lo^3")
    return pi_lo, p_lo


def build_b3_irreps(D):
    """Deterministically build the 10 B_3 irreducible representation bases of degree <= D
    in physicist Hermite polynomials H_a(w0) * H_b(w1) * H_c(w2).
    """
    def perms_distinct(a, b, c):
        out = []
        for t in ((a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)):
            if t not in out:
                out.append(t)
        return out

    irreps = {}
    for par, suf in ((0, "g"), (1, "u")):
        a1, a2, e0, e1 = [], [], [], []
        for a in range(par, D + 1, 2):
            for b in range(par, a + 1, 2):
                for c in range(par, b + 1, 2):
                    if a + b + c > D:
                        continue
                    a1.append([(1, x, y, z) for (x, y, z) in perms_distinct(a, b, c)])
                    if a > b > c:
                        a2.append([
                            (1, a, b, c), (-1, b, a, c), (1, b, c, a),
                            (-1, c, b, a), (1, c, a, b), (-1, a, c, b),
                        ])
                    if a == b == c:
                        pass
                    elif a > b == c:
                        e0.append([(1, a, b, b), (-1, b, a, b)])
                        e1.append([(1, a, b, b), (1, b, a, b), (-2, b, b, a)])
                    elif a == b > c:
                        e0.append([(1, c, a, a), (-1, a, c, a)])
                        e1.append([(1, c, a, a), (1, a, c, a), (-2, a, a, c)])
                    else:
                        e0.append([(1, c, a, b), (1, c, b, a), (-1, a, c, b), (-1, b, c, a)])
                        e1.append([
                            (1, c, a, b), (1, c, b, a), (1, a, c, b), (1, b, c, a),
                            (-2, a, b, c), (-2, b, a, c),
                        ])
                        e0.append([
                            (1, c, a, b), (-1, c, b, a), (1, b, c, a), (-1, a, c, b),
                            (-2, a, b, c), (2, b, a, c),
                        ])
                        e1.append([(-3, c, a, b), (3, c, b, a), (3, b, c, a), (-3, a, c, b)])
        par_triple = (par, par, par)
        irreps["A1" + suf] = {
            "weights": [1],
            "comps": [a1],
            "parities": [par_triple],
            "symm_type": ("1D", 1),
        }
        irreps["A2" + suf] = {
            "weights": [1],
            "comps": [a2],
            "parities": [par_triple],
            "symm_type": ("1D", -1),
        }
        irreps["E" + suf] = {
            "weights": [3, 1],
            "comps": [e0, e1],
            "parities": [par_triple, par_triple],
            "symm_type": ("2D", 0),
        }

    for par_a, par_bc, sym_name, anti_name in ((1, 0, "T1u", "T2u"), (0, 1, "T2g", "T1g")):
        s0, s1, s2 = [], [], []
        t0, t1, t2 = [], [], []
        for a in range(par_a, D + 1, 2):
            for b in range(par_bc, D + 1 - a, 2):
                for c in range(par_bc, min(b, D - a - b) + 1, 2):
                    if b == c:
                        s0.append([(1, a, b, b)])
                        s1.append([(1, b, a, b)])
                        s2.append([(1, b, b, a)])
                    else:
                        s0.append([(1, a, b, c), (1, a, c, b)])
                        s1.append([(1, b, a, c), (1, c, a, b)])
                        s2.append([(1, b, c, a), (1, c, b, a)])
                        t0.append([(1, a, b, c), (-1, a, c, b)])
                        t1.append([(1, c, a, b), (-1, b, a, c)])
                        t2.append([(1, b, c, a), (-1, c, b, a)])
        pars3 = [(par_a, par_bc, par_bc), (par_bc, par_a, par_bc), (par_bc, par_bc, par_a)]
        irreps[sym_name] = {
            "weights": [1, 1, 1],
            "comps": [s0, s1, s2],
            "parities": pars3,
            "symm_type": ("3D", 1),
        }
        irreps[anti_name] = {
            "weights": [1, 1, 1],
            "comps": [t0, t1, t2],
            "parities": pars3,
            "symm_type": ("3D", -1),
        }
    return irreps


def verify_irrep_structure(D, irreps):
    """Independently check parity, total degree <= D, and S_3-invariance of every irrep block."""
    def swap01(ts):
        return [(c, b, a, k) for (c, a, b, k) in ts]

    def swap12(ts):
        return [(c, a, k, b) for (c, a, b, k) in ts]

    def scale_ts(s, ts):
        return [(s * c, a, b, k) for (c, a, b, k) in ts]

    def to_dict(ts):
        d = {}
        for c, a, b, k in ts:
            key = (a, b, k)
            d[key] = d.get(key, 0) + c
        return {k: v for k, v in d.items() if v != 0}

    for name in B3_ORDER:
        if name not in irreps:
            fail("BASIS_MISSING", f"Missing irrep block {name}")
        info = irreps[name]
        comps = info["comps"]
        parities = info["parities"]
        weights = info["weights"]
        st, sgn = info["symm_type"]
        if len(comps) != len(parities) or len(comps) != len(weights):
            fail("BASIS_SHAPE", f"Component count mismatch in {name}")
        n = len(comps[0])
        for ci, comp in enumerate(comps):
            if len(comp) != n:
                fail("BASIS_LEN", f"Row count mismatch in {name} comp {ci}")
            p0, p1, p2 = parities[ci]
            for ri, row in enumerate(comp):
                for (co, a, b, k) in row:
                    if type(co) is not int or type(a) is not int or type(b) is not int or type(k) is not int:
                        fail("BASIS_TYPE", f"Non-integer term in {name} row {ri}")
                    if a < 0 or b < 0 or k < 0 or a + b + k > D:
                        fail("BASIS_DEGREE", f"Degree bound violated in {name} row {ri}: ({a},{b},{k}) > D={D}")
                    if (a % 2) != p0 or (b % 2) != p1 or (k % 2) != p2:
                        fail("BASIS_PARITY", f"Parity violated in {name} comp {ci} row {ri}: ({a},{b},{k})")
        if st == "1D":
            if weights != [1]:
                fail("BASIS_SYMM", f"1D block {name} must have weight [1]")
            for ri, r in enumerate(comps[0]):
                if to_dict(swap01(r)) != to_dict(scale_ts(sgn, r)):
                    fail("BASIS_SYMM", f"{name} row {ri} failed swap01")
                if to_dict(swap12(r)) != to_dict(scale_ts(sgn, r)):
                    fail("BASIS_SYMM", f"{name} row {ri} failed swap12")
        elif st == "2D":
            if weights != [3, 1]:
                fail("BASIS_SYMM", f"2D block {name} must have weights [3, 1]")
            for ri in range(n):
                r0, r1 = comps[0][ri], comps[1][ri]
                if to_dict(swap01(r0)) != to_dict(scale_ts(-1, r0)):
                    fail("BASIS_SYMM", f"{name} row {ri} r0 failed swap01")
                if to_dict(swap01(r1)) != to_dict(r1):
                    fail("BASIS_SYMM", f"{name} row {ri} r1 failed swap01")
                if to_dict(scale_ts(2, swap12(r0))) != to_dict(r0 + r1):
                    fail("BASIS_SYMM", f"{name} row {ri} r0 failed swap12")
                if to_dict(scale_ts(2, swap12(r1))) != to_dict(scale_ts(3, r0) + scale_ts(-1, r1)):
                    fail("BASIS_SYMM", f"{name} row {ri} r1 failed swap12")
        elif st == "3D":
            if weights != [1, 1, 1]:
                fail("BASIS_SYMM", f"3D block {name} must have weights [1, 1, 1]")
            for ri in range(n):
                r0, r1, r2 = comps[0][ri], comps[1][ri], comps[2][ri]
                if to_dict(swap01(r0)) != to_dict(scale_ts(sgn, r1)):
                    fail("BASIS_SYMM", f"{name} row {ri} r0 failed swap01")
                if to_dict(swap01(r1)) != to_dict(scale_ts(sgn, r0)):
                    fail("BASIS_SYMM", f"{name} row {ri} r1 failed swap01")
                if to_dict(swap01(r2)) != to_dict(scale_ts(sgn, r2)):
                    fail("BASIS_SYMM", f"{name} row {ri} r2 failed swap01")
                if to_dict(swap12(r0)) != to_dict(scale_ts(sgn, r0)):
                    fail("BASIS_SYMM", f"{name} row {ri} r0 failed swap12")
                if to_dict(swap12(r1)) != to_dict(scale_ts(sgn, r2)):
                    fail("BASIS_SYMM", f"{name} row {ri} r1 failed swap12")
                if to_dict(swap12(r2)) != to_dict(scale_ts(sgn, r1)):
                    fail("BASIS_SYMM", f"{name} row {ri} r2 failed swap12")
        else:
            fail("BASIS_SYMM", f"Unknown symmetry type {st} in {name}")


def verify_psd_matrix(name, W, expected_n, shift_bits, delta_hint):
    """Certify W is symmetric n x n integer matrix and W >= 0 via exact integer Cholesky
    of (K^2 * W - delta * I) plus exact diagonal dominance on E = K^2 * W - L L^T.
    """
    if len(W) != expected_n:
        fail("PSD_DIM", f"Block {name}: expected {expected_n} rows, got {len(W)}")
    if expected_n == 0:
        return 0
    for i in range(expected_n):
        row = W[i]
        if len(row) != expected_n:
            fail("PSD_DIM", f"Block {name}: row {i} length {len(row)} != {expected_n}")
        for j in range(expected_n):
            if type(row[j]) is not int:
                fail("PSD_TYPE", f"Block {name}[{i}][{j}] is not int")
    for i in range(expected_n):
        if W[i][i] <= 0:
            fail("PSD_DIAG", f"Block {name}[{i}][{i}] <= 0")
        for j in range(i + 1, expected_n):
            if W[i][j] != W[j][i]:
                fail("PSD_SYMM", f"Block {name} not symmetric at ({i},{j}): {W[i][j]} != {W[j][i]}")

    if type(shift_bits) is not int or shift_bits < 16 or shift_bits > 128:
        fail("PSD_SHIFT", f"Invalid shift_bits {shift_bits}")
    if type(delta_hint) is not int or delta_hint <= 0:
        fail("PSD_DELTA", f"Invalid delta_hint for {name}: {delta_hint}")

    K = 1 << shift_bits
    K2 = K * K
    n = expected_n
    L = [[0] * n for _ in range(n)]
    for j in range(n):
        s = K2 * W[j][j] - delta_hint
        lj = L[j]
        for k in range(j):
            v = lj[k]
            s -= v * v
        if s <= 0:
            fail("PSD_CHOLESKY", f"Block {name}: non-positive pivot at col {j}")
        ljj = isqrt(s)
        if ljj <= 0:
            fail("PSD_CHOLESKY", f"Block {name}: zero ljj at col {j}")
        lj[j] = ljj
        half = ljj >> 1
        for i in range(j + 1, n):
            li = L[i]
            s2 = K2 * W[i][j]
            for k in range(j):
                s2 -= li[k] * lj[k]
            if s2 >= 0:
                li[j] = (s2 + half) // ljj
            else:
                li[j] = -((-s2 + half) // ljj)

    # Exact symmetric residual E = K^2 * W - L @ L^T diagonal dominance check
    min_margin = None
    for i in range(n):
        li = L[i]
        diag = K2 * W[i][i]
        for k in range(i + 1):
            v = li[k]
            diag -= v * v
        off = 0
        for j in range(n):
            if j == i:
                continue
            lj = L[j]
            m_k = i + 1 if i < j else j + 1
            dot = 0
            for k in range(m_k):
                dot += li[k] * lj[k]
            eij = K2 * W[i][j] - dot
            off += -eij if eij < 0 else eij
        margin = diag - off
        if margin < 0:
            fail("PSD_GERSHGORIN", f"Block {name} row {i} failed diagonal dominance (margin={margin})")
        if min_margin is None or margin < min_margin:
            min_margin = margin
    return min_margin


def hermite_phys_table(D, x_int):
    """Exact integer table [H_0(x), H_1(x), ..., H_D(x)] for integer x."""
    tbl = [0] * (D + 1)
    tbl[0] = 1
    if D >= 1:
        tbl[1] = 2 * x_int
    x2 = 2 * x_int
    for k in range(1, D):
        tbl[k + 1] = x2 * tbl[k] - 2 * k * tbl[k - 1]
    return tbl


def hermite_even_sqrt2_table(D, x_int, H2_poly):
    """Exact integer table [H_{2a}(sqrt(2)*x) for a=0..D] for integer x."""
    x2 = x_int * x_int
    pows = [1] * (D + 1)
    for k in range(1, D + 1):
        pows[k] = pows[k - 1] * x2
    out = [0] * (D + 1)
    for a in range(D + 1):
        row = H2_poly[a]
        s = 0
        for m in range(a + 1):
            s += row[m] * pows[m]
        out[a] = s
    return out


def verify_gram_hermite_identity(D, irreps, W_int, exps, S_W_bits, q_map, D_Q, H2_poly):
    """Verify Q_Gram(w) == Q_Hermite(w) identically on R^3 via exact integer evaluation at all
    sorted simplicial triples (i, j, k) with 0 <= k <= j <= i and i + j + k <= D.
    """
    # Validate exps and find E_max
    E_max = 0
    for name in B3_ORDER:
        n = len(irreps[name]["comps"][0])
        el = exps[name]
        if len(el) != n:
            fail("EXP_LEN", f"Exponent list length mismatch in {name}")
        for e in el:
            if type(e) is not int or e < 0:
                fail("EXP_TYPE", f"Invalid exponent in {name}: {e!r}")
            if e > E_max:
                E_max = e

    # Precompute integer row shift multipliers 2^(E_max - e_i)
    row_shifts = {name: [E_max - e for e in exps[name]] for name in B3_ORDER}

    # Precompute Hermite tables for x = 0..D
    H_tbl = [hermite_phys_table(D, x) for x in range(D + 1)]
    H2_tbl = [hermite_even_sqrt2_table(D, x, H2_poly) for x in range(D + 1)]

    # Precompute orbit list with distinct permutations
    orb_perms = []
    for (A, B, C), qv in q_map.items():
        if qv == 0:
            continue
        perms = []
        for t in ((A, B, C), (A, C, B), (B, A, C), (B, C, A), (C, A, B), (C, B, A)):
            if t not in perms:
                perms.append(t)
        orb_perms.append((qv, perms))

    rhs_scale = 1 << (S_W_bits + 2 * E_max)
    n_pts = 0
    for i in range(D + 1):
        hi, h2i = H_tbl[i], H2_tbl[i]
        for j in range(i + 1):
            if i + j > D:
                continue
            hj, h2j = H_tbl[j], H2_tbl[j]
            for k in range(j + 1):
                if i + j + k > D:
                    continue
                hk, h2k = H_tbl[k], H2_tbl[k]
                # LHS: (2^(2*E_max) * S_W) * Q_Gram(i, j, k)
                lhs = 0
                for name in B3_ORDER:
                    W = W_int[name]
                    n = len(W)
                    if n == 0:
                        continue
                    info = irreps[name]
                    shifts = row_shifts[name]
                    for wc, comp in zip(info["weights"], info["comps"]):
                        v = [0] * n
                        any_nz = False
                        for r in range(n):
                            s_val = 0
                            for (co, a, b, c) in comp[r]:
                                s_val += co * hi[a] * hj[b] * hk[c]
                            if s_val != 0:
                                v[r] = s_val << shifts[r]
                                any_nz = True
                        if not any_nz:
                            continue
                        q_blk = 0
                        for r in range(n):
                            vr = v[r]
                            if vr == 0:
                                continue
                            wr = W[r]
                            acc_row = wr[r] * vr
                            off_acc = 0
                            for col in range(r + 1, n):
                                vc = v[col]
                                if vc != 0:
                                    off_acc += wr[col] * vc
                            q_blk += vr * (acc_row + (off_acc << 1))
                        lhs += wc * q_blk

                # RHS: D_Q * Q_Hermite(i, j, k)
                rhs = 0
                for qv, perms in orb_perms:
                    e_val = 0
                    for (a, b, c) in perms:
                        e_val += h2i[a] * h2j[b] * h2k[c]
                    rhs += qv * e_val

                if lhs * D_Q != rhs * rhs_scale:
                    fail(
                        "GRAM_IDENTITY",
                        f"Polynomial mismatch at simplicial node ({i},{j},{k}): "
                        f"diff = {lhs * D_Q - rhs * rhs_scale}",
                    )
                n_pts += 1
    return n_pts


def simplex_child_edge(G, N, p, q, comb):
    """Compute exact 2^N * G on the half-simplex lambda_p >= lambda_q via
    2*l_p = 2*u_p + u_q, 2*l_q = u_q, and 2*l_r = 2*u_r for r not in {p, q}.
    Pure exact integer arithmetic with zero divisions; positive factor 2^N preserves all signs.
    Does not mutate G.
    """
    if type(p) is not int or type(q) is not int or p == q or not (0 <= p <= 3 and 0 <= q <= 3):
        fail("CHART2_TREE_EDGE", f"Invalid distinct simplex indices ({p!r}, {q!r})")
    out = [
        [[0] * (N - m - k3 + 1) for k3 in range(N - m + 1)]
        for m in range(N + 1)
    ]
    for k2 in range(N + 1):
        rem2 = N - k2
        for k3 in range(rem2 + 1):
            rem01 = rem2 - k3
            line = G[k2][k3]
            for k0 in range(rem01 + 1):
                val = line[k0]
                if val == 0:
                    continue
                k1 = rem01 - k0
                ks = [k0, k1, k2, k3]
                kp = ks[p]
                kq = ks[q]
                base_shift = N - kp - kq
                row_comb = comb[kp]
                nk = [k0, k1, k2, k3]
                for t in range(kp + 1):
                    nk[p] = t
                    nk[q] = kq + kp - t
                    out[nk[2]][nk[3]][nk[0]] += (val * row_comb[t]) << (base_shift + t)
    return out


def verify_chart2_simplex(D, s_num, s_den, P_monom, comb, polya_k, tree=-1):
    """Exact integer verification that P(z) < 0 on Chart 2 simplex:
    V0=(2s,2s,2s), V1=(4s/3,4s/3,4s/3), V2=(2s,2s,0), V3=(2s,s,s)
    via exact barycentric expansion, optional Polya elevation, and exact edge-bisection tree.
    """
    if type(polya_k) is not int or polya_k < 0 or polya_k > 10:
        fail("CHART2_POLYA", f"Invalid chart2_polya_k: {polya_k}")

    q2 = 3 * s_den
    N = 2 * D
    pow_s = [1] * (N + 1)
    pow_q = [1] * (N + 1)
    pow6 = [1] * (N + 1)
    pow4 = [1] * (N + 1)
    pow3 = [1] * (N + 1)
    for k in range(1, N + 1):
        pow_s[k] = pow_s[k - 1] * s_num
        pow_q[k] = pow_q[k - 1] * q2
        pow6[k] = pow6[k - 1] * 6
        pow4[k] = pow4[k - 1] * 4
        pow3[k] = pow3[k - 1] * 3

    # Stage 1: H_arr[d][j0][j2] in (A, B, C) where z2_s = A, z1_s = A+B, z0_s = A+B+C
    H_arr = [[[0] * (2 * d + 1 - j0) for j0 in range(2 * d + 1)] for d in range(D + 1)]
    for (i, j, k), pval in P_monom.items():
        if pval == 0:
            continue
        d = i + j + k
        sc = pval * pow_s[2 * d] * pow_q[N - 2 * d]
        a2 = 2 * i
        ab2 = 2 * (i + j)
        d2 = 2 * d
        for j2 in range(a2 + 1):
            c1 = sc * comb[a2][j2]
            rem_ab = ab2 - j2
            for j1 in range(rem_ab + 1):
                j0 = d2 - j1 - j2
                H_arr[d][j0][j2] += c1 * comb[rem_ab][j1]

    # Stage 2: substitute B = 6*l2 and homogenize with (W + l2)^(N - 2d), W = l0 + l1 + l3
    M1 = [[[0] * (N + 1 - m - j0) for j0 in range(N + 1 - m)] for m in range(N + 1)]
    for d in range(D + 1):
        d2 = 2 * d
        rem_d = N - d2
        for j0 in range(d2 + 1):
            for j2 in range(d2 + 1 - j0):
                hv = H_arr[d][j0][j2]
                if hv == 0:
                    continue
                j1 = d2 - j0 - j2
                hv6 = hv * pow6[j1]
                for q in range(rem_d + 1):
                    M1[j1 + q][j0][j2] += hv6 * comb[rem_d][q]

    # Stages 3..5: compute exact degree-N homogeneous table G[k2][k3][k0] (k1 = N - k2 - k3 - k0)
    G = []
    for m in range(N + 1):
        rem = N - m
        M2 = [[0] * (rem + 1 - p) for p in range(rem + 1)]
        for j0 in range(rem + 1):
            for j2 in range(rem + 1 - j0):
                v = M1[m][j0][j2]
                if v == 0:
                    continue
                for p in range(j0 + 1):
                    s3 = j0 - p + j2
                    M2[p][s3] += v * comb[j0][p] * pow3[s3]
        M3 = [[0] * (rem + 1 - p) for p in range(rem + 1)]
        for p in range(rem + 1):
            for s3 in range(rem + 1 - p):
                v = M2[p][s3]
                if v == 0:
                    continue
                r_w = rem - p - s3
                for q in range(r_w + 1):
                    M3[p][s3 + q] += v * comb[r_w][q]
        slice_m = []
        for k3 in range(rem + 1):
            r01 = rem - k3
            g_line = [0] * (r01 + 1)
            for p in range(r01 + 1):
                v = M3[p][k3]
                if v == 0:
                    continue
                ry = r01 - p
                for a in range(p + 1):
                    va = v * comb[p][a] * pow6[a] * pow4[p - a]
                    for b in range(ry + 1):
                        g_line[a + b] += va * comb[ry][b]
            slice_m.append(g_line)
        G.append(slice_m)

    # Optional exact Polya degree elevation: multiply G by (l0 + l1 + l2 + l3) polya_k times!
    cur_deg = N
    for _ in range(polya_k):
        nxt_deg = cur_deg + 1
        G_nxt = [
            [[0] * (nxt_deg - m - k3 + 1) for k3 in range(nxt_deg - m + 1)]
            for m in range(nxt_deg + 1)
        ]
        for m in range(cur_deg + 1):
            rem = cur_deg - m
            for k3 in range(rem + 1):
                r01 = rem - k3
                line = G[m][k3]
                for k0 in range(r01 + 1):
                    val = line[k0]
                    if val == 0:
                        continue
                    # multiply by l0, l1, l2, l3
                    G_nxt[m][k3][k0 + 1] += val
                    G_nxt[m][k3][k0] += val
                    G_nxt[m + 1][k3][k0] += val
                    G_nxt[m][k3 + 1][k0] += val
        G = G_nxt
        cur_deg = nxt_deg

    # Walk exact 3D-simplex edge-bisection binary partition tree:
    # -1 = leaf (all homogeneous Bernstein coeffs < 0); [p, q, left, right] = split edge (p, q).
    stack = [(tree, G, Fraction(1, 1), 0)]
    leaves = 0
    splits = 0
    max_depth = 0
    n_coeffs_total = 0
    vol_sum = Fraction(0, 1)

    while stack:
        node, G_cur, vol, depth = stack.pop()
        if depth > max_depth:
            max_depth = depth
        if type(node) is int and node == -1:
            for m in range(cur_deg + 1):
                for k3 in range(cur_deg - m + 1):
                    for gv in G_cur[m][k3]:
                        n_coeffs_total += 1
                        if gv >= 0:
                            fail(
                                "CHART2_NONNEG",
                                f"Chart 2 simplex leaf coefficient >= 0 (found {gv})",
                            )
            leaves += 1
            vol_sum += vol
        elif isinstance(node, list) and len(node) == 4:
            p, q, left_node, right_node = node
            if type(p) is not int or type(q) is not int or not (0 <= p < q <= 3):
                fail("CHART2_TREE_EDGE", f"Invalid Chart 2 split edge ({p!r}, {q!r})")
            G_left = simplex_child_edge(G_cur, cur_deg, p, q, comb)
            G_right = simplex_child_edge(G_cur, cur_deg, q, p, comb)
            half_vol = vol * Fraction(1, 2)
            splits += 1
            stack.append((right_node, G_right, half_vol, depth + 1))
            stack.append((left_node, G_left, half_vol, depth + 1))
        else:
            fail("CHART2_TREE_NODE", f"Malformed Chart 2 tree node: {node!r}")

    if vol_sum != Fraction(1, 1):
        fail("CHART2_COVERAGE", f"Chart 2 simplex leaf volume sum {vol_sum} != 1")
    if leaves != splits + 1:
        fail("CHART2_TREE_COUNT", f"Invalid Chart 2 tree counts: leaves={leaves}, splits={splits}")
    expected_per_leaf = ((cur_deg + 3) * (cur_deg + 2) * (cur_deg + 1)) // 6
    if n_coeffs_total != leaves * expected_per_leaf:
        fail(
            "CHART2_COEFF_COUNT",
            f"Chart 2 checked {n_coeffs_total} coeffs != {leaves} * {expected_per_leaf}",
        )
    return n_coeffs_total, cur_deg, splits, leaves, max_depth


def casteljau_split_1d(b):
    """Exact integer midpoint bisection of unweighted degree-D Bernstein coefficients b[0..D].
    Returns (left, right) each scaled by 2^D (positive constant preserves all signs identically).
    """
    D = len(b) - 1
    cur = list(b)
    left = [0] * (D + 1)
    right = [0] * (D + 1)
    left[0] = cur[0] << D
    right[D] = cur[D] << D
    for k in range(1, D + 1):
        lim = D + 1 - k
        for i in range(lim):
            cur[i] = cur[i] + cur[i + 1]
        shift = D - k
        left[k] = cur[0] << shift
        right[D - k] = cur[lim - 1] << shift
    return left, right


def split_tensor_3d(T3, axis, D):
    L3 = [[[0] * (D + 1) for _ in range(D + 1)] for _ in range(D + 1)]
    R3 = [[[0] * (D + 1) for _ in range(D + 1)] for _ in range(D + 1)]
    if axis == 0:
        for b in range(D + 1):
            for c in range(D + 1):
                l, r = casteljau_split_1d([T3[a][b][c] for a in range(D + 1)])
                for a in range(D + 1):
                    L3[a][b][c] = l[a]
                    R3[a][b][c] = r[a]
    elif axis == 1:
        for a in range(D + 1):
            for c in range(D + 1):
                l, r = casteljau_split_1d([T3[a][b][c] for b in range(D + 1)])
                for b in range(D + 1):
                    L3[a][b][c] = l[b]
                    R3[a][b][c] = r[b]
    elif axis == 2:
        for a in range(D + 1):
            for b in range(D + 1):
                l, r = casteljau_split_1d(T3[a][b])
                L3[a][b] = l
                R3[a][b] = r
    else:
        fail("CHART1_AXIS", f"Invalid split axis {axis!r}")
    return L3, R3


def verify_chart1_bernstein_tree(D, s_num, s_den, P_monom, comb, tree):
    """Exact integer verification that t^(2D) P(2s/t, 2s*u1/t, 2s*u1*u2/t) < 0 on [0, 1]^3
    in coordinates (T, U1, U2) = (t^2, u1^2, u2^2) via an explicit binary partition tree.
    """
    C1_pow = [[[0] * (D + 1) for _ in range(D + 1)] for _ in range(D + 1)]
    pow_2s = [1] * (2 * D + 1)
    pow_sd = [1] * (2 * D + 1)
    s2 = 2 * s_num
    for k in range(1, 2 * D + 1):
        pow_2s[k] = pow_2s[k - 1] * s2
        pow_sd[k] = pow_sd[k - 1] * s_den

    for (i, j, k), pv in P_monom.items():
        if pv == 0:
            continue
        d = i + j + k
        C1_pow[D - d][j + k][k] += pv * pow_2s[2 * d] * pow_sd[2 * (D - d)]

    combD = [comb[D][i] for i in range(D + 1)]
    lcmD = 1
    for v in combD:
        lcmD = ilcm(lcmD, v)
    mult_i = [lcmD // combD[i] for i in range(D + 1)]

    def pow_to_unw_1d(arr):
        out = [0] * (D + 1)
        for r in range(D + 1):
            s_acc = 0
            for i in range(r + 1):
                ai = arr[i]
                if ai != 0:
                    s_acc += ai * comb[r][i] * mult_i[i]
            out[r] = s_acc
        return out

    # Convert power basis to unweighted Bernstein along axes 2, 1, 0 (scaled by lcmD^3 > 0)
    B = [[[0] * (D + 1) for _ in range(D + 1)] for _ in range(D + 1)]
    for a in range(D + 1):
        for b in range(D + 1):
            B[a][b] = pow_to_unw_1d(C1_pow[a][b])
    for a in range(D + 1):
        for c in range(D + 1):
            col = pow_to_unw_1d([B[a][b][c] for b in range(D + 1)])
            for b in range(D + 1):
                B[a][b][c] = col[b]
    for b in range(D + 1):
        for c in range(D + 1):
            col = pow_to_unw_1d([B[a][b][c] for a in range(D + 1)])
            for a in range(D + 1):
                B[a][b][c] = col[a]

    # Walk binary partition tree iteratively, tracking exact dyadic boxes and volume sum
    # Tree encoding: int -1 = leaf; [axis, left_subtree, right_subtree] = internal split
    unit_box = (
        (Fraction(0, 1), Fraction(1, 1)),
        (Fraction(0, 1), Fraction(1, 1)),
        (Fraction(0, 1), Fraction(1, 1)),
    )
    stack = [(tree, B, unit_box, 0)]
    leaves = 0
    splits = 0
    max_depth = 0
    vol_sum = Fraction(0, 1)

    while stack:
        node, T3, box, depth = stack.pop()
        if depth > max_depth:
            max_depth = depth
        if type(node) is int and node == -1:
            # Verify all (D+1)^3 Bernstein coefficients are strictly negative
            for a in range(D + 1):
                for b in range(D + 1):
                    for val in T3[a][b]:
                        if val >= 0:
                            fail(
                                "CHART1_LEAF_NONNEG",
                                f"Chart 1 leaf at box {box} has non-negative Bernstein coeff {val}",
                            )
            leaves += 1
            vol = (box[0][1] - box[0][0]) * (box[1][1] - box[1][0]) * (box[2][1] - box[2][0])
            vol_sum += vol
        elif isinstance(node, list) and len(node) == 3:
            axis, left_node, right_node = node
            if type(axis) is not int or axis not in (0, 1, 2):
                fail("CHART1_TREE_AXIS", f"Invalid split axis in tree: {axis!r}")
            lo, hi = box[axis]
            mid = (lo + hi) * Fraction(1, 2)
            box_l = tuple((lo, mid) if idx == axis else box[idx] for idx in range(3))
            box_r = tuple((mid, hi) if idx == axis else box[idx] for idx in range(3))
            L3, R3 = split_tensor_3d(T3, axis, D)
            splits += 1
            stack.append((right_node, R3, box_r, depth + 1))
            stack.append((left_node, L3, box_l, depth + 1))
        else:
            fail("CHART1_TREE_NODE", f"Malformed Chart 1 tree node: {node!r}")

    if vol_sum != Fraction(1, 1):
        fail("CHART1_COVERAGE", f"Chart 1 leaf volume sum {vol_sum} != 1")
    if leaves != splits + 1:
        fail("CHART1_TREE_COUNT", f"Invalid binary tree counts: leaves={leaves}, splits={splits}")
    return splits, leaves, max_depth


def verify_bound_gate(s_num, s_den, P0_int, Q0_int, cert_bound_num, cert_bound_den):
    """Stage 7 exact Machin pi^(3/2) bound and strict improvement over prior world record."""
    if Q0_int <= 0:
        fail("ORIGIN_Q0", f"Q(0) must be strictly positive, got D_Q*Q(0)={Q0_int}")
    if P0_int <= 0:
        fail("ORIGIN_P0", f"P(0) must be strictly positive, got D_Q*P(0)={P0_int}")
    pi_lo, p_lo = machin_pi_three_halves_lower()
    if p_lo <= Fraction(0, 1) or p_lo * p_lo > pi_lo * pi_lo * pi_lo:
        fail("PI_32_BOUND", "Invalid Machin lower bound on pi^(3/2)")
    prefactor = Fraction(8 * (s_num ** 3), 3 * (s_den ** 3))
    exact_ub = prefactor * Fraction(P0_int, Q0_int) / p_lo
    claimed_ub = Fraction(cert_bound_num, cert_bound_den)
    prior_ub = Fraction(PRIOR_RECORD_NUM, PRIOR_RECORD_DEN)

    if exact_ub <= Fraction(18, 49):
        fail("BOUND_BELOW_LATTICE", "Computed bound fell below Groemer-Hoylman lattice density 18/49")
    if exact_ub > claimed_ub:
        fail(
            "BOUND_EXCEEDED",
            f"Certified upper bound exceeds claimed {cert_bound_num}/{cert_bound_den}",
        )
    if claimed_ub >= prior_ub:
        fail(
            "NOT_WORLD_RECORD",
            f"Claimed bound {cert_bound_num}/{cert_bound_den} does not strictly beat "
            f"{PRIOR_RECORD_NUM}/{PRIOR_RECORD_DEN}",
        )
    return exact_ub, claimed_ub, prior_ub


def verify_certificate(cert, target_num=None, target_den=None, irreps_override=None):
    """Full end-to-end exact zero-float verification of a 102f certificate dictionary."""
    if not isinstance(cert, dict):
        fail("SCHEMA", "Certificate must be a JSON object")

    D = cert.get("D")
    s_num = cert.get("s_num")
    s_den = cert.get("s_den")
    S_W_bits = cert.get("S_W_bits")
    psd_shift_bits = cert.get("psd_shift_bits")
    D_Q = cert.get("D_Q")
    cert_bound_num = cert.get("bound_num") if target_num is None else target_num
    cert_bound_den = cert.get("bound_den") if target_den is None else target_den
    chart2_polya_k = cert.get("chart2_polya_k", 0)

    if type(D) is not int or D < 3 or (D % 2) != 1:
        fail("SCHEMA_D", f"D must be odd int >= 3, got {D!r}")
    if type(s_num) is not int or type(s_den) is not int or s_num <= 0 or s_den <= 0:
        fail("SCHEMA_SCALE", f"Invalid scale s={s_num!r}/{s_den!r}")
    if type(S_W_bits) is not int or S_W_bits < 1:
        fail("SCHEMA_SW", f"Invalid S_W_bits={S_W_bits!r}")
    if type(psd_shift_bits) is not int or psd_shift_bits < 16 or psd_shift_bits > 128:
        fail("PSD_SHIFT", f"Invalid psd_shift_bits={psd_shift_bits!r}")
    if type(chart2_polya_k) is not int or chart2_polya_k < 0 or chart2_polya_k > 10:
        fail("CHART2_POLYA", f"Invalid chart2_polya_k={chart2_polya_k!r}")
    if type(D_Q) is not int or D_Q <= 0:
        fail("SCHEMA_DQ", f"Invalid D_Q={D_Q!r}")
    if type(cert_bound_num) is not int or type(cert_bound_den) is not int or cert_bound_den <= 0:
        fail("SCHEMA_BOUND", "Invalid target bound rational")

    fact = make_fact_table(2 * D + 4)
    comb = make_comb_table(2 * D + chart2_polya_k + 4)

    # Stage 1: Structural B_3-irrep verification
    irreps = build_b3_irreps(D) if irreps_override is None else irreps_override
    verify_irrep_structure(D, irreps)

    # Stage 2: Exact integer PSD certification of all 10 Gram blocks
    W_int = cert.get("W_int")
    exps = cert.get("exps")
    delta_hints = cert.get("delta_hints")
    if not isinstance(W_int, dict) or not isinstance(exps, dict) or not isinstance(delta_hints, dict):
        fail("SCHEMA_GRAM", "Missing W_int, exps, or delta_hints")
    expected_keys = set(B3_ORDER)
    if set(W_int.keys()) != expected_keys or set(exps.keys()) != expected_keys or set(delta_hints.keys()) != expected_keys:
        fail("SCHEMA_BLOCK", "Block key sets for W_int, exps, and delta_hints must equal B3_ORDER exactly")

    total_rows = 0
    for name in B3_ORDER:
        expected_n = len(irreps[name]["comps"][0])
        total_rows += expected_n
        verify_psd_matrix(name, W_int[name], expected_n, psd_shift_bits, delta_hints[name])

    # Stage 3: Exact Hermite polynomial identity Q_Gram == Q_Hermite on R^3
    q_list = cert.get("q_int")
    if not isinstance(q_list, list):
        fail("SCHEMA_Q", "q_int must be a list of [A, B, C, q_int_val]")
    orbits = [
        (A, B, C)
        for A in range(D + 1)
        for B in range(A + 1)
        for C in range(B + 1)
        if A + B + C <= D
    ]
    q_map = {}
    for entry in q_list:
        if not isinstance(entry, list) or len(entry) != 4:
            fail("SCHEMA_Q_ENTRY", f"Malformed q_int entry: {entry!r}")
        A, B, C, qv = entry
        if type(A) is not int or type(B) is not int or type(C) is not int or type(qv) is not int:
            fail("SCHEMA_Q_TYPE", f"Non-int in q_int entry: {entry!r}")
        if not (0 <= C <= B <= A and A + B + C <= D):
            fail("SCHEMA_Q_ORBIT", f"Out-of-range orbit ({A},{B},{C})")
        if (A, B, C) in q_map:
            fail("SCHEMA_Q_DUP", f"Duplicate orbit ({A},{B},{C})")
        q_map[(A, B, C)] = qv
    if len(q_map) != len(orbits):
        fail("SCHEMA_Q_COUNT", f"Expected {len(orbits)} orbits, got {len(q_map)}")

    # Exact integer table for H_{2a}(sqrt(2)*z) = sum_{m=0}^a H2_poly[a][m] * z^(2m)
    H2_poly = []
    for a in range(D + 1):
        row = [0] * (a + 1)
        p8 = 1
        for m in range(a + 1):
            sgn = -1 if ((a - m) % 2) == 1 else 1
            row[m] = sgn * (fact[2 * a] // (fact[a - m] * fact[2 * m])) * p8
            p8 *= 8
        H2_poly.append(row)

    n_simplicial = verify_gram_hermite_identity(D, irreps, W_int, exps, S_W_bits, q_map, D_Q, H2_poly)

    # Stage 4: Exact origin values P(0), Q(0) and monomial expansion of D_Q * P(z)
    P0_int = 0
    Q0_int = 0
    P_monom = {}
    for (A, B, C), qv in q_map.items():
        if A == B == C:
            m3 = 1
        elif A == B or B == C:
            m3 = 3
        else:
            m3 = 6
        h_abs = (fact[2 * A] // fact[A]) * (fact[2 * B] // fact[B]) * (fact[2 * C] // fact[C])
        sgn = -1 if ((A + B + C) % 2) == 1 else 1
        Q0_int += qv * m3 * sgn * h_abs
        P0_int += qv * m3 * h_abs

        cv = qv * sgn
        if cv == 0:
            continue
        perms = []
        for t in ((A, B, C), (A, C, B), (B, A, C), (B, C, A), (C, A, B), (C, B, A)):
            if t not in perms:
                perms.append(t)
        for (a, b, c) in perms:
            ha, hb, hc = H2_poly[a], H2_poly[b], H2_poly[c]
            for i in range(a + 1):
                hai = ha[i]
                if hai == 0:
                    continue
                c_i = cv * hai
                for j in range(b + 1):
                    hbj = hb[j]
                    if hbj == 0:
                        continue
                    c_ij = c_i * hbj
                    for k in range(c + 1):
                        hck = hc[k]
                        if hck == 0:
                            continue
                        key = (i, j, k)
                        P_monom[key] = P_monom.get(key, 0) + c_ij * hck

    if Q0_int <= 0:
        fail("ORIGIN_Q0", f"Q(0) must be strictly positive, got D_Q*Q(0)={Q0_int}")
    if P0_int <= 0:
        fail("ORIGIN_P0", f"P(0) must be strictly positive, got D_Q*P(0)={P0_int}")
    if P_monom.get((0, 0, 0), 0) != P0_int:
        fail("ORIGIN_MONOM_MISMATCH", "Constant term of P_monom disagrees with P0_int")

    # Stage 5: Exact Chart 2 simplex negativity
    c2_tree = cert.get("chart2_tree", -1)
    c2_coeffs, c2_deg, c2_splits, c2_leaves, c2_depth = verify_chart2_simplex(
        D, s_num, s_den, P_monom, comb, chart2_polya_k, c2_tree
    )

    # Stage 6: Exact Chart 1 Bernstein binary partition tree negativity
    c1_tree = cert.get("chart1_tree")
    c1_splits, c1_leaves, c1_depth = verify_chart1_bernstein_tree(D, s_num, s_den, P_monom, comb, c1_tree)

    # Stage 7: Exact Machin pi^(3/2) bound & strict improvement over live world record
    exact_ub, claimed_ub, prior_ub = verify_bound_gate(
        s_num, s_den, P0_int, Q0_int, cert_bound_num, cert_bound_den
    )

    return {
        "D": D,
        "degree": 2 * D,
        "s": f"{s_num}/{s_den}",
        "total_gram_rows": total_rows,
        "simplicial_nodes_verified": n_simplicial,
        "chart2_coeffs_verified": c2_coeffs,
        "chart2_degree": c2_deg,
        "chart2_splits": c2_splits,
        "chart2_leaves": c2_leaves,
        "chart2_max_depth": c2_depth,
        "chart1_splits": c1_splits,
        "chart1_leaves": c1_leaves,
        "chart1_max_depth": c1_depth,
        "P0_int": P0_int,
        "Q0_int": Q0_int,
        "exact_ub": exact_ub,
        "claimed_ub": claimed_ub,
        "prior_ub": prior_ub,
        "margin": prior_ub - claimed_ub,
    }


def deep_copy_json(obj):
    return json.loads(json.dumps(obj))


def run_negative_controls(cert, info):
    """Run 15 planted-error negative controls; every control MUST be rejected."""
    results = []

    def expect_fail(nc_id, desc, expected_prefix, fn):
        try:
            fn()
        except VerificationError as exc:
            if not exc.code.startswith(expected_prefix):
                fail(
                    "NC_WRONG_CODE",
                    f"{nc_id} failed with unexpected code {exc.code} (expected prefix {expected_prefix})",
                )
            results.append((nc_id, desc, exc.code))
            return
        fail("NC_ESCAPED", f"{nc_id} ({desc}) unexpectedly PASSED verification!")

    # NC-01: Break PSD by subtracting large amount from diagonal of A1g
    def nc01():
        bad = deep_copy_json(cert)
        bad["W_int"]["A1g"][0][0] = -1
        verify_certificate(bad)
    expect_fail("NC-01", "Negative diagonal in A1g Gram block", "PSD_", nc01)

    # NC-02: Break subtle PSD by dropping a positive diagonal entry below eigenvalue margin
    def nc02():
        bad = deep_copy_json(cert)
        W = bad["W_int"]["A1g"]
        W[0][0] = W[0][0] // 2
        verify_certificate(bad)
    expect_fail("NC-02", "Subtle PSD break (halved A1g[0][0])", "PSD_", nc02)

    # NC-03: Break matrix symmetry W[0][1] != W[1][0]
    def nc03():
        bad = deep_copy_json(cert)
        bad["W_int"]["A1g"][0][1] += 1
        verify_certificate(bad)
    expect_fail("NC-03", "Asymmetric Gram matrix A1g", "PSD_SYMM", nc03)

    # NC-04: Tamper with Hermite coefficient q_int[0] by +1 (breaks Q_Gram == Q_Hermite)
    def nc04():
        bad = deep_copy_json(cert)
        bad["q_int"][0][3] += 1
        verify_certificate(bad)
    expect_fail("NC-04", "Tampered Hermite coeff q_{0,0,0} (+1)", "GRAM_IDENTITY", nc04)

    # NC-05: Tamper with irrep basis degree (inject degree D+1 term)
    def nc05():
        D = cert["D"]
        ir_bad = build_b3_irreps(D)
        ir_bad["A1g"]["comps"][0][0] = [(1, D + 1, 0, 0)]
        verify_certificate(cert, irreps_override=ir_bad)
    expect_fail("NC-05", "Basis degree > D injection", "BASIS_DEGREE", nc05)

    # NC-06: Tamper with irrep S_3 symmetry (flip sign in Eg component 0)
    def nc06():
        D = cert["D"]
        ir_bad = build_b3_irreps(D)
        r0 = list(ir_bad["Eg"]["comps"][0][0])
        c0, a0, b0, k0 = r0[0]
        r0[0] = (-c0, a0, b0, k0)
        ir_bad["Eg"]["comps"][0][0] = r0
        verify_certificate(cert, irreps_override=ir_bad)
    expect_fail("NC-06", "Broken S_3 symmetry in Eg basis", "BASIS_SYMM", nc06)

    # NC-07: Break Chart 2 negativity by adding positive constant +1 to W_int[A1g][0][0] AND q_int[(0,0,0)]
    # Keeps W_int strictly PSD AND keeps Q_Gram == Q_Hermite identically, failing specifically at Stage 5!
    def nc07():
        bad = deep_copy_json(cert)
        e0 = bad["exps"]["A1g"][0]
        S_W_bits = bad["S_W_bits"]
        D_Q = bad["D_Q"]
        bad["W_int"]["A1g"][0][0] += 1 << (S_W_bits + 2 * e0)
        for entry in bad["q_int"]:
            if entry[0] == 0 and entry[1] == 0 and entry[2] == 0:
                entry[3] += D_Q
                break
        verify_certificate(bad)
    expect_fail("NC-07", "Consistent +1 shift in Q and P (fails Chart 2)", "CHART2_NONNEG", nc07)

    # NC-08: Break Chart 1 tree by replacing root with a single unsplit leaf (or malformed node)
    def nc08():
        bad = deep_copy_json(cert)
        bad["chart1_tree"] = -1
        verify_certificate(bad)
    expect_fail("NC-08", "Unsplit Chart 1 root leaf", "CHART1_LEAF_NONNEG", nc08)

    # NC-09: Break Chart 1 partition coverage by truncating a subtree with invalid node
    def nc09():
        bad = deep_copy_json(cert)
        bad["chart1_tree"] = [0, -1]
        verify_certificate(bad)
    expect_fail("NC-09", "Malformed incomplete Chart 1 partition tree", "CHART1_TREE_NODE", nc09)

    # NC-10: Claim bogus tighter bound 18/49 (below certified bound)
    def nc10():
        verify_bound_gate(cert["s_num"], cert["s_den"], info["P0_int"], info["Q0_int"], 18, 49)
    expect_fail("NC-10", "Bogus tighter bound claim 18/49", "BOUND_EXCEEDED", nc10)

    # NC-11: Claim non-improving bound equal to prior record 367565074/1000000000
    def nc11():
        verify_bound_gate(
            cert["s_num"], cert["s_den"], info["P0_int"], info["Q0_int"],
            PRIOR_RECORD_NUM, PRIOR_RECORD_DEN,
        )
    expect_fail("NC-11", "Non-improving bound equal to prior record", "NOT_WORLD_RECORD", nc11)

    # NC-12: Zero Gram matrices (degenerate Q=0)
    def nc12():
        bad = deep_copy_json(cert)
        for name in B3_ORDER:
            n = len(bad["W_int"][name])
            bad["W_int"][name] = [[0] * n for _ in range(n)]
        verify_certificate(bad)
    expect_fail("NC-12", "Zero Gram matrices (degenerate Q=0)", "PSD_DIAG", nc12)

    # NC-13: Malformed Chart 2 simplex partition tree
    def nc13():
        bad = deep_copy_json(cert)
        bad["chart2_tree"] = [1, 2, -1]
        verify_certificate(bad)
    expect_fail("NC-13", "Malformed incomplete Chart 2 simplex tree", "CHART2_TREE_NODE", nc13)

    # NC-14: Floating-point JSON input boundary rejection
    def nc14():
        json.loads('{"D": 15.0}', parse_float=reject_json_float, parse_constant=reject_json_float)
    expect_fail("NC-14", "Floating-point token in JSON certificate", "JSON_FLOAT", nc14)

    # NC-15: Extra unchecked Gram block key injection
    def nc15():
        bad = deep_copy_json(cert)
        bad["W_int"]["BOGUS"] = [[1]]
        verify_certificate(bad)
    expect_fail("NC-15", "Extra unchecked Gram block key in W_int", "SCHEMA_BLOCK", nc15)

    return results


def format_fraction_decimal(frac, digits=12, round_up=True):
    """Exact decimal string using integer arithmetic only (ceil when round_up else floor)."""
    scale = 10 ** digits
    num = frac.numerator * scale
    den = frac.denominator
    if round_up:
        q_val = (num + den - 1) // den
    else:
        q_val = num // den
    whole = q_val // scale
    rem = q_val % scale
    return f"{whole}.{str(rem).zfill(digits)}"


def main():
    t0 = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "certificate.json")

    with open(cert_path, "rb") as fh:
        raw = fh.read()
    cert_sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(
        raw.decode("utf-8"),
        parse_float=reject_json_float,
        parse_constant=reject_json_float,
    )

    with open(os.path.abspath(__file__), "rb") as fh:
        self_sha = hashlib.sha256(fh.read()).hexdigest()

    # Quick self-AST check for zero float literals and zero assert statements
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=os.path.abspath(__file__))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            fail("SELF_AST", "assert statement found in verifier")
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            fail("SELF_AST", f"float/complex literal {node.value!r} found in verifier")

    info = verify_certificate(cert)
    nc_results = run_negative_controls(cert, info)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000

    print("PASS: 102f zero-float exact certification succeeded")
    print(f"  Degree 2D           : {info['degree']} (D = {info['D']})")
    print(f"  Scale s             : {info['s']}")
    print(f"  B3 Gram rows        : {info['total_gram_rows']} across 10 irrep blocks (all PSD)")
    print(f"  Simplicial identity : {info['simplicial_nodes_verified']}/{info['simplicial_nodes_verified']} exact nodes")
    print(
        f"  Chart 2 simplex     : {info['chart2_leaves']} leaves "
        f"({info['chart2_splits']} splits, max depth {info['chart2_max_depth']}, "
        f"{info['chart2_coeffs_verified']} coeffs < 0, deg {info['chart2_degree']}, vol=1)"
    )
    print(f"  Chart 1 Bernstein   : {info['chart1_leaves']} leaves ({info['chart1_splits']} splits, max depth {info['chart1_max_depth']}, vol=1)")
    print(f"  Exact UB (ceil 12d) : {format_fraction_decimal(info['exact_ub'], 12, True)}")
    print(f"  Claimed UB          : {info['claimed_ub'].numerator}/{info['claimed_ub'].denominator} = {format_fraction_decimal(info['claimed_ub'], 12, True)}")
    print(f"  Prior Palomar UB    : {PRIOR_RECORD_NUM}/{PRIOR_RECORD_DEN} = {format_fraction_decimal(info['prior_ub'], 12, False)}")
    print(f"  Strict improvement  : {format_fraction_decimal(info['margin'], 12, False)}")
    print(f"  Negative controls   : {len(nc_results)}/{len(nc_results)} REJECTED")
    for nc_id, desc, code in nc_results:
        print(f"    [{nc_id}] REJECTED ({code}): {desc}")
    print(f"  verify_102f.py SHA  : {self_sha}")
    print(f"  certificate.json SHA: {cert_sha}")
    print(f"  Elapsed             : {elapsed_ms} ms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
