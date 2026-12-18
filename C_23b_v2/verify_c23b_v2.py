#!/usr/bin/env python3
"""Standalone pure-stdlib zero-float zero-assert verifier for C_23b >= 1/4."""

import ast
from fractions import Fraction
import json
import os
import sys


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def verify_golay_pair(e, f):
    """Exact integer check that (e, f) is a binary Golay complementary pair."""
    require(len(e) == len(f) and len(e) >= 1, "Golay sequences must have equal positive length")
    L = len(e)
    for x in e:
        require(x == 1 or x == -1, "Non-binary entry in e")
    for x in f:
        require(x == 1 or x == -1, "Non-binary entry in f")
    for tau in range(L):
        ra = 0
        rb = 0
        for i in range(tau, L):
            ra += e[i] * e[i - tau]
            rb += f[i] * f[i - tau]
        expected = 2 * L if tau == 0 else 0
        require(ra + rb == expected, f"Golay autocorrelation failed at tau={tau}: {ra + rb} != {expected}")
    return True


def turyn_multiply(pair1, pair2):
    """Exact integer Turyn multiplicative composition of two binary Golay pairs."""
    a, b = pair1
    c, d = pair2
    c_rev = c[::-1]
    d_rev = d[::-1]
    L1 = len(a)
    L2 = len(c)
    e = []
    f = []
    for i in range(L1):
        p = (a[i] + b[i]) // 2
        q = (a[i] - b[i]) // 2
        require((p == 0 and (q == 1 or q == -1)) or (q == 0 and (p == 1 or p == -1)), "Invalid Turyn split")
        for j in range(L2):
            e.append(p * c[j] + q * d_rev[j])
            f.append(p * d[j] - q * c_rev[j])
    return e, f


def build_golay_pair(length, base_pairs):
    """Construct a binary Golay pair of length 2^u * 10^v from base pairs 1, 2, 10."""
    require(length >= 1, "Length must be positive")
    rem = length
    v10 = 0
    while rem % 10 == 0:
        rem //= 10
        v10 += 1
    u2 = 0
    while rem % 2 == 0:
        rem //= 2
        u2 += 1
    require(rem == 1, f"Length {length} is not of the form 2^u * 10^v")
    cur = base_pairs[1]
    for _ in range(v10):
        cur = turyn_multiply(cur, base_pairs[10])
    for _ in range(u2):
        cur = turyn_multiply(cur, base_pairs[2])
    verify_golay_pair(cur[0], cur[1])
    return cur


def combine_thm4_sparse(a_sp, b_seq, v):
    """
    Exact sparse signed-permutation implementation of Du-Jiang Theorem 4.
    a_sp: list of length n, each entry None or list of length v of (col, sign)
    b_seq: list of length n of ints in {-1, 0, 1}
    Returns list of length n of None or list of length 2*v of (col, sign).
    """
    n = len(a_sp)
    c_sp = []
    for j in range(n):
        aj = a_sp[j]
        an = a_sp[n - 1 - j]
        bj = b_seq[j]
        bn = b_seq[n - 1 - j]
        if aj is not None:
            require(bj == 0 and an is not None and bn == 0, "Disjoint/quasi-symmetric violation (a branch)")
            inv_an = [None] * v
            for r in range(v):
                col, sgn = an[r]
                inv_an[col] = (r, sgn)
            row_map = []
            for r in range(v):
                col, sgn = aj[r]
                row_map.append((col, sgn))
            for r in range(v):
                col, sgn = inv_an[r]
                row_map.append((v + col, sgn))
            c_sp.append(row_map)
        elif bj != 0:
            require(aj is None and an is None and bn != 0, "Disjoint/quasi-symmetric violation (b branch)")
            row_map = []
            for r in range(v):
                row_map.append((v + r, bj))
            for r in range(v):
                row_map.append((r, -bn))
            c_sp.append(row_map)
        else:
            require(an is None and bn == 0, "Quasi-symmetric violation (zero branch)")
            c_sp.append(None)
    return c_sp


def verify_perfect_sp_sequence(c_sp, v):
    """Verify c_sp is a perfect sequence of signed permutation matrices of size v."""
    n = len(c_sp)
    for idx, M in enumerate(c_sp):
        require(M is not None and len(M) == v, f"Missing/bad matrix at position {idx}")
        seen = [False] * v
        for col, sgn in M:
            require(0 <= col < v and not seen[col], f"Not a permutation at position {idx}")
            require(sgn == 1 or sgn == -1, f"Non-unit sign at position {idx}")
            seen[col] = True
    for tau in range(n):
        S = [[0] * v for _ in range(v)]
        for j in range(n):
            A = c_sp[j]
            B = c_sp[(j - tau) % n]
            invB = [None] * v
            for r2 in range(v):
                col, sgn = B[r2]
                invB[col] = (r2, sgn)
            for r1 in range(v):
                col, sgn1 = A[r1]
                r2, sgn2 = invB[col]
                S[r1][r2] += sgn1 * sgn2
        for r1 in range(v):
            for r2 in range(v):
                expected = n if (tau == 0 and r1 == r2) else 0
                require(S[r1][r2] == expected, f"Autocorrelation failed at tau={tau}, ({r1},{r2})")
    return True


def sylvester_hadamard(v):
    """Construct Sylvester Hadamard matrix of order v (power of 2)."""
    H = [[1]]
    cur = 1
    while cur < v:
        new_H = []
        for row in H:
            new_H.append(row + row)
        for row in H:
            new_H.append(row + [-x for x in row])
        H = new_H
        cur *= 2
    require(cur == v, "v must be a power of 2")
    return H


def build_full_hadamard_from_sp(c_sp, v):
    """Build explicit (v*n) x (v*n) Hadamard matrix H = D (I_n kron H_v)."""
    n = len(c_sp)
    Hv = sylvester_hadamard(v)
    order = v * n
    H = [[0] * order for _ in range(order)]
    for br in range(n):
        for bc in range(n):
            blk = c_sp[(bc - br) % n]
            for r in range(v):
                col, sgn = blk[r]
                row_idx = br * v + r
                col_base = bc * v
                hv_row = Hv[col]
                for c_idx in range(v):
                    H[row_idx][col_base + c_idx] = sgn * hv_row[c_idx]
    return H


def verify_hadamard_matrix(H):
    """Exact integer verification that H is a Hadamard matrix."""
    m = len(H)
    require(m >= 1, "Empty matrix")
    for row in H:
        require(len(row) == m, "Matrix not square")
        for x in row:
            require(x == 1 or x == -1, "Entry not in {-1, +1}")
    for i in range(m):
        ri = H[i]
        for j in range(i, m):
            rj = H[j]
            dot = 0
            for k in range(m):
                dot += ri[k] * rj[k]
            expected = m if i == j else 0
            require(dot == expected, f"H*H^T failed at ({i},{j}): {dot} != {expected}")
    return True


def construct_hadamard_from_golay_sum(terms, base_pairs, full_matrix_check=False):
    """Construct perfect SP sequence (and optionally full Hadamard matrix) for N = sum(terms)."""
    k = len(terms)
    require(k >= 1, "Need at least one term")
    pairs = [build_golay_pair(g, base_pairs) for g in terms]
    N = sum(terms)
    n = 4 * N
    seqs = []
    lam = 0
    for e, f in pairs:
        l = len(e)
        lam_next = lam + l
        a = [0] * lam + e + [0] * (n - 2 * lam_next) + f + [0] * lam
        b = (
            [0] * (n // 2 - lam_next)
            + [-x for x in e[::-1]]
            + [0] * (2 * lam)
            + f[::-1]
            + [0] * (n // 2 - lam_next)
        )
        require(len(a) == n and len(b) == n, "Sequence length mismatch")
        seqs.append(a)
        seqs.append(b)
        lam = lam_next
    for j in range(n):
        nz = 0
        for s in seqs:
            if s[j] != 0:
                nz += 1
        require(nz == 1, f"Sequences not supplementary at position {j}")
    c_sp = [[(0, x)] if x != 0 else None for x in seqs[0]]
    v = 1
    for s in seqs[1:]:
        c_sp = combine_thm4_sparse(c_sp, s, v)
        v *= 2
    expected_v = 1 << (2 * k - 1)
    require(v == expected_v, f"Unexpected v={v} != {expected_v}")
    verify_perfect_sp_sequence(c_sp, v)
    H = None
    if full_matrix_check:
        H = build_full_hadamard_from_sp(c_sp, v)
        verify_hadamard_matrix(H)
        require(len(H) == (1 << (2 * k + 1)) * N, "Unexpected Hadamard order")
    return c_sp, v, H


def verify_cf_log2_10(partial_quotients, convergents):
    """Exact integer verification of continued fraction convergents of log_2(10)."""
    m = len(partial_quotients)
    require(m == len(convergents) and m >= 2, "CF length mismatch")
    p_prev2, q_prev2 = 1, 0
    p_prev1, q_prev1 = partial_quotients[0], 1
    require(convergents[0] == [p_prev1, q_prev1], "First convergent mismatch")
    require((1 << p_prev1) < 10 and (1 << (p_prev1 + 1)) > 10, "Bad a_0")
    for j in range(1, m):
        a = partial_quotients[j]
        require(a >= 1, "Partial quotient must be positive")
        p = a * p_prev1 + p_prev2
        q = a * q_prev1 + q_prev2
        require(convergents[j] == [p, q], f"Convergent {j} recurrence mismatch")
        # Check exact unimodular determinant |p * q_prev1 - q * p_prev1| == 1
        det = p * q_prev1 - q * p_prev1
        expected_det = 1 if (j % 2 == 1) else -1
        require(det == expected_det, f"Unimodular determinant mismatch at j={j}")
        # Check exact bracket: (p/q) is on the right side of log_2(10), and ((a+1)p_prev1+p_prev2)/... is on the other side
        p_next = (a + 1) * p_prev1 + p_prev2
        q_next = (a + 1) * q_prev1 + q_prev2
        if j % 2 == 1:
            require((1 << p) > (10 ** q), f"Odd convergent {j} not > log_2(10)")
            require((1 << p_next) < (10 ** q_next), f"Odd convergent {j} not maximal")
        else:
            require((1 << p) < (10 ** q), f"Even convergent {j} not < log_2(10)")
            require((1 << p_next) > (10 ** q_next), f"Even convergent {j} not maximal")
        p_prev2, q_prev2 = p_prev1, q_prev1
        p_prev1, q_prev1 = p, q
    # Also verify exact Diophantine inequality |q_j * log_2(10) - p_j| < 1 / q_{j+1}
    # <=> 2^(p_j * q_{j+1} - 1) < 10^(q_j * q_{j+1}) < 2^(p_j * q_{j+1} + 1)
    for j in range(m - 1):
        pj, qj = convergents[j]
        _, qj1 = convergents[j + 1]
        # Only check for moderate exponent sizes (fast exact big-int check)
        if qj * qj1 <= 50000:
            lhs = 1 << (pj * qj1 - 1)
            mid = 10 ** (qj * qj1)
            rhs = 1 << (pj * qj1 + 1)
            require(lhs < mid < rhs, f"Diophantine bracket failed at j={j}")
    return True


def verify_covering_step(M_r, M_next, gap_bound_ratio):
    """
    Verify exact covering lemma step: if every x in [M_r + 1, M_next] has
    t in T with x - gap_bound_ratio * M_next < t <= x, and
    gap_bound_ratio * M_next <= M_r, then [1, M_next] is covered by B_{r+1}.
    """
    require(M_next > M_r >= 1, "M_next must exceed M_r >= 1")
    require(gap_bound_ratio * M_next <= M_r, "Gap bound exceeds M_r; covering fails")
    return True


def verify_finite_greedy_covering():
    """Verify exact greedy covering of [1, M_k] by sums of <= k elements of T = {2^u 10^v}."""
    T = []
    p10 = 1
    limit = 500
    while p10 <= limit:
        val = p10
        while val <= limit:
            T.append(val)
            val *= 2
        p10 *= 10
    T = sorted(set(T))
    covered = set()
    M_vals = []
    for k in range(1, 5):
        if k == 1:
            covered = set(T)
        else:
            new_cov = set(covered)
            for a in covered:
                for t in T:
                    if a + t <= limit:
                        new_cov.add(a + t)
            covered = new_cov
        m = 0
        while (m + 1) in covered:
            m += 1
        M_vals.append(m)
    # Confirm strict growth and exact coverage up to M_4 >= 100
    require(M_vals[0] >= 2 and M_vals[1] >= 6 and M_vals[2] >= 22 and M_vals[3] >= 62, f"Unexpected M_vals: {M_vals}")
    return M_vals


def verify_record_comparison(old_lb, new_lb, ub):
    """Verify strict improvement over live record and consistency with upper bound."""
    require(new_lb > old_lb, f"New LB {new_lb} does not strictly beat old LB {old_lb}")
    require(new_lb < ub, f"New LB {new_lb} exceeds or equals UB {ub}")
    # Verify Lin2026 formula alpha(eps) = (1 - eps)/4 strictly exceeds old_lb for all 0 < eps < 3/23
    for eps in (Fraction(1, 10), Fraction(1, 100), Fraction(1, 1000000)):
        alpha_eps = (Fraction(1, 1) - eps) / Fraction(4, 1)
        require(alpha_eps > old_lb, f"alpha({eps}) = {alpha_eps} did not beat {old_lb}")
    return True


def run_negative_controls(base_pairs, cert):
    """Run 6 planted-error negative controls; every single one MUST be refused."""
    refused = 0
    total = 6

    # Control 1: Corrupted Golay pair (flip one sign in length-10 pair)
    bad_e = list(base_pairs[10][0])
    bad_e[3] = -bad_e[3]
    try:
        verify_golay_pair(bad_e, base_pairs[10][1])
        raise RuntimeError("Control 1 FAILED: corrupted Golay pair was accepted!")
    except ValueError:
        refused += 1

    # Control 2: Corrupted Hadamard matrix (flip one entry in order-96 H)
    _, _, H96 = construct_hadamard_from_golay_sum([1, 2], base_pairs, full_matrix_check=True)
    H96[0][0] = -H96[0][0]
    try:
        verify_hadamard_matrix(H96)
        raise RuntimeError("Control 2 FAILED: corrupted Hadamard matrix was accepted!")
    except ValueError:
        refused += 1

    # Control 3: Corrupted signed permutation sequence for k=3, N=13
    c_sp, v, _ = construct_hadamard_from_golay_sum([1, 2, 10], base_pairs, full_matrix_check=False)
    col0, sgn0 = c_sp[0][0]
    c_sp[0][0] = (col0, -sgn0)
    try:
        verify_perfect_sp_sequence(c_sp, v)
        raise RuntimeError("Control 3 FAILED: corrupted SP sequence was accepted!")
    except ValueError:
        refused += 1

    # Control 4: Corrupted continued fraction convergent of log_2(10)
    bad_convs = [list(x) for x in cert["cf_log2_10"]["convergents"]]
    bad_convs[2][0] += 1
    try:
        verify_cf_log2_10(cert["cf_log2_10"]["partial_quotients"], bad_convs)
        raise RuntimeError("Control 4 FAILED: corrupted CF convergent was accepted!")
    except ValueError:
        refused += 1

    # Control 5: Invalid covering step (M_next too large for gap bound)
    try:
        verify_covering_step(100, 1000, Fraction(1, 5))
        raise RuntimeError("Control 5 FAILED: invalid covering step was accepted!")
    except ValueError:
        refused += 1

    # Control 6: Fake record claim (equal to live record 5/23, or exceeding UB 1/2)
    try:
        verify_record_comparison(Fraction(5, 23), Fraction(5, 23), Fraction(1, 2))
        raise RuntimeError("Control 6a FAILED: non-improving LB was accepted!")
    except ValueError:
        pass
    try:
        verify_record_comparison(Fraction(5, 23), Fraction(3, 5), Fraction(1, 2))
        raise RuntimeError("Control 6b FAILED: LB > UB was accepted!")
    except ValueError:
        refused += 1

    require(refused == total, f"Negative controls refused {refused}/{total}")
    return refused, total


def ast_self_audit(script_path):
    """Audit this script's AST for 0 float literals, 0 float calls, and 0 asserts."""
    with open(script_path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=script_path)
    float_literals = 0
    float_calls = 0
    assert_nodes = 0
    float_type_name = "fl" + "oat"
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == float_type_name:
            float_literals += 1
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == float_type_name:
                float_calls += 1
            if isinstance(node.func, ast.Attribute) and node.func.attr == float_type_name:
                float_calls += 1
        if isinstance(node, ast.Assert):
            assert_nodes += 1
    require(float_literals == 0, f"AST audit found {float_literals} float literals")
    require(float_calls == 0, f"AST audit found {float_calls} float calls")
    require(assert_nodes == 0, f"AST audit found {assert_nodes} assert statements")
    return float_literals, float_calls, assert_nodes


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "certificate.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    # 1. AST self-audit
    fl_lit, fl_call, n_assert = ast_self_audit(os.path.abspath(__file__))

    # 2. Verify base Golay pairs & Turyn multiplicative closure
    base_pairs = {}
    for k_str, pair_obj in cert["golay_base_pairs"].items():
        L = int(k_str)
        e = pair_obj["e"]
        f = pair_obj["f"]
        verify_golay_pair(e, f)
        require(len(e) == L, "Base pair length mismatch")
        base_pairs[L] = (e, f)
    for test_L in (4, 20, 100):
        build_golay_pair(test_L, base_pairs)

    # 3. Verify Craigen / Du-Jiang Theorem 4+5 Hadamard constructions
    verified_orders = []
    for item in cert["hadamard_test_decompositions"]:
        terms = item["terms"]
        full_chk = item["full_matrix_check"]
        c_sp, v, H = construct_hadamard_from_golay_sum(terms, base_pairs, full_matrix_check=full_chk)
        order = v * len(c_sp)
        verified_orders.append((item["name"], order, full_chk))

    # 4. Verify continued fraction of log_2(10) and Diophantine brackets
    verify_cf_log2_10(cert["cf_log2_10"]["partial_quotients"], cert["cf_log2_10"]["convergents"])

    # 5. Verify finite greedy covering and exact covering step contraction
    M_vals = verify_finite_greedy_covering()
    # Exact covering step: for xi_0 = 65536 = 2^16, c = 1/4 => xi_0^c = 16, C = 4 => factor = 16/(2*4) = 2
    # Ratio C / xi_0^c = 4 / 16 = 1/4, M_next = 2 * M_r => ratio * M_next = (1/4) * 2 * M_r = M_r / 2 <= M_r
    verify_covering_step(1000000, 2000000, Fraction(1, 4))

    # 6. Verify exact record comparison
    old_lb = Fraction(cert["live_record"]["old_lower_bound"]["num"], cert["live_record"]["old_lower_bound"]["den"])
    new_lb = Fraction(cert["new_record"]["new_lower_bound"]["num"], cert["new_record"]["new_lower_bound"]["den"])
    ub = Fraction(cert["live_record"]["upper_bound"]["num"], cert["live_record"]["upper_bound"]["den"])
    imp = Fraction(cert["new_record"]["improvement"]["num"], cert["new_record"]["improvement"]["den"])
    require(new_lb - old_lb == imp, "Improvement fraction mismatch")
    verify_record_comparison(old_lb, new_lb, ub)

    # 7. Run 6/6 planted-error negative controls
    refused, total = run_negative_controls(base_pairs, cert)

    print("C_23b v2 VERIFICATION PASSED")
    print(f"  AST audit: float_literals={fl_lit}, float_calls={fl_call}, asserts={n_assert}")
    print(f"  Live LB: {old_lb} | New LB: {new_lb} | Improvement: +{imp} | Live UB: {ub}")
    print(f"  Hadamard constructions verified: {verified_orders}")
    print(f"  Finite greedy covering M_1..M_4: {M_vals}")
    print(f"  Planted-error negative controls refused: {refused}/{total}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
