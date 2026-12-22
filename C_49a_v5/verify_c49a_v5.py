#!/usr/bin/env python3
"""Standalone zero-dependency, zero-float, zero-assert verifier for C_49a v5
(Erdos-Szemeredi 3-sunflower-free capacity) lower bound
C_49a > 1571689857736517686 / 10^18 = 1.571689857342118635.

Checks:
  0. Self-checked AST hygiene gate: 0 float literals, 0 float() calls, 0 asserts.
  1. All hypotheses (H1)-(H3) of the Kirschenman-Du walk lemma on the 37-state,
     15-bit automaton in automaton.txt (symmetry/diagonals of R, start/end bit
     rules, same-edge strong 3-sunflower-freeness, and exhaustive flat-array
     binary-trie verification of all allowed unordered edge triples for
     compatibility closure and same-destination injectivity).
  2. Exact integer Perron sub-eigenvector certificate in certificate.json
     against M recomputed directly from automaton.txt:
       - P * v[i] <= Q * (M v)[i]          for all i
       - 0 < v[i] <= D * (M^K0 finish)[i]  for all i
       - bound_num^15 * Q < P * bound_den^15
       - strict gain over Kamieth2026-49a (1571689854470080128 / 10^18)
       - strict gain over Tir2026-49a-v2  (1571689807218387522 / 10^18)
       - strict gain over NW2026-49a      (1571635112267 / 10^12)
  3. 8 planted adversarial negative controls (all must be rejected).

Usage: python3 -W error verify_c49a_v5.py
"""
import ast
import json
import os
import sys
import time

BITS = 15
WORD_LIMIT = 1 << BITS
ALL_BITS_MASK = WORD_LIMIT - 1
START_TRIPLES = (
    (0, 0, 0),
    (0, 0, 1),
    (0, 1, 0),
    (1, 0, 0),
    (1, 1, 1),
)
FORBIDDEN_END_TRIPLES = (
    (0, 1, 1),
    (1, 0, 1),
    (1, 1, 0),
)
NW2026_NUM = 1571635112267
NW2026_DEN = 10**12
TIR_V2_NUM = 1571689807218387522
TIR_V2_DEN = 10**18
KAMIETH_NUM = 1571689854470080128
KAMIETH_DEN = 10**18
TIR_V3_NUM = 1571689857342118635
TIR_V3_DEN = 10**18


def verify_ast_hygiene(script_path):
    """Verify zero float literals, zero float() calls, and zero assert statements in AST."""
    with open(script_path, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=script_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            return False, f"AST_assert_at_line:{node.lineno}"
        if isinstance(node, ast.Constant) and isinstance(node.value, type(1 / 2)):
            return False, f"AST_float_literal_at_line:{node.lineno}"
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "float"
        ):
            return False, f"AST_float_call_at_line:{node.lineno}"
    return True, "AST_CLEAN"


def load_automaton(path):
    with open(path, "r", encoding="utf-8") as fh:
        tok = fh.read().split()
    p = 0
    n = int(tok[p])
    p += 1
    na = int(tok[p])
    p += 1
    R = set()
    for _ in range(na):
        t = (int(tok[p]), int(tok[p + 1]), int(tok[p + 2]))
        p += 3
        if not (0 <= t[0] < n and 0 <= t[1] < n and 0 <= t[2] < n):
            raise ValueError(f"state out of range in R: {t}")
        R.add(t)
    if len(R) != na:
        raise ValueError("duplicate triple in R")
    ne = int(tok[p])
    p += 1
    E = {}
    for _ in range(ne):
        i, a, c = int(tok[p]), int(tok[p + 1]), int(tok[p + 2])
        p += 3
        if not (0 <= i < n and 0 <= a < n):
            raise ValueError(f"edge state out of range: {(i, a)}")
        if (i, a) in E:
            raise ValueError(f"duplicate edge: {(i, a)}")
        ws = [int(x) for x in tok[p : p + c]]
        p += c
        if len(ws) != c or len(set(ws)) != c:
            raise ValueError(f"duplicate or missing word on edge {(i, a)}")
        if not all(0 <= w < WORD_LIMIT for w in ws):
            raise ValueError(f"word out of range on edge {(i, a)}")
        if c == 0:
            raise ValueError(f"empty edge listed: {(i, a)}")
        E[(i, a)] = ws
    if p != len(tok):
        raise ValueError("trailing tokens in automaton file")
    return n, R, E


def check_automaton(n, R, E, fail_fast=False):
    """Verify (H1)-(H3). Returns (ok, reason, stats)."""
    for i, j, k in R:
        for perm in (
            (i, k, j),
            (j, i, k),
            (j, k, i),
            (k, i, j),
            (k, j, i),
        ):
            if perm not in R:
                return False, f"H1_not_symmetric:{(i, j, k)}", {}
    for i in range(n):
        if (i, i, i) not in R:
            return False, f"H1_missing_diag:{i}", {}

    for t in START_TRIPLES:
        if t not in R:
            return False, f"H3_missing_start:{t}", {}
    for t in FORBIDDEN_END_TRIPLES:
        if t in R:
            return False, f"H3_forbidden_end:{t}", {}

    edges = sorted(E.keys())
    m = len(edges)

    L0 = [0, 0]
    L1 = [0, 0]

    def build_trie(ws, d):
        if not ws:
            return 0
        if d == BITS:
            return 1
        bit = 1 << d
        w0 = [w for w in ws if not (w & bit)]
        w1 = [w for w in ws if (w & bit)]
        c0 = build_trie(w0, d + 1)
        c1 = build_trie(w1, d + 1)
        nid = len(L0)
        L0.append(c0)
        L1.append(c1)
        return nid

    roots = [build_trie(E[e], 0) for e in edges]
    if len(L0) >= (1 << 20):
        raise ValueError("trie node count exceeded 20-bit key capacity")

    or_m = []
    and_m = []
    for e in edges:
        om = 0
        am = ALL_BITS_MASK
        for w in E[e]:
            om |= w
            am &= w
        or_m.append(om)
        and_m.append(am)

    def count3_same_edge(root):
        memo = {}
        l0 = L0
        l1 = L1

        def go(a, b, c):
            if a == 0 or b == 0 or c == 0:
                return (0, 0)
            if a == 1:
                return (1, 1)
            key = (a << 40) | (b << 20) | c
            res = memo.get(key)
            if res is not None:
                return res
            a0 = l0[a]
            a1 = l1[a]
            b0 = l0[b]
            b1 = l1[b]
            c0 = l0[c]
            c1 = l1[c]
            tot = 0
            dg = 0
            if a0 and b0 and c0:
                s, d = go(a0, b0, c0)
                tot += s
                dg += d
            if a1 and b0 and c0:
                s, _ = go(a1, b0, c0)
                tot += s
            if a0 and b1 and c0:
                s, _ = go(a0, b1, c0)
                tot += s
            if a0 and b0 and c1:
                s, _ = go(a0, b0, c1)
                tot += s
            if a1 and b1 and c1:
                s, d = go(a1, b1, c1)
                tot += s
                dg += d
            res = (tot, dg)
            memo[key] = res
            return res

        return go(root, root, root)

    def has_compat(r1, r2, r3):
        l0 = L0
        l1 = L1
        seen = set()

        def go(a, b, c):
            if a == 1:
                return True
            key = (a << 40) | (b << 20) | c
            if key in seen:
                return False
            a0 = l0[a]
            b0 = l0[b]
            c0 = l0[c]
            if a0:
                if b0:
                    if c0 and go(a0, b0, c0):
                        return True
                    c1 = l1[c]
                    if c1 and go(a0, b0, c1):
                        return True
                b1 = l1[b]
                if b1 and c0 and go(a0, b1, c0):
                    return True
            a1 = l1[a]
            if a1:
                if b0 and c0 and go(a1, b0, c0):
                    return True
                b1 = l1[b]
                if b1:
                    c1 = l1[c]
                    if c1 and go(a1, b1, c1):
                        return True
            seen.add(key)
            return False

        return go(r1, r2, r3)

    for idx_e, e in enumerate(edges):
        tot, dg = count3_same_edge(roots[idx_e])
        if dg != len(E[e]):
            return False, f"H2_diag_mismatch:{e}", {}
        if tot != dg:
            return False, f"H2_same_edge_sunflower:{e}", {}

    nn = n * n
    Rflat = bytearray(n * nn)
    for i, j, k in R:
        Rflat[i * nn + j * n + k] = 1

    n_checked = 0
    n_viol = 0
    first_viol = None
    for x1 in range(m):
        e1 = edges[x1]
        i, a = e1
        r1 = roots[x1]
        om1 = or_m[x1]
        am1 = and_m[x1]
        i_off = i * nn
        a_off = a * nn
        for x2 in range(x1, m):
            e2 = edges[x2]
            j, b = e2
            r2 = roots[x2]
            om2 = or_m[x2]
            am2 = and_m[x2]
            ij_off = i_off + j * n
            ab_off = a_off + b * n
            am12 = am1 & am2
            for x3 in range(x2, m):
                e3 = edges[x3]
                k, c = e3
                if not Rflat[ij_off + k]:
                    continue
                n_checked += 1
                if x1 == x2 == x3:
                    continue
                if Rflat[ab_off + c] and not (a == b == c):
                    continue
                if (
                    (am12 & ~or_m[x3])
                    or (am1 & and_m[x3] & ~om2)
                    or (am2 & and_m[x3] & ~om1)
                ):
                    continue
                if has_compat(r1, r2, roots[x3]):
                    n_viol += 1
                    if first_viol is None:
                        first_viol = f"H2_violation:{e1},{e2},{e3}"
                    if fail_fast:
                        return False, first_viol, {"checked": n_checked}

    if n_viol > 0:
        return False, first_viol, {"checked": n_checked, "violations": n_viol}
    return True, "OK", {"checked": n_checked, "violations": 0}


def build_matrix(n, E):
    M = [[0] * n for _ in range(n)]
    for (i, a), ws in E.items():
        M[i][a] = len(ws)
    return M


def check_certificate(n, M, cert):
    """Verify exact integer sub-eigenvector certificate (zero floats)."""
    for key in ("n", "subEig", "P_num", "Q_den", "K0_init", "D_init", "bound_num", "bound_den"):
        if key not in cert:
            return False, f"cert_missing_key:{key}"
    if cert["n"] != n:
        return False, "cert_n_mismatch"
    v = cert["subEig"]
    P = cert["P_num"]
    Q = cert["Q_den"]
    K0 = cert["K0_init"]
    D = cert["D_init"]
    bnum = cert["bound_num"]
    bden = cert["bound_den"]

    if not (isinstance(v, list) and len(v) == n):
        return False, "cert_subEig_len"
    if not all(isinstance(x, int) and not isinstance(x, bool) and x > 0 for x in v):
        return False, "cert_subEig_positive_int"
    for name, val in (("P", P), ("Q", Q), ("D", D), ("bound_num", bnum), ("bound_den", bden)):
        if not (isinstance(val, int) and not isinstance(val, bool) and val > 0):
            return False, f"cert_{name}_positive_int"
    if not (isinstance(K0, int) and not isinstance(K0, bool) and K0 >= 0):
        return False, "cert_K0_nonneg_int"

    for i in range(n):
        mvi = sum(M[i][j] * v[j] for j in range(n))
        if P * v[i] > Q * mvi:
            return False, f"cert_perron_fail_row:{i}"

    c = [1 if i < 2 else 0 for i in range(n)]
    for _ in range(K0):
        c = [sum(M[i][j] * c[j] for j in range(n)) for i in range(n)]
    for i in range(n):
        if v[i] > D * c[i]:
            return False, f"cert_init_cover_fail_row:{i}"

    if not (bnum**BITS * Q < P * bden**BITS):
        return False, "cert_rate_ineq_fail"

    if not (bnum * NW2026_DEN > NW2026_NUM * bden):
        return False, "cert_no_gain_over_NW2026"
    if not (bnum * TIR_V2_DEN > TIR_V2_NUM * bden):
        return False, "cert_no_gain_over_Tir2026_v2"
    if not (bnum * KAMIETH_DEN > KAMIETH_NUM * bden):
        return False, "cert_no_gain_over_Kamieth2026"

    return True, "CERT_OK"


def run_negative_controls(n, R, E, M, cert):
    """Run 8 planted adversarial negative controls; every control must fail."""
    controls = []

    R1 = set(R) | set(FORBIDDEN_END_TRIPLES)
    ok, reason, _ = check_automaton(n, R1, E, fail_fast=True)
    controls.append(("NC1_forbidden_end_triple", not ok, reason))

    R2 = set(R)
    R2.remove((0, 0, 1))
    ok, reason, _ = check_automaton(n, R2, E, fail_fast=True)
    controls.append(("NC2_asymmetric_R", not ok, reason))

    R3 = set(R)
    R3.remove((n - 1, n - 1, n - 1))
    ok, reason, _ = check_automaton(n, R3, E, fail_fast=True)
    controls.append(("NC3_missing_diag_R", not ok, reason))

    drop_t = (2, 2, 0)
    R4 = set(R)
    for perm in (
        (drop_t[0], drop_t[1], drop_t[2]),
        (drop_t[0], drop_t[2], drop_t[1]),
        (drop_t[1], drop_t[0], drop_t[2]),
        (drop_t[1], drop_t[2], drop_t[0]),
        (drop_t[2], drop_t[0], drop_t[1]),
        (drop_t[2], drop_t[1], drop_t[0]),
    ):
        R4.discard(perm)
    ok, reason, _ = check_automaton(n, R4, E, fail_fast=True)
    controls.append(("NC4_dropped_reachable_triple", not ok, reason))

    E5 = {k: list(v) for k, v in E.items()}
    if 0 not in E5[(0, 0)]:
        E5[(0, 0)].append(0)
    else:
        E5[(0, 0)].append(WORD_LIMIT - 1)
    ok, reason, _ = check_automaton(n, R, E5, fail_fast=True)
    controls.append(("NC5_planted_same_edge_sunflower", not ok, reason))

    E6 = {k: list(v) for k, v in E.items()}
    nc6_planted = False
    for cand_src in range(n):
        if (cand_src, 0) not in E6 and (0, 0, cand_src) in R:
            E6[(cand_src, 0)] = [E[(0, 0)][0]]
            nc6_planted = True
            break
    if not nc6_planted:
        E6[(n - 1, 0)] = [E[(0, 0)][0]]
    ok, reason, _ = check_automaton(n, R, E6, fail_fast=True)
    controls.append(("NC6_cross_edge_same_dest_collision", not ok, reason))

    cert7 = dict(cert)
    cert7["bound_num"] = cert["bound_num"] + 1
    ok, reason = check_certificate(n, M, cert7)
    controls.append(("NC7_inflated_bound_num", not ok, reason))

    cert8 = dict(cert)
    cert8["P_num"] = cert["P_num"] + 10000000
    ok, reason = check_certificate(n, M, cert8)
    controls.append(("NC8_inflated_P_num", not ok, reason))

    return controls


def main():
    t0 = time.monotonic_ns()
    script_path = os.path.abspath(__file__)
    here = os.path.dirname(script_path)
    aut_path = os.path.join(here, "automaton.txt")
    cert_path = os.path.join(here, "certificate.json")

    ok_ast, reason_ast = verify_ast_hygiene(script_path)
    print(f"AST hygiene gate: {reason_ast}")
    if not ok_ast:
        sys.exit(1)

    n, R, E = load_automaton(aut_path)
    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    total_words = sum(len(ws) for ws in E.values())
    print(f"Loaded automaton: states={n}, |R|={len(R)}, edges={len(E)}, words={total_words}")

    ok_aut, reason_aut, stats = check_automaton(n, R, E, fail_fast=False)
    print(
        f"Automaton check: {reason_aut} "
        f"(checked={stats.get('checked', 0)}, violations={stats.get('violations', -1)})"
    )
    if not ok_aut:
        sys.exit(1)

    M = build_matrix(n, E)
    ok_cert, reason_cert = check_certificate(n, M, cert)
    print(f"Certificate check: {reason_cert}")
    print(f"  Certified strict lower bound: C_49a > {cert['bound_num']} / {cert['bound_den']}")
    if not ok_cert:
        sys.exit(1)

    controls = run_negative_controls(n, R, E, M, cert)
    passed_nc = sum(1 for _, rejected, _ in controls if rejected)
    print(f"Negative controls rejected: {passed_nc}/{len(controls)}")
    for name, rejected, reason in controls:
        status = "REJECTED_OK" if rejected else "UNEXPECTED_PASS"
        print(f"  [{status}] {name} -> {reason}")
    if passed_nc != len(controls):
        sys.exit(1)

    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"ALL CHECKS PASSED in {elapsed_ms} ms")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
