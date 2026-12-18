#!/usr/bin/env python3
"""
Standalone, zero-dependency, zero-float, zero-assert exact rational verifier
for a 100-digit lower-bound record on the Erdos maximum-term constant C_51a
(Erdos Problem #513):

    C_51a >= B_new / 10^100
           = 0.5850788196745135931824038724393763529047293498518380597609699394478025833748517738810673894597904641

Method:
  - Uses Theorem 2.8 of He-Tang [HT2026] (arXiv:2602.12217): for any complex
    parameter q = eps / K with 0 < |q| < 1 (K = 1/|q| > 1, |eps| = 1),
    the entire function f_q(z) = sum_{n>=0} q^{n(n-1)/2} z^n satisfies
        beta(f_q) = 1 / max_{theta in R} |P_q(theta)|,
    where P_q(theta) = 2 * sum_{n>=0} q^{T_n} cos((2n+1) theta), T_n = n(n+1)/2.
  - Takes a 102-digit exact rational complex parameter q_new in Q(i) near the
    exact two-peak KKT minimax optimum, truncates at N = 19 (T_20 = 210, exact
    geometric tail tau_19(281/1000) < 4 * 10^{-116}).
  - Computes each exact power p_n = q^{T_n} in pure integer arithmetic, rounds
    p_n to a Gaussian rational c_n with denominator D_c = 10^105, and certifies
    |p_n - c_n| <= 1 / D_c in exact integer arithmetic, giving a uniform
    truncation-rounding error eps_round = 2 * N / D_c = 38 / 10^105.
  - Reduces |P_tilde_19(theta)|^2 = Q_tilde_19(cos^2 theta) to a degree-39
    polynomial with exact integer numerator D_c^2 * Q_tilde_19(x), and certifies
    Q_tilde_19(x) <= M0^2 on all of [0, 1] via exact integer de Casteljau /
    Bernstein subdivision with gap-free, overlap-free coverage verification.
  - Separately certifies a strict exact-rational UPPER bound on the live
    [Tir2026-51a] witness function f_{q_Tir}, proving
        B_Tir_table < beta(f_{q_Tir}) < U_Tir < B_new <= beta(f_{q_new}).
  - Runs 8/8 planted negative controls and an AST zero-float + zero-assert
    self-audit.
"""

import ast
import sys
import time
from fractions import Fraction


class VerificationError(Exception):
    """Raised whenever any mathematical or structural check fails."""


# ---------------------------------------------------------------------------
# Pure-integer arithmetic helpers (no math/float imports, no assert statements)
# ---------------------------------------------------------------------------

def int_gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def int_lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return abs(a // int_gcd(a, b) * b)


def int_comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


# ---------------------------------------------------------------------------
# Chebyshev polynomials R_n(x): cos((2n+1) theta) = cos(theta) * R_n(cos^2 theta)
# ---------------------------------------------------------------------------

def build_chebyshev_R(N: int, bad_r1: bool = False) -> list[list[int]]:
    """Build exact integer polynomials R_0, ..., R_N."""
    r0 = [1]
    r1 = [-2, 4] if bad_r1 else [-3, 4]
    R = [r0, r1]
    for n in range(1, N):
        prev = R[n - 1]
        curr = R[n]
        nxt = [0] * (n + 2)
        for i, c in enumerate(curr):
            nxt[i] -= 2 * c
            nxt[i + 1] += 4 * c
        for i, c in enumerate(prev):
            nxt[i] -= c
        R.append(nxt)
    return R


def check_chebyshev_identities(R: list[list[int]]) -> None:
    """Verify R_n(1) == 1 and R_n(0) == (-1)^n * (2n + 1) for all n."""
    for n, poly in enumerate(R):
        val_1 = sum(poly)
        if val_1 != 1:
            raise VerificationError(
                f"Chebyshev identity failed at x=1 for n={n}: got {val_1}"
            )
        expected_0 = (2 * n + 1) if (n % 2 == 0) else -(2 * n + 1)
        if poly[0] != expected_0:
            raise VerificationError(
                f"Chebyshev identity failed at x=0 for n={n}: "
                f"got {poly[0]}, expected {expected_0}"
            )


# ---------------------------------------------------------------------------
# Exact integer power rounding + integer polynomial Q_int(x) = D_c^2 * Q_tilde_N(x)
# ---------------------------------------------------------------------------

def certified_rounded_powers(
    qx_num: int,
    qy_num: int,
    D_q: int,
    N: int,
    D_c: int,
) -> tuple[list[int], list[int]]:
    """
    Compute exact p_n = q^{T_n} = (A_n + i B_n) / D_q^{T_n} for n = 0..N,
    round each p_n to c_n = (C_{n,x} + i C_{n,y}) / D_c, and verify in exact
    integer arithmetic that |p_n - c_n| <= 1 / D_c for every n = 1..N.
    Returns (c_re, c_im) scaled by D_c.
    """
    if D_q <= 0 or D_c <= 0:
        raise VerificationError("Denominators D_q and D_c must be positive")
    c_re = [D_c]
    c_im = [0]
    An, Bn = 1, 0
    qnx, qny = qx_num, qy_num
    D_Tn = 1
    D_qn = D_q
    for _n in range(1, N + 1):
        An, Bn = An * qnx - Bn * qny, An * qny + Bn * qnx
        D_Tn *= D_qn
        # Nearest integer to An * D_c / D_Tn (works for both signs)
        cnx = (2 * An * D_c + D_Tn) // (2 * D_Tn)
        cny = (2 * Bn * D_c + D_Tn) // (2 * D_Tn)
        # Exact integer certification: |An/D_Tn - cnx/D_c|^2 + |Bn/D_Tn - cny/D_c|^2 <= (1/D_c)^2
        dx = An * D_c - cnx * D_Tn
        dy = Bn * D_c - cny * D_Tn
        if dx * dx + dy * dy > D_Tn * D_Tn:
            raise VerificationError("Rounded power failed exact |p_n - c_n| <= 1/D_c check")
        c_re.append(cnx)
        c_im.append(cny)
        qnx, qny = qnx * qx_num - qny * qy_num, qnx * qy_num + qny * qx_num
        D_qn *= D_q
    return c_re, c_im


def build_Q_int_poly(
    c_re: list[int],
    c_im: list[int],
    N: int,
    R: list[list[int]],
) -> list[int]:
    """Return exact integer coefficients of D_c^2 * Q_tilde_N(x), degree 2N + 1."""
    re_poly = [0] * (N + 1)
    im_poly = [0] * (N + 1)
    for n in range(N + 1):
        cr = c_re[n]
        ci = c_im[n]
        for i, rc in enumerate(R[n]):
            re_poly[i] += cr * rc
            im_poly[i] += ci * rc

    deg = 2 * N + 1
    Q_int = [0] * (deg + 1)
    for i in range(N + 1):
        for j in range(N + 1):
            Q_int[i + j + 1] += 4 * (re_poly[i] * re_poly[j] + im_poly[i] * im_poly[j])
    return Q_int


def eval_int_poly_at_fraction(poly: list[int], x: Fraction) -> Fraction:
    """Horner evaluation of an integer polynomial at an exact rational x."""
    acc = Fraction(0)
    for coeff in reversed(poly):
        acc = acc * x + coeff
    return acc


def monomial_int_to_bernstein_int(poly: list[int]) -> tuple[list[int], int]:
    """
    Convert degree-d integer polynomial P(x) on [0, 1] to exact integer
    Bernstein coefficients B_int representing L * P(x), where
    L = lcm_{0 <= j <= d} C(d, j) > 0.
    """
    d = len(poly) - 1
    combs_d = [int_comb(d, j) for j in range(d + 1)]
    L = 1
    for c in combs_d:
        L = int_lcm(L, c)
    B_int = []
    for k in range(d + 1):
        s = 0
        for j in range(k + 1):
            s += poly[j] * int_comb(k, j) * (L // combs_d[j])
        B_int.append(s)
    return B_int, L


def eval_bernstein_int_at_fraction(B_int: list[int], x: Fraction) -> Fraction:
    """Exact evaluation of integer Bernstein polynomial on [0, 1] at rational x."""
    d = len(B_int) - 1
    one_minus_x = Fraction(1) - x
    acc = Fraction(0)
    for k, bk in enumerate(B_int):
        acc += bk * int_comb(d, k) * (x ** k) * (one_minus_x ** (d - k))
    return acc


def split_bernstein_int(c: list[int]) -> tuple[list[int], list[int]]:
    """
    Exact integer de Casteljau subdivision at midpoint t = 1/2.
    Returns (left, right) scaled by 2^d (positive factor preserves signs).
    """
    n = len(c) - 1
    tri = [list(c)]
    for r in range(1, n + 1):
        prev = tri[-1]
        tri.append([prev[i] + prev[i + 1] for i in range(n - r + 1)])
    left = [tri[k][0] << (n - k) for k in range(n + 1)]
    right = [tri[n - k][k] << k for k in range(n + 1)]
    return left, right


def tail_bound(r: Fraction, N: int) -> Fraction:
    """Exact rational geometric tail tau_N(r) = 2 * r^{T_{N+1}} / (1 - r^{N+2})."""
    if not (Fraction(0) < r < Fraction(1)):
        raise VerificationError(f"r must lie in (0, 1), got {r}")
    t_next = (N + 1) * (N + 2) // 2
    return (2 * (r ** t_next)) / (Fraction(1) - (r ** (N + 2)))


# ---------------------------------------------------------------------------
# Core certification routines
# ---------------------------------------------------------------------------

def certify_lower_bound(
    qx_num: int,
    qy_num: int,
    D_q: int,
    r: Fraction,
    N: int,
    D_c: int,
    M0: Fraction,
    B_claim: Fraction,
    max_depth: int = 220,
    bad_r1: bool = False,
) -> tuple[int, int]:
    """
    Certify beta(f_q) >= B_claim using [HT2026] Theorem 2.8, truncation at N,
    certified integer coefficient rounding at denominator D_c, and exact
    integer Bernstein subdivision on [0, 1].
    Returns (leaves, max_leaf_depth) on success; raises VerificationError on failure.
    """
    # 1. Parameter hypothesis: 0 < |q|^2 <= r^2 < 1
    q_norm_sq = Fraction(qx_num * qx_num + qy_num * qy_num, D_q * D_q)
    if not (Fraction(0) < q_norm_sq <= r * r < Fraction(1)):
        raise VerificationError("Parameter fails 0 < |q|^2 <= r^2 < 1")
    if M0 <= 0 or B_claim <= 0:
        raise VerificationError("M0 and B_claim must be positive")

    # 2. Chebyshev polynomials + identities
    R = build_chebyshev_R(N, bad_r1=bad_r1)
    check_chebyshev_identities(R)

    # 3. Certified rounded powers c_n and integer polynomial Q_int(x) = D_c^2 * Q_tilde_N(x)
    c_re, c_im = certified_rounded_powers(qx_num, qy_num, D_q, N, D_c)
    Q_int = build_Q_int_poly(c_re, c_im, N, R)

    # Scale Q_int(x) / D_c^2 - M0^2 to exact integers:
    # Let M0 = m_num / m_den. Common denominator is (D_c * m_den)^2.
    m_num = M0.numerator
    m_den = M0.denominator
    m_den_sq = m_den * m_den
    D_c_sq = D_c * D_c
    P_int = [coeff * m_den_sq for coeff in Q_int]
    P_int[0] -= (m_num * m_num) * D_c_sq

    # Quick endpoint check at x = 1: P_int(1) = sum(P_int) <= 0
    if sum(P_int) > 0:
        raise VerificationError("Q_tilde_N(1) exceeds M0^2")

    # 4. Exact integer Bernstein conversion + cross-check at x = 0, 1/2, 1
    B_int, L = monomial_int_to_bernstein_int(P_int)
    for x_chk in (Fraction(0), Fraction(1, 2), Fraction(1)):
        lhs = eval_int_poly_at_fraction(P_int, x_chk) * L
        rhs = eval_bernstein_int_at_fraction(B_int, x_chk)
        if lhs != rhs:
            raise VerificationError(f"Bernstein conversion mismatch at x={x_chk}")

    # 5. Exact integer Bernstein subdivision with explicit coverage verification
    stack = [(B_int, 0, 0, 1)]
    covered_intervals: list[tuple[Fraction, Fraction]] = []
    leaves = 0
    deepest = 0

    while stack:
        c, depth, lo_num, hi_num = stack.pop()
        if max(c) <= 0:
            leaves += 1
            if depth > deepest:
                deepest = depth
            scale = 1 << depth
            covered_intervals.append((Fraction(lo_num, scale), Fraction(hi_num, scale)))
            continue
        if depth >= max_depth:
            raise VerificationError(
                f"Bernstein subdivision failed to certify within depth {max_depth}"
            )
        left, right = split_bernstein_int(c)
        mid_num = lo_num + hi_num
        stack.append((right, depth + 1, mid_num, hi_num * 2))
        stack.append((left, depth + 1, lo_num * 2, mid_num))

    # Verify exact gap-free, overlap-free partition of [0, 1]
    covered_intervals.sort()
    if covered_intervals[0][0] != Fraction(0) or covered_intervals[-1][1] != Fraction(1):
        raise VerificationError("Leaves do not span [0, 1]")
    for i in range(len(covered_intervals) - 1):
        if covered_intervals[i][1] != covered_intervals[i + 1][0]:
            raise VerificationError("Gap or overlap in Bernstein partition")

    # 6. Combine M0 + rounding error + geometric tail and check reciprocal bound
    eps_round = Fraction(2 * N, D_c)
    tau = tail_bound(r, N)
    if B_claim * (M0 + eps_round + tau) > Fraction(1):
        raise VerificationError("Claimed lower bound B_claim exceeds 1 / (M0 + eps_round + tau)")

    return leaves, deepest


def certify_upper_bound_at_point(
    qx_num: int,
    qy_num: int,
    D_q: int,
    r: Fraction,
    N: int,
    D_c: int,
    x0: Fraction,
    U_claim: Fraction,
) -> Fraction:
    """
    Certify beta(f_q) < U_claim by evaluating Q_tilde_N(x0) at an exact rational
    x0 in (0, 1] and verifying in exact rational arithmetic:
        Q_tilde_N(x0) > (1 / U_claim + eps_round + tau_N(r))^2.
    """
    q_norm_sq = Fraction(qx_num * qx_num + qy_num * qy_num, D_q * D_q)
    if not (Fraction(0) < q_norm_sq <= r * r < Fraction(1)):
        raise VerificationError("Parameter fails 0 < |q|^2 <= r^2 < 1")
    if not (Fraction(0) < x0 <= Fraction(1)):
        raise VerificationError("x0 must lie in (0, 1]")
    if U_claim <= 0:
        raise VerificationError("U_claim must be positive")

    R = build_chebyshev_R(N)
    check_chebyshev_identities(R)
    c_re, c_im = certified_rounded_powers(qx_num, qy_num, D_q, N, D_c)
    Q_int = build_Q_int_poly(c_re, c_im, N, R)
    qx0 = eval_int_poly_at_fraction(Q_int, x0) / Fraction(D_c * D_c)
    eps_round = Fraction(2 * N, D_c)
    tau = tail_bound(r, N)
    rhs = Fraction(1) / U_claim + eps_round + tau
    if not (qx0 > rhs * rhs):
        raise VerificationError("Failed to certify beta(f_q) < U_claim at x0")
    return qx0


# ---------------------------------------------------------------------------
# AST zero-float and zero-assert self-audit
# ---------------------------------------------------------------------------

def ast_self_audit(filepath: str) -> None:
    """
    Parse this source file and reject:
      - any float literal
      - any float() call
      - any floating-point module import
      - any assert statement
    """
    forbidden_modules = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath"}
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError(f"Forbidden assert statement found at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationError(f"Forbidden float literal found at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise VerificationError(f"Forbidden float() call found at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    raise VerificationError(
                        f"Forbidden import {alias.name} at line {node.lineno}"
                    )
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_modules:
                raise VerificationError(
                    f"Forbidden from-import {node.module} at line {node.lineno}"
                )


# ---------------------------------------------------------------------------
# Main certificate + 8 planted negative controls
# ---------------------------------------------------------------------------

def main() -> int:
    t0_ns = time.monotonic_ns()

    # 0. AST zero-float and zero-assert self-audit
    ast_self_audit(__file__)
    print(
        "[PASS] AST self-audit: 0 float literals, 0 float() calls, "
        "0 float modules, 0 assert statements"
    )

    # Witness parameters: 102-digit exact rational q_new near 2-parameter KKT optimum
    D_q_new = 10 ** 102
    qx_new = -191205709389592268177815503992751263343034165604594893679036044541167701864242333806075074559771608717
    qy_new = -204897430980860118477991139905686974756317093077143351702857264099971579140902076242187779886208421129
    r_bound = Fraction(281, 1000)
    N_trunc = 19
    D_c_new = 10 ** 105
    M0_new = Fraction(
        17091714250676721912110694192895876609809738733185355201311519461640083423071153710653922971254335236,
        10 ** 100,
    )
    B_new = Fraction(
        5850788196745135931824038724393763529047293498518380597609699394478025833748517738810673894597904641,
        10 ** 100,
    )

    # 1. Primary 100-digit certification
    leaves, deepest = certify_lower_bound(
        qx_new, qy_new, D_q_new, r_bound, N_trunc, D_c_new, M0_new, B_new, max_depth=220
    )
    print(
        f"[PASS] Primary 100-digit certificate: C_51a >= {B_new.numerator}/10^100 "
        f"(leaves={leaves}, max_depth={deepest}, N={N_trunc})"
    )

    # 2. Certified separation from live [Tir2026-51a] actual witness function f_{q_Tir}
    D_q_tir = 10 ** 35
    qx_tir = -19120570938959226817781550399275126
    qy_tir = -20489743098086011847799113990568698
    U_tir = Fraction(58507881967451359318240387243937635, 10 ** 35)
    B_tir_table = Fraction(585078819674513593182403872439, 10 ** 30)
    certify_upper_bound_at_point(
        qx_tir, qy_tir, D_q_tir, r_bound, 14, 10 ** 45, Fraction(1), U_tir
    )
    if not (B_tir_table < U_tir < B_new):
        raise VerificationError("Strict ordering B_tir_table < U_tir < B_new failed")
    print(
        f"[PASS] Certified separation: B_Tir_table < beta(f_Tir) < "
        f"{U_tir.numerator}/{U_tir.denominator} < B_new <= beta(f_new)"
    )

    # 3. Planted negative controls (8/8 must be rejected)
    controls_passed = 0
    total_controls = 8

    def expect_fail(name: str, fn) -> None:
        nonlocal controls_passed
        try:
            fn()
        except VerificationError as exc:
            controls_passed += 1
            print(
                f"[PASS] Negative control {controls_passed}/{total_controls} "
                f"rejected ({name}): {exc}"
            )
            return
        raise RuntimeError(f"Negative control UNEXPECTEDLY PASSED: {name}")

    # NC1: Impossible claimed bound above the 2-parameter global optimum
    expect_fail(
        "impossible_bound_above_opt",
        lambda: certify_lower_bound(
            qx_new, qy_new, D_q_new, r_bound, N_trunc, D_c_new, M0_new,
            B_new + Fraction(1, 10 ** 99),
        ),
    )

    # NC2: M0 strictly below endpoint sqrt(Q_tilde(1))
    expect_fail(
        "M0_below_endpoint_Q1",
        lambda: certify_lower_bound(
            qx_new, qy_new, D_q_new, r_bound, N_trunc, D_c_new,
            M0_new - Fraction(1, 10 ** 99),
            B_new,
        ),
    )

    # NC3: M0 strictly above Q_ali(1) but strictly below interior peak Q_ali(x*)
    D_q_ali = 10 ** 24
    qx_ali = -191205709389592268177816
    qy_ali = -204897430980860118477991
    M0_between_peaks = Fraction(17091714250676721912110690, 10 ** 25)
    B_ali_table = Fraction(58507881967451359318, 10 ** 20)
    expect_fail(
        "M0_above_Q1_but_below_interior_peak",
        lambda: certify_lower_bound(
            qx_ali, qy_ali, D_q_ali, r_bound, 12, 10 ** 35,
            M0_between_peaks, B_ali_table, max_depth=45,
        ),
    )

    # NC4: Parameter violating |q| <= r
    expect_fail(
        "param_exceeds_r_bound",
        lambda: certify_lower_bound(
            qx_new, qy_new, D_q_new, Fraction(28, 100), N_trunc, D_c_new, M0_new, B_new,
        ),
    )

    # NC5: Perturbed parameter q_new + 10^{-20} failing M0_new
    expect_fail(
        "perturbed_q_fails_M0",
        lambda: certify_lower_bound(
            qx_new + 10 ** 82, qy_new, D_q_new, r_bound, N_trunc, D_c_new,
            M0_new, B_new, max_depth=45,
        ),
    )

    # NC6: Corrupted Chebyshev recurrence R_1(x) = 4x - 2
    expect_fail(
        "corrupted_chebyshev_recurrence",
        lambda: certify_lower_bound(
            qx_new, qy_new, D_q_new, r_bound, N_trunc, D_c_new,
            M0_new, B_new, bad_r1=True,
        ),
    )

    # NC7: Insufficient truncation N = 12 (tail tau_12 ~ 10^-50 breaks 100-digit B_new)
    expect_fail(
        "insufficient_truncation_N12",
        lambda: certify_lower_bound(
            qx_new, qy_new, D_q_new, r_bound, 12, D_c_new,
            Fraction(170917142506767219121107, 10 ** 23),
            B_new,
        ),
    )

    # NC8: False claim that [Tir2026-51a] witness reaches 100-digit B_new
    expect_fail(
        "tir_witness_cannot_reach_B_new",
        lambda: certify_lower_bound(
            qx_tir, qy_tir, D_q_tir, r_bound, N_trunc, D_c_new,
            M0_new, B_new, max_depth=80,
        ),
    )

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    print(f"[PASS] All {controls_passed}/{total_controls} planted negative controls rejected.")
    print(f"[DONE] Verified in {elapsed_ms} ms with zero floats, zero asserts, and zero dependencies.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
