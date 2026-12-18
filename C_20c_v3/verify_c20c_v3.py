#!/usr/bin/env python3
"""
Standalone zero-float, zero-assert, pure-stdlib Python 3 verifier for the
KLS constant upper bound C_20c (Terence Tao's teorth/optimizationproblems 20c).

Certifies three exact rational pillars end-to-end with zero floating-point
arithmetic anywhere in the AST:

  Pillar 1 (Concave Cubic-to-Quartic Barrier):
    Certifies a positive-coefficient strictly concave rational polynomial
    phi(u) = 1 - sum_k p_k u^k on [0, 1] and piecewise-constant rational
    alpha(u) in [1/2, 1) satisfying RawCubicQuarticTransfer.RawCubicQuarticBarrier
    (H = 802604693/2000000 from Zhao's Lean-verified OriginalCubic4013023465,
    J = 95000) across all u in [0, 1] and Z in [0, 8]. By concavity of phi,
    taking the tangent at rational u_0 = 992/1000 discharges the same-test
    cubic-quartic support UniversalCubicQuarticUnitSupport(A, B).

  Pillar 2 (M=200 Weighted Appell Generator + Exact SOS Quadratic-Cap Bellman):
    Certifies every field of RawCubicQuarticWeightedBudget.ScalarCertificate
    for head length M = 200 (finite degrees d = 2..399 plus exact closed-form
    infinite tail d >= 400 via PositiveEnergyWeightTailPrefix.firstCost_tail),
    together with N = 208 exact bivariate sum-of-squares quadratic-cap Bellman
    stage certificates and exact infinite tail (WeightedOrbitBellmanTail),
    yielding a strict new universal isotropic log-concave Poincare bound:
        C_P^{iso} <= 1 + K*q < 13.7828  (vs Zhao KLS14: 13.810833).

  Pillar 3 (High-Order Spectral-Weighted Bakry-Ledoux Buser Transfer):
    Certifies a K = 29 exact rational spectral-weight certificate in the
    Bakry-Ledoux transfer framework ([Iqb2026r] Prop. 4.1 & Lemma 4.2),
    proving Phi_w(u) > 1 for all u >= 1 (exact tail + complete gap-free
    adaptive secant-curvature bisection) and sharp transfer constant
    C_buser = I(w)^2 / pi < 2.5187952 (strictly below PR #1114's 2.5187953704).

  Combined Headline Bound:
    C_20c <= sqrt(C_buser * C_P^{iso}) < 5.892013 (5892013/1000000),
    strictly improving both live constants/20c.md (< 5.8983*) and
    open PR #1114 (< 5.8980219*).
"""
from __future__ import annotations

import ast
import copy
import json
import pathlib
import platform
import time
from fractions import Fraction as Q

SCALE_12 = 10**24       # Fixed-point scale for Pillar 1 & Pillar 2
SCALE_B = 10**36        # Fixed-point scale for Pillar 3 (Buser spectral)
GUARD_B = 10**6
S_INT_B = SCALE_B * GUARD_B  # 10^42 internal scale for pure-integer Taylor exp(-y)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def q_of(pair: list[int]) -> Q:
    require(isinstance(pair, list) and len(pair) == 2, f"bad rational pair: {pair}")
    n, d = pair[0], pair[1]
    require(isinstance(n, int) and isinstance(d, int) and d > 0, f"bad rational ints: {pair}")
    return Q(n, d)


def isqrt_floor(n: int) -> int:
    require(n >= 0, "isqrt_floor negative input")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n: int) -> int:
    require(n >= 0, "isqrt_ceil negative input")
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def q_to_fp_lo(x: Q, scale: int) -> int:
    return (x.numerator * scale) // x.denominator


def q_to_fp_hi(x: Q, scale: int) -> int:
    return -((-(x.numerator * scale)) // x.denominator)


def fp_mul_lo(a: int, b: int, scale: int) -> int:
    require(a >= 0 and b >= 0, "fp_mul_lo requires nonnegative inputs")
    return (a * b) // scale


def fp_mul_hi(a: int, b: int, scale: int) -> int:
    require(a >= 0 and b >= 0, "fp_mul_hi requires nonnegative inputs")
    return -((-(a * b)) // scale)


def fp_div_lo(a: int, b: int, scale: int) -> int:
    require(a >= 0 and b > 0, "fp_div_lo domain error")
    return (a * scale) // b


def fp_div_hi(a: int, b: int, scale: int) -> int:
    require(a >= 0 and b > 0, "fp_div_hi domain error")
    return -((-(a * scale)) // b)


def sqrt_q_enclosure(x: Q, scale: int) -> tuple[int, int]:
    """Exact outward-rounded enclosure [lo, hi] (at `scale`) of sqrt(x) for x >= 0,
    verified by exact rational squaring."""
    require(x >= 0, "sqrt_q_enclosure negative input")
    if x == 0:
        return 0, 0
    num = x.numerator * scale * scale
    den = x.denominator
    lo = isqrt_floor(num // den)
    hi = isqrt_ceil(-((-num) // den))
    require(lo * lo * den <= num, "sqrt lower squaring check failed")
    require(hi * hi * den >= num, "sqrt upper squaring check failed")
    return lo, hi


def fmt_fp(val: int, scale: int, digits: int = 10) -> str:
    sign = "-" if val < 0 else ""
    av = -val if val < 0 else val
    pow10 = 10**digits
    scaled = (av * pow10) // scale
    ip = scaled // pow10
    fp = scaled % pow10
    return f"{sign}{ip}.{fp:0{digits}d}"


def fmt_fp_hi(val: int, scale: int, digits: int = 10) -> str:
    require(val >= 0, "fmt_fp_hi requires nonnegative input")
    pow10 = 10**digits
    scaled = -((-(val * pow10)) // scale)
    ip = scaled // pow10
    fp = scaled % pow10
    return f"{ip}.{fp:0{digits}d}"


def fmt_q(x: Q, digits: int = 10) -> str:
    scale = 10**digits
    return fmt_fp(q_to_fp_lo(x, scale), scale, digits)


def fmt_q_hi(x: Q, digits: int = 10) -> str:
    scale = 10**digits
    return fmt_fp_hi(q_to_fp_hi(x, scale), scale, digits)


# ==============================================================================
# SELF AST AUDIT (ZERO FLOATS, ZERO ASSERTS, ZERO FORBIDDEN IMPORTS/DIVISIONS)
# ==============================================================================
def self_ast_audit() -> dict[str, int]:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_imports = {
        "math", "cmath", "numpy", "scipy", "mpmath",
        "decimal", "statistics", "random", "torch", "jax",
    }
    forbidden_calls = {"float", "complex", "round"}
    float_consts = 0
    bad_calls = 0
    bad_imports = 0
    assert_nodes = 0
    raw_int_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_consts += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_calls:
                bad_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_imports:
                bad_imports += 1
        elif isinstance(node, ast.Assert):
            assert_nodes += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            left_int = isinstance(node.left, ast.Constant) and isinstance(node.left.value, int)
            right_int = isinstance(node.right, ast.Constant) and isinstance(node.right.value, int)
            if left_int or right_int:
                raw_int_divs += 1
    require(float_consts == 0, f"AST violation: {float_consts} float/complex constants")
    require(bad_calls == 0, f"AST violation: {bad_calls} forbidden float/complex/round calls")
    require(bad_imports == 0, f"AST violation: {bad_imports} forbidden math/numeric imports")
    require(assert_nodes == 0, f"AST violation: {assert_nodes} assert statements")
    require(raw_int_divs == 0, f"AST violation: {raw_int_divs} raw int / divisions")
    return {
        "float_constants": float_consts,
        "forbidden_calls": bad_calls,
        "forbidden_imports": bad_imports,
        "assert_statements": assert_nodes,
        "raw_int_divisions": raw_int_divs,
    }


# ==============================================================================
# PILLAR 1: CONCAVE CUBIC-TO-QUARTIC BARRIER VERIFIER
# ==============================================================================
def verify_pillar1(p1: dict) -> dict:
    H_raw = q_of(p1["H_raw"])
    require(H_raw == Q(802604693, 2000000), "H_raw must equal Zhao OriginalCubic4013023465 constant 802604693/2000000")
    J_int = p1["J"]
    require(isinstance(J_int, int) and J_int > 0, "J must be a positive integer")
    J_q = Q(J_int)

    terms_raw = p1["phi_poly_terms"]
    require(isinstance(terms_raw, list) and len(terms_raw) >= 1, "phi_poly_terms non-empty")
    poly_terms: list[tuple[int, Q]] = []
    seen_pows: set[int] = set()
    for row in terms_raw:
        require(len(row) == 3, "bad poly term")
        k, pn, pd = row[0], row[1], row[2]
        require(isinstance(k, int) and k >= 1 and k not in seen_pows, f"bad poly degree {k}")
        seen_pows.add(k)
        pk = Q(pn, pd)
        require(pk > 0, f"poly coeff must be strictly positive for concavity/antitonicity: p_{k}={pk}")
        poly_terms.append((k, pk))

    # Since every p_k > 0 and k >= 1, phi(u) = 1 - sum p_k u^k satisfies:
    #   phi(0) = 1, phi'(u) = -sum k p_k u^{k-1} < 0, phi''(u) = -sum k(k-1) p_k u^{k-2} <= 0
    # Hence phi is C^infty, strictly antitone, concave on [0, 1], with phi'(u) < 0 everywhere
    # (provided the k=1 term is present and positive!).
    require(1 in seen_pows, "k=1 term must be present so deriv phi(0) < 0")

    def eval_phi(u: Q) -> Q:
        return Q(1) - sum((pk * (u ** k) for k, pk in poly_terms), Q(0))

    def eval_neg_dphi(u: Q) -> Q:
        return sum((pk * Q(k) * (u ** (k - 1)) for k, pk in poly_terms), Q(0))

    phi_1 = eval_phi(Q(1))
    require(phi_1 > 0, f"phi(1) must be strictly positive, got {phi_1}")

    # Verify gap-free contiguous coverage of [0, 1] and strict barrier inequality on every interval
    intervals = p1["intervals"]
    require(isinstance(intervals, list) and len(intervals) >= 1, "empty barrier intervals")
    prev_u = Q(0)
    S = SCALE_12
    # Precompute constant sqrt(13824 * 8) = sqrt(110592) upper bound
    _, s110592_hi = sqrt_q_enclosure(Q(110592), S)
    c384_over_H = Q(384) / H_raw
    c176_H = Q(176) * H_raw
    J_over_H = J_q / H_raw
    min_margin_fp = 10**60

    for idx, row in enumerate(intervals):
        require(len(row) == 5, f"bad barrier interval {idx}")
        nL, nR, den, a_n, a_d = row
        require(isinstance(den, int) and den > 0 and nL < nR, f"bad interval bounds {idx}")
        uL = Q(nL, den)
        uR = Q(nR, den)
        require(uL == prev_u, f"gap/overlap in barrier partition at idx={idx}: {uL} != {prev_u}")
        prev_u = uR
        alpha = Q(a_n, a_d)
        require(Q(1, 2) <= alpha < Q(1), f"alpha out of [1/2, 1) at idx={idx}: {alpha}")

        phi_L = eval_phi(uL)
        phi_R = eval_phi(uR)
        neg_dphi_L = eval_neg_dphi(uL)
        require(phi_R > 0 and neg_dphi_L > 0, f"positivity failed at idx={idx}")

        # Monotonicity on u in [uL, uR], Z in [0, 8]:
        #   -phi'(u)/phi(u) >= neg_dphi_L / phi_L > 0  (since -phi' increasing, phi decreasing)
        #   inner(u, Z) >= alpha*(J/H)*phi_R - (44/(1-alpha) - 32)*uR - 2*sqrt(384*uR/H)
        #   rhs(u, Z)   <= 29 + 2*(sqrt(176*H*uR) + sqrt(110592)) / sqrt(J*phi_R)
        _, s_inner_hi = sqrt_q_enclosure(c384_over_H * uR, S)
        inner_rat = alpha * J_over_H * phi_R - (Q(44) / (Q(1) - alpha) - Q(32)) * uR
        inner_lb_fp = q_to_fp_lo(inner_rat, S) - 2 * s_inner_hi
        require(inner_lb_fp > 0, f"barrier inner_lb <= 0 at idx={idx}")

        q_factor_lo = q_to_fp_lo(neg_dphi_L / phi_L, S)
        lhs_lb_fp = fp_mul_lo(q_factor_lo, inner_lb_fp, S)

        _, s176_hi = sqrt_q_enclosure(c176_H * uR, S)
        s_den_lo, _ = sqrt_q_enclosure(J_q * phi_R, S)
        require(s_den_lo > 0, f"barrier denom sqrt <= 0 at idx={idx}")
        rhs_ub_fp = 29 * S + fp_div_hi(2 * (s176_hi + s110592_hi), s_den_lo, S)

        margin_fp = lhs_lb_fp - rhs_ub_fp
        require(margin_fp > 0, f"barrier criterion failed at idx={idx}: lhs_lb={lhs_lb_fp} <= rhs_ub={rhs_ub_fp}")
        if margin_fp < min_margin_fp:
            min_margin_fp = margin_fp

    require(prev_u == Q(1), f"barrier partition does not end at 1: {prev_u}")

    # Verify exact tangent support (A, B) at u0 in [0, 1]
    u0 = q_of(p1["u0"])
    require(Q(0) <= u0 <= Q(1), "u0 out of [0, 1]")
    phi_u0 = eval_phi(u0)
    neg_dphi_u0 = eval_neg_dphi(u0)
    A_expected = (J_q * neg_dphi_u0) / (Q(16) * H_raw)
    B_expected = (J_q * (phi_u0 + u0 * neg_dphi_u0)) / Q(576)
    A_sup = q_of(p1["A_support"])
    B_sup = q_of(p1["B_support"])
    require(A_sup == A_expected, "A_support does not match exact tangent J*(-phi'(u0))/(16*H)")
    require(B_sup == B_expected, "B_support does not match exact tangent J*(phi(u0)-u0*phi'(u0))/576")

    return {
        "H_raw": H_raw,
        "J": J_int,
        "poly_terms": len(poly_terms),
        "phi_1": fmt_q(phi_1, 8),
        "intervals": len(intervals),
        "min_margin": fmt_fp(min_margin_fp, S, 8),
        "A_support": A_sup,
        "B_support": B_sup,
    }


# ==============================================================================
# PILLAR 2: M=200 WEIGHTED APPELL GENERATOR + EXACT SOS BELLMAN VERIFIER
# ==============================================================================
def verify_pillar2(p2: dict, H_raw: Q, A_sup: Q, B_sup: Q) -> dict:
    M = p2["M"]
    require(isinstance(M, int) and M >= 8, "M must be int >= 8")
    K_q = q_of(p2["K"])
    C_q = q_of(p2["C"])
    c_q = q_of(p2["c"])
    a_tail_q = q_of(p2["alpha_tail"])
    require(K_q > 0 and C_q > 0 and c_q > 0, "K, C, c must be > 0")
    require(Q(0) <= a_tail_q < Q(1), "alpha_tail out of [0, 1)")

    t_list = p2["t"]
    y_list = p2["young"]
    a_list = p2["alpha"]
    require(len(t_list) == M - 1, f"t length must be M-1={M-1}")
    require(len(y_list) == M - 1, f"young length must be M-1={M-1}")
    require(len(a_list) == 2 * M - 2, f"alpha length must be 2M-2={2*M-2}")

    # Build 1-based lookup arrays t_q[2..M] (t_q[M] = tTail), y_q[2..M] (y_q[M] = yTail),
    # alpha_q[2..2M-1], zeta_q[2..M-1]
    t_q = [Q(0), Q(0)] + [q_of(x) for x in t_list]
    y_q = [Q(0), Q(0)] + [q_of(x) for x in y_list]
    a_q = [Q(0), Q(0)] + [q_of(x) for x in a_list]
    z_q = [Q(0)] * (M + 1)
    for row in p2["zeta"]:
        require(len(row) == 3, "bad zeta entry")
        d, zn, zd = row
        require(isinstance(d, int) and 3 <= d < M, f"zeta degree out of range: {d}")
        zv = Q(zn, zd)
        require(zv >= 0, f"negative zeta at d={d}")
        z_q[d] = zv

    t_tail_q = t_q[M]
    y_tail_q = y_q[M]
    for d in range(2, M + 1):
        require(t_q[d] > 0, f"t({d}) <= 0")
        require(y_q[d] > 0, f"young({d}) <= 0")
    for d in range(2, 2 * M):
        require(Q(0) <= a_q[d] < Q(1), f"alpha({d}) out of [0, 1)")

    # theta(d) = 1 for 3 <= d <= M else 0; lambda(d) = 1 for 2 <= d <= M-1 else 0
    # Hence theta in [0,1], lambda in [0,1], and lambda(d)=1 => d <= M-1 => theta(d+1)=1 automatically!
    def get_t(d: int) -> Q:
        return t_q[d] if d < M else t_tail_q

    def get_y(d: int) -> Q:
        return y_q[d] if d < M else y_tail_q

    def get_th(d: int) -> Q:
        return Q(1) if 3 <= d <= M else Q(0)

    def get_la(d: int) -> Q:
        return Q(1) if 2 <= d <= M - 1 else Q(0)

    def get_z(d: int) -> Q:
        return z_q[d] if d < M else Q(0)

    # Check base_budget and small_three_budget exactly
    require(Q(2) * t_q[2] / (K_q * K_q) <= C_q, "base_budget failed")
    require(
        Q(2) * t_q[2] / (K_q * K_q) + t_q[3] * H_raw / (Q(36) * (K_q ** 3)) <= C_q,
        "small_three_budget failed",
    )

    # Check zeta_cap: tripleHarmonicRatio(b) * zeta(b) < 1 for all b >= 2
    for b in range(2, M):
        zb = get_z(b)
        if zb > 0:
            r3 = Q(6 * (3 * b - 2), b * (b + 1) * (b + 2))
            require(r3 * zb < Q(1), f"zeta_cap failed at b={b}")

    # Check exact quadratic_payment (d=2) and terminal_payment (d=3..2M-1; trivial for d >= M since lambda=0)
    def gamma_q(d: int) -> Q:
        return Q(1) + get_th(d + 1) * get_t(d + 1) / (get_t(d) * Q(2) * K_q * Q(d + 1))

    def kappa_q(d: int) -> Q:
        return get_la(d) * t_q[2] * Q(d * d) / (Q(4) * K_q * get_y(d))

    g2 = gamma_q(2)
    k2 = kappa_q(2)
    require(Q(3) + k2 <= Q(4) * g2 * g2 / (Q(1) - a_q[2]), "quadratic_payment failed at d=2")
    for d in range(3, M):
        kd = kappa_q(d)
        require((Q(d) + kd) * (Q(1) - a_q[d]) <= Q(d), f"terminal_payment failed at d={d}")

    # Precompute exactCap(b) and affineRest(exactCap(b), b+2) for b = 2..M-1 (exact Fractions!)
    exact_cap = [Q(0), Q(0), Q(0), Q(864), Q(13824)]
    for n in range(5, M + 2):
        f_term = (
            Q(864 * n * (n - 1) * (n - 2) * (3 * n - 8), 6)
            + Q(9 * n * (n - 1) * (n - 2) * (n - 3) * (n - 4))
        )
        rm = Q(n * (n - 1) * (n - 5), (n - 2) * (n - 3) * (n - 4))
        exact_cap.append(f_term + rm * exact_cap[n - 2])

    def triple_nbr_q(b: int) -> Q:
        zb = get_z(b)
        if zb == 0:
            return Q(0)
        n = b + 2
        rm = Q(n * (n - 1) * (n - 5), (n - 2) * (n - 3) * (n - 4)) if n >= 5 else Q(0)
        ar = Q(9 * n * (n - 1) * (n - 2) * (n - 3) * (n - 4)) + rm * exact_cap[b]
        return zb * ar / (K_q * K_q * Q(n * n) * Q((b + 1) * (b + 1)) * get_y(b))

    # Outward-rounded fixed-point (S = 10^24) upper bounds for rawFirstCost(d), d = 3..2M-1
    # Note: inv_t_hi[a] >= 1/t(a), yot_hi[b] >= y(b)/t(b)
    S = SCALE_12
    inv_t_hi = [0] * (2 * M + 1)
    yot_hi = [0] * (2 * M + 1)
    t_hi_fp = [0] * (2 * M + 1)
    harm_inv_hi = [0] * (M + 1)  # upper bound on 1 / (1 + (1 - r3)*z(b))
    for d in range(2, 2 * M + 1):
        td = get_t(d)
        yd = get_y(d)
        t_hi_fp[d] = q_to_fp_hi(td, S)
        inv_t_hi[d] = q_to_fp_hi(Q(1) / td, S)
        yot_hi[d] = q_to_fp_hi(yd / td, S)
    for b in range(2, M):
        zb = get_z(b)
        if zb > 0:
            r3 = Q(6 * (3 * b - 2), b * (b + 1) * (b + 2))
            denom = Q(1) + (Q(1) - r3) * zb
            harm_inv_hi[b] = q_to_fp_hi(Q(1) / denom, S)
        else:
            harm_inv_hi[b] = S

    # Compute rigorous upper bound rfc_ub[d] >= rawFirstCost(d) for d = 3..2M-1
    # By TwoRowsHarmonicBudgetParameters.harmonicRatio_first_cost:
    #   (1 - th3)^2 / (1 - la3) + th3*eta3 = 1 / harmonicRatioDenom(r3, zb).
    # For a = 2 and 3 <= d <= M: theta(d) = 1 and lambda(d-1) = 1, so the a=2 term is 0.
    rfc_ub = [0] * (2 * M)
    for d in range(3, 2 * M):
        acc = 0
        start_a = 3 if d <= M else 2
        for a in range(start_a, d):
            b = d - a + 1
            prod = fp_mul_hi(inv_t_hi[a], yot_hi[b], S)
            if a == 3 and d >= 4 and b < M and z_q[b] > 0:
                prod = fp_mul_hi(prod, harm_inv_hi[b], S)
            acc += prod
        rfc_ub[d] = fp_mul_hi(t_hi_fp[d], acc, S)

    # Rigorous upper bound cost_ub[d] >= cost(d) for d = 2..2M-1
    cost_ub = [0] * (2 * M)
    for d in range(2, 2 * M):
        base_q = (K_q * C_q / get_y(d)) * Q(d * d) + t_q[3] * triple_nbr_q(d)
        cost_ub[d] = q_to_fp_hi(base_q, S) + (rfc_ub[d] if d >= 3 else 0)

    # Rigorous exact deg_loss(d) (exact rational!) for d = 2..2M-1
    def deg_loss_q(d: int) -> Q:
        ad = a_q[d]
        g = gamma_q(d)
        kap = kappa_q(d)
        oma = Q(1) - ad
        if d == 2:
            b1 = Q(16) * g * g / oma - Q(12) - Q(4) * kap
            b2 = Q(64) * g * g / (Q(3) * oma) - Q(20) - Q(8) * kap
            return max(b1, b2) + Q(2)
        L1 = Q(4 * d * d) + Q(8 * d * (d - 2), 3 * (d - 1))
        P1 = Q(2 * d * d + 2 * d) + Q(8 * d * (d - 2), 3 * (d - 1))
        low_ref = Q(4) + Q(8 * (d - 2), 3 * (d - 1))
        L2 = Q(4 * d * d) + Q(8 * d, 3)
        P2 = Q(2 * d * d + 6 * d)
        b1 = g * g * L1 / oma - P1 - kap * low_ref
        b2 = g * g * L2 / oma - P2 - Q(8) * kap
        return max(b1, b2) + Q(d)

    # Check coefficient(d) >= c for ALL finite degrees d = 5..2M-1
    c_fp_hi = q_to_fp_hi(c_q, S)
    min_coeff_gap_fp = 10**60
    for d in range(5, 2 * M):
        inc_q = K_q * (get_t(d - 1) / get_t(d)) * a_q[d - 1] * Q(d * d)
        inc_minus_dl_q = inc_q - deg_loss_q(d) - Q(1)
        coeff_lb_fp = q_to_fp_lo(inc_minus_dl_q, S) - cost_ub[d]
        gap = coeff_lb_fp - c_fp_hi
        require(gap >= 0, f"coefficient_lower failed at d={d}: gap={gap}")
        if gap < min_coeff_gap_fp:
            min_coeff_gap_fp = gap

    # Check INFINITE TAIL d >= 2M analytically via PositiveEnergyWeightTailPrefix.firstCost_tail!
    # First require alpha(2M-1) >= alpha_tail so incoming(2M) >= K * alpha_tail * (2M)^2
    require(a_q[2 * M - 1] >= a_tail_q, "alpha(2M-1) < alpha_tail breaks tail handoff at d=2M")
    # Compute rigorous upper bound F0_ub >= F0 where
    #   F0 = sum_{b=2}^{M-1} y(b)/t(b) + sum_{a=2}^{M-1} yTail/t(a) - (2M-2)*(yTail/tTail)
    # Using outward integer arithmetic at scale S:
    sum_yot_hi = sum(yot_hi[b] for b in range(2, M))
    sum_invt_hi = sum(inv_t_hi[a] for a in range(2, M))
    yt_over_tt_q = y_tail_q / t_tail_q
    F0_ub_fp = sum_yot_hi + fp_mul_hi(q_to_fp_hi(y_tail_q, S), sum_invt_hi, S) - q_to_fp_lo(Q(2 * M - 2) * yt_over_tt_q, S)

    # Exact rational Q2 and Q1 (see README derivation: for all d >= 2M,
    #   coeff(d) - c >= Q2 * d^2 - Q1 * d - (F0 + 1 + c)):
    oma_t = Q(1) - a_tail_q
    Q2_q = K_q * a_tail_q - (Q(4) / oma_t - Q(2)) - (K_q * C_q / y_tail_q)
    Q1_q = Q(8, 3) / oma_t - Q(14, 3) + Q(1) + yt_over_tt_q
    Q0_ub_fp = F0_ub_fp + S + q_to_fp_hi(c_q, S)
    d0 = 2 * M
    require(Q2_q > 0, f"tail Q2 <= 0: {Q2_q}")
    # Global quadratic minimum over all real d: Q2*d^2 - Q1*d - Q0 >= -Q0 - Q1^2/(4*Q2).
    # Using upper bound Q0_ub_fp >= S*Q0 and upper bound on Q1^2/(4*Q2), certifying
    #   tail_global_min_lb_fp = (-Q0_ub_fp) - ceil(S * Q1^2 / (4 * Q2)) > 0
    # proves Q2*d^2 - Q1*d - Q0 > 0 for EVERY real d (hence every integer d >= 2M)!
    vertex_drop_ub_fp = q_to_fp_hi((Q1_q * Q1_q) / (Q(4) * Q2_q), S)
    tail_at_d0_lb_fp = (-Q0_ub_fp) - vertex_drop_ub_fp
    require(tail_at_d0_lb_fp > 0, f"tail global quadratic min failed: {tail_at_d0_lb_fp}")

    # Check head_nonneg, fourth_nonneg, and strict head_margin (using exact upper bounds for head, -c3, -c4)!
    # head = deg_loss(2) + 1 + cost(2) <= head_ub
    # c - coeff(3) = c - incoming(3) + deg_loss(3) + 1 + cost(3) <= c_minus_c3_ub
    # c - coeff(4) = c - incoming(4) + deg_loss(4) + 1 + cost(4) <= c_minus_c4_ub
    # Note: we also need head_nonneg (0 <= c + head) and fourth_nonneg (0 <= quarticCoeff).
    # For c + head >= 0: since cost(2) >= 0, c + deg_loss(2) + 1 >= 0 is even stronger!
    head_lb_q = c_q + deg_loss_q(2) + Q(1)
    require(head_lb_q >= 0, "head_nonneg failed")
    c4_no_cost_q = K_q * (t_q[3] / t_q[4]) * a_q[3] * Q(16) - deg_loss_q(4) - Q(1)
    # Since cost(4) >= 0, coeff(4) <= c4_no_cost_q, so c - coeff(4) >= c - c4_no_cost_q!
    require(c_q - c4_no_cost_q >= 0, "fourth_nonneg failed")

    # Rigorous upper bounds (at scale S):
    c_plus_head_ub_fp = q_to_fp_hi(c_q + deg_loss_q(2) + Q(1), S) + cost_ub[2]
    inc3_q = K_q * (t_q[2] / t_q[3]) * a_q[2] * Q(9)
    inc4_q = K_q * (t_q[3] / t_q[4]) * a_q[3] * Q(16)
    c_minus_c3_ub_fp = q_to_fp_hi(c_q - inc3_q + deg_loss_q(3) + Q(1), S) + cost_ub[3]
    c_minus_c4_ub_fp = q_to_fp_hi(c_q - inc4_q + deg_loss_q(4) + Q(1), S) + cost_ub[4]
    require(c_minus_c3_ub_fp >= 0 and c_minus_c4_ub_fp >= 0, "unexpected negative head deficit")

    # Also need lower bound on quarticCoefficient for max(cub - qua*A, 0)!
    # Since max(cub - qua*A, 0)*(H/36) + qua*B is increasing in cub, and as a function of qua
    # has slope B - A*(H/36) when cub > qua*A and slope B > 0 when cub <= qua*A:
    # Check B - A*(H/36) > 0! If B_sup - A_sup*(H_raw/36) > 0, then headBound is STRICTLY INCREASING
    # in BOTH cub_c AND qua_c, so substituting upper bounds cub_ub and qua_ub is 100% rigorous!
    slope_qua_q = B_sup - A_sup * (H_raw / Q(36))
    require(slope_qua_q > 0, "headBound monotonicity in quarticCoefficient requires B > A*H/36")

    # Wait: careful! Even when B > A*H/36, check piecewise derivative:
    #   f(cub, qua) = max(cub - qua*A, 0)*(H/36) + qua*B
    #               = max(cub*(H/36) + qua*(B - A*H/36), qua*B).
    # Both arguments of max() have POSITIVE coefficients on cub (>=0) and qua (>0)!
    # Therefore f(cub, qua) is monotonically nondecreasing in BOTH cub and qua!
    cub_ub_fp = fp_mul_hi(c_minus_c3_ub_fp, q_to_fp_hi(t_q[3] / (K_q ** 3), S), S)
    qua_ub_fp = fp_mul_hi(c_minus_c4_ub_fp, q_to_fp_hi(t_q[4] / (K_q ** 4), S), S)
    branch1_ub_fp = (
        fp_mul_hi(cub_ub_fp, q_to_fp_hi(H_raw / Q(36), S), S)
        + fp_mul_hi(qua_ub_fp, q_to_fp_hi(slope_qua_q, S), S)
    )
    branch2_ub_fp = fp_mul_hi(qua_ub_fp, q_to_fp_hi(B_sup, S), S)
    hb34_ub_fp = branch1_ub_fp if branch1_ub_fp >= branch2_ub_fp else branch2_ub_fp
    term2_ub_fp = fp_mul_hi(c_plus_head_ub_fp, q_to_fp_hi(Q(2) * t_q[2] / (K_q * K_q), S), S)
    head_bound_ub_fp = term2_ub_fp + hb34_ub_fp
    rhs_budget_lb_fp = q_to_fp_lo(c_q * C_q, S)
    head_margin_fp = rhs_budget_lb_fp - head_bound_ub_fp
    require(head_margin_fp > 0, f"head_margin failed: margin_fp={head_margin_fp}")

    # ==========================================================================
    # EXACT RATIONAL 2-VARIABLE SOS BELLMAN VERIFICATION (ExactQuadraticCapBellman)
    # ==========================================================================
    bell = p2["bellman"]
    N_stages = bell["N_stages"]
    require(isinstance(N_stages, int) and N_stages >= M - 2, "N_stages must be >= M - 2 so tail weight is constant tTail")
    q_bound = q_of(bell["q"])
    lines_raw = bell["lines"]
    mus_raw = bell["mus"]
    require(len(lines_raw) == N_stages + 1, "bellman lines length mismatch")
    require(len(mus_raw) == N_stages, "bellman mus length mismatch")

    lines = [(q_of(pair[0]), q_of(pair[1])) for pair in lines_raw]
    mus = [q_of(m) for m in mus_raw]
    require(lines[N_stages] == (t_tail_q, -t_tail_q), "terminal Bellman line must be (tTail, -tTail)")

    A2_q = Q(2) / (K_q * K_q)
    for i in range(N_stages):
        w_i = get_t(i + 2)
        a_c, b_c = lines[i]
        a_n, b_n = lines[i + 1]
        mu_i = mus[i]
        require(a_c >= 0 and a_n > 0, f"Bellman negative slope at stage {i}")
        require(a_c + b_c <= 0, f"Bellman line({i}).eval(1) > 0")
        require(mu_i >= 0, f"Bellman negative mu at stage {i}")
        if mu_i == 0:
            # Stay/interior SOS identity:
            #   w_i*(r-s) + s*(a_n*s + b_n) - (a_c*r + b_c)
            #   = (w_i - a_c)*(r - s) + a_n*s^2 + (b_n - a_c)*s - b_c >= 0
            # Valid for all r >= s whenever 0 <= a_c <= w_i and 4*a_n*(-b_c) >= (b_n - a_c)^2!
            require(a_c <= w_i, f"Bellman mu=0 requires a_c <= w_i at stage {i}")
            require(Q(4) * a_n * (-b_c) >= (b_n - a_c) ** 2, f"Bellman mu=0 discriminant failed at stage {i}")
        else:
            # Exact quadratic-cap SOS identity:
            #   w_i*(r-s) + s*(a_n*s + b_n) - (a_c*r + b_c) - mu_i*(r*s - r^2 + A2)
            #   = mu_i*r^2 - mu_i*r*s + a_n*s^2 + (w_i - a_c)*r + (b_n - w_i)*s + (-b_c - mu_i*A2) >= 0
            # Global PSD on R^2 iff Delta = mu_i*(4*a_n - mu_i) > 0 and
            #   Delta*(-b_c - mu_i*A2) >= a_n*lr^2 + mu_i*lr*ls + mu_i*ls^2!
            Delta = mu_i * (Q(4) * a_n - mu_i)
            require(Delta > 0, f"Bellman PSD Delta <= 0 at stage {i}")
            lr = w_i - a_c
            ls = b_n - w_i
            c0 = -b_c - mu_i * A2_q
            require(
                Delta * c0 >= a_n * lr * lr + mu_i * lr * ls + mu_i * ls * ls,
                f"Bellman 3x3 PSD condition failed at stage {i}",
            )

    # Initial bound check: for any unit f with Z_1 > q_bound >= 1,
    # Z_1 * max(0, a_0*Z_1 + b_0) > q_bound * (a_0*q_bound + b_0) > C_q, contradicting budget <= C_q!
    a0, b0 = lines[0]
    require(q_bound >= Q(1), "Bellman q must be >= 1")
    require(a0 * q_bound + b0 > 0, "Bellman a0*q + b0 <= 0")
    require(q_bound * (a0 * q_bound + b0) > C_q, "Bellman initial contradiction q*(a0*q+b0) > C failed")

    cp_iso_ub = Q(1) + K_q * q_bound
    return {
        "M": M,
        "K": fmt_q(K_q, 8),
        "C": fmt_q(C_q, 8),
        "min_finite_coeff_gap": fmt_fp(min_coeff_gap_fp, S, 8),
        "tail_at_2M_lb": fmt_fp(tail_at_d0_lb_fp, S, 6),
        "head_margin": fmt_fp(head_margin_fp, S, 8),
        "N_stages": N_stages,
        "q": fmt_q(q_bound, 10),
        "C_P_iso_ub_q": cp_iso_ub,
        "C_P_iso_ub_str": fmt_q_hi(cp_iso_ub, 12),
    }


# ==============================================================================
# PILLAR 3: BAKRY-LEDOUX SPECTRAL-WEIGHTED BUSER TRANSFER VERIFIER
# ==============================================================================
def iv_exp_neg_q(x: Q) -> tuple[int, int]:
    """Rigorous outward-rounded enclosure [lo, hi] (at SCALE_B) of exp(-x) for x >= 0.

    For x >= 90: e^3 > 1 + 3 + 9/2 + 27/6 + 81/24 + 243/120 + 729/720 = 601/30 > 20,
    so e^90 = (e^3)^30 > 20^30 = 1073741824 * 10^30 > 10^39 > SCALE_B = 10^36,
    hence 0 < exp(-x) <= exp(-90) < 1/SCALE_B, certifying [0, 1].
    """
    require(x >= 0, "iv_exp_neg_q negative x")
    if x == 0:
        return SCALE_B, SCALE_B
    if x >= Q(90):
        return 0, 1
    p = x.numerator
    q = x.denominator
    m = 0
    while (p << 1) > q:
        q <<= 1
        m += 1
    term_lo = S_INT_B
    term_hi = S_INT_B
    sum_lo = S_INT_B
    sum_hi = S_INT_B
    sum_lo_35 = 0
    for k in range(1, 37):
        qk = q * k
        term_lo = (term_lo * p) // qk
        term_hi = -((-(term_hi * p)) // qk)
        if k & 1:
            sum_lo -= term_hi
            sum_hi -= term_lo
            if k == 35:
                sum_lo_35 = sum_lo
        else:
            sum_lo += term_lo
            sum_hi += term_hi
    require(sum_lo_35 > 0 and sum_lo_35 <= sum_hi, "exp Taylor bracket invalid")
    lo = sum_lo_35 // GUARD_B
    hi = -((-sum_hi) // GUARD_B)
    for _ in range(m):
        lo = (lo * lo) // SCALE_B
        hi = -((-(hi * hi)) // SCALE_B)
    return lo, hi


def pi_enclosure_q() -> tuple[Q, Q]:
    """Exact rational Machin enclosure pi/4 = 4*arctan(1/5) - arctan(1/239)."""
    def arctan_inv(n: int, pairs: int) -> tuple[Q, Q]:
        # Alternating series sum_{j=0}^{2*pairs-1} (-1)^j / ((2j+1) * n^(2j+1))
        # Partial sum ending at odd j is lower bound; ending at even j is upper bound.
        s = Q(0)
        n_sq = n * n
        p = n
        for j in range(2 * pairs):
            term = Q(1, (2 * j + 1) * p)
            if j & 1:
                s -= term
            else:
                s += term
            p *= n_sq
        lo = s
        hi = s + Q(1, (4 * pairs + 1) * p)
        return lo, hi

    a5_lo, a5_hi = arctan_inv(5, 16)
    a239_lo, a239_hi = arctan_inv(239, 6)
    pi_lo = Q(16) * a5_lo - Q(4) * a239_hi
    pi_hi = Q(16) * a5_hi - Q(4) * a239_lo
    require(pi_lo < pi_hi, "Machin pi enclosure inverted")
    return pi_lo, pi_hi


def verify_pillar3(p3: dict) -> dict:
    require(20 ** 30 > SCALE_B, "exp(-90) cutoff soundness check failed")
    a_q = q_of(p3["a"])
    w0_q = q_of(p3["w0"])
    u_tail = p3["u_tail"]
    atoms_raw = p3["atoms"]
    require(a_q > 0 and w0_q > 1, "Buser requires a > 0 and w0 > 1")
    require(isinstance(u_tail, int) and u_tail > 1, "Buser u_tail must be int > 1")
    require(isinstance(atoms_raw, list) and len(atoms_raw) >= 1, "Buser atoms non-empty")

    atoms: list[tuple[Q, Q]] = []
    for row in atoms_raw:
        require(len(row) == 4, "bad Buser atom")
        sk = Q(row[0], row[1])
        ck = Q(row[2], row[3])
        require(sk > 0 and ck > 0, "Buser atom must have s_k > 0, c_k > 0")
        atoms.append((sk, ck))

    # 1. Exact tail u >= u_tail: w0 * (1 - exp(-a * u_tail)) > 1
    _, exp_tail_hi = iv_exp_neg_q(a_q * Q(u_tail))
    w0_lo = q_to_fp_lo(w0_q, SCALE_B)
    tail_lb = (w0_lo * (SCALE_B - exp_tail_hi)) // SCALE_B
    require(tail_lb > SCALE_B, f"Buser tail check failed: tail_lb={tail_lb}")

    # 2. Complete gap-free adaptive secant-curvature bisection of [1, u_tail] (Lemma 4.2 of [Iqb2026r])
    # Precompute integer fixed-point enclosures of c_k and c_k * s_k for fast inner loop
    c_lo = [q_to_fp_lo(ck, SCALE_B) for _, ck in atoms]
    cs_hi = [q_to_fp_hi(ck * sk, SCALE_B) for sk, ck in atoms]

    def phi_point_lb(u: Q) -> int:
        _, e_au_hi = iv_exp_neg_q(a_q * u)
        tot = (w0_lo * (SCALE_B - e_au_hi)) // SCALE_B
        u_lo = q_to_fp_lo(u, SCALE_B)
        for idx, (sk, _) in enumerate(atoms):
            e_su_lo, _ = iv_exp_neg_q(sk * u)
            cu_lo = (c_lo[idx] * u_lo) // SCALE_B
            tot += (cu_lo * e_su_lo) // SCALE_B
        return tot

    def curvature_ub(uL: Q, uR: Q) -> int:
        # M(L, R) = sum_{s_k * R > 2} c_k * s_k * (s_k * R - 2) * exp(-s_k * L)
        tot = 0
        for idx, (sk, _) in enumerate(atoms):
            sr_minus_2 = sk * uR - Q(2)
            if sr_minus_2 > 0:
                _, e_sl_hi = iv_exp_neg_q(sk * uL)
                sr_hi = q_to_fp_hi(sr_minus_2, SCALE_B)
                t1 = -((-(cs_hi[idx] * sr_hi)) // SCALE_B)
                tot += -((-(t1 * e_sl_hi)) // SCALE_B)
        return tot

    # Build initial geometric-like coarse rational seed grid on [1, u_tail] so bisection is super fast
    seed_pts = [Q(1)]
    cur = 1
    while cur < u_tail:
        nxt = cur + max(1, cur // 4)
        if nxt >= u_tail:
            seed_pts.append(Q(u_tail))
            break
        seed_pts.append(Q(nxt))
        cur = nxt

    point_cache: dict[Q, int] = {}

    def get_phi_lb(u: Q) -> int:
        v = point_cache.get(u)
        if v is None:
            v = phi_point_lb(u)
            point_cache[u] = v
        return v

    stack: list[tuple[Q, Q, int]] = []
    for j in range(len(seed_pts) - 1, 0, -1):
        stack.append((seed_pts[j - 1], seed_pts[j], 0))

    leaves = 0
    min_phi_lb = 10**60
    covered_right = Q(1)
    while stack:
        uL, uR, depth = stack.pop()
        require(uL == covered_right, "gap in Buser interval coverage")
        vL = get_phi_lb(uL)
        vR = get_phi_lb(uR)
        v_min = vL if vL <= vR else vR
        if v_min <= SCALE_B:
            raise ValueError(f"Buser Phi_w <= 1 at endpoint in [{uL}, {uR}]")
        M_ub = curvature_ub(uL, uR)
        width_q = uR - uL
        w_sq_over_8_hi = q_to_fp_hi((width_q * width_q) / Q(8), SCALE_B)
        pen_hi = -((-(M_ub * w_sq_over_8_hi)) // SCALE_B)
        sec_lb = v_min - pen_hi
        if sec_lb > SCALE_B:
            leaves += 1
            covered_right = uR
            if sec_lb < min_phi_lb:
                min_phi_lb = sec_lb
        else:
            require(depth < 40, f"Buser bisection exceeded max depth at [{uL}, {uR}]")
            mid = (uL + uR) / Q(2)
            stack.append((mid, uR, depth + 1))
            stack.append((uL, mid, depth + 1))
    require(covered_right == Q(u_tail), "Buser coverage did not reach u_tail")

    # 3. Exact I(w) upper bound via verified integer squaring at SCALE_12 (10^24)
    S = SCALE_12
    _, sqrt_a_hi = sqrt_q_enclosure(a_q, S)
    I_ub_q = Q(2) * w0_q * Q(sqrt_a_hi, S)
    for sk, ck in atoms:
        _, inv_sqrt_sk_hi = sqrt_q_enclosure(Q(1) / sk, S)
        I_ub_q += ck * Q(inv_sqrt_sk_hi, S)

    pi_lo, pi_hi = pi_enclosure_q()
    C_buser_ub_q = (I_ub_q * I_ub_q) / pi_lo
    return {
        "K_atoms": len(atoms),
        "u_tail": u_tail,
        "leaves": leaves,
        "tail_lb": fmt_fp(tail_lb, SCALE_B, 12),
        "min_phi_lb": fmt_fp(min_phi_lb, SCALE_B, 12),
        "I_ub_q": I_ub_q,
        "I_ub_str": fmt_q_hi(I_ub_q, 12),
        "pi_lo_str": fmt_q(pi_lo, 15),
        "pi_hi_str": fmt_q_hi(pi_hi, 15),
        "C_buser_ub_q": C_buser_ub_q,
        "C_buser_ub_str": fmt_q_hi(C_buser_ub_q, 12),
    }


def check_headline(r2: dict, r3: dict, target_c20c: Q) -> int:
    c20c_sq_ub_q = r3["C_buser_ub_q"] * r2["C_P_iso_ub_q"]
    require(
        c20c_sq_ub_q < target_c20c * target_c20c,
        f"Headline C_20c target {target_c20c} not strictly certified",
    )
    _, c20c_ub_fp = sqrt_q_enclosure(c20c_sq_ub_q, SCALE_12)
    return c20c_ub_fp


def verify_full(cert: dict, target_c20c: Q) -> tuple[dict, dict, dict, dict]:
    r1 = verify_pillar1(cert["pillar1_concave_quartic_barrier"])
    r2 = verify_pillar2(cert["pillar2_poincare_m200"], r1["H_raw"], r1["A_support"], r1["B_support"])
    r3 = verify_pillar3(cert["pillar3_buser_spectral"])
    c20c_ub_fp = check_headline(r2, r3, target_c20c)

    # Also compute standalone Buser corollaries against Zhao KLS14, Du2026-20c, and BK2026
    zhao_cp = Q(13810833, 1000000)
    du_cp = Q(29619, 2000)
    bk_cp = Q(25)
    _, c20c_zhao_fp = sqrt_q_enclosure(r3["C_buser_ub_q"] * zhao_cp, SCALE_12)
    _, c20c_du_fp = sqrt_q_enclosure(r3["C_buser_ub_q"] * du_cp, SCALE_12)
    _, c20c_bk_fp = sqrt_q_enclosure(r3["C_buser_ub_q"] * bk_cp, SCALE_12)

    summary = {
        "pillar1": {k: v for k, v in r1.items() if not isinstance(v, Q)},
        "pillar1_A_support": fmt_q(r1["A_support"], 8),
        "pillar1_B_support": fmt_q(r1["B_support"], 8),
        "pillar2": {k: v for k, v in r2.items() if not isinstance(v, Q)},
        "pillar3": {k: v for k, v in r3.items() if not isinstance(v, Q)},
        "C_20c_headline_ub": fmt_fp_hi(c20c_ub_fp, SCALE_12, 12),
        "C_20c_target_str": f"{target_c20c.numerator}/{target_c20c.denominator}",
        "corollaries": {
            "with_Zhao_KLS14": fmt_fp_hi(c20c_zhao_fp, SCALE_12, 12),
            "with_Du2026_20c": fmt_fp_hi(c20c_du_fp, SCALE_12, 12),
            "with_BK2026": fmt_fp_hi(c20c_bk_fp, SCALE_12, 12),
        },
    }
    return summary, r1, r2, r3


def run_negative_controls(cert: dict, r1: dict, r2: dict, r3: dict) -> tuple[int, list[str]]:
    """Run 10 planted-error mutations spanning all 3 pillars; every single one MUST fail."""
    def nc1_weaken_J(c: dict) -> None:
        c["pillar1_concave_quartic_barrier"]["J"] -= 2000

    def nc2_barrier_gap(c: dict) -> None:
        del c["pillar1_concave_quartic_barrier"]["intervals"][10]

    def nc3_barrier_alpha_lt_half(c: dict) -> None:
        c["pillar1_concave_quartic_barrier"]["intervals"][-1][3] = 4999

    def nc4_tamper_B_support(c: dict) -> None:
        c["pillar1_concave_quartic_barrier"]["B_support"][0] -= 1

    def nc5_tighten_K(c: dict) -> None:
        n, d = c["pillar2_poincare_m200"]["K"]
        c["pillar2_poincare_m200"]["K"] = [n - d // 100, d]

    def nc6_overtight_bellman_q(c: dict) -> None:
        n, d = c["pillar2_poincare_m200"]["bellman"]["q"]
        c["pillar2_poincare_m200"]["bellman"]["q"] = [n - d // 1000, d]

    def nc7_tamper_bellman_stage(c: dict) -> None:
        b_pair = c["pillar2_poincare_m200"]["bellman"]["lines"][10][1]
        b_pair[0] += b_pair[1] // 1000

    def nc8_corrupt_buser_atom(c: dict) -> None:
        # Reduce weight of largest-s atom (active at u=1) so Phi_w(1) < 1 fails immediately
        c["pillar3_buser_spectral"]["atoms"][-1][2] = (c["pillar3_buser_spectral"]["atoms"][-1][2] * 9) // 10

    def nc9_insufficient_buser_tail(c: dict) -> None:
        c["pillar3_buser_spectral"]["u_tail"] //= 2

    cases = [
        ("NC1_pillar1_weaken_J", nc1_weaken_J),
        ("NC2_pillar1_partition_gap", nc2_barrier_gap),
        ("NC3_pillar1_alpha_lt_half", nc3_barrier_alpha_lt_half),
        ("NC4_pillar1_tampered_B_support", nc4_tamper_B_support),
        ("NC5_pillar2_overtight_K", nc5_tighten_K),
        ("NC6_pillar2_overtight_bellman_q", nc6_overtight_bellman_q),
        ("NC7_pillar2_tampered_bellman_SOS", nc7_tamper_bellman_stage),
        ("NC8_pillar3_corrupted_spectral_atom", nc8_corrupt_buser_atom),
        ("NC9_pillar3_insufficient_u_tail", nc9_insufficient_buser_tail),
    ]

    refused: list[str] = []
    for name, mutator in cases:
        mut = copy.deepcopy(cert)
        mutator(mut)
        failed = False
        try:
            if name.startswith("NC1") or name.startswith("NC2") or name.startswith("NC3") or name.startswith("NC4"):
                verify_pillar1(mut["pillar1_concave_quartic_barrier"])
            elif name.startswith("NC5") or name.startswith("NC6") or name.startswith("NC7"):
                verify_pillar2(mut["pillar2_poincare_m200"], r1["H_raw"], r1["A_support"], r1["B_support"])
            else:
                verify_pillar3(mut["pillar3_buser_spectral"])
        except ValueError:
            failed = True
        require(failed, f"NEGATIVE CONTROL FAILED TO REJECT: {name}")
        refused.append(name)

    # NC10: overtight headline target C_20c < 5.89201 must fail!
    failed_10 = False
    try:
        check_headline(r2, r3, Q(589201, 100000))
    except ValueError:
        failed_10 = True
    require(failed_10, "NEGATIVE CONTROL FAILED TO REJECT: NC10_overtight_headline_target")
    refused.append("NC10_overtight_headline_target")

    return len(refused), refused


def main() -> None:
    t0 = time.perf_counter_ns()
    ast_report = self_ast_audit()
    cert_path = pathlib.Path(__file__).resolve().parent / "cert_c20c_v3.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    # Certify headline target C_20c < 5.892013 (5892013 / 1000000)
    target = Q(5892013, 1000000)
    result, r1, r2, r3 = verify_full(cert, target)
    nc_count, nc_names = run_negative_controls(cert, r1, r2, r3)
    elapsed_ns = time.perf_counter_ns() - t0
    elapsed_ms = elapsed_ns // 1000000

    report = {
        "status": "CERTIFIED_PASS",
        "python": platform.python_version(),
        "machine": platform.machine(),
        "ast_audit": ast_report,
        "result": result,
        "negative_controls_refused": nc_count,
        "negative_controls": nc_names,
        "runtime_ms": elapsed_ms,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
