#!/usr/bin/env python3
"""
Exact zero-float, zero-assert, pure-stdlib verifier for the world-record lower bound:
    C_30a = lim_{n -> inf} |Av_n(1324)|^{1/n} >= 21489 / 2000 = 10.7445

Mathematical architecture:
  1. Descending Av(213)/Av(132) plane-forest staircase & Harris matrix [Gu2026].
  2. NEW Right-Spine Transfer Lemma: improves Gu's Lemma 10.2 leaf-addition factor
     from Phi(t) = 1/(1 - kappa(t)) to the sharp factor Psi(t) = (1 - kappa(t))/(1 - 2*kappa(t)),
     certified in exact rational arithmetic via t > mu*(mu - 1)/(2*mu - 1)^2.
  3. Exact pure-Fraction enumeration of all 197 plane forests of size |L| <= 6.
  4. 774 six-point rational moment-LP certificates (m = 6..134) with exact all-j
     monotone-ratio tail domination and one-line geometric tail contraction (m >= 135).
  5. Global discriminant identity Disc(P_s) = (1 - 2s)^3 (9 - 2s) / (16 s^2) > 0,
     exact rational quadratic root brackets for 6 exponentials, exact odd-power
     rational log-series bounds, and strict positive contradiction margin.
"""

import ast
import copy
import hashlib
import json
import os
import sys
import time
from fractions import Fraction


class VerificationError(Exception):
    """Raised whenever any exact mathematical invariant or check fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def fdiv(a, b):
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    require(fb != 0, "Division by zero in fdiv")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def fr(pair):
    require(
        isinstance(pair, list) and len(pair) == 2
        and isinstance(pair[0], int) and isinstance(pair[1], int)
        and not isinstance(pair[0], bool) and not isinstance(pair[1], bool)
        and pair[1] > 0,
        f"Invalid rational pair: {pair}",
    )
    return Fraction(pair[0], pair[1])


def fpow_int(base, exp):
    require(isinstance(exp, int) and exp >= 0, f"Invalid exponent: {exp}")
    res = Fraction(1, 1)
    b = base if isinstance(base, Fraction) else Fraction(base, 1)
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e >>= 1
    return res


def frac_to_dec(val, digits=10):
    sign = "-" if val < 0 else ""
    av = -val if val < 0 else val
    scale = 10 ** digits
    scaled = (av.numerator * scale) // av.denominator
    int_part = scaled // scale
    frac_part = scaled % scale
    return f"{sign}{int_part}.{str(frac_part).zfill(digits)}"


def ceil_to_den(val, den):
    num = (val.numerator * den + val.denominator - 1) // val.denominator
    return Fraction(num, den)


def rat_log1p_upper(u, terms=6):
    """
    Exact rational upper bound on log(1 + u) for u >= 0.
    With t = u / (2 + u) in [0, 1):
      log(1 + u) = 2 * sum_{i=0}^{inf} t^{2i+1} / (2i + 1)
                 < 2 * sum_{i=0}^{terms-1} t^{2i+1} / (2i + 1)
                   + 2 * t^{2*terms+1} / ((2*terms + 1) * (1 - t^2)).
    """
    require(u >= 0, "rat_log1p_upper requires u >= 0")
    if u == 0:
        return Fraction(0, 1)
    t = fdiv(u, 2 + u)
    t2 = t * t
    acc = Fraction(0, 1)
    tp = t
    for i in range(terms):
        acc += fdiv(2 * tp, 2 * i + 1)
        tp = tp * t2
    rem = fdiv(2 * tp, (2 * terms + 1) * (1 - t2))
    return acc + rem


def rat_log_lower(x_val, terms=6):
    """
    Exact rational lower bound on log(x_val) for x_val >= 1.
    Truncating the all-positive series 2 * sum_{i>=0} t^{2i+1}/(2i+1)
    at t = (x_val - 1)/(x_val + 1) gives a strict lower bound for x_val > 1.
    """
    require(x_val >= 1, "rat_log_lower requires x_val >= 1")
    if x_val == 1:
        return Fraction(0, 1)
    u = x_val - 1
    t = fdiv(u, 2 + u)
    t2 = t * t
    acc = Fraction(0, 1)
    tp = t
    for i in range(terms):
        acc += fdiv(2 * tp, 2 * i + 1)
        tp = tp * t2
    return acc


def run_ast_self_audit(script_path):
    """Verify ZERO float literals, ZERO float() calls, ZERO ast.Assert nodes."""
    with open(script_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=script_path)
    float_literals = 0
    float_calls = 0
    assert_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Assert):
            assert_nodes += 1
    require(float_literals == 0, f"AST audit failed: found {float_literals} float literals")
    require(float_calls == 0, f"AST audit failed: found {float_calls} float() calls")
    require(assert_nodes == 0, f"AST audit failed: found {assert_nodes} ast.Assert nodes")
    return {
        "float_literals": float_literals,
        "float_calls": float_calls,
        "assert_nodes": assert_nodes,
    }


def verify_right_spine_sanity():
    """
    Independent exact-integer combinatorial sanity check of the Right-Spine Transfer Lemma:
    verifies W_{S+}(r_t) >= B_t(r_t) * W_S(r_t) where B_t(r_t) = (1 - q)/(1 - 2q)
    for all plane forests |S| <= 4 and all leaf additions S -> S+ at exact rational q = 1/10.
    """
    q_test = Fraction(1, 10)
    r_test = fdiv(1, 1 - q_test)
    Br_test = fdiv(1 - q_test, 1 - 2 * q_test)
    qb = q_test * Br_test
    deg = 6
    B_ser = [Br_test * fpow_int(qb, d) for d in range(deg + 1)]

    def mul_ser(sa, sb):
        out = [Fraction(0, 1)] * (deg + 1)
        for i in range(deg + 1):
            ai = sa[i]
            if ai == 0:
                continue
            for j in range(deg + 1 - i):
                out[i + j] += ai * sb[j]
        return out

    def apply_R(ser):
        inner = [Fraction(0, 1)] * (deg + 1)
        for d in range(deg + 1):
            val = ser[d]
            if d + 1 <= deg:
                val += (r_test - 1) * r_test * ser[d + 1]
            if d >= 1:
                val += (r_test - 1) * ser[d]
            inner[d] = val
        return mul_ser(B_ser, inner)

    memo_W = {}

    def eval_W(forest):
        if forest in memo_W:
            return memo_W[forest]
        if not forest:
            res = [Fraction(1, 1)] + [Fraction(0, 1)] * deg
        else:
            res = mul_ser(apply_R(eval_W(forest[:-1])), eval_W(forest[-1]))
        memo_W[forest] = res
        return res

    def gen_forests(n):
        if n == 0:
            return [()]
        out = []
        for k in range(1, n + 1):
            for ch in gen_forests(k - 1):
                for rest in gen_forests(n - k):
                    out.append((ch,) + rest)
        return out

    def leaf_additions(forest):
        out = set()
        for i in range(len(forest) + 1):
            out.add(forest[:i] + ((),) + forest[i:])
        for i, tr in enumerate(forest):
            for tr2 in leaf_additions(tr):
                out.add(forest[:i] + (tr2,) + forest[i + 1:])
        return sorted(out)

    pairs_checked = 0
    equality_witnessed = False
    for n in range(5):
        for f in gen_forests(n):
            wf = eval_W(f)[0]
            for f2 in leaf_additions(f):
                wf2 = eval_W(f2)[0]
                require(wf2 >= Br_test * wf, f"Right-spine inequality failed at {f} -> {f2}")
                if wf2 == Br_test * wf:
                    equality_witnessed = True
                pairs_checked += 1
    require(equality_witnessed, "Expected sharpness equality witness for Right-Spine Lemma")
    return pairs_checked


def _exact_small_WL_frac(q_rat, r_rat, pts, v_rat, max_m):
    """Exact Fraction enumeration of W_L(s_k) / W_L(v) over ALL plane forests |L| <= max_m."""
    Bv = fdiv(1, 1 - q_rat * v_rat)
    Bs = [fdiv(1, 1 - q_rat * s) for s in pts]
    Br = Bs[0]
    c = fdiv((r_rat - 1) * v_rat, v_rat - r_rat)
    cs = [Fraction(0, 1)] + [fdiv((r_rat - 1) * s, s - r_rat) for s in pts[1:]]
    qb = q_rat * Br
    B_ser = [Br * fpow_int(qb, d) for d in range(max_m + 1)]
    Kp = len(pts)

    def mul_ser(sa, sb, deg):
        out = [Fraction(0, 1)] * (deg + 1)
        for i in range(deg + 1):
            ai = sa[i]
            if ai == 0:
                continue
            for j in range(deg + 1 - i):
                out[i + j] += ai * sb[j]
        return out

    def apply_R(node, deg):
        fv, fpts, ser = node
        f0 = ser[0]
        gv = Bv * (fv + c * (fv - f0))
        gpts = [Fraction(0, 1)] + [Bs[k] * (fpts[k] + cs[k] * (fpts[k] - f0)) for k in range(1, Kp)]
        inner = [Fraction(0, 1)] * (deg + 1)
        for d in range(deg + 1):
            val = ser[d]
            if d + 1 < len(ser):
                val += (r_rat - 1) * r_rat * ser[d + 1]
            if d >= 1 and d < len(ser):
                val += (r_rat - 1) * ser[d]
            inner[d] = val
        gser = mul_ser(B_ser, inner, deg)
        gpts[0] = gser[0]
        return (gv, gpts, gser)

    def mul_node(n1, n2, deg):
        return (
            n1[0] * n2[0],
            [n1[1][k] * n2[1][k] for k in range(Kp)],
            mul_ser(n1[2], n2[2], deg),
        )

    by_size = [[] for _ in range(max_m + 1)]
    by_size[0] = [(Fraction(1, 1), [Fraction(1, 1)] * Kp, [Fraction(1, 1)] + [Fraction(0, 1)] * max_m)]
    max_Y = [[Fraction(0, 1)] * Kp for _ in range(max_m + 1)]
    max_YR = [[Fraction(0, 1)] * Kp for _ in range(max_m)]
    max_Y[0] = [Fraction(1, 1)] * Kp
    forest_counts = [1]
    for m in range(1, max_m + 1):
        deg = max_m - m
        for mL in range(m):
            mC = m - 1 - mL
            for nodeL in by_size[mL]:
                RL = apply_R(nodeL, deg)
                if mC == 0:
                    for k in range(Kp):
                        val = fdiv(RL[1][k], RL[0])
                        if val > max_YR[mL][k]:
                            max_YR[mL][k] = val
                for nodeC in by_size[mC]:
                    nd = mul_node(RL, nodeC, deg)
                    by_size[m].append(nd)
                    for k in range(Kp):
                        val = fdiv(nd[1][k], nd[0])
                        if val > max_Y[m][k]:
                            max_Y[m][k] = val
        forest_counts.append(len(by_size[m]))
    return max_Y, max_YR, forest_counts


def _certify_mu_gu_exact(cert):
    """Verify exact Gu Sec. 14 rational quadratic brackets certifying mu(lambda(p)) < mu_bar."""
    rho = Fraction(4, 27)
    p = fr(cert["p"])
    tV0_lo = fr(cert["tV0_lo"])
    tV0_hi = fr(cert["tV0_hi"])
    g_lo = fr(cert["g_lo"])
    g_hi = fr(cert["g_hi"])
    require(0 < p < Fraction(1, 2), "p out of (0, 1/2)")
    require(tV0_lo < tV0_hi and g_lo < g_hi, "Invalid bracket ordering")

    h_p = 1 - fdiv(rho * (1 + p) * (1 + p), p)
    E_p = 1 - rho * (1 + p) * (1 + p)
    require(h_p > 0 and E_p > 0, "h_p or E_p nonpositive")
    W_lam_p = 1 + fdiv(h_p, E_p)
    u_star = fdiv(h_p, W_lam_p * W_lam_p)
    lam = fdiv(u_star, rho)
    require(0 < lam < 1, "lambda out of (0, 1)")
    D_lam = fdiv((1 - p * p) * W_lam_p, E_p)
    s0 = fdiv(rho * D_lam, 1 - rho * D_lam)
    require(0 < s0 < Fraction(1, 2), "s0 out of (0, 1/2)")

    h_s0 = 1 - fdiv(rho * (1 + s0) * (1 + s0), s0)
    b_s0 = fdiv(rho * (1 + s0), s0)
    H_star = fdiv(h_s0, rho)
    P_b = H_star + Fraction(27, 16) * b_s0

    # Global discriminant identity: Disc(P_s0) = (1 - 2*s0)^3 * (9 - 2*s0) / (16 * s0^2) > 0
    disc_lhs = P_b * P_b - 4 * H_star
    disc_rhs = fdiv(fpow_int(1 - 2 * s0, 3) * (9 - 2 * s0), 16 * s0 * s0)
    require(disc_lhs == disc_rhs and disc_lhs > 0, "Global discriminant identity failed")

    def P(X):
        return X * X - P_b * X + H_star

    W_lo = 1 + tV0_lo * b_s0
    W_hi = 1 + tV0_hi * b_s0
    require(W_lo > fdiv(P_b, 2), "W_lo not strictly above midpoint of P")
    require(P(W_lo) < 0 and P(W_hi) > 0, "P bracket for W* failed")

    c_star = Fraction(1, 3) + Fraction(4, 9) * u_star * D_lam

    def Q(X):
        return X * X - c_star * X + Fraction(1, 3) * u_star

    require(g_hi < fdiv(c_star, 2), "g_hi not strictly below midpoint of Q")
    require(Q(g_lo) > 0 and Q(g_hi) < 0, "Q bracket for g* failed")

    coeff_dg = Fraction(4, 9) - Fraction(16, 27) * u_star * D_lam
    require(coeff_dg > 0, "coeff_dg nonpositive")
    dg_lo = fdiv(Fraction(4, 9) * u_star - coeff_dg * g_hi, c_star - 2 * g_lo)
    dg_hi = fdiv(Fraction(4, 9) * u_star - coeff_dg * g_lo, c_star - 2 * g_hi)
    require(dg_lo > 0, "dg_lo nonpositive")

    require(Fraction(1, 2) - Fraction(4, 9) * tV0_hi > 0, "tV numerator nonpositive")
    require(Fraction(1, 3) - g_hi > 0, "tV denominator nonpositive")
    tV_lo = fdiv(Fraction(1, 2) - Fraction(4, 9) * tV0_hi, Fraction(1, 3) - g_lo)
    tV_hi = fdiv(Fraction(1, 2) - Fraction(4, 9) * tV0_lo, Fraction(1, 3) - g_hi)

    require(Fraction(4, 9) - dg_hi > 0, "dtV term negative")
    dtV_hi = fdiv(
        1 + Fraction(16, 27) * tV0_hi - (Fraction(4, 9) - dg_hi) * tV_lo,
        Fraction(1, 3) - g_hi,
    )
    V_hi = Fraction(1, 2) + g_hi * tV_hi
    dV_hi = 1 + dg_hi * tV_hi + g_hi * dtV_hi
    mu_hi = Fraction(5, 9) * V_hi + Fraction(1, 6) * dV_hi
    return lam, mu_hi, s0


def verify_lower_bound(lb):
    """
    Certify lim_{n->inf} |Av_n(1324)|^{1/n} >= C_LB in pure Fraction and int arithmetic.
    Raises VerificationError on any violation.
    """
    C_LB = fr(lb["C_LB"])
    z = fdiv(1, C_LB)
    mu1 = fr(lb["mu1"])
    q = fr(lb["q"])
    v = fr(lb["v"])
    aux_pts = [fr(p) for p in lb["aux_pts"]]
    exact_m = lb["exact_m"]
    M_max = lb["M_max"]
    J_chk = lb["J_chk"]
    DEN_Y = lb["DEN_Y"]
    DEN_W = lb["DEN_W"]
    K_t = fr(lb["K_t"])
    exp_certs = lb["exp_certs"]
    A_weights = [fr(a_) for a_ in lb["A_weights"]]
    lp_certs = lb["lp_certs"]

    # 1. Exact rational Right-Spine Transfer Lemma (Psi_2) & Harris matrix convergence checks
    # Psi(t) = (1 - kappa(t)) / (1 - 2*kappa(t)) > mu  <=>  t > mu*(mu - 1) / (2*mu - 1)^2
    require(0 < z < Fraction(1, 4), "z out of (0, 1/4)")
    require(mu1 > 1, "mu1 must exceed 1")
    require(
        z > fdiv(mu1 * (mu1 - 1), (2 * mu1 - 1) * (2 * mu1 - 1)),
        "First-step Right-Spine bound Psi(z) > mu1 failed",
    )
    require(0 < q < Fraction(1, 2), "q out of (0, 1/2)")
    t0 = q * (1 - q)
    theta = fdiv(t0, z)
    require(theta > 1, "theta must exceed 1")
    require(z * mu1 < Fraction(1, 4), "z * mu1 >= 1/4")
    require(
        z * mu1 > fdiv(theta * (theta - 1), (2 * theta - 1) * (2 * theta - 1)),
        "Second-step Right-Spine bound Psi(z*mu1) > theta failed",
    )

    v2_inv = fdiv(1, v * v)
    require(v2_inv < Fraction(1, 2), "v^{-2} >= 1/2")
    require(z * theta * theta < v2_inv * (1 - v2_inv), "Harris convergence hat_q < v^{-2} failed")

    r = fdiv(1, 1 - q)
    require(r < v, "r must be strictly below v")
    Bv = fdiv(1, 1 - q * v)
    Br = fdiv(1, 1 - q * r)
    a = fdiv(r, v)
    beta = fdiv(Br, Bv)
    c = fdiv(r - 1, 1 - a)

    # 2. Auxiliary evaluation points & exact closed-form geometric contraction parameters
    pts = [r] + aux_pts
    K = len(pts)
    for idx in range(K - 1):
        require(pts[idx] < pts[idx + 1], "Evaluation points must be strictly increasing")
    require(pts[-1] < v, "Top evaluation point must lie below v")
    a_pts = [fdiv(s, v) for s in pts]
    Bs = [fdiv(1, 1 - q * s) for s in pts]
    cs = [Fraction(0, 1)] + [fdiv((r - 1) * s, s - r) for s in pts[1:]]
    rho_last = fdiv(fdiv(Bs[-1], Bv) * (1 + cs[-1]), 1 + c)
    K_last = fdiv(1 + c, 1 + cs[-1])
    require(0 < rho_last < 1 and 0 < K_last < 1, "rho_last or K_last out of (0, 1)")
    for k in range(1, K):
        require(fdiv(Bs[k], Bv) * cs[k] >= c, f"Point k={k} fails (B(s_k)/B(v))*c_k >= c")

    # 3. Exact Fraction base enumeration over ALL forests |L| <= exact_m
    ex_Y, ex_YR, forest_counts = _exact_small_WL_frac(q, r, pts, v, exact_m)
    Y = [[Fraction(0, 1)] * K for _ in range(M_max + 1)]
    YR = [[Fraction(0, 1)] * K for _ in range(M_max)]
    for m in range(exact_m + 1):
        Y[m] = [ceil_to_den(ex_Y[m][k], DEN_Y) for k in range(K)]
    for m in range(exact_m):
        YR[m] = [ceil_to_den(ex_YR[m][k], DEN_Y) for k in range(K)]

    # 4. Exact pure-Fraction verification of ALL moment-LP certificates for m = exact_m..M_max-1
    A_pow_q = [[fpow_int(a_pts[i], j) for j in range(J_chk + 1)] for i in range(K)]
    H_q = [[Fraction(0, 1)] * (J_chk + 1) for _ in range(K)]
    for j in range(J_chk + 1):
        H_q[0][j] = beta * A_pow_q[0][j] * (1 + j * (r - 1))
        for k in range(1, K):
            H_q[k][j] = fdiv(Bs[k], Bv) * ((1 + cs[k]) * A_pow_q[k][j] - cs[k] * A_pow_q[0][j])

    require(len(lp_certs) == M_max - exact_m, "lp_certs length mismatch")
    moment_certs_checked = 0
    for idx_m, m in enumerate(range(exact_m, M_max)):
        row_certs = lp_certs[idx_m]
        require(len(row_certs) == K, f"Row length mismatch at m={m}")
        for k in range(K):
            rc = row_certs[k]
            R_rat = Fraction(rc["R"], DEN_Y)
            require(0 < R_rat <= 1, f"R_rat out of (0, 1] at m={m}, k={k}")
            if rc.get("closed"):
                require(k == K - 1, "Closed shortcut only valid at k == K - 1")
                require(rho_last * Y[m][K - 1] <= R_rat, f"Closed bound failed at m={m}")
            else:
                w_list = [Fraction(wi, DEN_W) for wi in rc["w"]]
                wc = Fraction(rc["wc"], DEN_W)
                require(len(w_list) == K, f"w_list length mismatch at m={m}, k={k}")
                require(all(w >= 0 for w in w_list) and wc >= 0, f"Negative weights at m={m}, k={k}")
                exp_lhs = sum(w_list[i] * Y[m][i] for i in range(K)) + wc
                require(exp_lhs <= R_rat * (1 + c), f"Expectation bound failed at m={m}, k={k}")
                for j in range(J_chk + 1):
                    lhs = wc + sum(w_list[i] * A_pow_q[i][j] for i in range(K))
                    rhs = H_q[k][j] + c * R_rat * A_pow_q[0][j]
                    require(lhs >= rhs, f"Finite-j moment bound failed at m={m}, k={k}, j={j}")
                if k == 0:
                    u_J = (beta * (1 + J_chk * (r - 1)) + c * R_rat) * A_pow_q[0][J_chk]
                    tail_ok = wc >= u_J
                    if not tail_ok:
                        for istar in range(K - 1, 0, -1):
                            if w_list[istar] > 0:
                                tau = fdiv(a_pts[0], a_pts[istar])
                                if (
                                    (J_chk + 1) * tau <= J_chk
                                    and (beta * (1 + J_chk * (r - 1)) + c * R_rat) * fpow_int(tau, J_chk)
                                    <= w_list[istar]
                                ):
                                    tail_ok = True
                                    break
                    require(tail_ok, f"Infinite-j tail failed at m={m}, k=0")
                else:
                    coeff_k = fdiv(Bs[k], Bv) * (1 + cs[k])
                    tail_ok = any(w_list[i] >= coeff_k for i in range(k, K))
                    if not tail_ok and wc >= coeff_k * A_pow_q[k][J_chk]:
                        tail_ok = True
                    if not tail_ok:
                        for istar in range(K - 1, k, -1):
                            if w_list[istar] > 0:
                                tau_k = fdiv(a_pts[k], a_pts[istar])
                                if coeff_k * fpow_int(tau_k, J_chk) <= w_list[istar]:
                                    tail_ok = True
                                    break
                    require(tail_ok, f"Infinite-j tail failed at m={m}, k={k}")
            YR[m][k] = R_rat
            moment_certs_checked += 1
        for k in range(K):
            mx = Fraction(0, 1)
            for m1 in range(m + 1):
                prod = YR[m1][k] * Y[m - m1][k]
                if prod > mx:
                    mx = prod
            Y[m + 1][k] = ceil_to_den(mx, DEN_Y)

    # 5. Exact geometric tail closure for ALL m >= M_max
    c0_last = fdiv((r - 1) * r, pts[-1] - r)
    require(0 < c0_last <= 1, "Linear convexity weight c0_last out of (0, 1]")
    require(0 < K_t <= 1, "Tail constant K_t must lie in (0, 1]")
    rho_pows = [fpow_int(rho_last, j) for j in range(2 * M_max + 2)]
    for j in range(M_max + 1):
        require(Y[j][0] <= rho_pows[j], f"Y[{j}][0] > rho_last^{j}")
    for j in range(M_max):
        require(YR[j][0] <= rho_pows[j + 1], f"YR[{j}][0] > rho_last^{j+1}")
    require(Y[M_max][0] <= K_t * rho_pows[M_max], "Y[M_max][0] > K_t * rho_last^M_max")
    for m1 in range(M_max):
        for m2 in range(M_max):
            if m1 + 1 + m2 >= M_max:
                require(
                    YR[m1][0] * Y[m2][0] <= K_t * rho_pows[m1 + 1 + m2],
                    f"Split tail closure failed at ({m1}, {m2})",
                )
    Y_tail = Y[M_max][0] if Y[M_max][0] >= K_t * rho_pows[M_max] else K_t * rho_pows[M_max]
    lhs_contr = beta * ((1 - c0_last) * K_t + c0_last * K_last)
    rhs_contr = K_t * rho_last * (1 + c * (1 - Y_tail))
    require(lhs_contr <= rhs_contr, "Geometric tail contraction inequality failed")

    # 6. Certify all Gu Sec. 14 exponential parameters & multi-exponential deficit domination
    L_exp = len(exp_certs)
    require(L_exp == len(A_weights) and L_exp >= 1, "exp_certs/A_weights length mismatch")
    require(all(aw >= 0 for aw in A_weights), "Negative A_weight")
    lams = []
    mubars = []
    exp_summary = []
    for j in range(L_exp):
        lam_j, mu_hi_j, s0_j = _certify_mu_gu_exact(exp_certs[j])
        lams.append(lam_j)
        mubars.append(mu_hi_j)
        exp_summary.append({
            "p": exp_certs[j]["p"],
            "lam_dec": frac_to_dec(lam_j, 8),
            "mu_bar_dec": frac_to_dec(mu_hi_j, 8),
            "s0_dec": frac_to_dec(s0_j, 6),
            "A_weight": [A_weights[j].numerator, A_weights[j].denominator],
        })

    lam_pows = [[Fraction(1, 1)] * (M_max + 1) for _ in range(L_exp)]
    for j in range(L_exp):
        for m in range(1, M_max + 1):
            lam_pows[j][m] = lam_pows[j][m - 1] * lams[j]
    for m in range(M_max + 1):
        u_m = fdiv(c * Y[m][0], 1 + c * (1 - Y[m][0]))
        def_hi = rat_log1p_upper(u_m, terms=6)
        rhs_exp = sum(A_weights[j] * lam_pows[j][m] for j in range(L_exp))
        require(def_hi <= rhs_exp, f"Deficit bound failed at m={m}")

    tail_req = fdiv(c * K_t, 1 + c * (1 - Y_tail))
    tail_supply = Fraction(0, 1)
    for j in range(L_exp):
        if lams[j] >= rho_last:
            tail_supply += A_weights[j] * fpow_int(fdiv(lams[j], rho_last), M_max + 1)
    require(tail_req <= tail_supply, "Infinite exponential tail domination failed")

    # 7. Final strict contradiction: log(z * B(v) * (1 + c) / (4/27)) > sum_j A_j * mu_bar_j
    X_final = fdiv(z * Bv * (1 + c), Fraction(4, 27))
    alpha_lo = rat_log_lower(X_final, terms=6)
    cost_hi = sum(A_weights[j] * mubars[j] for j in range(L_exp))
    require(alpha_lo > cost_hi, "Final strict margin alpha_lo > cost_hi failed")

    return {
        "passed": True,
        "C_LB_rat": [C_LB.numerator, C_LB.denominator],
        "C_LB_dec": frac_to_dec(C_LB, 6),
        "mu1_dec": frac_to_dec(mu1, 8),
        "theta_dec": frac_to_dec(theta, 8),
        "q_rat": [q.numerator, q.denominator],
        "v_rat": [v.numerator, v.denominator],
        "num_eval_points": K,
        "exact_forest_counts": forest_counts,
        "moment_certs_checked": moment_certs_checked,
        "M_max": M_max,
        "rho_last_dec": frac_to_dec(rho_last, 8),
        "K_t_rat": [K_t.numerator, K_t.denominator],
        "exponentials": exp_summary,
        "alpha_lo_dec": frac_to_dec(alpha_lo, 10),
        "cost_hi_dec": frac_to_dec(cost_hi, 10),
        "strict_margin_dec": frac_to_dec(alpha_lo - cost_hi, 10),
    }


def run_negative_controls(lb_clean):
    """Run 8 planted-error negative controls; every mutated certificate MUST raise VerificationError."""
    controls = []

    def expect_fail(name, mutated):
        failed = False
        reason = ""
        try:
            verify_lower_bound(mutated)
        except VerificationError as exc:
            failed = True
            reason = str(exc)
        require(failed, f"Negative control {name} unexpectedly PASSED!")
        controls.append({"name": name, "rejected": True, "reason": reason})

    # NC1: Inflate C_LB beyond certified bound
    m1 = copy.deepcopy(lb_clean)
    m1["C_LB"] = [21501, 2000]
    expect_fail("nc_01_inflate_C_LB", m1)

    # NC2: Inflate mu1 above Psi(z)
    m2 = copy.deepcopy(lb_clean)
    m2["mu1"] = [m2["mu1"][0] + 1000, m2["mu1"][1]]
    expect_fail("nc_02_inflate_mu1", m2)

    # NC3: Inflate q so theta exceeds Psi(z * mu1)
    m3 = copy.deepcopy(lb_clean)
    m3["q"] = [m3["q"][0] + 500, m3["q"][1]]
    expect_fail("nc_03_inflate_q_theta", m3)

    # NC4: Inflate v past Harris convergence threshold
    m4 = copy.deepcopy(lb_clean)
    m4["v"] = [m4["v"][0] + 5000, m4["v"][1]]
    expect_fail("nc_04_inflate_v_harris", m4)

    # NC5: Deflate R in a moment-LP certificate
    m5 = copy.deepcopy(lb_clean)
    m5["lp_certs"][0][0]["R"] = m5["lp_certs"][0][0]["R"] - 10000
    expect_fail("nc_05_deflate_moment_R", m5)

    # NC6: Deflate K_t below tail contraction threshold
    m6 = copy.deepcopy(lb_clean)
    m6["K_t"] = [m6["K_t"][0] - 500, m6["K_t"][1]]
    expect_fail("nc_06_deflate_tail_Kt", m6)

    # NC7: Corrupt quadratic root bracket tV0_hi (shift both below root so P(W_hi) < 0)
    m7 = copy.deepcopy(lb_clean)
    lo_n, lo_d = m7["exp_certs"][0]["tV0_lo"]
    m7["exp_certs"][0]["tV0_lo"] = [lo_n * 10 - 200, lo_d * 10]
    m7["exp_certs"][0]["tV0_hi"] = [lo_n * 10 - 100, lo_d * 10]
    expect_fail("nc_07_corrupt_quad_bracket", m7)

    # NC8: Deflate exponential weight A_weights[1]
    m8 = copy.deepcopy(lb_clean)
    m8["A_weights"][1] = [m8["A_weights"][1][0] - 50000, m8["A_weights"][1][1]]
    expect_fail("nc_08_deflate_A_weight", m8)

    return controls


def main():
    t_start = time.monotonic_ns()
    script_path = os.path.abspath(__file__)
    cert_dir = os.path.dirname(script_path)
    cert_path = os.path.join(cert_dir, "cert_c30a_lb_v2.json")

    ast_res = run_ast_self_audit(script_path)
    spine_pairs = verify_right_spine_sanity()

    with open(cert_path, "rb") as f:
        raw_bytes = f.read()
    cert_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    lb_data = json.loads(raw_bytes.decode("utf-8"))

    lb_res = verify_lower_bound(lb_data)
    nc_res = run_negative_controls(lb_data)

    elapsed_ms = (time.monotonic_ns() - t_start) // 1000000
    print(f"AST_AUDIT: {ast_res}")
    print(f"RIGHT_SPINE_SANITY: {spine_pairs} forest leaf-addition pairs verified (exact sharpness witnessed)")
    print(f"CERT_SHA256: {cert_sha256} ({len(raw_bytes)} bytes)")
    print(
        f"LOWER_BOUND_CERTIFIED: C_30a >= {lb_res['C_LB_rat'][0]}/{lb_res['C_LB_rat'][1]} "
        f"= {lb_res['C_LB_dec']} (theta={lb_res['theta_dec']}, "
        f"alpha_lo={lb_res['alpha_lo_dec']}, cost_hi={lb_res['cost_hi_dec']}, "
        f"margin={lb_res['strict_margin_dec']})"
    )
    print(f"NEGATIVE_CONTROLS: {len(nc_res)}/{len(nc_res)} planted faults rejected")
    for nc in nc_res:
        print(f"  [REJECTED] {nc['name']}: {nc['reason']}")
    print(f"ELAPSED_MS: {elapsed_ms}")


if __name__ == "__main__":
    main()
