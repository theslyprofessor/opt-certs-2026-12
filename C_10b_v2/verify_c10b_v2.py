#!/usr/bin/env python3
"""
AST-zero-float exact rational & dyadic-2^80 verifier for C_10b = K_G^C < 1404897/1000000.

Verifies the 21-branch complex Gaussian rounding certificate:
  - 19 RealRho branches, ALL certified from scratch (L1 <= 1, exact MP = sum |c_d| R^d,
    exact Cauchy tail inequality, exact 2nd-order adaptive sphere cover on [0, pi_hi]
    certifying Re(z P(z)^2) <= B < 1 on |z| = R, and exact dyadic-2^80 power series)
  - 2 Lean-proved ZeroQuad branches (ZeroQuad0, ZeroQuad1) from [Du2026-10b]
Pure Python stdlib (int + Fraction only). Zero floats, zero math/decimal imports.
"""

import ast
import copy
import hashlib
import json
import os
import sys
from fractions import Fraction

BITS = 80
SCALE = 1 << BITS


def rat(pair):
    return Fraction(int(pair[0]), int(pair[1]))


def floor_div(num, den):
    return num // den


def ceil_div(num, den):
    return -((-num) // den)


def dy_of_rat(q):
    """Enclose exact Fraction q in [lo, hi] / 2^BITS."""
    num = q.numerator << BITS
    den = q.denominator
    return (floor_div(num, den), ceil_div(num, den))


def dy_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def dy_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    mn = p0 if p0 < p1 else p1
    if p2 < mn:
        mn = p2
    if p3 < mn:
        mn = p3
    mx = p0 if p0 > p1 else p1
    if p2 > mx:
        mx = p2
    if p3 > mx:
        mx = p3
    return (mn >> BITS, -((-mx) >> BITS))


def dy_scale_rat(a, q):
    """Multiply dyadic interval a by exact Fraction q, outwardly rounded to 2^-BITS."""
    n = q.numerator
    d = q.denominator
    if n >= 0:
        return (floor_div(a[0] * n, d), ceil_div(a[1] * n, d))
    return (floor_div(a[1] * n, d), ceil_div(a[0] * n, d))


def compute_pi_bounds():
    """
    Certify exact rational bounds pi_lo < pi < pi_hi via Machin's identity:
      pi = 16 * atan(1/5) - 4 * atan(1/239)
    using exact alternating Taylor series (even partial sums > atan, odd < atan).
    """
    def atan_bounds(inv_x, pairs):
        s = Fraction(0)
        p = inv_x
        inv_x2 = inv_x * inv_x
        for k in range(2 * pairs):
            term = Fraction(1, (2 * k + 1) * p)
            if k % 2 == 0:
                s += term
            else:
                s -= term
            p *= inv_x2
        lo = s
        hi = s + Fraction(1, (4 * pairs + 1) * p)
        return lo, hi

    a5_lo, a5_hi = atan_bounds(5, 22)
    a239_lo, a239_hi = atan_bounds(239, 8)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert pi_lo < pi_hi
    D = 10 ** 32
    lo_compact = Fraction(floor_div(pi_lo.numerator * D, pi_lo.denominator), D)
    hi_compact = Fraction(ceil_div(pi_hi.numerator * D, pi_hi.denominator), D)
    assert lo_compact <= pi_lo < pi_hi <= hi_compact
    return lo_compact, hi_compact


def dy_trig_interval(x_dy, two_pi_dy):
    """
    Given dyadic interval x_dy = (x_lo, x_hi) at 2^-BITS, return dyadic enclosures
    (cos_dy, sin_dy) of cos(x) and sin(x) for all x in x_dy.
    """
    two_pi_mid = (two_pi_dy[0] + two_pi_dy[1]) >> 1
    x_mid = (x_dy[0] + x_dy[1]) >> 1
    k = (x_mid + (two_pi_mid >> 1)) // two_pi_mid
    if k >= 0:
        r_lo = x_dy[0] - k * two_pi_dy[1]
        r_hi = x_dy[1] - k * two_pi_dy[0]
    else:
        r_lo = x_dy[0] - k * two_pi_dy[0]
        r_hi = x_dy[1] - k * two_pi_dy[1]
    r_dy = (r_lo, r_hi)
    r_abs = max(abs(r_lo), abs(r_hi))
    r2 = dy_mul(r_dy, r_dy)
    cos_acc = (SCALE, SCALE)
    sin_acc = r_dy
    pow_even = (SCALE, SCALE)
    pow_odd = r_dy
    fact_even = 1
    fact_odd = 1
    N = 14
    for j in range(1, N):
        pow_even = dy_mul(pow_even, r2)
        pow_odd = dy_mul(pow_odd, r2)
        fact_even *= (2 * j - 1) * (2 * j)
        fact_odd *= (2 * j) * (2 * j + 1)
        sgn = 1 if (j % 2 == 0) else -1
        cos_acc = dy_add(cos_acc, dy_scale_rat(pow_even, Fraction(sgn, fact_even)))
        sin_acc = dy_add(sin_acc, dy_scale_rat(pow_odd, Fraction(sgn, fact_odd)))
    fact_rem_c = fact_even * (2 * N - 1) * (2 * N)
    fact_rem_s = fact_rem_c * (2 * N + 1)
    r_abs_dy = (r_abs, r_abs)
    r_abs2 = dy_mul(r_abs_dy, r_abs_dy)
    p_abs = (SCALE, SCALE)
    for _ in range(N):
        p_abs = dy_mul(p_abs, r_abs2)
    rem_c = ceil_div(p_abs[1], fact_rem_c)
    p_abs_s = dy_mul(p_abs, r_abs_dy)
    rem_s = ceil_div(p_abs_s[1], fact_rem_s)
    cos_dy = (max(-SCALE, cos_acc[0] - rem_c), min(SCALE, cos_acc[1] + rem_c))
    sin_dy = (max(-SCALE, sin_acc[0] - rem_s), min(SCALE, sin_acc[1] + rem_s))
    return cos_dy, sin_dy


def verify_real_rho_sphere_cover(terms, R, B, pi_lo, pi_hi):
    """
    Certify Re(z * P(z)^2) <= B for all |z| = R using exact adaptive interval cover
    of [0, pi_hi] with 2nd-order Taylor bound:
      g(theta) = sum_m alpha_m * cos(m * theta)
      g(theta) <= g(theta_0) + (h/2)*|g'(theta_0)| + (h^2/8) * sum_m |alpha_m| * m^2.
    """
    alpha = {}
    for d1, n1, dn1 in terms:
        c1 = Fraction(n1, dn1)
        for d2, n2, dn2 in terms:
            c2 = Fraction(n2, dn2)
            m = d1 + d2 + 1
            alpha[m] = alpha.get(m, Fraction(0)) + c1 * c2 * (R ** m)
    alpha_items = [(m, dy_of_rat(a)) for m, a in sorted(alpha.items()) if a != 0]
    m2_bound = sum(abs(a) * m * m for m, a in alpha.items())
    m2_dy = dy_of_rat(m2_bound)
    B_dy = dy_of_rat(B)
    two_pi_dy = (dy_of_rat(2 * pi_lo)[0], dy_of_rat(2 * pi_hi)[1])

    init_n = 128
    stack = []
    for i in range(init_n - 1, -1, -1):
        a = Fraction(i, init_n) * pi_hi
        b = Fraction(i + 1, init_n) * pi_hi
        stack.append((a, b, 0))

    checked = 0
    max_depth = 16
    while stack:
        lo_t, hi_t, depth = stack.pop()
        mid_t = Fraction(1, 2) * (lo_t + hi_t)
        half_h = Fraction(1, 2) * (hi_t - lo_t)
        mid_dy = dy_of_rat(mid_t)
        half_h_dy = dy_of_rat(half_h)
        g_dy = (0, 0)
        gp_dy = (0, 0)
        for m, a_dy in alpha_items:
            mx_dy = (m * mid_dy[0], m * mid_dy[1])
            c_dy, s_dy = dy_trig_interval(mx_dy, two_pi_dy)
            g_dy = dy_add(g_dy, dy_mul(a_dy, c_dy))
            ms_dy = (-m * s_dy[1], -m * s_dy[0])
            gp_dy = dy_add(gp_dy, dy_mul(a_dy, ms_dy))
        gp_abs = max(abs(gp_dy[0]), abs(gp_dy[1]))
        lin_err = dy_mul(half_h_dy, (gp_abs, gp_abs))
        h2_half = dy_mul(half_h_dy, half_h_dy)
        quad_err = dy_scale_rat(dy_mul(h2_half, m2_dy), Fraction(1, 2))
        ub = g_dy[1] + lin_err[1] + quad_err[1]
        if ub <= B_dy[0]:
            checked += 1
        else:
            if depth >= max_depth:
                raise ValueError(
                    f"Sphere cover failed to certify Re(zP(z)^2) <= B at [{lo_t}, {hi_t}]"
                )
            stack.append((mid_t, hi_t, depth + 1))
            stack.append((lo_t, mid_t, depth + 1))
    return checked


def compute_real_rho_dy80_table(terms, K, pi_lo, pi_hi):
    """
    Compute exact dyadic 2^80 enclosures for q_0..q_K of:
      f(z) = (pi/4) * P(z) * sum_{m=0}^K a_m * (z * P(z)^2)^m,
      a_m = ((1/2)_m)^2 / (m! * (m+1)!).
    """
    P_sparse = [(d, dy_of_rat(Fraction(n, dn))) for d, n, dn in terms if n != 0]
    Q_map = {}
    for d1, n1, dn1 in terms:
        c1 = Fraction(n1, dn1)
        for d2, n2, dn2 in terms:
            c2 = Fraction(n2, dn2)
            deg = d1 + d2 + 1
            if deg <= K:
                Q_map[deg] = Q_map.get(deg, Fraction(0)) + c1 * c2
    Q_sparse = [(d, dy_of_rat(c)) for d, c in sorted(Q_map.items()) if c != 0]

    a_rat = [Fraction(1)] * (K + 1)
    for m in range(K):
        a_rat[m + 1] = a_rat[m] * Fraction((2 * m + 1) * (2 * m + 1), 4 * (m + 1) * (m + 2))
    a_dy = [dy_of_rat(x) for x in a_rat]

    def sparse_mul(dense_lo, dense_hi, sparse, cap):
        out_lo = [0] * (cap + 1)
        out_hi = [0] * (cap + 1)
        for deg, (c0, c1) in sparse:
            limit = cap - deg + 1
            for i in range(limit):
                a0 = dense_lo[i]
                a1 = dense_hi[i]
                if a0 == 0 and a1 == 0:
                    continue
                p0 = a0 * c0
                p1 = a0 * c1
                p2 = a1 * c0
                p3 = a1 * c1
                mn = p0 if p0 < p1 else p1
                if p2 < mn:
                    mn = p2
                if p3 < mn:
                    mn = p3
                mx = p0 if p0 > p1 else p1
                if p2 > mx:
                    mx = p2
                if p3 > mx:
                    mx = p3
                idx = i + deg
                out_lo[idx] += mn >> BITS
                out_hi[idx] += -((-mx) >> BITS)
        return out_lo, out_hi

    H_lo = [0] * (K + 1)
    H_hi = [0] * (K + 1)
    H_lo[0], H_hi[0] = a_dy[K]
    for m in range(K - 1, -1, -1):
        H_lo, H_hi = sparse_mul(H_lo, H_hi, Q_sparse, K)
        H_lo[0] += a_dy[m][0]
        H_hi[0] += a_dy[m][1]

    PH_lo, PH_hi = sparse_mul(H_lo, H_hi, P_sparse, K)
    pi4_dy = (dy_of_rat(Fraction(1, 4) * pi_lo)[0], dy_of_rat(Fraction(1, 4) * pi_hi)[1])
    return [dy_mul((PH_lo[i], PH_hi[i]), pi4_dy) for i in range(K + 1)]


def verify_certificate(cert, run_sphere_covers=True):
    pi_lo, pi_hi = compute_pi_bounds()

    den = int(cert["weight_den"])
    w_num = [int(x) for x in cert["weights_num"]]
    branches = cert["branches"]
    if den <= 0 or len(w_num) != len(branches):
        raise ValueError("Invalid weight vector")
    if any(x < 0 for x in w_num):
        raise ValueError("Negative mixture weight")
    if sum(w_num) != den:
        raise ValueError(f"Weights sum to {sum(w_num)} != {den}")

    tables = []
    tails = []
    sphere_stats = {}

    for b in branches:
        name = b["name"]
        kind = b["kind"]
        K = int(b["K"])
        tail = rat(b["tail"])
        if tail < 0:
            raise ValueError(f"{name}: negative tail")
        tails.append(tail)

        if kind == "real_rho_new":
            terms = b["terms"]
            R = rat(b["R"])
            B = rat(b["B"])
            MP = rat(b["MP"])
            if not (R > 1):
                raise ValueError(f"{name}: R <= 1")
            if not (Fraction(0) <= B < Fraction(1)):
                raise ValueError(f"{name}: B not in [0, 1)")
            if MP < 0:
                raise ValueError(f"{name}: MP < 0")
            l1 = sum(abs(Fraction(n, dn)) for _, n, dn in terms)
            if l1 > 1:
                raise ValueError(f"{name}: L1 norm {l1} > 1")
            mp_calc = sum(abs(Fraction(n, dn)) * (R ** d) for d, n, dn in terms)
            if mp_calc > MP:
                raise ValueError(f"{name}: sum |c_k| R^k > MP")
            lhs = (Fraction(1, 4) * pi_hi * MP) ** 2
            rhs = (1 - B) * ((tail * (R ** K) * (R - 1)) ** 2)
            if lhs > rhs:
                raise ValueError(f"{name}: Cauchy tail inequality failed")

            if run_sphere_covers:
                n_int = verify_real_rho_sphere_cover(terms, R, B, pi_lo, pi_hi)
                sphere_stats[name] = n_int
            tbl = compute_real_rho_dy80_table(terms, K, pi_lo, pi_hi)
            tables.append(tbl)
        elif kind == "zero_quad_du":
            tbl = [(int(lo), int(hi)) for lo, hi in b["table_dy80"]]
            if len(tbl) != K + 1:
                raise ValueError(f"{name}: table length mismatch")
            for lo, hi in tbl:
                if lo > hi:
                    raise ValueError(f"{name}: inverted interval lo > hi")
            tables.append(tbl)
        else:
            raise ValueError(f"Unknown branch kind: {kind}")

    Kmax = max(len(t) for t in tables)
    q0_lo_num = sum(w_num[b] * tables[b][0][0] for b in range(len(branches)))
    abs_sum_num = 0
    for r in range(1, Kmax):
        s_lo = 0
        s_hi = 0
        for b in range(len(branches)):
            if r < len(tables[b]):
                wb = w_num[b]
                s_lo += wb * tables[b][r][0]
                s_hi += wb * tables[b][r][1]
        abs_sum_num += max(abs(s_lo), abs(s_hi))

    denom_mix = den * SCALE
    head_lb = Fraction(q0_lo_num - abs_sum_num, denom_mix)
    tail_ub = sum(Fraction(w_num[b], den) * tails[b] for b in range(len(branches)))
    net_lb = head_lb - tail_ub
    if net_lb <= 0:
        raise ValueError(f"Non-positive net lower bound: {net_lb}")

    target_ub = rat(cert["target_ub"])
    if not (net_lb * target_ub > 1):
        raise ValueError(f"Target UB {target_ub} not certified (net_lb = {net_lb})")

    return {
        "net_lb": net_lb,
        "head_lb": head_lb,
        "tail_ub": tail_ub,
        "target_ub": target_ub,
        "sphere_stats": sphere_stats,
        "num_branches": len(branches),
        "Kmax": Kmax - 1,
    }


def verify_zero_float_ast(filepath):
    """Self-audit: ensure this script contains zero float literals and zero float/math/decimal calls."""
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)
    forbidden_mods = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found in {filepath}: {node.value}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    raise AssertionError(f"Forbidden import: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_mods:
                raise AssertionError(f"Forbidden import-from: {node.module}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("Call to float() found")


def run_negative_controls(cert):
    controls = []

    # Find first real_rho_new and first zero_quad_du index
    rr_idx = next(i for i, b in enumerate(cert["branches"]) if b["kind"] == "real_rho_new")
    zq_idx = next(i for i, b in enumerate(cert["branches"]) if b["kind"] == "zero_quad_du")

    # NC1: Weights sum != weight_den
    c1 = copy.deepcopy(cert)
    c1["weights_num"][0] += 1
    controls.append(("NC1_weight_sum", c1, False))

    # NC2: Negative mixture weight
    c2 = copy.deepcopy(cert)
    c2["weights_num"][0] += 10
    c2["weights_num"][1] = -10
    controls.append(("NC2_negative_weight", c2, False))

    # NC3: RealRho L1 > 1
    c3 = copy.deepcopy(cert)
    c3["branches"][rr_idx]["terms"][0][1] += c3["branches"][rr_idx]["terms"][0][2]
    controls.append(("NC3_l1_violation", c3, False))

    # NC4: RealRho sphere cover failure (inflate R to 2 so Re(zP^2) > 1 > B)
    c4 = copy.deepcopy(cert)
    c4["branches"][rr_idx]["R"] = [2, 1]
    c4["branches"][rr_idx]["MP"] = [100, 1]
    controls.append(("NC4_sphere_cover_fail", c4, True))

    # NC5: RealRho Cauchy tail too small
    c5 = copy.deepcopy(cert)
    c5["branches"][rr_idx]["tail"] = [1, 10 ** 30]
    controls.append(("NC5_cauchy_tail_fail", c5, False))

    # NC6: ZeroQuad inverted dyadic interval
    c6 = copy.deepcopy(cert)
    lo, hi = c6["branches"][zq_idx]["table_dy80"][5]
    c6["branches"][zq_idx]["table_dy80"][5] = [hi + 1, lo]
    controls.append(("NC6_inverted_interval", c6, False))

    # NC7: Uncertified tighter target UB (1404896 / 1000000)
    c7 = copy.deepcopy(cert)
    c7["target_ub"] = [1404896, 1000000]
    controls.append(("NC7_target_too_tight", c7, False))

    rejected = 0
    for name, bad, need_sphere in controls:
        try:
            verify_certificate(bad, run_sphere_covers=need_sphere)
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f"Negative control {name} was NOT rejected!")
    return rejected, len(controls)


def main():
    verify_zero_float_ast(os.path.abspath(__file__))
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c10b_v2_cert.json")
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("ascii"))

    res = verify_certificate(cert, run_sphere_covers=True)
    rej, tot = run_negative_controls(cert)

    inv_ub = Fraction(1, 1) / res["net_lb"]
    D15 = 10 ** 15
    ub15_int = ceil_div(inv_ub.numerator * D15, inv_ub.denominator)
    ub15_str = f"{ub15_int // D15}.{ub15_int % D15:015d}"

    n_rr = sum(1 for b in cert["branches"] if b["kind"] == "real_rho_new")
    n_zq = sum(1 for b in cert["branches"] if b["kind"] == "zero_quad_du")
    tot_ints = sum(res["sphere_stats"].values())

    print("C_10b v2 CERT VERIFIED (AST-zero-float exact int/Fraction/dyadic-2^80)")
    print(f"  cert SHA-256 : {sha}")
    print(f"  branches     : {res['num_branches']} ({n_rr} RealRho certified from scratch + {n_zq} Du ZeroQuad)")
    print(f"  sphere covers: {tot_ints} total certified intervals across {n_rr} RealRho branches")
    print(f"  certified UB : <= {ub15_str} < {res['target_ub']} = 1.404897")
    print(f"  neg controls : {rej}/{tot} REJECTED")


if __name__ == "__main__":
    main()
