#!/usr/bin/env python3
"""
Exact zero-float rational verifier for the upper bound
    C_1c <= 8215069 / 20000000 = 0.41075345
on the Barnard-Steinerberger autocorrelation constant,
strictly improving [Iqb2026v] (821507 / 2000000 = 0.4107535*).

Pure Python 3 standard library only (fractions.Fraction, int, math.{comb,factorial,isqrt,lcm}).
AST-audited: 0 float literals, 0 float() calls, 0 assert statements, 8/8 negative controls.
"""

from __future__ import annotations

import ast
import copy
import json
import sys
import time
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt, lcm
from pathlib import Path


class VerificationError(Exception):
    """Raised whenever any exact rational inequality fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def verify_ast_hygiene(script_path: Path) -> None:
    """Self-audit AST: 0 float literals, 0 float() calls, 0 assert statements."""
    tree = ast.parse(script_path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError(f"AST hygiene violation: assert at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationError(f"AST hygiene violation: float literal at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise VerificationError(f"AST hygiene violation: float() call at line {node.lineno}")


def q_ceil(x: Q) -> int:
    return -((-x) // 1)


def sqrt_up(x: Q) -> Q:
    require(x >= 0, "sqrt_up domain")
    if x == 0:
        return Q(0)
    scale = 10**36
    scaled = (x * scale) // 1
    root = isqrt(scaled)
    if root * root == scaled and (x * scale).denominator == 1:
        return Q(root, 10**18)
    return Q(root + 1, 10**18)


def pi_bounds() -> tuple[Q, Q]:
    """Exact rational enclosure of pi via Machin's identity with alternating remainders."""
    def atan_inv(n: int) -> tuple[Q, Q]:
        lo = sum(Q((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(10))
        hi = lo + Q(1, 21 * n**21)
        return lo, hi

    a_lo, a_hi = atan_inv(5)
    b_lo, b_hi = atan_inv(239)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


@lru_cache(maxsize=None)
def trig(z: Q, cosine: bool = False) -> tuple[Q, Q]:
    """Exact outward-rounded enclosure (lo, hi) of sin(z) or cos(z) via degree-484 Taylor."""
    require(abs(z) < 160, "Taylor range")
    val = sum(
        Q((-1) ** (j // 2), factorial(j)) * (z**j)
        for j in range(0 if cosine else 1, 485, 2)
    )
    err = abs(z) ** 485 / factorial(485)
    scale = 10**20
    lo = Q(((val - err) * scale) // 1, scale)
    hi = Q(q_ceil((val + err) * scale), scale)
    return lo, hi


def phi_lo(x: Q, z: Q) -> Q:
    """Exact lower bound on phi(z) = 1 - cos(x * z)."""
    return Q(1) - trig(x * z, True)[1]


def chebyshev_to_monomial(weights: list[Q]) -> list[Q]:
    """Convert sum_{j=0}^d weights[j] * T_j(t) to monomial basis [c_0, ..., c_d]."""
    result = [Q(0)] * len(weights)
    prev: list[int] = []
    cur: list[int] = [1]
    for w in weights:
        for i, h in enumerate(cur):
            result[i] += w * h
        nxt = [0] + [(2 if prev else 1) * h for h in cur]
        for i, h in enumerate(prev):
            nxt[i] -= h
        prev, cur = cur, nxt
    return result


def certify_poly_nonneg(poly: list[Q], lo: Q, hi: Q, max_depth: int = 36) -> int:
    """Certify poly(t) >= 0 for all t in [lo, hi] via exact integer Bernstein bisection."""
    require(lo < hi, "Bernstein interval order")
    n = len(poly) - 1
    c = [
        sum(poly[i] * comb(i, j) * (lo ** (i - j)) for i in range(j, n + 1)) * ((hi - lo) ** j)
        for j in range(n + 1)
    ]
    b = [
        sum(c[j] * Q(comb(i, j), comb(n, j)) for j in range(i + 1))
        for i in range(n + 1)
    ]
    den = lcm(*(v.denominator for v in b))
    stack: list[tuple[list[int], int]] = [([int(v * den) for v in b], 0)]
    leaves = 0
    while stack:
        row, depth = stack.pop()
        if min(row) >= 0:
            leaves += 1
            continue
        require(row[0] >= 0 and row[-1] >= 0 and depth < max_depth, "Bernstein polynomial sign failure")
        left: list[int] = []
        right: list[int] = []
        for i in range(n, -1, -1):
            left.append(row[0] << i)
            right.append(row[-1] << i)
            row = [p + q for p, q in zip(row, row[1:])]
        stack.append((left, depth + 1))
        stack.append((right[::-1], depth + 1))
    return leaves


def build_pyth_segments(
    triples: list[tuple[int, int, int]],
    cos_lo: Q,
    cos_hi: Q,
    sin_hi: Q,
    t_cut: Q,
    t_tent: Q,
) -> list[tuple[Q, Q, Q, Q]]:
    """
    Build exact piecewise-affine lower bound L(t) = c0 + c1 * t <= F_trig(t) on [t_cut, t_tent],
    where F_trig(t) = max(0, 1 - cos(x*r)*t - sin(x*r)*sqrt(1 - t^2)).
    For each Pythagorean triple (a, b, c) with a^2 + b^2 = c^2 and b, c > 0:
      sqrt(1 - t^2) <= (c - a*t) / b  for all t in [-1, 1].
    Returns list of (lo, hi, c0, c1) covering [t_cut, t_tent] contiguously.
    """
    # Verify every Pythagorean triple
    for a, b, c in triples:
        require(type(a) is int and type(b) is int and type(c) is int, "Pythagorean ints")
        require(b > 0 and c > 0 and a * a + b * b == c * c, "invalid Pythagorean triple")

    # Sort tangent centers t_k = a/c and build partition breakpoints (midpoints + 0)
    sorted_tr = sorted(triples, key=lambda tr: Q(tr[0], tr[2]))

    def aff_for(tr: tuple[int, int, int], nonneg_side: bool) -> tuple[Q, Q]:
        a, b, c = tr
        c_use = cos_hi if nonneg_side else cos_lo
        # 1 - c_use*t - sin_hi*(c - a*t)/b = (1 - sin_hi*c/b) + (-c_use + sin_hi*a/b)*t
        return Q(1) - sin_hi * Q(c, b), -c_use + sin_hi * Q(a, b)

    # Collect ALL exact rational pairwise intersections of {0, L_k} on (t_cut, t_tent) + 0
    lines_neg = [(Q(0), Q(0))] + [aff_for(tr, False) for tr in sorted_tr]
    lines_pos = [(Q(0), Q(0))] + [aff_for(tr, True) for tr in sorted_tr]

    def env_segs(lo_bound: Q, hi_bound: Q, line_list: list[tuple[Q, Q]]) -> list[tuple[Q, Q, Q, Q]]:
        pts_set = {lo_bound, hi_bound}
        for i in range(len(line_list)):
            a0, a1 = line_list[i]
            for j in range(i + 1, len(line_list)):
                b0, b1 = line_list[j]
                if a1 != b1:
                    t_int = (b0 - a0) / (a1 - b1)
                    if lo_bound < t_int < hi_bound:
                        pts_set.add(t_int)
        pts = sorted(pts_set)
        out: list[tuple[Q, Q, Q, Q]] = []
        for lo, hi in zip(pts, pts[1:]):
            mid = (lo + hi) / 2
            best_c0, best_c1 = max(line_list, key=lambda ab: ab[0] + ab[1] * mid)
            if out and out[-1][2] == best_c0 and out[-1][3] == best_c1:
                prev_lo, _, _, _ = out[-1]
                out[-1] = (prev_lo, hi, best_c0, best_c1)
            else:
                out.append((lo, hi, best_c0, best_c1))
        return out

    segs: list[tuple[Q, Q, Q, Q]] = []
    if t_cut < Q(0) < t_tent:
        segs.extend(env_segs(t_cut, Q(0), lines_neg))
        segs.extend(env_segs(Q(0), t_tent, lines_pos))
    elif t_tent <= Q(0):
        segs.extend(env_segs(t_cut, t_tent, lines_neg))
    else:
        segs.extend(env_segs(t_cut, t_tent, lines_pos))
    return segs


def certify_pyth_envelope(
    raw_coeffs: list[int],
    caps: list[Q],
    cos_lo: Q,
    cos_hi: Q,
    sin_hi: Q,
    b_lo: Q,
    t_cut: Q,
    triples: list[tuple[int, int, int]],
    dual_scale: int,
) -> tuple[Q, Q, int]:
    """
    Certify F_trig(t) >= sum_{j=0}^d f_j T_j(t) + h * K(t) on [-1, 1],
    where K(t) = max(0, 1 - (1 - t) / b_lo) is a valid upper bound on the central tent
    (Wait: for |z| <= r, phi(z) <= b_hi = 1 - cos_lo(x*r), so K(t) = max(0, 1 - (1-t)/b_lo)
    satisfies K(cos(x*z)) <= 1 - phi(z)/b_lo <= 1 - phi(z)/b_hi; Wait: we need K(t) >= 1 - (1-t)/b_lo
    on the LHS! Since h >= 0 and we certify sum f_j T_j(t) + h * K_hi(t) <= F_trig(t),
    using K_hi(t) = max(0, 1 - (1 - t) / b_hi) with b_hi = 1 - cos_lo(x*r) guarantees
    K_hi(cos(x*z)) >= 1 - phi(z) / b_lo = tau_r(z)!).
    Here we pass b_hi = 1 - cos_lo(x*r) as b_lo parameter (verified in caller).
    """
    require(all(type(v) is int for v in raw_coeffs), "dual integer coeffs")
    vals = [Q(v, dual_scale) for v in raw_coeffs]
    weights, h = vals[:-1], vals[-1]
    require(h >= 0 and len(weights) == len(caps) + 1, "dual size or negative slope")

    t_tent = Q(1) - b_lo
    require(Q(-1) < t_cut < t_tent < Q(1), "envelope breakpoint order")

    base = [-c for c in chebyshev_to_monomial(weights)]
    leaves = 0

    # Piece 0: [-1, t_cut], F_trig = 0, K = 0
    leaves += certify_poly_nonneg(base.copy(), Q(-1), t_cut)

    # Middle pieces: [t_cut, t_tent], F_trig >= L_k(t), K = 0
    segs = build_pyth_segments(triples, cos_lo, cos_hi, sin_hi, t_cut, t_tent)
    for lo, hi, c0, c1 in segs:
        poly = base.copy()
        poly[0] += c0
        poly[1] += c1
        leaves += certify_poly_nonneg(poly, lo, hi)

    # Tent piece: [t_tent, 1], F_trig >= 0, K(t) = 1 - (1 - t) / b_lo
    poly_tent = base.copy()
    poly_tent[0] += h * (Q(1) / b_lo - Q(1))
    poly_tent[1] -= h / b_lo
    leaves += certify_poly_nonneg(poly_tent, t_tent, Q(1))

    intercept = weights[0] - sum(abs(w) * cap for w, cap in zip(weights[1:], caps))
    return intercept, h, leaves


def verify_certificate(cert: dict, verbose: bool = True) -> dict:
    """Full exact rational verification of C_1c <= m from certificate dict."""
    t0_ns = time.perf_counter_ns()

    m = Q(cert["m_num"], cert["m_den"])
    x = Q(cert["x_num"], cert["x_den"])
    B = Q(cert["B_num"], cert["B_den"])
    kernel_scale = int(cert["kernel_scale"])
    dual_scale = int(cert["dual_scale"])
    dual_deg = int(cert["dual_deg"])

    # Strict improvement over live record [Iqb2026v] 821507 / 2000000 = 0.4107535
    live_ub = Q(821507, 2000000)
    require(Q(4107, 10000) < m < live_ub, "target m must strictly beat live UB [Iqb2026v]")
    require(kernel_scale > 0 and dual_scale > 0 and dual_deg >= 20, "scales/deg")

    pi_lo, pi_hi = pi_bounds()
    L_lo = 2 * pi_lo / x
    L_hi = 2 * pi_hi / x
    require(Q(1398, 1000) < L_lo < L_hi < Q(1399, 1000), "period L0 bounds")
    require(2 * L_lo > Q(2), "doubled circle injective embedding of [-1, 1]")

    # Fourier mode bounds s_j = 1 - 2m + 2m * sin(x*j)/(x*j)
    cap2 = [Q(1) - 2 * m + 2 * m * trig(x * j, False)[1] / (x * j) for j in range(1, dual_deg + 1)]
    require(all(v > 0 for v in cap2), "positive cap2")
    caps = [sqrt_up(v) for v in cap2]
    delta = cap2[0]

    # Nonnegative trigonometric kernel P(z) = sum_{j=0}^N p_j cos(j x z) >= 0 on [-1, 1]
    kp_int = cert["kernel_p"]
    require(all(type(v) is int for v in kp_int) and len(kp_int) >= 2, "kernel_p ints")
    p = [Q(v, kernel_scale) for v in kp_int]
    N_w = len(p)
    require(sum(p) == Q(1), "kernel normalization")
    require(min(p) > 0, "kernel positive Fourier coefficients")
    require(sum(p[j] * ((x * j) ** 2) for j in range(1, N_w)) <= 2 * B, "kernel curvature B")
    require(N_w - 1 <= dual_deg, "kernel degree <= dual_deg")

    P_mono = chebyshev_to_monomial(p)
    p_nonneg_leaves = certify_poly_nonneg(P_mono, Q(-1), Q(1))

    u = p[0] + sum(p[j] * caps[j - 1] for j in range(2, N_w))
    U_exact = u + p[1] * caps[0]
    U = Q(4055, 10000)
    require(Q(4, 10) < u < U_exact < U, "uniform cap U")

    # 2-step extended doubled window:
    # Step 1: P(z) >= P_min1 = 44/100 on |z| <= s1 = 7/50 (0.14)
    # Step 2: P(z) >= P_min2 = 95/1000 on |z| <= s2 = 9/40 (0.225)
    s1 = Q(7, 50)
    s2 = Q(9, 40)
    require(x * s2 < pi_lo, "s2 within half period")
    P_min1 = Q(44, 100)
    P_min2 = Q(95, 1000)
    P_s1 = P_mono.copy(); P_s1[0] -= P_min1
    P_s2 = P_mono.copy(); P_s2[0] -= P_min2
    p_s1_leaves = certify_poly_nonneg(P_s1, trig(x * s1, True)[0], Q(1))
    p_s2_leaves = certify_poly_nonneg(P_s2, trig(x * s2, True)[0], Q(1))

    triples = [(int(t[0]), int(t[1]), int(t[2])) for t in cert["pyth_triples"]]
    a_splits = [Q(s[0], s[1]) for s in cert["a_splits"]]
    cases = cert["cases"]
    require(len(cases) == 4 and len(a_splits) == 3, "4-radius monotone ladder")

    # Verify strict radius monotonicity r4 < r3 < r2 < r1 and split ordering
    radii = [Q(c["r_num"], c["r_den"]) for c in cases]
    require(Q(0) < radii[3] < radii[2] < radii[1] < radii[0], "radius monotonicity r4 < r3 < r2 < r1")
    require(Q(350, 1000) < a_splits[2] < a_splits[1] < a_splits[0] < u, "a_split ordering")

    # Coupled Phi_opp + Phi_ann <= delta 8-subcase partition + pure-rational Legendre dual
    tau_boxes = [(Q(k, 8), Q(k + 1, 8)) for k in range(8)]
    lam_grid_full = (Q(7, 10), Q(85, 100), Q(1), Q(12, 10), Q(15, 10))

    def check_case(
        cfg: dict,
        g_lo_idx: int,
        g_hi_idx: int,
        g_den: int,
        a_floor: Q,
        a_dbl: Q,
        a_mid: Q,
        allow_middle_ord: bool,
    ) -> dict:
        name = cfg["name"]
        r = Q(cfg["r_num"], cfg["r_den"])
        t_cut = Q(cfg["t_cut_num"], cfg["t_cut_den"])
        z_cut = Q(cfg["z_cut_num"], cfg["z_cut_den"])
        z0 = Q(cfg["z0_num"], cfg["z0_den"])

        require(L_lo - z_cut - r > Q(1), f"{name}: opposite lift separation")
        require(trig(x * z_cut, True)[1] < t_cut, f"{name}: dual cutoff cos(x*z_cut) < t_cut")
        require(x * z_cut < pi_lo, f"{name}: z_cut < L0/2")

        cos_lo, cos_hi = trig(x * r, True)
        _, sin_hi = trig(x * r, False)
        b = Q(1) - cos_hi      # lower bound on phi(r) = 1 - cos(x*r)
        b_hi = Q(1) - cos_lo   # upper bound on phi(r)
        require(Q(0) < b <= b_hi < Q(1), f"{name}: b range")
        require(Q(1) / b > p[1] * p[1], f"{name}: completion of square")
        e = Q(4, 3) * m * r
        J = Q(1) - 2 * m + e - delta / b
        require(J > Q(17, 100), f"{name}: central weight J > 0.17")

        # Certify Pythagorean-tangent Chebyshev duals using b_hi (conservative K_hi >= tau_r)
        lines: list[tuple[Q, Q]] = []
        total_leaves = 0
        for raw_c in cfg["duals"]:
            ic, sl, lv = certify_pyth_envelope(
                raw_c, caps, cos_lo, cos_hi, sin_hi, b_hi, t_cut, triples, dual_scale
            )
            lines.append((ic, sl))
            total_leaves += lv

        # Lemma 1 checks
        s_mid = Q(1, 20)
        s_ord = Q(9, 200)
        beta_ord = Q(210)
        require(2 * r < s_mid, f"{name}: 2r < s_mid")
        require(B < Q(1) / (4 * r * r), f"{name}: B < 1/(4r^2)")
        require(Q(3, 2) * (Q(1) - B * (2 * r) ** 2) > Q(1), f"{name}: one active")
        require(Q(3, 4) * U <= a_mid * (Q(1) - B * (2 * r) ** 2), f"{name}: overlapping windows")
        require(
            U / (Q(1) - B * (r + s_mid / 2) ** 2) - a_mid <= a_mid * (Q(1) - B * s_mid * s_mid),
            f"{name}: separated windows at s_mid",
        )
        if allow_middle_ord:
            require(beta_ord < Q(1) / (4 * r * r), f"{name}: beta_ord < 1/(4r^2)")
            require(
                2 * (Q(1) - beta_ord * s_ord * s_ord) * (Q(1) - B * (r + s_ord / 2) ** 2) > Q(1),
                f"{name}: small two windows",
            )

        require(Q(1052, 1000) ** 2 > Q(4, 5) ** 2 * Q(6, 5) ** 3, f"{name}: peak factor")

        # Window radius upper bound R_max (tight per case!)
        # For case1 (r=0.0228, g <= 0.008), R_max = 235/10000; others 23/1000
        R_max = Q(235, 10000) if r > Q(21, 1000) else Q(23, 1000)
        require(s2 + R_max < L_lo - Q(1), f"{name}: s2 + R_max < L0 - 1")
        require(z0 + R_max < L_lo - Q(1), f"{name}: z0 + R_max < L0 - 1")
        if allow_middle_ord:
            R_ord_max = sqrt_up(2 * r * r)
            require(s_ord > R_ord_max, f"{name}: s_ord > R_ord_max")
            require(z0 + R_ord_max < L_lo - Q(1), f"{name}: z0 + R_ord_max < L0 - 1")
            require(delta < e * phi_lo(x, s_ord - R_ord_max), f"{name}: unfolded near excess")
            require(phi_lo(x, z0 - R_ord_max) > Q(1, 2), f"{name}: unfolded far excess")

        # Exact bathtub cosine-window curvature bound on |w| <= R_test_cap:
        # phi(w) >= phi_lo(x, R_test_cap) * min(1, w^2 / R_test_cap^2)
        R_test_cap = Q(44, 1000) if r > Q(21, 1000) else Q(52, 1000)
        require(x * R_test_cap < pi_lo, f"{name}: R_test_cap < L0/2")
        c_curv = phi_lo(x, R_test_cap) / (R_test_cap * R_test_cap)
        alpha = c_curv / b

        z_lift_min = z0 - r - R_max
        z_in_min = s2 - R_max
        z_var_min = z0 - 2 * r - R_test_cap
        require(Q(0) < z_lift_min < L_lo / 2, f"{name}: z_lift_min range")
        require(Q(0) < z_in_min < L_lo / 2, f"{name}: z_in_min range")
        require(Q(0) < z_var_min < L_lo / 2, f"{name}: z_var_min range")
        require(z0 - r > Q(0), f"{name}: z0 - r > 0")

        phi_lift = phi_lo(x, z_lift_min)
        phi_in = phi_lo(x, z_in_min)
        phi_var = phi_lo(x, z_var_min)
        phi_05 = phi_lo(x, s_mid - R_max)
        phi_14 = phi_lo(x, s1 - R_max)
        require(phi_lift > 0 and phi_in > 0 and phi_var > 0 and phi_05 > 0 and phi_14 > 0, f"{name}: positive phis")

        d05_num = e + delta / phi_05
        d14_num = e + delta / phi_14

        worst: dict[str, tuple[Q, int]] = {}
        counts: dict[str, int] = {}
        eta_v_grid = (Q(1, 2000), Q(1, 1000), Q(2, 1000)) if name == "case1" else (Q(2, 1000),)
        lam_grid = lam_grid_full if name == "case1" else (Q(1),)
        R_tight = r + Q(1, 10000)
        phi_in_tight = phi_lo(x, s2 - R_tight)
        phi_lift_tight = phi_lo(x, z0 - r - R_tight)

        for idx in range(g_lo_idx, g_hi_idx):
            g_lo = Q(idx, g_den)
            g_hi = Q(idx + 1, g_den)
            a_star = max(a_floor, u - g_hi)
            excess = g_hi / (Q(1) - B * r * r)
            mult = min(Q(1052, 1000), Q(1) + excess / (2 * a_star)) / a_star

            if a_star >= a_dbl:
                branch = f"{name}_double"
                lam = 4 * B * r * r
                require(r * r * (Q(1) + excess / a_star) < R_max * R_max, f"{name}: R_dbl <= R_max at {idx}")
                # 2-step extended doubled window:
                # Step 1: 0.05 < |z| <= 0.14 => A(z) <= d05_num * mult <= a_star * P_min1
                # Step 2: 0.14 < |z| <= 0.225 => A(z) <= d14_num * mult <= a_star * P_min2
                require(d05_num * mult <= a_star * P_min1, f"{name}: step1 s1=0.14 check at {idx}")
                require(d14_num * mult <= a_star * P_min2, f"{name}: step2 s2=0.225 check at {idx}")

                guard = max(ic + sl * a_star for ic, sl in lines)
                require(guard > 0, f"{name}: guard > 0 at band {idx}")
                q_lo = a_star - delta / (2 * guard)
                require(Q(0) < q_lo < 2 * m and excess < q_lo, f"{name}: primary mass q_lo at {idx}")
                scale_q = Q(1) + excess / q_lo
                require(r * r * scale_q < R_max * R_max, f"{name}: primary window R <= R_max at {idx}")
                use_tight = (r * r * scale_q < R_tight * R_tight) and (r * r * (Q(1) + excess / a_star) < R_tight * R_tight)
                phi_in_b = phi_in_tight if use_tight else phi_in
                phi_lift_b = phi_lift_tight if use_tight else phi_lift

                var = r * r * excess / q_lo
                gamma0 = (q_lo / (2 * m)) ** 2 / 3
                p_tilde_max = (R_test_cap * 2 * m / q_lo) * Q(999, 1000)
                require(p_tilde_max * q_lo / (2 * m) < R_test_cap, f"{name}: test radius < R_test_cap")

                # Verify EVERY tau subcase in coupled Phi_opp + Phi_ann <= delta via pure-rational Legendre dual
                band_margin: Q | None = None
                for t_lo, t_hi in tau_boxes:
                    inner_num = e + (Q(1) - t_lo) * delta / phi_in_b
                    lift_num = e + t_hi * delta / phi_lift_b
                    cap = max(inner_num * mult, lift_num * scale_q * sqrt_up(scale_q) / q_lo)
                    require(cap < a_star, f"{name}: cap < a_star at band {idx}")

                    c_err = q_lo * t_hi * delta / (4 * m * m * phi_var)
                    E_lo = t_lo * delta / b
                    E_hi = t_hi * delta / b
                    best_extra: Q | None = None
                    for eta_v in eta_v_grid:
                        k_var = (Q(1) - eta_v) * gamma0
                        eps = (c_err * c_err) / (4 * eta_v * gamma0)
                        w_tot = var + eps
                        if k_var * p_tilde_max * p_tilde_max - w_tot > Q(1) / alpha:
                            for lval in lam_grid:
                                base_ex = (Q(1) + 2 * lval * alpha * w_tot) ** 2 / (2 * lval * alpha * k_var)
                                ex = base_ex - (Q(1) - lval) * E_lo if lval <= Q(1) else base_ex + (lval - Q(1)) * E_hi
                                if best_extra is None or ex < best_extra:
                                    best_extra = ex
                    require(best_extra is not None, f"{name}: large arc check failed at band {idx}")

                    c_sq = ((u - cap / 2) * p[1]) ** 2 / (Q(1) / b - p[1] * p[1])
                    gap = J - u * u - c_sq
                    mg = gap + (Q(1) - lam) * u * g_lo - (Q(1) - u) * cap - best_extra
                    if band_margin is None or mg < band_margin:
                        band_margin = mg

                require(band_margin is not None and band_margin > 0, f"{name}: nonpositive margin at band {idx}")
                margin = band_margin
            elif allow_middle_ord and a_star >= a_mid:
                branch = f"{name}_middle"
                lam = 4 * B * r * r
                cap = (2 * e + 2 * delta) * mult
                require(cap < a_star, f"{name}: cap < a_star at band {idx}")
                c_sq = ((u - cap / 2) * p[1]) ** 2 / (Q(1) / b - p[1] * p[1])
                gap = J - u * u - c_sq
                margin = gap + (Q(1) - lam) * u * g_lo - (Q(1) - u) * cap
                require(margin > 0, f"{name}: nonpositive margin at band {idx} ({branch})")
            else:
                require(allow_middle_ord, f"{name}: unexpected low a_star={a_star}")
                branch = f"{name}_ordinary"
                lam = B / beta_ord
                cap = (2 * e + 2 * delta) * mult
                require(cap < a_star, f"{name}: cap < a_star at band {idx}")
                c_sq = ((u - cap / 2) * p[1]) ** 2 / (Q(1) / b - p[1] * p[1])
                gap = J - u * u - c_sq
                margin = gap + (Q(1) - lam) * u * g_lo - (Q(1) - u) * cap
                require(margin > 0, f"{name}: nonpositive margin at band {idx} ({branch})")

            counts[branch] = counts.get(branch, 0) + 1
            if branch not in worst or margin < worst[branch][0]:
                worst[branch] = (margin, idx)

        return {
            "name": name,
            "J": J,
            "b": b,
            "dual_leaves": total_leaves,
            "counts": counts,
            "worst": worst,
        }

    # Case 1: a_{r1} >= 0.398 => g = L - a_{r1} <= U - 0.398 = 0.0075
    g1_den = 100000
    g1_hi = 760
    require(Q(g1_hi, g1_den) >= U - a_splits[0], "case1 g coverage")
    res1 = check_case(cases[0], 0, g1_hi, g1_den, a_splits[0], a_splits[0], Q(335, 1000), False)

    # Case 2: a_{r1} < 0.398 and a_{r2} >= 0.391 => g in [u - 0.398, U - 0.391]
    g2_den = 100000
    g2_lo = 490
    g2_hi = 1460
    require(Q(g2_lo, g2_den) <= u - a_splits[0], "case2 g_lo <= u - a_split0")
    require(Q(g2_hi, g2_den) >= U - a_splits[1], "case2 g_hi >= U - a_split1")
    res2 = check_case(cases[1], g2_lo, g2_hi, g2_den, a_splits[1], a_splits[1], Q(335, 1000), False)

    # Case 3: a_{r2} < 0.391 and a_{r3} >= 0.380 => g in [u - 0.391, U - 0.380]
    g3_den = 10000
    g3_lo = 119
    g3_hi = 256
    require(Q(g3_lo, g3_den) <= u - a_splits[1], "case3 g_lo <= u - a_split1")
    require(Q(g3_hi, g3_den) >= U - a_splits[2], "case3 g_hi >= U - a_split2")
    res3 = check_case(cases[2], g3_lo, g3_hi, g3_den, a_splits[2], a_splits[2], Q(335, 1000), False)

    # Case 4: a_{r3} < 0.380 => g in [u - 0.380, U - 0.17]
    g4_den = 10000
    g4_lo = 229
    g4_hi = 2360
    require(Q(g4_lo, g4_den) <= u - a_splits[2], "case4 g_lo <= u - a_split2")
    require(Q(g4_hi, g4_den) >= U - Q(17, 100), "case4 g_hi >= U - 0.17")
    res4 = check_case(cases[3], g4_lo, g4_hi, g4_den, Q(17, 100), Q(350, 1000), Q(335, 1000), True)

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 10**6
    all_res = [res1, res2, res3, res4]
    total_bands = sum(sum(r["counts"].values()) for r in all_res)
    total_dual_leaves = sum(r["dual_leaves"] for r in all_res)
    global_min_margin = min(val for r in all_res for (val, _) in r["worst"].values())

    if verbose:
        print(f"CERTIFIED: C_1c <= {m} (strictly below [Iqb2026v] {live_ub}, gain = {live_ub - m})")
        print(f"  L0 in ({L_lo * 10**6 // 1}e-6, {q_ceil(L_hi * 10**6)}e-6), delta = {delta * 10**12 // 1}e-12")
        print(f"  kernel deg={N_w-1}: u = {u * 10**12 // 1}e-12, U_exact = {U_exact * 10**12 // 1}e-12")
        print(f"  kernel Bernstein leaves: nonneg={p_nonneg_leaves}, s1={p_s1_leaves}, s2={p_s2_leaves}")
        print(f"  total bands = {total_bands}, total dual leaves = {total_dual_leaves}")
        for r in all_res:
            print(f"  {r['name']}: dual_leaves={r['dual_leaves']}, J={r['J'] * 10**9 // 1}e-9")
            for br, (val, idx) in r["worst"].items():
                print(f"    {br:18s}: bands={r['counts'][br]:4d}, worst_idx={idx:4d}, floor_margin_1e18={val * 10**18 // 1}")
        print(f"  global min margin = {global_min_margin * 10**12 // 1}e-12 ({elapsed_ms} ms)")

    return {
        "m": m,
        "gain": live_ub - m,
        "global_min_margin": global_min_margin,
        "total_bands": total_bands,
        "total_dual_leaves": total_dual_leaves,
        "elapsed_ms": elapsed_ms,
    }


def run_negative_controls(cert: dict) -> tuple[int, int]:
    """Run 8 planted-error negative controls; every control MUST be rejected."""
    controls: list[tuple[str, dict]] = []

    c1 = copy.deepcopy(cert)
    c1["m_num"] = 41075340
    controls.append(("NC1_too_low_m", c1))

    c2 = copy.deepcopy(cert)
    c2["kernel_p"][0] -= 50000000
    c2["kernel_p"][1] += 50000000
    controls.append(("NC2_bad_kernel_p", c2))

    c3 = copy.deepcopy(cert)
    c3["cases"][0]["duals"][0][0] += 10**6
    controls.append(("NC3_bad_dual_intercept", c3))

    c4 = copy.deepcopy(cert)
    c4["cases"][1]["r_num"] = c4["cases"][0]["r_num"]
    controls.append(("NC4_nonmonotone_radii", c4))

    c5 = copy.deepcopy(cert)
    c5["cases"][0]["z_cut_num"] = 390
    controls.append(("NC5_bad_z_cut_separation", c5))

    c6 = copy.deepcopy(cert)
    c6["a_splits"][0][0] = 402
    controls.append(("NC6_bad_a_split_gap", c6))

    c7 = copy.deepcopy(cert)
    c7["pyth_triples"][0][2] += 1
    controls.append(("NC7_invalid_pyth_triple", c7))

    c8 = copy.deepcopy(cert)
    c8["cases"][0]["duals"][0][-1] = -1
    controls.append(("NC8_negative_dual_slope", c8))

    rejected = 0
    for name, bad_cert in controls:
        try:
            verify_certificate(bad_cert, verbose=False)
        except VerificationError as exc:
            print(f"  [PASS] {name:26s} rejected: {exc}")
            rejected += 1
        else:
            print(f"  [FAIL] {name:26s} WAS NOT REJECTED!")
    return rejected, len(controls)


def main() -> int:
    script_path = Path(__file__).resolve()
    verify_ast_hygiene(script_path)
    print("[AST ] 0 float literals, 0 float() calls, 0 assert statements")
    cert_path = script_path.parent / "certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    verify_certificate(cert, verbose=True)
    print("\nNegative controls:")
    rej, tot = run_negative_controls(cert)
    require(rej == tot, f"negative controls failed: {rej}/{tot}")
    print(f"ALL CHECKS PASSED ({rej}/{tot} negative controls rejected).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
