#!/usr/bin/env python3
"""
Exact zero-float rational verifier for the upper bound
    C_1c <= 82151 / 200000 = 0.410755
on the Barnard-Steinerberger autocorrelation constant.

Pure Python standard library only (fractions.Fraction, int, math.{comb,factorial,isqrt,lcm}).
Zero float operations, zero assert statements.
"""

from __future__ import annotations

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
        # 10 terms (j=0..9): last term j=9 is negative, so partial sum is a lower bound,
        # and adding the j=10 positive term gives an upper bound.
        lo = sum(Q((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(10))
        hi = lo + Q(1, 21 * n**21)
        return lo, hi

    a_lo, a_hi = atan_inv(5)
    b_lo, b_hi = atan_inv(239)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


@lru_cache(maxsize=None)
def trig(z: Q, cosine: bool = False) -> tuple[Q, Q]:
    """Exact outward-rounded enclosure (lo, hi) of sin(z) or cos(z) via degree-364 Taylor."""
    require(abs(z) < 110, "Taylor range")
    val = sum(
        Q((-1) ** (j // 2), factorial(j)) * (z**j)
        for j in range(0 if cosine else 1, 365, 2)
    )
    err = abs(z) ** 365 / factorial(365)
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


def certify_poly_nonneg(poly: list[Q], lo: Q, hi: Q, max_depth: int = 32) -> int:
    """Certify poly(t) >= 0 for all t in [lo, hi] via exact integer Bernstein bisection."""
    require(lo < hi, "Bernstein interval order")
    n = len(poly) - 1
    # Shift and scale poly to [0, 1]: q(s) = poly(lo + s * (hi - lo))
    c = [
        sum(poly[i] * comb(i, j) * (lo ** (i - j)) for i in range(j, n + 1)) * ((hi - lo) ** j)
        for j in range(n + 1)
    ]
    # Convert power basis on [0, 1] to Bernstein basis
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


def certify_envelope(
    dual: dict,
    caps: list[Q],
    width: Q,
    t_cut: Q,
    dual_scale: int,
) -> tuple[Q, Q, int]:
    """
    Certify F_eta(t) >= sum_{j=0}^d f_j T_j(t) + h * K(t) on [-1, 1],
    where F_eta(t) = 1_{t > t_cut} * max(0, (1 - eta)*(1 - t) - (1/eta - 1)*width)
    and K(t) = max(0, 1 - (1 - t)/width).
    Returns (intercept, slope h, bernstein_leaves).
    """
    eta = Q(dual["eta_num"], dual["eta_den"])
    require(Q(0) < eta < Q(1), "eta range")
    raw = dual["coeffs"]
    require(all(type(v) is int for v in raw), "dual integer coeffs")
    vals = [Q(v, dual_scale) for v in raw]
    weights, h = vals[:-1], vals[-1]
    require(h >= 0 and len(weights) == len(caps) + 1, "dual size or negative slope")

    c1 = Q(1) - eta
    c2 = Q(1) / eta - Q(1)
    t_zero = Q(1) - (Q(1) / eta) * width
    edges = [Q(-1), t_cut, t_zero, Q(1) - width, Q(1)]
    require(
        edges[0] < edges[1] < edges[2] < edges[3] < edges[4],
        "envelope piece order",
    )

    base = [-c for c in chebyshev_to_monomial(weights)]
    leaves = 0
    for j, (left, right) in enumerate(zip(edges, edges[1:])):
        poly = base.copy()
        if j == 1:
            # F_eta(t) = c1 * (1 - t) - c2 * width = (c1 - c2 * width) - c1 * t
            poly[0] += c1 - c2 * width
            poly[1] -= c1
        elif j == 3:
            # -h * K(t) = -h * (1 - (1 - t)/width) = h * (1/width - 1) - (h/width) * t
            poly[0] += h * (Q(1) / width - Q(1))
            poly[1] -= h / width
        leaves += certify_poly_nonneg(poly, left, right)

    intercept = weights[0] - sum(abs(w) * cap for w, cap in zip(weights[1:], caps))
    return intercept, h, leaves


def verify_certificate(cert: dict, verbose: bool = True) -> dict:
    """Full exact rational verification of C_1c <= m from certificate dict."""
    t0_ns = time.perf_counter_ns()

    m = Q(cert["m_num"], cert["m_den"])
    x = Q(cert["x_num"], cert["x_den"])
    B = Q(cert["B"])
    dual_scale = int(cert["dual_scale"])
    dual_deg = int(cert["dual_deg"])
    a_split = Q(cert["a_split_num"], cert["a_split_den"])

    # Strict improvement over live record 821517 / 2000000 = 0.4107585
    live_ub = Q(821517, 2000000)
    require(Q(4107, 10000) < m < live_ub, "target m must strictly beat live UB")
    require(dual_scale > 0 and dual_deg >= 14, "dual_scale/deg")

    # Period L0 = 2*pi / x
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

    # Nonnegative trigonometric kernel P(z) = |sum w_k e^{i k x z} / S|^2 = sum p_j cos(j x z)
    w_int = cert["kernel_w"]
    require(all(type(v) is int for v in w_int) and len(w_int) >= 2, "kernel_w ints")
    S_w = sum(w_int)
    require(S_w != 0, "kernel_w nonzero sum")
    N_w = len(w_int)
    p = [
        Q((2 if i else 1) * sum(y * z for y, z in zip(w_int, w_int[i:])), S_w * S_w)
        for i in range(N_w)
    ]
    require(sum(p) == Q(1), "kernel normalization")
    require(min(p) > 0, "kernel positive Fourier coefficients")
    require(sum(p[j] * ((x * j) ** 2) for j in range(1, N_w)) <= 2 * B, "kernel curvature B")
    require(N_w - 1 <= dual_deg, "kernel degree <= dual_deg")

    u = p[0] + sum(p[j] * caps[j - 1] for j in range(2, N_w))
    U_exact = u + p[1] * caps[0]
    U = Q(406, 1000)
    require(Q(4, 10) < u < U_exact < U, "uniform cap U")

    # Certify P(z) >= P_min = 17/100 on |z| <= s_dbl = 1/5 (t = cos(x*z) in [cos_lo(x/5), 1])
    s_dbl = Q(1, 5)
    require(x * s_dbl < pi_lo, "s_dbl within half period")
    t_sdbl_lo = trig(x * s_dbl, True)[0]
    P_min = Q(17, 100)
    P_mono = chebyshev_to_monomial(p)
    P_shifted = P_mono.copy()
    P_shifted[0] -= P_min
    p_leaves = certify_poly_nonneg(P_shifted, t_sdbl_lo, Q(1))

    # Extract Case 1 and Case 2 radii and verify monotonicity r2 < r1 (so a_{r2} <= a_{r1})
    c1_cfg = cert["case1"]
    c2_cfg = cert["case2"]
    r1 = Q(c1_cfg["r_num"], c1_cfg["r_den"])
    r2 = Q(c2_cfg["r_num"], c2_cfg["r_den"])
    require(Q(0) < r2 < r1, "two-radius monotonicity r2 < r1")
    require(Q(17, 100) < a_split < u, "a_split range")

    # Helper: verify Lemma 1 + doubled/middle/ordinary bands for a given radius config
    def check_case(
        cfg: dict,
        case_name: str,
        g_lo_idx: int,
        g_hi_idx: int,
        g_den: int,
        a_floor: Q,
        a_dbl: Q,
        a_mid: Q,
        allow_middle_ord: bool,
    ) -> dict:
        r = Q(cfg["r_num"], cfg["r_den"])
        t_cut = Q(cfg["t_cut_num"], cfg["t_cut_den"])
        z_cut = Q(cfg["z_cut_num"], cfg["z_cut_den"])
        z0 = Q(cfg["z0_num"], cfg["z0_den"])

        # Opposite-lift separation and dual cutoff
        require(L_lo - z_cut - r > Q(1), f"{case_name}: opposite lift separation")
        require(trig(x * z_cut, True)[1] < t_cut, f"{case_name}: dual cutoff cos(x*z_cut) < t_cut")
        require(x * z_cut < pi_lo, f"{case_name}: z_cut < L0/2")

        b = phi_lo(x, r)
        require(Q(0) < b < Q(1), f"{case_name}: b range")
        require(Q(1) / b > p[1] * p[1], f"{case_name}: completion of square")
        e = Q(4, 3) * m * r
        J = Q(1) - 2 * m + e - delta / b
        require(J > Q(17, 100), f"{case_name}: central weight J > 0.17")

        # Certify all Chebyshev dual envelopes for this radius
        width = (x * r) ** 2 / 2
        lines: list[tuple[Q, Q]] = []
        total_leaves = 0
        for dual in cfg["duals"]:
            ic, sl, lv = certify_envelope(dual, caps, width, t_cut, dual_scale)
            lines.append((ic, sl))
            total_leaves += lv

        # Lemma 1 checks
        s_mid = Q(1, 20)  # 0.05
        s_ord = Q(9, 200)  # 0.045
        beta_ord = Q(210)
        require(2 * r < s_mid, f"{case_name}: 2r < s_mid")
        require(B < Q(1) / (4 * r * r), f"{case_name}: B < 1/(4r^2)")
        require(Q(3, 2) * (Q(1) - B * (2 * r) ** 2) > Q(1), f"{case_name}: one active")
        require(Q(3, 4) * U <= a_mid * (Q(1) - B * (2 * r) ** 2), f"{case_name}: overlapping windows")
        require(
            U / (Q(1) - B * (r + s_mid / 2) ** 2) - a_mid <= a_mid * (Q(1) - B * s_mid * s_mid),
            f"{case_name}: separated windows at s_mid",
        )
        if allow_middle_ord:
            require(beta_ord < Q(1) / (4 * r * r), f"{case_name}: beta_ord < 1/(4r^2)")
            require(
                2 * (Q(1) - beta_ord * s_ord * s_ord) * (Q(1) - B * (r + s_ord / 2) ** 2) > Q(1),
                f"{case_name}: small two windows",
            )

        # Peak of rho*(2-rho)^(3/2) <= 1.052
        require(Q(1052, 1000) ** 2 > Q(4, 5) ** 2 * Q(6, 5) ** 3, f"{case_name}: peak factor")

        # Window radius upper bound R_max for Lemma 2
        R_max = Q(23, 1000)
        require(s_dbl + R_max < L_lo - Q(1), f"{case_name}: s_dbl + R_max < L0 - 1")
        require(z0 + R_max < L_lo - Q(1), f"{case_name}: z0 + R_max < L0 - 1")
        if allow_middle_ord:
            # For ordinary/middle regimes on s_ord < |z| <= z0: only W=1 meets window,
            # and H-mass <= delta / phi(s_ord - R_ord_max) < e
            R_ord_max = sqrt_up(2 * r * r)
            require(s_ord > R_ord_max, f"{case_name}: s_ord > R_ord_max")
            require(z0 + R_ord_max < L_lo - Q(1), f"{case_name}: z0 + R_ord_max < L0 - 1")
            require(delta < e * phi_lo(x, s_ord - R_ord_max), f"{case_name}: unfolded near excess")
            require(phi_lo(x, z0 - R_ord_max) > Q(1, 2), f"{case_name}: unfolded far excess")

        # Opposite-lift rectangle geometry (no pre-enlargement: S1, S2 partition [z0, L0 - z0])
        z_rect = L_hi / 2 - z0 + r
        require(z_rect < L_lo - Q(1), f"{case_name}: rectangle diameter < L0 - 1")
        require(x * z_rect < pi_lo, f"{case_name}: z_rect < L0/2")
        # Monotonicity of (1 - cos t)/t^2 on (0, pi]: lower bound on phi(z)/z^2 is phi_lo(z_rect)/z_rect^2
        c_curv = phi_lo(x, z_rect) / (z_rect * z_rect)
        alpha = c_curv / b

        # Lower bounds on phi for lift_cap, inner_cap (at s_dbl = 0.20), and Lemma 4 variance test
        R_test_cap = Q(55, 1000)
        z_lift_min = z0 - r - R_max
        z_in_min = s_dbl - R_max
        z_var_min = z0 - 2 * r - R_test_cap
        require(Q(0) < z_lift_min < L_lo / 2, f"{case_name}: z_lift_min range")
        require(Q(0) < z_in_min < L_lo / 2, f"{case_name}: z_in_min range")
        require(Q(0) < z_var_min < L_lo / 2, f"{case_name}: z_var_min range")
        require(z0 - r > Q(0), f"{case_name}: S_k~ inside (0, L0)")

        phi_lift = phi_lo(x, z_lift_min)
        phi_in = phi_lo(x, z_in_min)
        phi_var = phi_lo(x, z_var_min)
        require(phi_lift > 0 and phi_in > 0 and phi_var > 0, f"{case_name}: positive phi mins")

        inner_num = e + delta / phi_in
        lift_num = e + delta / phi_lift

        # Extended s_dbl = 0.20 check: on 0.05 < |z| <= 0.20, A(z) <= D_05 <= a_dbl * P_min <= theta * P(z)
        # Check R_dbl_max for doubled bands: we verify r^2 * (1 + V/a) <= R_max^2 per band below!
        phi_05 = phi_lo(x, s_mid - R_max)
        require(phi_05 > 0, f"{case_name}: phi_05 > 0")
        d05_num = e + delta / phi_05

        worst: dict[str, tuple[Q, int]] = {}
        counts: dict[str, int] = {}
        eta_v = Q(4, 1000)  # 0.004

        for idx in range(g_lo_idx, g_hi_idx):
            g_lo = Q(idx, g_den)
            g_hi = Q(idx + 1, g_den)
            a_star = max(a_floor, u - g_hi)
            excess = g_hi / (Q(1) - B * r * r)
            mult = min(Q(1052, 1000), Q(1) + excess / (2 * a_star)) / a_star

            if a_star >= a_dbl:
                branch = f"{case_name}_double"
                lam = 4 * B * r * r
                # Verify R_dbl^2 <= R_max^2 for both nu and mu|_{[-r,r]}
                # For nu: R^2 = r^2 * (2 - a/q) <= r^2 * (1 + excess/a_star)
                require(r * r * (Q(1) + excess / a_star) < R_max * R_max, f"{case_name}: R_dbl <= R_max")
                # Extended s_dbl = 0.20 check: A(z) <= d05_num * mult <= a_star * P_min <= theta * P(z)
                require(d05_num * mult <= a_star * P_min, f"{case_name}: extended s_dbl=0.20 check")

                guard = max(ic + sl * a_star for ic, sl in lines)
                require(guard > 0, f"{case_name}: guard > 0 at band {idx}")
                q_lo = a_star - delta / (2 * guard)
                require(Q(0) < q_lo < 2 * m and excess < q_lo, f"{case_name}: primary mass q_lo")
                scale_q = Q(1) + excess / q_lo
                require(r * r * scale_q < R_max * R_max, f"{case_name}: primary window R <= R_max")

                cap = max(inner_num * mult, lift_num * scale_q * sqrt_up(scale_q) / q_lo)

                # Lemma 4 variance bound: sigma^2 >= (1 - eta_v)*gamma0 * p~^2 - eps - var
                var = r * r * excess / q_lo
                gamma0 = (q_lo / (2 * m)) ** 2 / 3
                k_var = (Q(1) - eta_v) * gamma0
                c_err = q_lo * delta / (4 * m * m * phi_var)
                eps = (c_err * c_err) / (4 * eta_v * gamma0)
                p_tilde_max = Q(11, 100)
                require(p_tilde_max * q_lo / (2 * m) < R_test_cap, f"{case_name}: test radius < 0.055")
                require(k_var * p_tilde_max * p_tilde_max - var - eps > Q(1) / alpha, f"{case_name}: large arc")
                extra = (Q(1) + 2 * alpha * (var + eps)) ** 2 / (2 * alpha * k_var)
            elif allow_middle_ord and a_star >= a_mid:
                branch = f"{case_name}_middle"
                lam = 4 * B * r * r
                cap = (2 * e + 2 * delta) * mult
                extra = Q(0)
            else:
                require(allow_middle_ord, f"{case_name}: unexpected low a_star={a_star}")
                branch = f"{case_name}_ordinary"
                lam = B / beta_ord
                cap = (2 * e + 2 * delta) * mult
                extra = Q(0)

            require(cap < a_star, f"{case_name}: cap < a_star at band {idx}")
            # Exact completion of square with (u - cap/2)*p1:
            c_sq = ((u - cap / 2) * p[1]) ** 2 / (Q(1) / b - p[1] * p[1])
            gap = J - u * u - c_sq
            margin = gap + (Q(1) - lam) * u * g_lo - (Q(1) - u) * cap - extra
            require(margin > 0, f"{case_name}: nonpositive margin at band {idx} ({branch})")

            counts[branch] = counts.get(branch, 0) + 1
            if branch not in worst or margin < worst[branch][0]:
                worst[branch] = (margin, idx)

        return {
            "J": J,
            "b": b,
            "dual_leaves": total_leaves,
            "counts": counts,
            "worst": worst,
        }

    # CASE 1: a_{r1} >= a_split => g = L - a_{r1} <= U - a_split
    g1_den = 100000
    g1_hi = 1600  # 0.0160 > U - 0.391 = 0.015
    require(Q(g1_hi, g1_den) >= U - a_split, "case1 g coverage >= U - a_split")
    res1 = check_case(
        c1_cfg,
        case_name="case1",
        g_lo_idx=0,
        g_hi_idx=g1_hi,
        g_den=g1_den,
        a_floor=a_split,
        a_dbl=a_split,
        a_mid=Q(335, 1000),
        allow_middle_ord=False,
    )

    # CASE 2: a_{r1} < a_split => a_{r2} <= a_{r1} < a_split => g = L - a_{r2} > u - a_split
    g2_den = 10000
    g2_lo = 119  # 0.0119 < u - 0.391 = 0.01199...
    g2_hi = 2400  # 0.2400 > U - 0.17 = 0.236
    require(Q(g2_lo, g2_den) <= u - a_split, "case2 g_lo <= u - a_split (no gap)")
    require(Q(g2_hi, g2_den) >= U - Q(17, 100), "case2 g_hi >= U - 0.17")
    res2 = check_case(
        c2_cfg,
        case_name="case2",
        g_lo_idx=g2_lo,
        g_hi_idx=g2_hi,
        g_den=g2_den,
        a_floor=Q(17, 100),
        a_dbl=Q(c2_cfg["a_dbl_num"], c2_cfg["a_dbl_den"]),
        a_mid=Q(c2_cfg["a_mid_num"], c2_cfg["a_mid_den"]),
        allow_middle_ord=True,
    )

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 10**6
    if verbose:
        print(f"CERTIFIED: C_1c <= {m} (strictly below live UB {live_ub}, gain = {live_ub - m})")
        print(f"  L0 in ({L_lo * 10**6 // 1}e-6, {q_ceil(L_hi * 10**6)}e-6), delta = {delta * 10**12 // 1}e-12")
        print(f"  kernel u = {u * 10**12 // 1}e-12, U_exact = {U_exact * 10**12 // 1}e-12, P_min_leaves = {p_leaves}")
        for name, res in [("case1", res1), ("case2", res2)]:
            print(f"  {name}: dual_leaves={res['dual_leaves']}, J={res['J'] * 10**9 // 1}e-9")
            for br, (val, idx) in res["worst"].items():
                print(f"    {br:16s}: bands={res['counts'][br]:4d}, worst_idx={idx:4d}, floor_margin_1e18={val * 10**18 // 1}")
        print(f"  elapsed: {elapsed_ms} ms")

    return {
        "m": m,
        "gain": live_ub - m,
        "p_leaves": p_leaves,
        "res1": res1,
        "res2": res2,
        "elapsed_ms": elapsed_ms,
    }


def run_negative_controls(cert: dict) -> tuple[int, int]:
    """Run 8 planted-error negative controls; every control MUST be rejected."""
    controls: list[tuple[str, dict]] = []

    # NC1: Unprovably low target m = 82150/200000 = 0.410750
    c1 = copy.deepcopy(cert)
    c1["m_num"] = 82150
    controls.append(("NC1_too_low_m", c1))

    # NC2: Corrupted kernel weight
    c2 = copy.deepcopy(cert)
    c2["kernel_w"][0] += 500
    controls.append(("NC2_bad_kernel_w", c2))

    # NC3: Perturbed Chebyshev dual intercept (+1e-4) violates envelope
    c3 = copy.deepcopy(cert)
    c3["case1"]["duals"][0]["coeffs"][0] += 10**6
    controls.append(("NC3_bad_dual_intercept", c3))

    # NC4: Reversed radii r2 >= r1 violates monotonicity a_{r2} <= a_{r1}
    c4 = copy.deepcopy(cert)
    c4["case2"]["r_num"] = c4["case1"]["r_num"]
    c4["case2"]["r_den"] = c4["case1"]["r_den"]
    controls.append(("NC4_nonmonotone_radii", c4))

    # NC5: z_cut too large violates opposite-lift separation L_lo - z_cut - r > 1
    c5 = copy.deepcopy(cert)
    c5["case1"]["z_cut_num"] = 390
    controls.append(("NC5_bad_z_cut_separation", c5))

    # NC6: a_split pushed too low leaves gap between Case 1 and Case 2
    c6 = copy.deepcopy(cert)
    c6["a_split_num"] = 395
    controls.append(("NC6_bad_a_split_gap", c6))

    # NC7: t_cut pushed below cos(x * z_cut) violates dual cutoff
    c7 = copy.deepcopy(cert)
    c7["case1"]["t_cut_num"] = -125
    controls.append(("NC7_bad_t_cut", c7))

    # NC8: Negative slope h in Chebyshev dual
    c8 = copy.deepcopy(cert)
    c8["case2"]["duals"][0]["coeffs"][-1] = -1
    controls.append(("NC8_negative_dual_slope", c8))

    passed = 0
    for name, bad_cert in controls:
        try:
            verify_certificate(bad_cert, verbose=False)
        except VerificationError as exc:
            passed += 1
            print(f"  [PASS] {name}: rejected ({exc})")
        else:
            print(f"  [FAIL] {name}: UNEXPECTEDLY ACCEPTED!")
    return passed, len(controls)


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "certificate.json"
    cert = json.loads(cert_path.read_text())
    verify_certificate(cert, verbose=True)
    print("\nRunning planted-error negative controls:")
    passed, total = run_negative_controls(cert)
    print(f"Negative controls: {passed}/{total} rejected as expected.")
    if passed != total:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
