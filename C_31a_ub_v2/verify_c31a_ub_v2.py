#!/usr/bin/env python3
"""
Standalone zero-float exact verifier for C_31a (Binary Chvatal-Sankoff constant):
  C_31a < 8219629193816215 / 10^16 = 0.8219629193816215*

Pure Python 3 stdlib only (ast, json, fractions, pathlib, sys).
Zero float literals, zero float() calls, zero assert statements, zero external deps.

Builds directly on [Tom2026]'s certified h = 13 Lueker automaton M_13
(z = 223/625, lambda = 8116075413730513074 / 2^64) and [Gu2026]'s run-shortening
KL-divergence redistribution framework (b = 25, k = 26), introducing two new
exact refinements over live [TirC31a2026] (0.8219629193816920*) and open PR #1111
([TirC31a2026-v2], 0.8219629193816782*):
  1. Extended Chain Covering Lemma for h <= p' < p < 2h - 1:
     Operation 2 of [Gu2026] applies verbatim for every p in {h + 1, ..., 2h - 2}
     and p' in {h, ..., p - 1}. When w = p - p' < j = 2h - 1 - p', the j modified
     gaps partition into w disjoint residue-class chains modulo w: r_0 = j mod w
     chains of length q_0 + 1 and w - r_0 chains of length q_0 = floor(j / w).
     For length-2 chains (e_0 = min(x_0, x_1), e_1 = min(x_1, x_2)), exact case
     summation yields per-chain factor kappa_2 = (1 + z - z^2) / (1 - z), giving
     exact edge-ratio penalty rho = kappa_2 / kappa_1 = (1 + z - z^2) / (1 - z^2)
     for p = 24 -> p' = 14 (d = -1 -> d' = -11) and rho^2 for p = 23 -> p' = 13
     (d = -2 -> d' = -12).
  2. Coupled partial-order redistribution across all 12 negative columns d = -1..-12:
     Adding the two transitive edges (-1, s) -> (-11, s') and (-2, s) -> (-12, s')
     (s' <= s) with capacities A_{-11} = rho^{-1} [r(1+z)]^{-11} and
     A_{-12} = rho^{-2} [r(1+z)]^{-12} forces any upper set taking a tail of d = -11
     (resp. d = -12) to also take the corresponding positive tail of d = -1 (resp.
     d = -2). This eliminates the m = 10, 11 upper-set bottleneck completely with
     pure unperturbed multipliers g_t = P_t / Q_t and minimum upper-set slack
     > 0.00523 across all m >= 0.

Certifies:
  1. Self-AST audit (0 float literals, 0 float() calls, 0 assert, 0 forbidden imports).
  2. Exact calibrations of [Tom2026] base bound, [Gu2026] (j_max = 6), and
     [TirC31a2026] (j_max = 10).
  3. Exact zero-float proof of all parameter inequalities, edge weight bounds,
     slice-mass identities, sign-change and prefix-growth bounds, rigorous tail
     enclosures for Z(m) and B(m), all coupled upper-set max-flow inequalities
     for m = 0..13 (and analytic positivity for m >= 14), atanh logarithm enclosures,
     and C_31a < 8219629193816215 / 10^16.
  4. Deterministic zero-float Covering Lemma audit on M_3, M_5, and M_13 (explicitly
     testing p = 24 -> p' = 14 and p = 23 -> p' = 13 on real canonical paths of M_13).
  5. 8/8 planted-error negative controls strictly rejected.
"""

import ast
import json
from fractions import Fraction as Q
from pathlib import Path
import sys


CERT_PATH = Path(__file__).resolve().parent / "c31a_ub_v2_cert.json"


def audit_self_ast():
    """Verify zero float literals, zero float() calls, zero assert, zero forbidden imports."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(__file__))
    forbidden_mods = {"math", "cmath", "decimal", "numpy", "scipy", "random", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError(f"AST audit failed: float literal {node.value!r}")
        if isinstance(node, ast.Assert):
            raise RuntimeError("AST audit failed: assert statement forbidden")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_mods:
                    raise RuntimeError(f"AST audit failed: forbidden import {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in forbidden_mods:
                raise RuntimeError(f"AST audit failed: forbidden import from {node.module}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise RuntimeError("AST audit failed: float() call forbidden")


def dyadic_floor(fr, bits=110):
    """Exact dyadic rational <= fr with denominator 2^bits."""
    return Q((fr.numerator << bits) // fr.denominator, 1 << bits)


def dyadic_ceil(fr, bits=110):
    """Exact dyadic rational >= fr with denominator 2^bits."""
    num = fr.numerator << bits
    den = fr.denominator
    return Q((num + den - 1) // den, 1 << bits)


def log_interval(x, n_terms=45):
    """Rigorous exact Fraction enclosure [lo, hi] for ln(x), x > 0, via atanh."""
    if x <= 0:
        raise ValueError("log argument must be positive")
    v = (x - 1) / (x + 1)
    v2 = v * v
    s = Q(0)
    vp = v
    for j in range(n_terms):
        s += 2 * vp / (2 * j + 1)
        vp *= v2
    abs_vp = -vp if vp < 0 else vp
    rem = 2 * abs_vp / ((2 * n_terms + 1) * (1 - v2))
    return s - rem, s + rem


def frac_str(fr, digits=16, round_up=True):
    """Exact decimal string rounded up (UB) or down (LB) using integer arithmetic only."""
    scale = 10**digits
    if fr < 0:
        return "-" + frac_str(-fr, digits=digits, round_up=not round_up)
    num = fr.numerator * scale
    den = fr.denominator
    val = (num + den - 1) // den if round_up else num // den
    return f"{val // scale}.{val % scale:0{digits}d}"


def chain_weight_bound(p, pp, b, r, kappa_list):
    """Exact preimage weight bound W(p -> pp) for h <= pp < p."""
    w = p - pp
    if w <= 0:
        raise ValueError("must have pp < p")
    if pp >= b:
        return r**w
    j = b - pp
    q0, r0 = divmod(j, w)
    if q0 + 1 >= len(kappa_list):
        raise ValueError("chain length exceeds precomputed kappa_list")
    return (r**w) * (kappa_list[q0 + 1] ** r0) * (kappa_list[q0] ** (w - r0))


def compute_kappas(z, max_m=3):
    """Exact rational kappa_m = (1 - z) * S_m(0,...,0) via 2-state recurrence."""
    # For m = 0: kappa_0 = 1
    # For m = 1: kappa_1 = 1 + z
    # For m = 2: kappa_2 = (1 + z - z^2) / (1 - z)
    a = Q(1)
    b_st = z / (1 - z)
    kappas = [Q(1)]
    for _ in range(max_m):
        a_new = a + b_st
        b_new = a * z / (1 - z)
        a, b_st = a_new, b_new
        kappas.append((a + b_st) * (1 - z))
    return kappas


def verify_coupled_theorem(
    z,
    lam,
    h,
    b,
    k,
    alphas,
    coupled_edges,
    claimed_ub,
    n_series_Z=26,
    n_series_delta=45,
    n_atanh=45,
    bits=110,
):
    """
    Core exact rational verifier for Theorem 1 (and negative controls).
    alphas: list of 12 exact Fractions [alpha_1, ..., alpha_12] where
            A_{-j} = alpha_j * [r * (1 + z)]^{-j} (1 <= j <= 12).
    coupled_edges: list of tuples (j_hi, j_lo) representing (-j_hi, s) -> (-j_lo, s').
    Returns (ok: bool, info: dict).
    """
    if not (h == 13 and b == 2 * h - 1 and k == b + 1):
        return False, {"reason": "unexpected (h, b, k)"}
    if len(alphas) != 12:
        return False, {"reason": "alphas must have length 12"}
    for idx, al in enumerate(alphas):
        if al < 0 or al > 1:
            return False, {"reason": f"alpha_{idx + 1} out of [0, 1]"}

    # Basic parameters
    if not (Q(0) < z < Q(1, 2) and Q(0) < lam < Q(1)):
        return False, {"reason": "basic range check failed for z or lam"}

    r = (z * z) / (lam * (1 - z))
    q = z / r
    if not (z < r < Q(1, 2) and Q(0) < q < Q(1)):
        return False, {"reason": "r or q out of range"}

    kappas = compute_kappas(z, max_m=3)
    kappa1 = kappas[1]
    kappa2 = kappas[2]
    if kappa1 != 1 + z:
        return False, {"reason": "kappa_1 algebraic identity failed"}
    if kappa2 != (1 + z - z * z) / (1 - z):
        return False, {"reason": "kappa_2 algebraic identity failed"}

    v_star = q / kappa1

    # Check exact edge weight inequalities A_d / A_{d'} >= W(p -> p')
    # A_0 = 1, A_{-j} = alpha_j * [r * (1 + z)]^{-j}
    A_neg = {}
    for j in range(1, 13):
        if alphas[j - 1] > 0:
            A_neg[j] = alphas[j - 1] / ((r * kappa1) ** j)
            # Check d = 0 -> d' = -j: A_0 / A_{-j} >= W(25 -> 25 - j) = [r * kappa1]^j
            w_0_j = chain_weight_bound(b, b - j, b, r, kappas)
            if Q(1) / A_neg[j] < w_0_j:
                return False, {"reason": f"edge weight failed for 0 -> -{j}"}

    for j_hi, j_lo in coupled_edges:
        if not (1 <= j_hi < j_lo <= 12):
            return False, {"reason": f"invalid coupled edge (-{j_hi} -> -{j_lo})"}
        if j_hi not in A_neg or j_lo not in A_neg:
            return False, {"reason": f"coupled edge references zero-capacity column"}
        p_src = b - j_hi
        p_dst = b - j_lo
        if not (h <= p_dst < p_src < b):
            return False, {"reason": f"coupled edge p range invalid: {p_src} -> {p_dst}"}
        w_edge = chain_weight_bound(p_src, p_dst, b, r, kappas)
        if A_neg[j_hi] / A_neg[j_lo] < w_edge:
            return False, {
                "reason": f"edge weight failed for -{j_hi} -> -{j_lo}: "
                f"A_src/A_dst={frac_str(A_neg[j_hi]/A_neg[j_lo], 8)} < W={frac_str(w_edge, 8)}"
            }

    # Effective negative-column sum S_eff, theta, H
    S_eff = Q(0)
    vp = v_star
    for j in range(1, 13):
        S_eff += alphas[j - 1] * vp
        vp *= v_star

    theta = q * (q - (1 - q) * S_eff)
    if not (Q(0) < theta < Q(1)):
        return False, {"reason": "theta out of (0, 1)"}

    H = Q(1) / (1 - r) - theta / (1 - z)
    if H <= 0:
        return False, {"reason": "H <= 0"}

    # Exact slice-mass identity check for t = 0..5:
    # sum_{d+s=1+t, d>=-12, s>=0} mu(d,s) == (r/(1-q)) * r^t * (1 - theta * q^t)
    scale = r / (1 - q)
    for t in range(6):
        lhs = Q(0)
        for d in range(0, t + 2):
            lhs += (r**d) * (z ** (t + 1 - d))
        for j in range(1, 13):
            if alphas[j - 1] > 0:
                lhs += A_neg[j] * (z ** (t + 1 + j))
        rhs = scale * (r**t) * (1 - theta * (q**t))
        if lhs != rhs:
            return False, {"reason": f"slice-mass identity failed at t={t}"}

    # Unperturbed multipliers g_t = P_t / Q_t = H / (2 * r^t * (1 - theta * q^t))
    # Compute tight dyadic enclosures [g_lo[t], g_hi[t]] to keep denominators small and fast
    max_t = 16 + n_series_Z + 2
    g_lo = []
    g_hi = []
    f_lo = []
    f_hi = []
    r_pow = Q(1)
    q_pow = Q(1)
    for t in range(max_t):
        gt = H / ((1 << (t + 1)) * r_pow * (1 - theta * q_pow))
        gl = dyadic_floor(gt, bits)
        gh = dyadic_ceil(gt, bits)
        g_lo.append(gl)
        g_hi.append(gh)
        f_lo.append(gl - 1)
        f_hi.append(gh - 1)
        r_pow *= r
        q_pow *= q

    # Verify exact single sign change: f_0 < 0, f_1 < 0, f_2 < 0, f_3 > 0,
    # and g_{t+1}/g_t > 1 for all t >= 2 via exact sufficient condition
    # theta * q^2 * (1 - 2z) < 1 - 2r
    if not (f_hi[0] < 0 and f_hi[1] < 0 and f_hi[2] < 0 and f_lo[3] > 0):
        return False, {"reason": "sign pattern f_0,f_1,f_2 < 0 < f_3 failed"}
    if not (theta * q * q * (1 - 2 * z) < 1 - 2 * r):
        return False, {"reason": "monotonicity g_{t+1}/g_t > 1 for t >= 2 failed"}

    # Verify prefix-extension bound (Section 5 of [Gu2026]):
    # g_0 < 1 and g_t / g_{t-1} < 1/(2r) < 1/(2z) for all t >= 1
    if not (g_hi[0] < 1 and z < r):
        return False, {"reason": "prefix-extension bound failed"}

    # Rigorous enclosures for Z(m) = sum_{a >= 0} z^a f_{m+a} for m = 0..14
    # Tail bound for a >= N:
    # Since m + a >= 3 for N >= 3, f_{m+a} = g_{m+a} - 1 > 0, and
    # g_{m+a} = H / (2 * r^{m+a} * (1 - theta * q^{m+a})) < H / (2 * (1 - theta) * r^{m+a}).
    # Hence 0 < sum_{a >= N} z^a f_{m+a} < (H / (2*(1-theta)*(2r)^m)) * (z/(2r))^N / (1 - z/(2r)).
    # Wait: z^a * g_{m+a} < (H / (2*(1-theta)*(2r)^m)) * (z/(2r))^a!
    # Check: P_{m+a} = 2^{-(m+a+1)}, so g_{m+a} = (H / (2*(1-theta*q^{m+a}))) * (1/(2r))^{m+a}!
    # Yes! So z^a * g_{m+a} < (H / (2*(1-theta))) * (1/(2r))^m * (z/(2r))^a!
    z_over_2r = z / (2 * r)
    if not (Q(0) < z_over_2r < Q(1)):
        return False, {"reason": "z/(2r) not in (0, 1)"}

    Z_lo = []
    Z_hi = []
    for m in range(15):
        s_lo = Q(0)
        s_hi = Q(0)
        zp = Q(1)
        for a in range(n_series_Z):
            s_lo += zp * f_lo[m + a]
            s_hi += zp * f_hi[m + a]
            zp *= z
        # For a >= n_series_Z, m + a >= n_series_Z >= 3, so f_{m+a} > 0 => tail > 0
        tail_ub = (
            (H / (2 * (1 - theta)))
            * (Q(1) / ((2 * r) ** m))
            * (z_over_2r**n_series_Z)
            / (1 - z_over_2r)
        )
        Z_lo.append(dyadic_floor(s_lo, bits))
        Z_hi.append(dyadic_ceil(s_hi + tail_ub, bits))

    if not (Z_hi[0] < 0 and Z_hi[1] < 0 and Z_lo[2] > 0):
        return False, {"reason": "Z(0) < 0, Z(1) < 0, Z(2) > 0 check failed"}
    for m in range(3, 15):
        if not (Z_lo[m] > 0):
            return False, {"reason": f"Z({m}) > 0 check failed"}

    # Rigorous lower bounds B_lo[m] for B(m) = sum_{i >= 0} ((r^{i+1} - z^{i+1})/(r - z)) f_{m+i}
    # Since all omitted terms i >= n_series_Z have m + i >= 3 => f_{m+i} > 0, the finite sum is a rigorous LB!
    B_lo = []
    for m in range(14):
        s_lo = Q(0)
        rp = r
        zp = z
        for i in range(n_series_Z):
            w_i = (rp - zp) / (r - z)
            s_lo += w_i * f_lo[m + i]
            rp *= r
            zp *= z
        B_lo.append(dyadic_floor(s_lo, bits))

    # Build coupled groups from coupled_edges (partition {1..12} into connected components)
    parent = {j: j for j in range(1, 13)}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for j_hi, j_lo in coupled_edges:
        r1, r2 = find(j_hi), find(j_lo)
        if r1 != r2:
            parent[r2] = r1

    comps = {}
    for j in range(1, 13):
        root = find(j)
        comps.setdefault(root, []).append(j)

    def col_lb(j, s_start, m):
        """Rigorous lower bound on alpha_j * v_*^j * z^{s_start - j - m - 1} * Z(s_start - j - 1)."""
        if s_start is None or alphas[j - 1] == 0:
            return Q(0)
        t_start = s_start - j - 1
        coeff = alphas[j - 1] * (v_star**j) * (z ** (s_start - j - m - 1))
        # coeff > 0, so lower bound uses Z_lo[t_start]
        return coeff * Z_lo[t_start]

    # Verify all upper-set inequalities for m = 0..13 (for m >= 14, every column has t >= 2 => Z > 0 and B > 0!)
    slacks_lo = []
    for m in range(14):
        l_val = m + 1
        total_C_lb = Q(0)
        for root, members in comps.items():
            # Edges inside this component
            comp_edges = [(jh, jl) for (jh, jl) in coupled_edges if jh in members and jl in members]
            if not comp_edges:
                # Independent column j = members[0]
                j = members[0]
                if alphas[j - 1] == 0:
                    continue
                t_min = max(m - j, 0)
                if t_min <= 1:
                    # Worst case is taking the longest allowed tail s_j = max(l_val, j + 1)
                    s_min = max(l_val, j + 1)
                    val = col_lb(j, s_min, m)
                    if val < 0:
                        total_C_lb += val
            else:
                # Coupled component: for each member j, we only need to consider:
                # - s_j = None (empty tail)
                # - s_j in {max(l_val, j+1), ..., max_s} where max_s = max(j_lo + 2 for j_lo in members)
                #   Note: for any j with s_j >= j + 3, t_j = s_j - j - 1 >= 2 => Z(t_j) > 0!
                #   Moreover, for t_j >= 3, z^{t_j} Z(t_j) = sum_{a >= t_j} z^a f_a is strictly decreasing in t_j,
                #   so any forced s_hi <= s_lo achieves its minimum at s_hi in {max(l_val, j_hi+1), ..., s_lo}!
                #   And any s_lo with t_lo >= 2 has Z(t_lo) > 0, which is strictly worse than s_lo = None!
                #   Therefore it is 100% exact to enumerate:
                #     - for target columns (in-degree > 0): s_j in {None} U {s >= max(l_val, j+1) : s - j - 1 <= 1}
                #     - for source columns (out-degree > 0): s_j in {None} U {max(l_val, j+1) .. max_target_s}
                targets = {jl for (_, jl) in comp_edges}
                max_target_s = max(jl + 2 for jl in targets)
                # Build candidate lists per member
                cand_lists = []
                for j in members:
                    s_lo_j = max(l_val, j + 1)
                    if j in targets:
                        cands = [None] + [s for s in range(s_lo_j, j + 3)]
                    else:
                        cands = [None] + [s for s in range(s_lo_j, max_target_s + 1)]
                    cand_lists.append((j, cands))

                # Enumerate all valid assignments satisfying s_hi <= s_lo for each (j_hi, j_lo) in comp_edges
                best_comp = None

                def dfs(idx, assign):
                    nonlocal best_comp
                    if idx == len(cand_lists):
                        for jh, jl in comp_edges:
                            sh = assign[jh]
                            sl = assign[jl]
                            if sl is not None and (sh is None or sh > sl):
                                return
                        val = Q(0)
                        for j_m in members:
                            val += col_lb(j_m, assign[j_m], m)
                        if best_comp is None or val < best_comp:
                            best_comp = val
                        return
                    j_cur, cands = cand_lists[idx]
                    for s_val in cands:
                        assign[j_cur] = s_val
                        dfs(idx + 1, assign)

                dfs(0, {})
                total_C_lb += best_comp

        sl_m = B_lo[m] + total_C_lb
        slacks_lo.append(sl_m)
        if sl_m <= 0:
            return False, {
                "reason": f"upper-set inequality failed at m={m}: slack_lb={frac_str(sl_m, 8, False)}"
            }

    # Exact rational enclosure for Delta = ln(H / (4r)) + sum_{d >= 1} theta^d / (d * (2 - q^d))
    lH4r_lo, lH4r_hi = log_interval(H / (4 * r), n_atanh)
    series_sum = Q(0)
    th_p = theta
    q_p = q
    for d in range(1, n_series_delta + 1):
        series_sum += th_p / (d * (2 - q_p))
        th_p *= theta
        q_p *= q
    # Remainder: 0 < sum_{d > N} theta^d / (d * (2 - q^d)) < theta^{N+1} / ((N+1) * (2 - q^{N+1}) * (1 - theta))
    # Even simpler valid UB: theta^{N+1} / ((N+1) * (1 - theta)) since 2 - q^d > 1
    rem_ub = th_p / ((n_series_delta + 1) * (1 - theta))
    delta_lo = dyadic_floor(lH4r_lo + series_sum, bits)
    delta_hi = dyadic_ceil(lH4r_hi + series_sum + rem_ub, bits)

    if delta_lo <= 0:
        return False, {"reason": "Delta <= 0"}

    # Final bound: gamma_2 <= (2 ln(2z) + 2^{-26} Delta) / ln(lambda)
    # Note: 2 ln(2z) < 0, Delta > 0, ln(lambda) < 0.
    # For an UPPER BOUND on (num / den) with num < 0, den < 0:
    #   num / den = |num| / |den| <= |num|_hi / |den|_lo = (-num_lo) / (-den_hi)
    # Wait: num = 2 ln(2z) + 2^{-26} Delta.
    #   num >= 2 * l2z_lo + 2^{-26} * delta_lo  (this is the MORE negative = larger |num|!)
    #   Wait: CHECK SIGNS CAREFULLY!
    #   Let A = 2 ln(2z) < 0, B = 2^{-26} Delta > 0, D = ln(lambda) < 0.
    #   Then (A + B) / D = (-A - B) / (-D).
    #   To UPPER BOUND (-A - B) / (-D):
    #     - We need an UPPER BOUND on (-A - B) = (-A)_hi - B_lo = -2 * l2z_lo - 2^{-26} * delta_lo!
    #     - We need a LOWER BOUND on (-D) = -llam_hi (which must be > 0)!
    #   To LOWER BOUND (-A - B) / (-D):
    #     - We need a LOWER BOUND on (-A - B) = -2 * l2z_hi - 2^{-26} * delta_hi!
    #     - We need an UPPER BOUND on (-D) = -llam_lo!
    l2z_lo, l2z_hi = log_interval(2 * z, n_atanh)
    llam_lo, llam_hi = log_interval(lam, n_atanh)
    if not (l2z_hi < 0 and llam_hi < 0):
        return False, {"reason": "log(2z) < 0 or log(lambda) < 0 failed"}

    prefactor = Q(1, 1 << k)
    num_abs_hi = -2 * l2z_lo - prefactor * delta_lo
    num_abs_lo = -2 * l2z_hi - prefactor * delta_hi
    den_abs_lo = -llam_hi
    den_abs_hi = -llam_lo
    if not (num_abs_lo > 0 and den_abs_lo > 0):
        return False, {"reason": "sign check on final ratio failed"}

    gamma_ub = num_abs_hi / den_abs_lo
    gamma_lb = num_abs_lo / den_abs_hi

    if not (gamma_ub < claimed_ub):
        return False, {
            "reason": f"gamma_ub={frac_str(gamma_ub, 16, True)} >= claimed_ub={frac_str(claimed_ub, 16, True)}"
        }

    return True, {
        "r": r,
        "q": q,
        "v_star": v_star,
        "rho": kappa2 / kappa1,
        "theta": theta,
        "H": H,
        "f_0_hi": f_hi[0],
        "f_3_lo": f_lo[3],
        "Z_0_hi": Z_hi[0],
        "Z_1_hi": Z_hi[1],
        "Z_2_lo": Z_lo[2],
        "min_slack_lb": min(slacks_lo),
        "min_slack_m": slacks_lo.index(min(slacks_lo)),
        "slacks_lo": slacks_lo,
        "delta_lo": delta_lo,
        "delta_hi": delta_hi,
        "gamma_lb": gamma_lb,
        "gamma_ub": gamma_ub,
    }


def verify_base_bound(z, lam):
    """Exact rational enclosure for direct automaton bound 2*ln(2z)/ln(lambda)."""
    l2z_lo, l2z_hi = log_interval(2 * z, 45)
    llam_lo, llam_hi = log_interval(lam, 45)
    return (-2 * l2z_hi) / (-llam_lo), (-2 * l2z_lo) / (-llam_hi)


# ---------------------------------------------------------------------------
# Deterministic zero-float Covering Lemma audit on M_3, M_5, and M_13
# ---------------------------------------------------------------------------

def lcs_canonical_path(X, Y, h):
    """Compute true canonical UP-first backtracking block sequence on (0^h X, 0^h Y)."""
    Xp = "0" * h + X
    Yp = "0" * h + Y
    m, n = len(Xp), len(Yp)
    F = [[0] * (n + 1) for _ in range(m + 1)]
    for i in range(1, m + 1):
        xi = Xp[i - 1]
        Fi = F[i]
        Fim = F[i - 1]
        for j in range(1, n + 1):
            if xi == Yp[j - 1]:
                Fi[j] = Fim[j - 1] + 1
            else:
                a_v, b_v = Fim[j], Fi[j - 1]
                Fi[j] = a_v if a_v >= b_v else b_v
    i, j = m, n
    steps = []
    while i > h or j > h:
        if i > h and F[i - 1][j] == F[i][j]:
            steps.append(("U", Xp[i - 1]))
            i -= 1
        elif j > h and F[i][j - 1] == F[i][j]:
            steps.append(("L", Yp[j - 1]))
            j -= 1
        else:
            steps.append(("D", Xp[i - 1]))
            i -= 1
            j -= 1
    steps.reverse()
    blocks = []
    cx = []
    cy = []
    for typ, ch in steps:
        if typ == "U":
            cx.append(ch)
        elif typ == "L":
            cy.append(ch)
        else:
            cx.append(ch)
            cy.append(ch)
            blocks.append(("".join(cx), "".join(cy)))
            cx, cy = [], []
    return blocks


def run_M_h(blocks, h):
    """Exact integer simulation of Lueker's automaton M_h."""
    sx = "0" * h
    sy = "0" * h
    W_col = list(range(h + 1))
    W_row = list(range(h + 1))
    for bx, by in blocks:
        if len(bx) > h:
            bx = bx[-h:]
        if len(by) > h:
            by = by[-h:]
        dx = len(bx)
        dy = len(by)
        R = h + dx
        C = h + dy
        T = [[0] * (C + 1) for _ in range(R + 1)]
        for r_i in range(h + 1):
            T[r_i][h] = W_col[r_i]
        for c_i in range(h + 1):
            T[h][c_i] = W_row[c_i]
        for c_i in range(h + 1, C + 1):
            T[0][c_i] = W_col[0]
        for r_i in range(h + 1, R + 1):
            T[r_i][0] = W_row[0]
        full_x = sx + bx
        full_y = sy + by
        for r_i in range(1, h + 1):
            fx = full_x[r_i - 1]
            Tr = T[r_i]
            Trm = T[r_i - 1]
            for c_i in range(h + 1, C + 1):
                if fx == full_y[c_i - 1]:
                    Tr[c_i] = Trm[c_i - 1] + 1
                else:
                    a_v, b_v = Trm[c_i], Tr[c_i - 1]
                    Tr[c_i] = a_v if a_v >= b_v else b_v
        for r_i in range(h + 1, R + 1):
            fx = full_x[r_i - 1]
            Tr = T[r_i]
            Trm = T[r_i - 1]
            for c_i in range(1, C + 1):
                if fx == full_y[c_i - 1]:
                    Tr[c_i] = Trm[c_i - 1] + 1
                else:
                    a_v, b_v = Trm[c_i], Tr[c_i - 1]
                    Tr[c_i] = a_v if a_v >= b_v else b_v
        r_i, c_i = R, C
        while r_i > h or c_i > h:
            if r_i > 0 and T[r_i - 1][c_i] == T[r_i][c_i]:
                r_i -= 1
            elif c_i > 0 and T[r_i][c_i - 1] == T[r_i][c_i]:
                c_i -= 1
            else:
                r_i -= 1
                c_i -= 1
            if r_i < h or c_i < h:
                return False
        if r_i != h or c_i != h:
            return False
        sx = full_x[-h:]
        sy = full_y[-h:]
        W_col = [T[R - h + a][C] for a in range(h + 1)]
        W_row = [T[R][C - h + b_i] for b_i in range(h + 1)]
    return True


def shorten_run_op2(blocks, run_start, p, pp, h, apply_gap_min=True):
    """Apply Operation 2 to a c-run starting at block run_start with p matches -> pp matches."""
    w = p - pp
    ch = blocks[run_start][0][-1]
    ch_other = "1" if ch == "0" else "0"
    new_blocks = list(blocks)
    if apply_gap_min:
        for k1 in range(pp - h + 2, h + 1):
            d_cur = len(blocks[run_start + k1 - 1][1]) - 1
            d_del = len(blocks[run_start + k1 + w - 1][1]) - 1
            e_new = d_cur if d_cur <= d_del else d_del
            new_blocks[run_start + k1 - 1] = (ch, ch_other * e_new + ch)
    del new_blocks[run_start + h : run_start + h + w]
    return new_blocks


def audit_covering_lemma():
    """Deterministic zero-float Covering Lemma audit on M_3, M_5, and M_13."""
    # Deterministic LCG PRNG (integer only)
    state = 20261218

    def next_bit():
        nonlocal state
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        return "1" if ((state >> 16) & 1) else "0"

    def rand_str(length):
        return "".join(next_bit() for _ in range(length))

    tested_small = 0
    tested_m13_24_14 = 0
    tested_m13_23_13 = 0
    tested_m13_ge25 = 0

    # 1. Exhaustive p' in [h, p - 1] for p in [h + 1, 2h - 2] on M_3 and M_5
    for h in (3, 5):
        for trial in range(40):
            c = "0" if (trial & 1) == 0 else "1"
            cb = "1" if c == "0" else "0"
            run_len = h + 1 + (trial % (h - 2)) if h > 3 else 4
            X = rand_str(6) + cb + (c * run_len) + cb + rand_str(6)
            Y = rand_str(len(X) + 6)
            blocks = lcs_canonical_path(X, Y, h)
            if not run_M_h(blocks, h):
                raise RuntimeError(f"Base path failed M_{h}")
            i = 0
            while i < len(blocks):
                ch = blocks[i][0][-1]
                j = i + 1
                while j < len(blocks) and len(blocks[j][0]) == 1 and blocks[j][0] == ch:
                    j += 1
                p = j - i
                if h + 1 <= p < 2 * h - 1:
                    for pp in range(h, p):
                        nb = shorten_run_op2(blocks, i, p, pp, h, apply_gap_min=True)
                        tested_small += 1
                        if not run_M_h(nb, h):
                            raise RuntimeError(f"Covering Lemma failed on M_{h}: p={p} -> p'={pp}")
                i = j

    # 2. Explicit M_13 audit targeting p = 24 -> 14, p = 23 -> 13, and p >= 25 -> 13..24
    # Construct canonical paths with guaranteed p = 23, 24, 26 matches (plus random gaps in Y)
    for target_p in (23, 24, 26):
        for trial in range(12):
            c = "0" if (trial & 1) == 0 else "1"
            cb = "1" if c == "0" else "0"
            X = rand_str(5) + cb + (c * target_p) + cb + rand_str(5)
            # Build Y with random short gaps between c's so the run matches all target_p c's
            y_parts = [rand_str(4), cb]
            for _ in range(target_p):
                # gap length 0, 1, or 2
                gap = (1 if next_bit() == "1" else 0) + (1 if next_bit() == "1" else 0)
                y_parts.append(cb * gap + c)
            y_parts.append(cb + rand_str(4))
            Y = "".join(y_parts)
            blocks = lcs_canonical_path(X, Y, 13)
            if not run_M_h(blocks, 13):
                raise RuntimeError("Base path failed M_13")
            i = 0
            while i < len(blocks):
                ch = blocks[i][0][-1]
                j = i + 1
                while j < len(blocks) and len(blocks[j][0]) == 1 and blocks[j][0] == ch:
                    j += 1
                p = j - i
                if p == 24:
                    nb = shorten_run_op2(blocks, i, 24, 14, 13, apply_gap_min=True)
                    tested_m13_24_14 += 1
                    if not run_M_h(nb, 13):
                        raise RuntimeError("M_13 Covering Lemma failed on p=24 -> p'=14")
                elif p == 23:
                    nb = shorten_run_op2(blocks, i, 23, 13, 13, apply_gap_min=True)
                    tested_m13_23_13 += 1
                    if not run_M_h(nb, 13):
                        raise RuntimeError("M_13 Covering Lemma failed on p=23 -> p'=13")
                elif p >= 25:
                    for pp in (13, 14, 19, 24):
                        nb = shorten_run_op2(blocks, i, p, pp, 13, apply_gap_min=True)
                        tested_m13_ge25 += 1
                        if not run_M_h(nb, 13):
                            raise RuntimeError(f"M_13 Covering Lemma failed on p={p} -> p'={pp}")
                i = j

    if tested_small < 50 or tested_m13_24_14 < 5 or tested_m13_23_13 < 5 or tested_m13_ge25 < 10:
        raise RuntimeError(
            f"Insufficient Covering Lemma coverage: small={tested_small}, "
            f"24->14={tested_m13_24_14}, 23->13={tested_m13_23_13}, >=25={tested_m13_ge25}"
        )
    return tested_small, tested_m13_24_14, tested_m13_23_13, tested_m13_ge25


def run_negative_controls(z, lam, h, b, k, alphas_good, edges_good, claimed_ub):
    """Run 8 planted-error negative controls; every single one MUST be rejected."""
    nc_passed = 0
    total_nc = 8

    # NC1: Claimed bound perturbed downward below exact value (8219629193816214 / 10^16)
    ok, info = verify_coupled_theorem(
        z, lam, h, b, k, alphas_good, edges_good, Q(8219629193816214, 10**16)
    )
    if ok:
        raise RuntimeError("NC1 FAILED: overly tight claimed bound was accepted")
    nc_passed += 1

    # NC2: Drop chain penalty rho on d = -11 while keeping (-1 -> -11)
    alphas_nc2 = list(alphas_good)
    alphas_nc2[10] = Q(1)
    ok, info = verify_coupled_theorem(z, lam, h, b, k, alphas_nc2, edges_good, claimed_ub)
    if ok:
        raise RuntimeError("NC2 FAILED: missing rho penalty on d=-11 was accepted")
    nc_passed += 1

    # NC3: Drop chain penalty rho^2 to rho on d = -12 while keeping (-2 -> -12)
    alphas_nc3 = list(alphas_good)
    alphas_nc3[11] = alphas_good[10]
    ok, info = verify_coupled_theorem(z, lam, h, b, k, alphas_nc3, edges_good, claimed_ub)
    if ok:
        raise RuntimeError("NC3 FAILED: under-penalized d=-12 was accepted")
    nc_passed += 1

    # NC4: Drop coupling edges (-1 -> -11) and (-2 -> -12) (uncoupled partial order fails m=10)
    ok, info = verify_coupled_theorem(z, lam, h, b, k, alphas_good, [], claimed_ub)
    if ok:
        raise RuntimeError("NC4 FAILED: uncoupled d=-11,-12 was accepted")
    nc_passed += 1

    # NC5: Couple BOTH d = -11 and d = -12 to d = -1 (fails m=10 upper-set inequality)
    alphas_nc5 = list(alphas_good)
    alphas_nc5[11] = alphas_good[10]
    ok, info = verify_coupled_theorem(
        z, lam, h, b, k, alphas_nc5, [(1, 11), (1, 12)], claimed_ub
    )
    if ok:
        raise RuntimeError("NC5 FAILED: double coupling to d=-1 was accepted")
    nc_passed += 1

    # NC6: Corrupt lambda upward by +1000 / 2^64 (breaks claimed bound)
    ok, info = verify_coupled_theorem(
        z, lam + Q(1000, 1 << 64), h, b, k, alphas_good, edges_good, claimed_ub
    )
    if ok:
        raise RuntimeError("NC6 FAILED: corrupted lambda was accepted")
    nc_passed += 1

    # NC7: Illegal deletion p' = 12 < h = 13 (violates Covering Lemma)
    ok, info = verify_coupled_theorem(
        z, lam, h, b, k, alphas_good, [(1, 13)], claimed_ub
    )
    if ok:
        raise RuntimeError("NC7 FAILED: illegal target d=-13 (p'=12 < h) was accepted")
    nc_passed += 1

    # NC8: Omit gap shortening e_i = min(d_i, d_{i+w}) on M_13 for p = 24 -> p' = 14
    # Construct a canonical path where gap 13 has d_13 = 3 > d_23 = 0 and X follows with "1110"
    # matched to Y's "0"; omitting min() leaves "111" in Y's 13-letter window so M_13 MUST reject!
    X = "1" + ("0" * 24) + "1110"
    y_parts = ["1"]
    for idx in range(1, 25):
        if idx == 13:
            y_parts.append("1110")
        else:
            y_parts.append("0")
    y_parts.append("0")
    Y = "".join(y_parts)
    blocks = lcs_canonical_path(X, Y, 13)
    # Find the 0-run of length 24
    run_idx = None
    for idx in range(len(blocks)):
        if blocks[idx][0][-1] == "0":
            j = idx + 1
            while j < len(blocks) and len(blocks[j][0]) == 1 and blocks[j][0] == "0":
                j += 1
            if j - idx == 24:
                run_idx = idx
                break
    if run_idx is None:
        raise RuntimeError("NC8 setup error: could not find 24-match run")
    nb_good = shorten_run_op2(blocks, run_idx, 24, 14, 13, apply_gap_min=True)
    nb_bad = shorten_run_op2(blocks, run_idx, 24, 14, 13, apply_gap_min=False)
    if not run_M_h(nb_good, 13):
        raise RuntimeError("NC8 setup error: valid gap-shortened path rejected by M_13")
    if run_M_h(nb_bad, 13):
        raise RuntimeError("NC8 FAILED: un-shortened gap deletion was accepted by M_13")
    nc_passed += 1

    return nc_passed, total_nc


def main():
    print("=== C_31a_ub_v2 Zero-Float Exact Rational Verifier ===")

    # 1. Self-AST audit
    audit_self_ast()
    print("[PASS] 1. Self-AST audit: 0 float literals, 0 float() calls, 0 assert, 0 forbidden imports")

    # Load certificate JSON
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    up = cert["upstream_automaton"]
    red = cert["redistribution"]
    cl = cert["claimed_upper_bound"]

    h = int(up["h"])
    b = int(up["b"])
    k = int(red["k"])
    z = Q(int(up["z_num"]), int(up["z_den"]))
    lam = Q(int(up["lambda_num"]), int(up["lambda_den"]))
    claimed_ub = Q(int(cl["num"]), int(cl["den"]))

    # 2. Upstream calibrations
    base_lb, base_ub = verify_base_bound(z, lam)
    if not (base_ub < Q(8219629194028560, 10**16)):
        raise RuntimeError("Tom2026 base calibration failed")

    # Calibrate [Gu2026] (j_max = 6, uncoupled)
    ok_gu, info_gu = verify_coupled_theorem(
        z, lam, h, b, k, [Q(1)] * 6 + [Q(0)] * 6, [], Q(82196291938286845, 10**17)
    )
    if not ok_gu:
        raise RuntimeError(f"Gu2026 calibration failed: {info_gu}")

    # Calibrate [TirC31a2026] (j_max = 10, uncoupled)
    ok_v1, info_v1 = verify_coupled_theorem(
        z, lam, h, b, k, [Q(1)] * 10 + [Q(0)] * 2, [], Q(8219629193816920, 10**16)
    )
    if not ok_v1:
        raise RuntimeError(f"TirC31a2026 calibration failed: {info_v1}")

    print(
        f"[PASS] 2. Calibrations:\n"
        f"       [Tom2026]     base = [{frac_str(base_lb, 16, False)}, {frac_str(base_ub, 16, True)}]\n"
        f"       [Gu2026]      j=6  = [{frac_str(info_gu['gamma_lb'], 17, False)}, {frac_str(info_gu['gamma_ub'], 17, True)}] (< 0.82196291938286845)\n"
        f"       [TirC31a2026] j=10 = [{frac_str(info_v1['gamma_lb'], 16, False)}, {frac_str(info_v1['gamma_ub'], 16, True)}] (< 0.8219629193816920)"
    )

    # 3. Main Theorem (Coupled Partial Order on d = -1..-12)
    rho = (1 + z - z * z) / (1 - z * z)
    alphas_main = [Q(1)] * 10 + [Q(1) / rho, Q(1) / (rho * rho)]
    edges_main = [
        (-int(e["source_d"]), -int(e["target_d"])) for e in red["coupled_edges"]
    ]

    ok, info = verify_coupled_theorem(z, lam, h, b, k, alphas_main, edges_main, claimed_ub)
    if not ok:
        raise RuntimeError(f"Main theorem verification failed: {info}")

    pr1111_ub = Q(8219629193816782, 10**16)
    live_ub = Q(8219629193816920, 10**16)
    margin_pr1111 = pr1111_ub - info["gamma_ub"]
    margin_live = live_ub - info["gamma_ub"]

    print(
        f"[PASS] 3. Theorem 1 exact rational proof:\n"
        f"       rho          = {frac_str(info['rho'], 12, False)}\n"
        f"       theta        = {frac_str(info['theta'], 12, False)}\n"
        f"       Delta        in [{frac_str(info['delta_lo'], 15, False)}, {frac_str(info['delta_hi'], 15, True)}]\n"
        f"       min slack    >= {frac_str(info['min_slack_lb'], 8, False)} (at m = {info['min_slack_m']})\n"
        f"       C_31a        in [{frac_str(info['gamma_lb'], 18, False)}, {frac_str(info['gamma_ub'], 18, True)}]\n"
        f"       Certified UB <  {frac_str(claimed_ub, 16, True)}\n"
        f"       Margin vs live [TirC31a2026] >= {frac_str(margin_live, 17, False)}\n"
        f"       Margin vs open PR #1111      >= {frac_str(margin_pr1111, 17, False)}"
    )

    # 4. Deterministic Covering Lemma audit on M_3, M_5, and M_13
    t_small, t_24_14, t_23_13, t_ge25 = audit_covering_lemma()
    print(
        f"[PASS] 4. Covering Lemma audit: 0 rejections across "
        f"M_3/M_5 ({t_small} cases), M_13 24->14 ({t_24_14} cases), "
        f"M_13 23->13 ({t_23_13} cases), M_13 >=25 ({t_ge25} cases)"
    )

    # 5. Planted-error negative controls
    nc_ok, nc_tot = run_negative_controls(
        z, lam, h, b, k, alphas_main, edges_main, claimed_ub
    )
    print(f"[PASS] 5. Planted-error negative controls: {nc_ok}/{nc_tot} strictly rejected")
    print("=== ALL CHECKS PASSED ===")


if __name__ == "__main__":
    main()
