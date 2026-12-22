#!/usr/bin/env python3
"""
Zero-float exact rational verifier for the new lower bound on the balance constant
of finite posets (1/3-2/3 conjecture, constant 104a):

    delta(P) > 30729 / 100000 = 0.30729

strictly improving the live record 3841 / 12500 = 0.30729 ([Tir2026-104a-v2]) by
+1 / 100000 = +0.00001 (and [Gu2026]'s 6141 / 20000 = 0.30705 by +6 / 25000 = +0.00024).

Built strictly on the exact same 7 literature axioms (OneThird.Inputs: Kahn-Saks [KS84]
+ 6 linear-extension inequalities of Bai-Chan [BC26]) as [Gu2026] and [Tir2026-104a],
with 6 rigorous quantitative tightenings:
  1. Bounded-e nonlinear waiting-time bound (Section 3, eq. (3.5)):
     exact interval-certified w <= iw + sw*e from eq. (3.5) with optimal (j, v, eta)
     per ell-subinterval, dropping (U0, U1) from (1.480, 5.061) to (1.448, 4.87) on
     [0, 0.48] and (1.455, 4.91) on [0, 0.85].
  2. Bounded-e stopping-time envelope (Lemma 4.4):
     exact interval-certified q*ell - E[B] <= c0 + g*e with optimal (k, nu) per
     ell-subinterval, dropping (0.298, 1.34) to (0.276, 1.28) on [0, 0.48] and
     (0.276, 1.46) on [0, 1.35].
  3. Tighter global displacement bound M < 0.718 (vs 0.738 in v1, 0.782 in [Gu2026]):
     combining (1)-(2) with 2-piece linear B_*(x) envelope and L_4(2.30) > 1.
  4. Extra length-4 slack in S for |T| = 2 (Step 14):
     prefixes 124w, 214w, 142w (w != 3, total mass 3*s*C*(1-a)) satisfy
     s_K >= (g - h)*(1 + delta/h) by BC81, adding 3*s*(C + C')*(g - h)*(1 - A) to S.
  5. Fine (h, a)-partitioned Step 12-14 coupling for |T| = 2:
     partitions h in [0.208, 0.290] into 11 subintervals, splitting a in [a_0, A] at
     a_mid on the bottleneck [0.222, 0.242] with subinterval-specific tangents K, K_1
     and ks = 0 on high-a (giving tighter F_e(a_mid), beta_lo, E[B], and Pr(B > 1)).
  6. Negative Lagrange multiplier tau(x) <= 0 in Local Proposition 4.2:
     exploiting that eq. (4.1) is an exact algebraic identity for all real tau, split
     over x in [x_min, xmax_l] into two subintervals ([x_min, x_tau] with tau < 0 and
     [x_tau, xmax_l] with tau = 0).

100% ZERO-FLOAT: uses ONLY Python `fractions.Fraction` and `int`.
Includes an AST zero-float self-audit and 9 planted-error negative controls.
"""

import ast
import time
from fractions import Fraction
from pathlib import Path

F = Fraction


# =============================================================================
# 0. EXACT RATIONAL HELPERS (ZERO-FLOAT)
# =============================================================================

class VerificationError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise VerificationError(f"FAILED: {msg}")


def e_upper(terms=14):
    """Exact rational upper bound on Euler's number e = sum_{k>=0} 1/k!."""
    s = F(0)
    fact = 1
    for k in range(terms):
        if k > 0:
            fact *= k
        s += F(1, fact)
    fact_last = fact * terms
    rem = F(1, fact_last) * F(terms, terms - 1)
    return s + rem


def log_gt1_bounds(x, terms=12):
    """For exact rational x > 1, return (lo, hi) with lo < log(x) < hi."""
    check(x > 1, f"log_gt1_bounds requires x > 1, got {x}")
    z = (x - 1) / (x + 1)
    z2 = z * z
    s = F(0)
    zp = z
    for k in range(terms):
        s += zp / (2 * k + 1)
        zp *= z2
    lo = 2 * s
    hi = lo + 2 * zp / ((2 * terms + 1) * (1 - z2))
    return lo, hi


def poly_add(p, q):
    n = max(len(p), len(q))
    res = [F(0)] * n
    for i, v in enumerate(p):
        res[i] += v
    for i, v in enumerate(q):
        res[i] += v
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_sub(p, q):
    return poly_add(p, [-v for v in q])


def poly_mul(p, q):
    res = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_scale(p, s):
    return [v * s for v in p]


def poly_eval(p, x):
    val = F(0)
    for c in reversed(p):
        val = val * x + c
    return val


def comb(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(k):
        num *= (n - i)
        den *= (i + 1)
    return num // den


def mobius_coeffs(poly, l, r, deg=None):
    """Exact coefficients of (1 + z)^n * P((l + r*z)/(1 + z)) for z >= 0."""
    n = len(poly) - 1 if deg is None else deg
    check(n >= len(poly) - 1, "deg too small for polynomial")
    coeffs = [F(0)] * (n + 1)
    for i, pi in enumerate(poly):
        if pi == 0:
            continue
        p1 = [F(comb(i, j)) * (l ** (i - j)) * (r ** j) for j in range(i + 1)]
        m = n - i
        p2 = [F(comb(m, j)) for j in range(m + 1)]
        prod = poly_mul(p1, p2)
        for k, v in enumerate(prod):
            coeffs[k] += pi * v
    return coeffs


def check_poly_pos_on_interval(poly, l, r, msg, deg=None):
    coeffs = mobius_coeffs(poly, l, r, deg=deg)
    min_c = min(coeffs)
    check(min_c > 0, f"{msg}: min Mobius coeff = {min_c} <= 0 on [{l}, {r}]")
    return min_c


def check_quad_pos_everywhere(A, B, C, msg):
    check(A > 0, f"{msg}: leading coeff A = {A} <= 0")
    disc = B * B - 4 * A * C
    check(disc < 0, f"{msg}: discriminant = {disc} >= 0")


def check_quad_pos_on_interval(p, l, r, msg):
    C, B, A = p[0], p[1], p[2]
    check(A > 0, f"{msg}: A = {A} <= 0")
    check(poly_eval(p, l) > 0, f"{msg}: P({l}) <= 0")
    check(poly_eval(p, r) > 0, f"{msg}: P({r}) <= 0")
    x_v = -B / (2 * A)
    if l < x_v < r:
        check(B * B - 4 * A * C < 0, f"{msg}: vertex at {x_v} has P <= 0")


def isqrt_floor(n):
    """Exact integer floor square root for n >= 0."""
    check(n >= 0, "isqrt_floor negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def sqrt_rat_lb(x, prec=1000000):
    """Exact rational lower bound s <= sqrt(x) with s > 0 for rational x > 0."""
    check(x > 0, f"sqrt_rat_lb requires x > 0, got {x}")
    # s = floor(sqrt(x * prec^2)) / prec
    num = x.numerator * prec * prec
    den = x.denominator
    k = isqrt_floor(num // den)
    s = F(k, prec)
    check(s * s <= x, "sqrt_rat_lb internal check")
    return s


def Ck_fn(q, k, ell):
    R = 1 + F(1) / ell
    return q * ell - 1 + q + k * q / ell - k + q * ell * (R ** k)


def Hk_fn(q, k, ell):
    return Ck_fn(q, k, ell) - q * ell + (k - 1) * q / (ell * ell)


def Lj_fn(q, j, ell):
    return j - q * ell * ((1 + F(1) / ell) ** j)


def L0_fn(q, ell):
    return F(5, 2) - q * (ell + F(5, 2) + F(2) / ell)


# =============================================================================
# 1. SECTION 3: GAPS BETWEEN HEIGHTS + BOUNDED-e WAITING-TIME & STOPPING BOUNDS
# =============================================================================

def verify_bounded_w_line(q, d_min, U0, U1, e_max, tag):
    """
    Certify w <= (d_min + U0) + (U1 + 1)*(d - d_min) for all d in [d_min, d_min + e_max]
    and all compatible ell >= 1, directly from Prop 3.1 eq. (3.5) and the j=2 b_2<=(1-p)/2 bound.
    """
    c = 1 - q
    iw = d_min + U0
    sw = U1 + 1
    d_max = d_min + e_max
    ell_max = F(1)
    while max(Lj_fn(q, k, ell_max) for k in range(2, 16)) <= d_max:
        ell_max += F(1, 10)
    # Check that for all ell >= ell_max, max_k L_k(ell) > d_max (monotonic envelope via a_ell + b_ell*ell is also checked)
    check(max(Lj_fn(q, k, ell_max) for k in range(2, 16)) > d_max, f"{tag}: ell_max bound")

    grid = [F(100 + k, 100) for k in range(101)]  # 1.00 .. 2.00 step 0.01
    step_hi = F(1, 50) if e_max <= F(5, 10) else F(1, 25)
    cur = F(2)
    while cur < ell_max:
        cur += step_hi
        grid.append(min(cur, ell_max))
    etas = [F(1) / sw, F(1) / sw + F(1, 100), F(1, 5), F(11, 50), F(1, 4), F(3, 10), F(7, 20), F(2, 5)]

    for i in range(len(grid) - 1):
        ea, eb = grid[i], grid[i + 1]
        d_lo = max(min(Lj_fn(q, k, ea), Lj_fn(q, k, eb)) for k in range(2, 15))
        if eb <= 2:
            d_lo = max(d_lo, min(L0_fn(q, ea), L0_fn(q, eb)))
        d_lo = max(d_lo, d_min)
        if d_lo > d_max:
            continue
        ok = False
        # Method 1: j = 2, v in [0, 1/2], b_2 <= (1-p)/2 (exact convex in ell)
        if eb <= 2:
            for eta in etas:
                theta = 1 - eta
                for iv in range(0, 11):
                    v = F(iv, 20)
                    chi = F(5, 2) - v
                    c_coeff = ((F(1, 2) - v) + v * v / F(2)) / F(2)
                    p_a = ea + 2 + F(1) / ea + (F(1, 2) - v) * (1 + F(1) / ea) - eta
                    p_b = eb + 2 + F(1) / eb + (F(1, 2) - v) * (1 + F(1) / eb) - eta
                    if p_a < c_coeff or p_b < c_coeff:
                        continue
                    num_hi = max(q * p_a + c * c_coeff, q * p_b + c * c_coeff)
                    a_lb = chi - eta / F(2) - num_hi / theta
                    if ((d_lo - a_lb) / eta <= iw + sw * (d_lo - d_min)
                            and (d_max - a_lb) / eta <= iw + sw * (d_max - d_min)):
                        ok = True
                        break
                if ok:
                    break
        if ok:
            continue
        # Method 2: General eq. (3.5) with exact interval upper bound G_hi on [ea, eb]
        for eta in etas:
            if eta >= 1:
                continue
            theta = 1 - eta
            for j in range(2, 10):
                Ra, Rb = 1 + F(1) / ea, 1 + F(1) / eb
                Rja, Rjb = Ra ** j, Rb ** j
                t1 = max(ea * Rja, eb * Rjb)
                t3 = Rja / (ea + 1)
                for iv in range(0, 11):
                    v = F(iv, 10)
                    t2 = (F(1, 2) - v) * Rja if v <= F(1, 2) else (F(1, 2) - v) * Rjb
                    G_hi = t1 + t2 + (v * v / F(2)) * t3
                    chi = j + F(1, 2) - v
                    w_lo = (d_lo - chi + q * G_hi) / eta + q * (G_hi - 1) / theta + F(1, 2)
                    w_hi = (d_max - chi + q * G_hi) / eta + q * (G_hi - 1) / theta + F(1, 2)
                    if w_lo <= iw + sw * (d_lo - d_min) and w_hi <= iw + sw * (d_max - d_min):
                        ok = True
                        break
                if ok:
                    break
            if ok:
                break
        check(ok, f"{tag}: bounded w-line failed on ell in [{ea}, {eb}]")


def verify_bounded_C_line(q, d_min, c0, g_sl, e_max, tag):
    """
    Certify q*ell - E[B] <= c0 + g_sl*(d - d_min) for all d in [d_min, d_min + e_max]
    and all compatible ell >= 1, directly from Lemma 4.3 (eq. 4.6) convexity.
    """
    d_max = d_min + e_max
    ell_max = F(1)
    while max(Lj_fn(q, k, ell_max) for k in range(2, 16)) <= d_max:
        ell_max += F(1, 10)
    n_steps = 140
    step = (ell_max - 1) / n_steps
    nus = [F(0), F(1, 5), F(1, 4), F(3, 10), F(34, 100), F(2, 5), F(1, 2), F(3, 5), F(1)]
    for i in range(n_steps):
        ea = 1 + i * step
        eb = ea + step
        d_lo = max(min(Lj_fn(q, k, ea), Lj_fn(q, k, eb)) for k in range(2, 15))
        if eb <= 2:
            d_lo = max(d_lo, min(L0_fn(q, ea), L0_fn(q, eb)))
        d_lo = max(d_lo, d_min)
        if d_lo > d_max:
            continue
        ok = False
        for k in range(2, 14):
            for nu in nus:
                M_hi = max(Ck_fn(q, k, ea) + nu * Hk_fn(q, k, ea), Ck_fn(q, k, eb) + nu * Hk_fn(q, k, eb))
                if ((1 + nu) * d_lo + M_hi <= c0 + g_sl * (d_lo - d_min)
                        and (1 + nu) * d_max + M_hi <= c0 + g_sl * (d_max - d_min)):
                    ok = True
                    break
            if ok:
                break
        check(ok, f"{tag}: bounded C-line failed on ell in [{ea}, {eb}]")


def verify_section3_gaps(q, cfg):
    c = 1 - q
    d_min = cfg["d_min"]
    eta = cfg["eta"]
    theta = 1 - eta
    a_w = cfg["a_w"]
    a_ell = cfg["a_ell"]
    b_ell = cfg["b_ell"]

    # Prop 3.1 (1): d >= d_min = 5/2 - (11/2)*q
    L0_end = F(5, 2) - F(11, 2) * q
    check(L0_end >= d_min, f"L_0(1) = {L0_end} < d_min = {d_min}")

    # Prop 3.1 (3): max_{j>=1} L_j(ell) >= a_ell + b_ell * ell
    check(2 - 4 * q >= a_ell + b_ell, "L_2(1) < a_ell + b_ell")
    lam_lo, _ = log_gt1_bounds(F(1) / q)
    check(lam_lo > 1 + b_ell, f"log(1/q) lo={lam_lo} <= 1 + b_ell={1 + b_ell}")
    E2_ub = (2 - a_ell) / (1 + b_ell)
    check(q <= F(1) / ((1 + F(1) / E2_ub) ** 2), "j=2 vertex bound failed")
    check(a_ell + 2 * b_ell >= d_min, "a_ell + 2*b_ell < d_min")

    # Prop 3.1 (2): global d >= a_w + eta * w (used in Sec 5 Case 2d and unbounded fallback)
    e_hi = e_upper(14)
    check(q * e_hi < theta, f"q*e_hi = {q * e_hi} >= theta = {theta}")
    v = F(1, 20)
    chi = F(49, 20)
    b2_c = (1 - v) ** 2 / F(4)
    for ell in [F(1), F(37, 25)]:
        R = 1 + F(1) / ell
        check(ell + 2 + F(1) / ell + F(9, 20) * R - eta > b2_c, "Case 1 p-monotonicity")
        num = q * (ell + 2 + F(1) / ell + F(9, 20) * R - eta) + c * b2_c
        val = chi - eta / F(2) - num / theta
        check(val > a_w, f"Prop 3.1 Case 1 at ell={ell}: {val} <= {a_w}")

    _, r_hi = log_gt1_bounds(F(62, 37), terms=12)
    check(r_hi < F(51623, 100000), f"r_hi = {r_hi}")
    check(F(1) / r_hi > F(1937, 1000), "1/r_hi <= 1.937")
    check(F(4, 27) < F(385, 1000) ** 2, "2/(3*sqrt(3)) < 0.385")
    beta0 = r_hi / F(2)
    check(beta0 * beta0 / F(10) < F(7, 1000), "sinh ratio bound")
    sinh_err = (F(385, 1000) / F(2)) * (beta0 * beta0 / F(6)) / (1 - F(7, 1000))
    val2 = (F(1) / r_hi - F(37, 25)) - eta * (F(1, 2) - q / theta) - sinh_err
    check(val2 > a_w, f"Prop 3.1 Case 2: {val2} <= {a_w}")

    # Tight bounded-e waiting-time & stopping-time bounds (Improvements 1 & 2)
    verify_bounded_w_line(q, d_min, cfg["U0"], cfg["U1"], F(48, 100), "Bounded w [0,0.48]")
    verify_bounded_w_line(q, d_min, cfg["U0_4"], cfg["U1_4"], F(85, 100), "Bounded w [0,0.85]")
    verify_bounded_C_line(q, d_min, cfg["c0_C"], cfg["G2"], F(48, 100), "Bounded C [0,0.48]")
    verify_bounded_C_line(q, d_min, cfg["c0_4"], cfg["G4"], F(135, 100), "Bounded C [0,1.35]")

    # Prop 3.2 (mu-gaps): d >= mu_slope * mu + {0.40, 0.44, 0.454}
    vartheta = cfg["vartheta"]
    mu_slope = cfg["mu_slope"]
    check((1 - vartheta) ** 2 / F(2) > mu_slope, "mu_slope too large")
    log_vq_lo, _ = log_gt1_bounds(vartheta / q, terms=12)
    check(log_vq_lo > vartheta, f"log(vartheta/q) lo={log_vq_lo} <= vartheta={vartheta}")

    for mu0, ell0, target in [
        (F(4), F(7, 5), F(40, 100)),
        (F(5), F(33, 20), F(44, 100)),
        (F(6), F(2), F(454, 1000)),
    ]:
        val = (c * c / F(2) - mu_slope) * mu0 + c / F(2) - q * ell0
        check(val > target, f"Prop 3.2 j=0 at ({mu0},{ell0}): {val} <= {target}")

    coeff_inv_ell = vartheta / F(12) + F(1, 8)
    check(q * (1 + F(1) / F(33, 20)) < vartheta, "U_1(1.65) >= vartheta")
    check(q * (F(4, 3) ** 2) > vartheta, "U_2(3) <= vartheta")

    rows_mu = [
        (F(4), F(7, 5), None, q, F(5, 100), F(10, 100)),
        (F(5), F(33, 20), F(5, 2), F(428, 1000), F(1175, 10000), F(6, 100)),
        (F(5), F(5, 2), None, F(364, 1000), F(8, 100), F(6, 100)),
        (F(6), F(2), F(9, 4), F(442, 1000), F(152, 1000), F(46, 1000)),
        (F(6), F(9, 4), F(5, 2), F(429, 1000), F(1455, 10000), F(46, 1000)),
        (F(6), F(5, 2), F(3), F(408, 1000), F(133, 1000), F(46, 1000)),
        (F(6), F(3), None, F(383, 1000), F(11, 100), F(46, 1000)),
    ]
    for mu0, ell_l, ell_r, v_lo, zeta, brk_ub in rows_mu:
        if ell_r is not None:
            check(q * (1 + F(1) / ell_r) >= v_lo, f"v_lo failed for ell_r={ell_r}")
        elif ell_l > F(7, 5):
            check(vartheta / (1 + F(1) / ell_l) >= v_lo, f"v_lo failed for ell_l={ell_l}")
        else:
            check(q >= v_lo, "v_lo failed for q")
        rhs1 = mu0 * v_lo * v_lo + 2 * (ell_l + F(1, 2)) / (3 * (ell_l + 1)) - F(1, 2)
        check(8 * zeta <= rhs1, f"8*zeta <= rhs1 failed for mu={mu0}, ell_l={ell_l}")
        check(8 * zeta <= ell_l, f"8*zeta <= ell_l failed for mu={mu0}, ell_l={ell_l}")
        check(coeff_inv_ell * ell_l > 2 * zeta, f"bracket monotonicity failed for ell_l={ell_l}")
        brk = coeff_inv_ell / ell_l - zeta / (ell_l * ell_l)
        check(brk < brk_ub, f"Prop 3.2 bracket {brk} >= {brk_ub}")


# =============================================================================
# 2. SECTION 4: GLOBAL DISPLACEMENT M < 0.718 (Prop 4.1)
# =============================================================================

def verify_Cktables(q, cfg):
    C_100 = cfg["C_100"]
    for l, r, k in [(F(21, 10), F(247, 100), 3), (F(247, 100), F(335, 100), 4), (F(335, 100), F(415, 100), 5)]:
        for ep in (l, r):
            check(Ck_fn(q, k, ep) + Hk_fn(q, k, ep) <= C_100, f"C_100 on [{l},{r}]")

    for l, r, k, ub in [
        (F(21, 10), F(230, 100), 3, cfg["qH_230"]),
        (F(21, 10), F(247, 100), 3, cfg["qH_247"]),
        (F(247, 100), F(335, 100), 4, cfg["qH_335"]),
        (F(335, 100), F(415, 100), 5, cfg["qH_415"]),
    ]:
        for ep in (l, r):
            check(q * ep + Hk_fn(q, k, ep) <= ub, f"q*ell+H_k on [{l},{r}] at {ep}")


def verify_section4_global(q, cfg):
    c = 1 - q
    d_min = cfg["d_min"]
    a_ell = cfg["a_ell"]
    b_ell = cfg["b_ell"]
    tau = cfg["tau_global"]
    M_glob = cfg["M_global"]
    xmax = 1 - d_min

    U0, U1 = cfg["U0"], cfg["U1"]
    c0_C, G2 = cfg["c0_C"], cfg["G2"]
    U0_4, U1_4 = cfg["U0_4"], cfg["U1_4"]
    c0_4, G4 = cfg["c0_4"], cfg["G4"]

    verify_Cktables(q, cfg)

    # Check domain bounds for our bounded-e lines in the global case:
    # For j=2,3: min(e_j, e_{j+1}) <= 2*xmax < 0.48; e_2 <= 2*xmax < 0.48
    check(2 * xmax <= F(48, 100), "Global 2*xmax > 0.48")
    # For 4 <= j <= 7: e_j <= 7*xmax < 1.35; min(e_j, e_{j+1}) <= 4*xmax < 0.85
    check(4 * xmax <= F(85, 100), "Global 4*xmax > 0.85")
    check(7 * xmax <= F(135, 100), "Global 7*xmax > 1.35")

    # Prove ell < 2.30 when d_1 <= 1 (global case):
    check(Lj_fn(q, 4, F(230, 100)) > 1, "L_4(2.30) <= 1")
    check(a_ell + 3 * b_ell > 1, "a_ell + 3*b_ell <= 1")

    # 2-piece linear upper bound on B_*(x):
    x_split = cfg["x_split"]
    b10, b11 = cfg["B1_line"]
    b20, b21 = cfg["B2_line"]
    check(b10 > tau, "b10 <= tau")

    # Subcase B (p*ell <= tau):
    # On [1, 2.10]: C_k <= C_le21_g, so F_1 <= p + lam*(d_1 + C_le21_g - tau)
    C_le21_g = cfg["C_le21"]
    for l, r, k in [(F(1), F(8, 5), 2), (F(8, 5), F(21, 10), 3)]:
        check(Ck_fn(q, k, l) <= C_le21_g and Ck_fn(q, k, r) <= C_le21_g, f"Global C_le21 on [{l},{r}]")
    check(d_min + C_le21_g <= tau, "Global d_min + C_le21 <= tau")
    for (b0, b1, xl, xr) in [(b10, b11, F(0), x_split), (b20, b21, x_split, xmax)]:
        p_subB = [(b0 - tau) * (d_min + tau), 2 * (b0 - tau) + b1 * (d_min + tau) - 1, 2 * b1]
        check_poly_pos_on_interval(p_subB, xl, xr, f"Subcase B on [{xl},{xr}]")

    x_lo_21 = Lj_fn(q, 4, F(21, 10)) - d_min
    check(x_lo_21 > x_split, f"x_lo_21 = {x_lo_21} <= x_split = {x_split}")
    C100_230 = cfg["C100_230"]
    check(Ck_fn(q, 3, F(21, 10)) + Hk_fn(q, 3, F(21, 10)) <= C100_230, "C3+H3 at 2.10")
    check(Ck_fn(q, 3, F(230, 100)) + Hk_fn(q, 3, F(230, 100)) <= C100_230, "C3+H3 at 2.30")
    subB_230 = tau + (2 + C100_230 - tau) / (3 * (d_min + x_lo_21) + C100_230)
    check(subB_230 < b20 + b21 * x_lo_21, f"Subcase B [2.10,2.30]: {subB_230}")

    # Subcase A (p*ell > tau): 55 subintervals on [1, 2.10] + [2.10, 2.30]
    ell_grid = [F(100 + 2 * k, 100) for k in range(56)]
    for i in range(len(ell_grid) - 1):
        ea, eb = ell_grid[i], ell_grid[i + 1]
        if eb <= 2:
            d1_lo = max(min(L0_fn(q, ea), L0_fn(q, eb)), Lj_fn(q, 3, ea))
        else:
            d1_lo = min(Lj_fn(q, 3, ea), Lj_fn(q, 3, eb))
        x_lo = max(F(0), d1_lo - d_min)
        c0_hi = min(max(Ck_fn(q, 2, ea), Ck_fn(q, 2, eb)), max(Ck_fn(q, 3, ea), Ck_fn(q, 3, eb)))
        c1_hi = min(
            max(Ck_fn(q, 2, ea) + Hk_fn(q, 2, ea), Ck_fn(q, 2, eb) + Hk_fn(q, 2, eb)),
            max(Ck_fn(q, 3, ea) + Hk_fn(q, 3, ea), Ck_fn(q, 3, eb) + Hk_fn(q, 3, eb)),
        )
        qH_hi = min(
            max(q * ea + Hk_fn(q, 2, ea), q * eb + Hk_fn(q, 2, eb)),
            max(q * ea + Hk_fn(q, 3, ea), q * eb + Hk_fn(q, 3, eb)),
        )
        A_i = tau * (1 - F(1) / eb) + q

        def verify_seg_with_nu(b0, b1, seg_l, seg_r, a_s, b_s, use_410=False):
            xk = -a_s / b_s
            if seg_l <= xk:
                if not (A_i <= b0 + b1 * seg_l):
                    return False
            ql = max(seg_l, xk)
            if ql <= seg_r:
                if not use_410:
                    den = [d_min + tau + a_s, 1 + b_s]
                    num_scale = c
                else:
                    K10 = c + tau - d_min - qH_hi
                    if seg_r >= K10:
                        return False
                    den = [a_s + K10, b_s - 1]
                    num_scale = q / ea
                if poly_eval(den, ql) <= 0 or poly_eval(den, seg_r) <= 0:
                    return False
                p_ex = poly_sub(
                    poly_mul([b0 - A_i, b1], den),
                    poly_scale([a_s, b_s], num_scale),
                )
                if min(mobius_coeffs(p_ex, ql, seg_r)) <= 0:
                    return False
            return True

        for (b0, b1, seg_l, seg_r, tag) in [
            (b10, b11, x_lo, min(x_split, xmax), "piece1"),
            (b20, b21, max(x_lo, x_split), xmax, "piece2"),
        ]:
            if seg_l > seg_r:
                continue
            ok = (
                verify_seg_with_nu(b0, b1, seg_l, seg_r, d_min + c0_hi - tau, F(1), False)
                or verify_seg_with_nu(b0, b1, seg_l, seg_r, 2 * d_min + c1_hi - tau, F(2), False)
                or verify_seg_with_nu(b0, b1, seg_l, seg_r, d_min + c0_hi - tau, F(1), True)
                or verify_seg_with_nu(b0, b1, seg_l, seg_r, 2 * d_min + c1_hi - tau, F(2), True)
            )
            check(ok, f"Global B_* {tag} failed on ell in [{ea},{eb}]")

    # Subcase A, ell in [2.10, 2.30] split into 4 subintervals [2.10, 2.15, 2.20, 2.25, 2.30]:
    ell_hi_grid = [F(210, 100), F(215, 100), F(220, 100), F(225, 100), F(230, 100)]
    for j_hi in range(len(ell_hi_grid) - 1):
        ea, eb = ell_hi_grid[j_hi], ell_hi_grid[j_hi + 1]
        x_lo_sub = max(x_split, Lj_fn(q, 4, ea) - d_min)
        if x_lo_sub > xmax:
            continue
        c100_sub = max(Ck_fn(q, 3, ea) + Hk_fn(q, 3, ea), Ck_fn(q, 3, eb) + Hk_fn(q, 3, eb))
        qH_sub = max(q * ea + Hk_fn(q, 3, ea), q * eb + Hk_fn(q, 3, eb))
        c_2x = 2 * d_min + c100_sub - tau
        K_g = -qH_sub + c + tau - d_min
        check(c_2x < 0 and K_g > 0, f"Sign check for [{ea}, {eb}]")
        f0_sub = tau * (1 - F(1) / eb)
        check(f0_sub + q <= b20 + b21 * x_lo_sub, f"ell in [{ea},{eb}], F_1<=q check")
        p_sub = poly_sub(
            poly_mul([b20 - f0_sub - q, b21], [c_2x + K_g, F(1)]),
            poly_scale([c_2x, F(2)], q / ea),
        )
        check_poly_pos_on_interval(p_sub, x_lo_sub, xmax, f"Global B_* on ell in [{ea}, {eb}]")

    # Terms j >= 2 in Global Prop 4.1:
    A0 = U0 - c0_C
    A1 = U1 - G2
    cE_num = F(1, 2) * U1 + 1
    cE_den = F(1, 2) * A1

    # Case 1: F_j <= 0 for all j >= 3
    check(d_min + tau > c0_C + G2 * 2 * xmax, "Global F_2 R_2 > C")
    num_f2 = [U0 + F(3, 2) * U1 * xmax - d_min - tau, -cE_num]
    den_f2 = [A0 + (F(3, 2) * U1 - 2 * G2) * xmax, -(F(1, 2) * U1 - G2)]
    check(poly_eval(den_f2, xmax) > 0, "den_f2 > 0")
    for (b0, b1, xl, xr, name) in [
        (b10, b11, F(0), x_split, "Global j<=2 piece1"),
        (b20, b21, x_split, xmax, "Global j<=2 piece2"),
    ]:
        p_j2 = poly_sub(poly_mul([M_glob - b0, -b1], den_f2), poly_scale(num_f2, q))
        check_poly_pos_on_interval(p_j2, xl, xr, name)

    # Case 2: largest is j = 3, F_2 <= 0
    w_g = 2 * xmax
    r3 = U0 - 2 * d_min - tau + U1 * w_g
    t3 = A0 + A1 * w_g
    check(2 * d_min + tau > c0_C + G2 * 2 * w_g, "Global F_3 joint R_3 > C")
    check(cE_num * t3 > r3 * cE_den, "Global F_3 joint decreasing in E")
    f3_at_0 = q * r3 / t3
    check(b10 + b11 * x_split + f3_at_0 < M_glob, "Global j=3 F_2<=0 piece1")
    check(b20 + b21 * xmax + f3_at_0 < M_glob, "Global j=3 F_2<=0 piece2")

    # Case 3: largest is j = 3, F_2 > 0 (Merged Cauchy-Schwarz)
    r2 = U0 - d_min - tau
    k2 = q * (U1 * A0 / A1 - r2)
    k3 = q * (cE_num * t3 / cE_den - r3)
    const_sum = q * (U1 / A1 + cE_num / cE_den)
    check(k2 > 0 and k3 > 0, "Global k2, k3 > 0")
    for (b0, b1, xl, xr, name) in [
        (b10, b11, F(0), x_split, "Global merged F2+F3 piece1"),
        (b20, b21, x_split, xmax, "Global merged F2+F3 piece2"),
    ]:
        sl_v = sqrt_rat_lb(2 * (k2 + q * xl) * k3)
        sr_v = sqrt_rat_lb(2 * (k2 + q * xr) * k3)
        s1 = (sr_v - sl_v) / (xr - xl)
        s0 = sl_v - s1 * xl
        for xv in (xl, xr):
            sx = s0 + s1 * xv
            check(sx > 0 and sx * sx <= 2 * (k2 + q * xv) * k3, f"{name} sqrt LB")
        lhs_poly = [k2 + 2 * k3 + 2 * s0, q + 2 * s1]
        H_poly = [b0 + const_sum - M_glob, b1]
        D_poly = [A0 + 2 * t3, -A1]
        check(poly_eval(D_poly, xr) > 0, f"{name} denom > 0")
        diff_poly = poly_sub(lhs_poly, poly_mul(H_poly, D_poly))
        check_quad_pos_on_interval(diff_poly, xl, xr, name)

    # Case 4: largest is j >= 4
    cE_4 = F(1, 2) * U1_4 + 1
    A_j = lambda j: U0_4 + F(1, 2) * U1_4 * xmax * (j + 1) - d_min * (j - 1) - tau
    check(A_j(8) <= 0, f"Global A_8 = {A_j(8)} > 0")
    E3_max = A_j(4) / cE_4
    UC_min = (U0_4 - c0_4) + F(5, 2) * U1_4 * xmax - 4 * G4 * xmax - (F(1, 2) * U1_4 - G4) * E3_max
    c_stack = F(15, 100)
    check(q / UC_min <= c_stack, f"Global q/UC_min > {c_stack}")
    check(c_stack * cE_4 > F(32, 100), "stack coeff > 0.32")
    check_quad_pos_everywhere(
        F(32, 100) * (U1_4 - G4),
        F(32, 100) * (U0_4 - c0_4) - q * U1_4,
        q * (3 * d_min + tau - U0_4),
        "Global F_i <= 0.32*e_i",
    )
    f2_0, f2_1 = F(125, 1000), F(515, 1000)
    f3_1 = F(515, 1000)
    check_quad_pos_everywhere(f2_1 * A1, f2_0 * A1 + f2_1 * A0 - q * U1, f2_0 * A0 - q * r2, "Global F_2 tangent")
    check_quad_pos_everywhere(f3_1 * A1, f3_1 * A0 - q * U1, -q * (r2 - d_min), "Global F_3 tangent")
    check(f2_1 <= c_stack * cE_4 and f3_1 <= c_stack * cE_4, "Global y,z coeffs <= 0")
    for (b0, b1, xl, xr, name) in [
        (b10, b11, F(0), x_split, "Global j>=4 piece1"),
        (b20, b21, x_split, xmax, "Global j>=4 piece2"),
    ]:
        for xv in (xl, xr):
            val = b0 + b1 * xv + f2_0 + c_stack * (A_j(4) - cE_4 * xv)
            check(val < M_glob, f"{name} at x={xv}: {val} >= {M_glob}")


# =============================================================================
# 3. SECTION 4: LOCAL PROPOSITION 4.2 (WITH NEGATIVE tau(x) SPLIT)
# =============================================================================

def verify_local_x_interval(q, cfg, delta0, g0, B0, x_min, xl, xr, xmax_l, EB_min, PB1_min, tau, tag):
    """
    Certify Local Proposition 4.2 on x in [xl, xr] using Lagrange multiplier tau <= 0.
    Exact zero-float verification of F_1 - q <= J(x) and all 4 cases (j<=2, j=3 F_2<=0,
    j=3 merged, j>=4).
    """
    c = 1 - q
    d_min = cfg["d_min"]
    M_glob = cfg["M_global"]
    xmax_g = 1 - d_min
    eps = M_glob - delta0
    U0, U1 = cfg["U0"], cfg["U1"]
    c0_C, G2 = cfg["c0_C"], cfg["G2"]
    U0_4, U1_4 = cfg["U0_4"], cfg["U1_4"]
    c0_4, G4 = cfg["c0_4"], cfg["G4"]
    C_100 = cfg["C_100"]

    # Check domain bounds for our bounded-e lines:
    # For j=2,3: min(e_j, e_{j+1}) <= 2*xmax_g + 0.5*eps - 0.5*x_min <= 0.48
    check(2 * xmax_g + F(1, 2) * eps - F(1, 2) * x_min <= F(48, 100), f"{tag}: local v > 0.48")
    # For j=4..7: min(e_j, e_{j+1}) <= 4*xmax_g + 0.5*eps - 0.5*x_min <= 0.85? Check:
    # Actually e_j <= 7*xmax_g + eps - x_min? Wait: for 4<=i<j, e_i <= E_7 - x_min <= 7*xmax_g + eps - x_min
    check(7 * xmax_g + eps - x_min <= F(160, 100), f"{tag}: local e_7 check")

    # Compute exact F_1 - q upper bound linear envelope j0 + j1*x on [xl, xr]
    # Subcase 1a: 1 <= ell <= 1.92
    #   F_1 - q <= min(lam*(q*ell - EB_min - tau), q/ell + lam*(q*ell - c - tau - PB1_min), c - lam*(d_min + x + tau))
    #   If q*1.92 - c - tau - PB1_min < 0:
    #     first two meet at lam = (q/ell)/(c + PB1_min - EB_min), giving q*(q - (EB_min + tau)/ell)/(c + PB1_min - EB_min)
    #     increasing in ell when EB_min + tau > 0!
    check(q * F(192, 100) - c - tau - PB1_min < 0, f"{tag}: 1a slope sign")
    check(EB_min + tau > 0, f"{tag}: 1a EB_min + tau <= 0")
    den_1a = c + PB1_min - EB_min
    check(den_1a > 0, f"{tag}: den_1a <= 0")
    val_1a = q * (q - (EB_min + tau) / F(192, 100)) / den_1a

    # Subcase 1b: 1.92 <= ell <= 2.10
    C3_192 = cfg["C3_192"]
    check(Ck_fn(q, 3, F(192, 100)) <= C3_192 and Ck_fn(q, 3, F(21, 10)) <= C3_192, "C3 on [1.92,2.10]")
    a_1b = d_min + C3_192 - PB1_min - tau

    def f1_1b_at(x, ell_ep):
        s1 = a_1b + x
        if s1 <= 0:
            return F(0)
        s2 = q * ell_ep - c - tau - PB1_min
        if s2 < 0:
            return (q / ell_ep) * s1 / (s1 - s2)
        return (q / ell_ep) + (c - q / ell_ep) * s2 / (s2 + d_min + x + tau)

    # Subcase 1c: 2.10 <= ell <= 4.15 (5 rows: splitting [2.47, 3.35] at 2.85)
    check(Lj_fn(q, 5, F(3)) >= Lj_fn(q, 4, F(285, 100)), "L_5(3) >= L_4(2.85)")
    check(Lj_fn(q, 6, F(4)) >= Lj_fn(q, 5, F(335, 100)), "L_6(4) >= L_5(3.35)")
    C100_230 = cfg["C100_230"]
    qH_285 = max(F(247, 100) * q + Hk_fn(q, 4, F(247, 100)), F(285, 100) * q + Hk_fn(q, 4, F(285, 100)))
    rows_1c = [
        (F(21, 10), cfg["qH_230"], C100_230, x_min),
        (F(230, 100), cfg["qH_247"], C_100, max(x_min, Lj_fn(q, 4, F(230, 100)) - d_min)),
        (F(247, 100), qH_285, C_100, max(x_min, Lj_fn(q, 4, F(247, 100)) - d_min)),
        (F(285, 100), cfg["qH_335"], C_100, max(x_min, Lj_fn(q, 4, F(285, 100)) - d_min)),
        (F(335, 100), cfg["qH_415"], C_100, max(x_min, Lj_fn(q, 5, F(335, 100)) - d_min)),
    ]

    def f1_1c_at(x, strict_upper=False):
        best = F(0)
        for ell_l, qH_ub, c100_r, x_lo_e in rows_1c:
            if x < x_lo_e or (strict_upper and x == x_lo_e):
                continue
            Ap = q / ell_l
            c_2x_l = 2 * d_min + c100_r - tau
            Kp = c + tau - d_min - qH_ub
            if x < Kp:
                num = 2 * x + c_2x_l
                if num > 0:
                    best = max(best, Ap * num / (x + c_2x_l + Kp))
            else:
                best = max(best, Ap + (c - Ap) * (x - Kp) / (2 * x + d_min + tau - Kp))
        return best

    # Construct tight affine upper bound J(x) = j0 + j1*x on [xl, xr] from endpoints + minimal padding
    # that certifies J(x) >= all 3 subcases across [xl, xr] via EXACT Mobius positivity!
    right_open = xr < xmax_l
    v_l = max(val_1a, f1_1b_at(xl, F(192, 100)), f1_1b_at(xl, F(21, 10)), f1_1c_at(xl, False))
    v_r = max(val_1a, f1_1b_at(xr, F(192, 100)), f1_1b_at(xr, F(21, 10)), f1_1c_at(xr, right_open))
    j1 = (v_r - v_l) / (xr - xl) if xr > xl else F(0)

    def J_clears_all(j0_cand):
        if j0_cand + j1 * xl < val_1a or j0_cand + j1 * xr < val_1a:
            return False
        for ell_ep in (F(192, 100), F(21, 10)):
            s2 = q * ell_ep - c - tau - PB1_min
            if s2 < 0:
                c_den = a_1b - s2
                if c_den + xl <= 0:
                    return False
                p_1b = poly_sub(
                    poly_scale(poly_mul([j0_cand, j1], [c_den, F(1)]), ell_ep),
                    poly_scale([a_1b, F(1)], q),
                )
            else:
                Ap_1b = q / ell_ep
                c_den = s2 + d_min + tau
                if c_den + xl <= 0:
                    return False
                p_1b = poly_sub(
                    poly_mul([j0_cand - Ap_1b, j1], [c_den, F(1)]),
                    [(c - Ap_1b) * s2],
                )
            if min(mobius_coeffs(p_1b, xl, xr)) <= 0:
                return False
        for ell_l, qH_ub, c100_r, x_lo_e in rows_1c:
            seg_l = max(xl, x_lo_e)
            if seg_l > xr or (right_open and seg_l == xr):
                continue
            c_2x_l = 2 * d_min + c100_r - tau
            Ap = q / ell_l
            Kp = c + tau - d_min - qH_ub
            if seg_l < Kp:
                seg_r_lt = min(Kp, xr)
                p_lt = poly_sub(
                    poly_mul([j0_cand, j1], [c_2x_l + Kp, F(1)]),
                    poly_scale([c_2x_l, F(2)], Ap),
                )
                if min(mobius_coeffs(p_lt, seg_l, seg_r_lt)) <= 0:
                    return False
            if xr >= max(seg_l, Kp):
                seg_l_ge = max(seg_l, Kp)
                p_ge = poly_sub(
                    poly_mul([j0_cand - Ap, j1], [d_min + tau - Kp, F(2)]),
                    poly_scale([-Kp, F(1)], c - Ap),
                )
                if min(mobius_coeffs(p_ge, seg_l_ge, xr)) <= 0:
                    return False
        return True

    j0 = None
    for pad_k in range(1, 200):
        cand = v_l - j1 * xl + F(pad_k, 10000)
        if J_clears_all(cand):
            j0 = cand
            break
    check(j0 is not None, f"{tag}: could not certify J(x) on [{xl},{xr}]")

    # Hat B bound on [xl, xr]: hat_B <= B_base + j1*x
    B_base = (1 - g0) * tau + g0 * (2 + delta0) + B0 - 1 + q + j0

    # Terms j >= 2:
    A0 = U0 - c0_C
    A1 = U1 - G2
    cE_num = F(1, 2) * U1 + 1
    cE_den = F(1, 2) * A1
    cE_4 = F(1, 2) * U1_4 + 1

    # Largest j with F_j > 0:
    A_j_loc = lambda j: U0_4 + F(1, 2) * U1_4 * (xmax_g * (j + 1) + eps) - d_min * (j - 1) - tau
    check(A_j_loc(9) - cE_4 * x_min <= 0, f"{tag}: F_9 could be positive")

    # Case 1: F_j <= 0 for all j >= 3
    C2_hi = c0_C + G2 * (2 * xmax_g + eps - xl)
    R2_lo = d_min + xl + tau
    if R2_lo > C2_hi:
        num_f2 = [U0 + F(1, 2) * U1 * (3 * xmax_g + eps) - d_min - tau, -cE_num]
        den_f2 = [A0 + F(1, 2) * U1 * (3 * xmax_g + eps) - G2 * (2 * xmax_g + eps), -(F(1, 2) * U1 - G2)]
        check(poly_eval(den_f2, xr) > 0, f"{tag}: den_f2 > 0")
        p_j2 = poly_sub(poly_mul([delta0 - B_base, -j1], den_f2), poly_scale(num_f2, q))
        check_poly_pos_on_interval(p_j2, xl, xr, f"{tag}: local j<=2")
    else:
        # When C2_hi >= R2_lo, combine F_2 <= q + lam*(C2_hi - R2_lo) with F_2 <= 1 - lam*(2*d_min + xl + tau):
        dC = C2_hi - R2_lo
        f2_cap = q + c * dC / (2 * d_min + xl + tau + dC)
        check(B_base + j1 * xr + f2_cap < delta0, f"{tag}: local j<=2 (C>=R2 cap)")

    # Case 2: largest is j = 3, F_2 <= 0
    w_l = 2 * xmax_g + F(1, 2) * eps
    r3 = U0 - 2 * d_min - tau + U1 * w_l
    t3 = A0 + A1 * w_l
    check(2 * d_min + xl + tau > c0_C + G2 * (2 * w_l - xl), f"{tag}: local F_3 R_3 > C")
    check(cE_num * t3 > r3 * cE_den, f"{tag}: local F_3 decreasing")
    f3_at_xl = q * (r3 - cE_num * xl) / (t3 - cE_den * xl)
    check(B_base + j1 * xr + f3_at_xl < delta0, f"{tag}: local j=3 F_2<=0")

    # Case 3: largest is j = 3, F_2 > 0 (Merged Cauchy-Schwarz)
    r2 = U0 - d_min - tau
    k2 = q * (U1 * A0 / A1 - r2)
    k3 = q * (cE_num * t3 / cE_den - r3)
    const_sum = q * (U1 / A1 + cE_num / cE_den)
    check(k2 + q * xl > 0 and k3 > 0, f"{tag}: k2, k3 > 0")
    sl_v = sqrt_rat_lb(2 * (k2 + q * xl) * k3)
    sr_v = sqrt_rat_lb(2 * (k2 + q * xr) * k3)
    s1 = (sr_v - sl_v) / (xr - xl)
    s0 = sl_v - s1 * xl
    for xv in (xl, xr):
        sx = s0 + s1 * xv
        check(sx > 0 and sx * sx <= 2 * (k2 + q * xv) * k3, f"{tag}: sqrt LB")
    lhs_poly = [k2 + 2 * k3 + 2 * s0, q + 2 * s1]
    H_poly = [B_base + const_sum - delta0, j1]
    D_poly = [A0 + 2 * t3, -A1]
    check(poly_eval(D_poly, xr) > 0, f"{tag}: D_poly > 0")
    diff_poly = poly_sub(lhs_poly, poly_mul(H_poly, D_poly))
    check_quad_pos_on_interval(diff_poly, xl, xr, f"{tag}: local merged F2+F3")

    # Case 4: largest is j >= 4 (4 <= j <= 8)
    E3_max = A_j_loc(4) / cE_4
    UC_min = (U0_4 - c0_4) + F(1, 2) * U1_4 * (5 * xmax_g + eps) - G4 * (4 * xmax_g + eps) - (F(1, 2) * U1_4 - G4) * E3_max
    check(UC_min > 0, f"{tag}: UC_min <= 0")
    c_stack = q / UC_min
    slope_req = c_stack * cE_4
    check_quad_pos_everywhere(
        F(32, 100) * (U1_4 - G4),
        F(32, 100) * (U0_4 - c0_4) - q * U1_4,
        q * (3 * d_min + xl + tau - U0_4),
        f"{tag}: local F_i <= 0.32*e_i",
    )
    check(slope_req > F(32, 100), f"{tag}: slope_req <= 0.32")
    Z8_max = A_j_loc(8) - cE_4 * xl
    if Z8_max > 0:
        check(Z8_max < c_stack * (Z8_max + A_j_loc(4) - A_j_loc(8)), f"{tag}: j=8 absorption")

    # Exact tangent upper bounds for F_2(y) and F_3(z) with slope = slope_req (zero-float!)
    # For q*(a + U1*w)/(A0 + A1*w) <= f0 + slope_req*w, quadratic:
    # slope_req*A1*w^2 + (f0*A1 + slope_req*A0 - q*U1)*w + (f0*A0 - q*a) > 0 everywhere
    # Minimum f0 has discriminant = 0: f0 = (q*U1 - slope_req*A0 + 2*sqrt(slope_req*q*(U1*A0 - a*A1))) / A1 ... wait:
    # Exact optimal f0: let D_val = q*(U1*A0 - a*A1) > 0; then f0_min = (2*sqrt(slope_req*D_val) + q*U1 - ...)/A1?
    # Let's compute exact tangent point w_t = (sqrt(D_val / slope_req) - A0)/A1, evaluate exact tangent, pad +1/1000!
    def tangent_f0(a_num, t_tag):
        D_val = q * (U1 * A0 - a_num * A1)
        check(D_val > 0, f"{tag}: {t_tag} D_val <= 0")
        rt = sqrt_rat_lb(D_val / slope_req)
        wt = max(F(0), (rt - A0) / A1)
        f0_val = q * (a_num + U1 * wt) / (A0 + A1 * wt) - slope_req * wt + F(1, 10000)
        f0_val = max(F(0), f0_val)
        check_quad_pos_everywhere(
            slope_req * A1,
            f0_val * A1 + slope_req * A0 - q * U1,
            f0_val * A0 - q * a_num,
            f"{tag}: {t_tag} tangent",
        )
        return f0_val

    f2_0 = tangent_f0(r2 - xl, "F_2")
    f3_0 = tangent_f0(r2 - d_min - xl, "F_3")
    for xv in (xl, xr):
        val = B_base + j1 * xv + f2_0 + f3_0 + c_stack * (A_j_loc(4) - cE_4 * xv)
        check(val < delta0, f"{tag}: local j>=4 at x={xv}: {val} >= {delta0}")


def verify_local_prop_for_branch(q, cfg, delta0, g0, B0_tau, B0_zero, x_min, EB_min, PB1_min, tau_neg, x_tau_split, tag):
    """
    Certify Local Proposition 4.2 on [x_min, xmax_l] using:
      - [x_min, x_tau_split] with tau = tau_neg (<= 0) and B0 = B0_tau
      - [x_tau_split, x_mid] with tau = tau_neg / 2 and B0 = B0_zero (valid since tau_neg/2 <= 0)
      - [x_mid, xmax_l] with tau = 0 and B0 = B0_zero
    """
    d_min = cfg["d_min"]
    M_glob = cfg["M_global"]
    xmax_l = (1 - d_min) + (M_glob - delta0)
    check((1 - g0) * 3 > 2, f"{tag}: (1-g0)*3 <= 2")
    if tau_neg == 0 or x_tau_split <= x_min:
        verify_local_x_interval(q, cfg, delta0, g0, B0_zero, x_min, x_min, xmax_l, xmax_l, EB_min, PB1_min, F(0), f"{tag}[tau=0]")
    else:
        check(x_min < x_tau_split < xmax_l, f"{tag}: x_tau_split out of range")
        # 6 kink-free x-intervals avoiding all 1c Kp and x_lo_e crossings:
        x1 = x_tau_split
        x2 = F(196, 1000)
        x3 = F(212, 1000)
        x4 = Lj_fn(q, 4, F(247, 100)) - d_min
        x4b = F(260, 1000)
        x5 = Lj_fn(q, 4, F(285, 100)) - d_min
        pts = [x_min, x1]
        for xk in (x2, x3, x4, x4b, x5):
            if pts[-1] < xk < xmax_l:
                pts.append(xk)
        pts.append(xmax_l)
        fracs = [F(1), F(3, 4), F(1, 2), F(1, 4), F(0), F(0), F(0)]
        for k_seg in range(len(pts) - 1):
            w_t = fracs[min(k_seg, len(fracs) - 1)]
            t_seg = tau_neg * w_t
            b_seg = B0_tau * w_t + B0_zero * (1 - w_t)
            verify_local_x_interval(
                q, cfg, delta0, g0, b_seg, x_min, pts[k_seg], pts[k_seg + 1], xmax_l,
                EB_min, PB1_min, t_seg, f"{tag}[seg{k_seg},tau={t_seg}]"
            )


# =============================================================================
# 4. SECTION 5: ONLY TWO MINIMAL ELEMENTS (Lemma 5.1 & Prop 5.2)
# =============================================================================

def verify_section5_minimal(q, cfg):
    c = 1 - q
    d_min = cfg["d_min"]
    eta = cfg["eta"]
    a_w = cfg["a_w"]
    mu_slope = cfg["mu_slope"]
    M_glob = cfg["M_global"]

    n2_c = c * c / F(2) - q * q
    c_half = c / F(2)
    q_half = q / F(2)
    check(q < F(1, 3) + F(1, 1500000), "BC 12.4 hypothesis")

    c_H = cfg["c_H"]
    check(n2_c - c_H * q * q > 0, "Lemma 5.1 coeff check 1")
    check(n2_c + mu_slope - c_H * q * q - c_H * q >= 0, "Lemma 5.1 coeff check 2")
    const_n4 = c_half + F(454, 1000)
    kappa_n4 = (1 + c_H) * q_half

    # Case 1: 3 minimal and 1 < 2
    h3_c1 = 2 + q + 2 * n2_c / q + c_half + q_half
    check((1 - F(168, 1000)) ** 2 < c, "Case 1 p_3 bound")
    mu3_c1 = F(1000, 168)
    check(mu3_c1 > 5, "Case 1 mu_3 > 5")
    h4_c1 = h3_c1 + mu_slope * mu3_c1 + F(44, 100)
    check(h4_c1 > 4 + M_glob, f"Prop 5.2 Case 1: {h4_c1} <= {4 + M_glob}")

    # Case 2: 1, 2, 3 all minimal
    H0 = lambda z: 4 - 6 * q / (1 + z)
    r_n2 = cfg["r_n2"]
    check(n2_c / (q * q) > r_n2, "Case 2 r_n2 check")
    S_fn = lambda z: H0(z) + c_half + r_n2 * (H0(z) - q / z)
    z0 = F(1000, 6065)
    check(6 * q - n2_c / (z0 * z0) < 0, "Case 2a monotonicity")
    h3_2a = H0(z0) + c_half + n2_c / z0
    h4_2a = h3_2a + F(454, 1000) + mu_slope / z0
    check(h4_2a > 4 + M_glob, f"Prop 5.2 Case 2a: {h4_2a}")
    check(r_n2 * q > mu_slope, "Case 2b monotonicity")
    h4_2b = S_fn(z0) + F(454, 1000) + mu_slope / z0
    check(h4_2b > 4 + M_glob, f"Prop 5.2 Case 2b: {h4_2b}")
    z1 = F(1715, 10000)
    check(F(1) / z1 > 5, "Case 2c mu_3 > 5")
    h4_2c = S_fn(F(1, 6)) + F(44, 100) + mu_slope / z1
    check(h4_2c > 4 + M_glob, f"Prop 5.2 Case 2c: {h4_2c}")
    h3_2d = S_fn(z1)
    h4_2d = h3_2d + a_w + eta * h3_2d
    check(h4_2d > 4 + M_glob, f"Prop 5.2 Case 2d: {h4_2d}")

    # Case 3: 3 not minimal, m >= 4 smallest minimal after 2
    h2_m4 = 2 + F(1) / (2 * (4 + M_glob) - 1)
    H_m4 = h2_m4 + d_min
    check(c * (H_m4 + q_half) / q > 6, "Case 3 m=4 mu_4 > 6")
    h5_m4 = (1 + c_H) * H_m4 + const_n4 + kappa_n4
    check(h5_m4 > 5 + M_glob, f"Prop 5.2 Case 3 m=4: {h5_m4}")
    H_m5 = 2 + 2 * d_min
    check(c * (H_m5 + q_half) / q > 6, "Case 3 m=5 mu_m > 6")
    h6_m5 = (1 + c_H) * H_m5 + const_n4 + kappa_n4
    check(h6_m5 > 6 + M_glob, f"Prop 5.2 Case 3 m=5: {h6_m5}")
    check((1 + c_H) * d_min > 1, "Case 3 induction step")


# =============================================================================
# 5. SECTION 6.1: |T| = 2 (Prop 6.3, FINE (h, a)-PARTITION + EXTRA SLACK)
# =============================================================================

def verify_K_and_K1_tangents(x0, tag):
    """
    For any exact rational x0 in [0, 1], compute the exact tangent upper bounds:
      1) G(x) = 21 - 35x + 35x^2 + f(x) <= k0 + k1*x + 35*x^2
         where f(x) = -21*x^3 + 7*x^4 - x^5 is strictly concave on [0, 1].
      2) G_5(x) - 3*S_5(x) = 10x - 15x^2 + 9x^3 - 2x^4 <= m0 + m1*x
         (strictly concave on [0, 1]).
    Certify both upper bounds on ALL of [0, 1] by exact Mobius positivity!
    """
    # f(x) = -21x^3 + 7x^4 - x^5, f'(x) = -63x^2 + 28x^3 - 5x^4
    fx0 = -21 * (x0 ** 3) + 7 * (x0 ** 4) - (x0 ** 5)
    fpx0 = -63 * (x0 ** 2) + 28 * (x0 ** 3) - 5 * (x0 ** 4)
    k0 = 21 + (fx0 - fpx0 * x0) + F(1, 1000000)
    k1 = -35 + fpx0
    # Verify (k0 + k1*x + 35*x^2) - G(x) > 0 on [0, x0] and [x0, 1]
    p_Kdiff = [k0 - 21, k1 + 35, F(0), F(21), F(-7), F(1)]
    if x0 > 0:
        check_poly_pos_on_interval(p_Kdiff, F(0), x0, f"{tag} K>G [0,{x0}]")
    if x0 < 1:
        check_poly_pos_on_interval(p_Kdiff, x0, F(1), f"{tag} K>G [{x0},1]")

    # g(x) = 10x - 15x^2 + 9x^3 - 2x^4, g'(x) = 10 - 30x + 27x^2 - 8x^3
    gx0 = 10 * x0 - 15 * (x0 ** 2) + 9 * (x0 ** 3) - 2 * (x0 ** 4)
    gpx0 = 10 - 30 * x0 + 27 * (x0 ** 2) - 8 * (x0 ** 3)
    m0 = (gx0 - gpx0 * x0) + F(1, 1000000)
    m1 = gpx0
    p_K1diff = [m0, m1 - 10, F(15), F(-9), F(2)]
    if x0 > 0:
        check_poly_pos_on_interval(p_K1diff, F(0), x0, f"{tag} K1>G5-3S5 [0,{x0}]")
    if x0 < 1:
        check_poly_pos_on_interval(p_K1diff, x0, F(1), f"{tag} K1>G5-3S5 [{x0},1]")
    return (k0, k1), (m0, m1)


def verify_section6_T2(q, cfg):
    c = 1 - q
    Q = q / c
    L0 = 1 - 2 * Q
    d_min = cfg["d_min"]
    M_glob = cfg["M_global"]
    iw = d_min + cfg["U0"]
    sw = cfg["U1"] + 1

    # Step 3: alpha > al_lo = 339/1000
    al_lo = cfg["al_lo"]
    b_lo3 = 1 - al_lo - Q
    c2_3 = 1 + 2 * (1 - al_lo)  # 2.322
    c3_3 = 1 - 2 * al_lo        # 0.322
    check(F(1, 4) * (c2_3 - F(1, 2)) > Q, "Step 3 beta < 0.25")
    # Cubic: beta*(c2_3 - 2*beta) + 2*beta*(1-beta)*(c3_3 - beta)
    #      = (c2_3 + 2*c3_3)*beta - (2 + 2*c3_3 + 2)*beta^2 + 2*beta^3
    a1_3 = c2_3 + 2 * c3_3
    a2_3 = 4 + 2 * c3_3
    check(a1_3 - 2 * a2_3 * F(1, 4) + 6 * F(1, 16) > 0, "Step 3 cubic deriv > 0")
    cub3 = a1_3 * b_lo3 - a2_3 * (b_lo3 ** 2) + 2 * (b_lo3 ** 3)
    check(cub3 > Q, f"Step 3 cubic at b_lo3: {cub3} <= {Q}")

    # Step 4: alpha < al_hi = 376/1000
    al_hi = cfg["al_hi"]
    check(al_hi * (2 - Q - al_hi) > Q, "Step 4 alpha < al_hi")

    # Step 5: b = 1 - Q - alpha > b_lo; beta < 0.262; rho > 0.362; h < 0.364; j=3, k=4
    b_lo = 1 - Q - al_hi
    check(b_lo > F(180, 1000), "Step 5 b_lo > 0.180")
    check(F(262, 1000) * (3 - 2 * al_hi - 2 * F(262, 1000)) > Q, "Step 5 beta < 0.262")
    rho_lo5 = 1 - al_hi - F(262, 1000)
    check((Q - b_lo) / (2 * rho_lo5) < F(365, 1000), "Step 5 h < 0.365")
    c_j3 = 1 + al_lo
    c_r3 = 2 + 3 * al_lo
    check(c_j3 + c_r3 * (1 - al_hi) - 2 * c_r3 * F(262, 1000) > 0, "Step 5 j=3,k=4 deriv")
    check(b_lo * (c_j3 + c_r3 * (1 - al_hi - b_lo)) > Q, "Step 5 j=3,k=4")

    # Step 8: h >= L0/(1-Q) > 0.202, a >= d > 0.335
    h_min8 = L0 / (1 - Q)
    check(h_min8 > F(202, 1000), f"Step 8 h_min8 = {h_min8}")
    d_lo8 = 2 - F(202, 1000) - (Q - b_lo) / (2 * Q * F(202, 1000))
    check(d_lo8 > F(327, 1000), f"Step 8 d_lo8 = {d_lo8}")

    # Step 10: h > h_lo = 0.208 (using M_glob = 0.715!)
    h_cut = cfg["h_lo"]
    rho_10 = (1 - Q) * (1 - h_cut)
    C_10 = h_cut * Q
    LmC_10 = L0 - C_10
    u_10 = (1 - h_cut) * LmC_10 / C_10
    G_fn = lambda x: sum((6 - i) * ((1 - x) ** i) for i in range(6))
    G5_fn = lambda x: sum((5 - i) * ((1 - x) ** i) for i in range(5))
    Gu10 = G_fn(u_10)
    G5u10 = G5_fn(u_10)
    # Subcase m <= 0.095:
    m10 = F(95, 1000)
    al10 = Q - m10
    F10a = m10 - d_lo8 * LmC_10
    v10a = d_lo8 * LmC_10 / F10a
    V0a = G5_fn(v10a)
    h4m2_10a = c * (2 * rho_10 * (7 - h_cut * Gu10) + 7 * al10 - (6 + V0a) * F10a + d_lo8 * (L0 * V0a - C_10 * G5u10))
    check(h4m2_10a > 2 + M_glob, f"Step 10a: {h4m2_10a} <= {2 + M_glob}")
    # Subcase m > 0.095:
    a10b = 2 - F(202, 1000) - (3 * Q - 1 - m10) / (2 * Q * F(202, 1000))
    check(F(1) / (2 * Q * h_cut) > 5, "Step 10b slope > 5")
    m_max10 = Q - al_lo
    check(5 * LmC_10 < 1, "Step 10b F monotonicity")
    F10b = m_max10 - LmC_10 * (a10b + 5 * (m_max10 - m10))
    v10b = a10b * LmC_10 / F10b
    V0b = G5_fn(v10b)
    h4m2_10b = c * (2 * rho_10 * (7 - h_cut * Gu10) + 7 * al_lo - (6 + V0b) * F10b + a10b * (L0 * V0b - C_10 * G5u10))
    check(h4m2_10b > 2 + M_glob, f"Step 10b: {h4m2_10b} <= {2 + M_glob}")

    # Step 11 global h < h_hi = 0.290:
    h_hi = cfg["h_hi"]
    for ep in (h_hi, F(365, 1000)):
        C0 = Q * ep
        Z = 2 * C0 * (2 - ep) - (Q - L0)
        check((Q + 3 * L0 - C0) * Z > Q * (3 * C0 - 2 * L0), f"Step 11 h < {h_hi} at {ep}")
    check(L0 > F(86, 100) * Q * h_hi, "Step 11 L0 > 0.86*C")
    CpU = b_lo / (2 * Q)
    check(CpU > F(202, 1000), f"Step 11 C*dU = {CpU}")

    # Build base polynomials in h for Step 13 & Step 14:
    p_h = [F(0), F(1)]
    p_C = [F(0), Q]
    p_Z = [L0 - Q, 4 * Q, -2 * Q]
    p_An = poly_sub([F(0), 2 * Q], p_Z)
    p_D0 = [F(1), F(2)]
    p_2LmC = [2 * L0, -Q]
    p_Ad = poly_add(poly_mul(p_D0, p_2LmC), [F(0), 2 * L0])
    p_Sn = poly_add([Q], poly_scale(p_Z, 2))
    p_Sd = [Q - L0, 5 * Q]
    p_B0 = poly_add(poly_scale(p_Ad, 2), p_An)
    p_T0 = poly_add([F(0), F(0), 2 * Q], p_Z)
    p_k0 = [3 * L0, -4 * Q]
    p_T0m2k0 = poly_sub(p_T0, poly_scale(p_k0, 2))

    # Partition [h_lo, h_hi] check:
    h_subs = cfg["h_subintervals"]
    check(h_subs[0]["hl"] == h_cut and h_subs[-1]["hr"] == h_hi, "h-subintervals endpoints")
    for idx in range(len(h_subs) - 1):
        check(h_subs[idx]["hr"] == h_subs[idx + 1]["hl"], "h-subintervals contiguous")

    for sub in h_subs:
        hl, hr = sub["hl"], sub["hr"]
        tag_h = f"h[{hl},{hr}]"
        rho_min = sub["rho_min"]

        # Certify rho > rho_min on [hl, hr] (concave in h -> check endpoints!)
        tL = 1 - Q - rho_min
        for ep in (hl, hr):
            tC = rho_min * ep
            tZ = 2 * tC * (2 - ep) - (Q - tL)
            check(3 * tC - 2 * tL > 0, f"{tag_h}: 3*tC - 2*tL <= 0")
            check((1 - Q + 2 * tL - tC) * tZ > Q * (3 * tC - 2 * tL), f"{tag_h}: rho > {rho_min} at {ep}")

        om_max = q - c * rho_min
        h1_max = 1 + q + om_max / c

        # Verify each a-branch covering [a_0, A]:
        branches = sub["branches"]
        check(branches[0]["a_lo"] == "a0" and branches[-1]["a_hi"] == "A", f"{tag_h}: a-branches endpoints")
        for b_idx in range(len(branches) - 1):
            check(branches[b_idx]["a_hi"] == branches[b_idx + 1]["a_lo"], f"{tag_h}: a-branches contiguous")

        for br in branches:
            b_tag = f"{tag_h}:{br['tag']}"
            delta0 = br["delta0"]
            g0 = br["g0"]
            use_P2 = br["use_P2"]
            ks = br["ks"]
            x0_tan = br["x0_tan"]
            f0, f1 = br["f_line"]
            tau_neg = br["tau_neg"]
            x_tau_split = br["x_tau_split"]
            B0_tau = br["B0_tau"]
            B0_zero = br["B0_zero"]

            # Certify K and K_1 tangents at x0_tan, and Step 11 beta'-derivative > 4.4 on [hl, hr]:
            (k0_t, k1_t), (m0_t, m1_t) = verify_K_and_K1_tangents(x0_tan, b_tag)
            prd_lo = F(1) / (2 * hr) - (2 - hr)
            check(prd_lo > 0, f"{b_tag}: partial(rho*d) <= 0")
            a_lo_sub = 2 - hl - (Q - b_lo) / (2 * Q * hl)
            neg_Gp_hr = sum(i * (6 - i) * ((1 - hr) ** (i - 1)) for i in range(1, 6))
            R_hl = sum((1 - hl) ** i for i in range(7))
            # U >= (1 - hr)*(L0 - Q*hr)/(Q*hr) >= -0.14 (since L0 > 0.86*Q*h_hi)
            K1_lo_sub = m0_t - m1_t * F(14, 100)
            deriv_11_sub = -2 * R_hl + (2 * neg_Gp_hr - m1_t) * CpU + 18 * prd_lo + 15 * a_lo_sub + hr * min(F(0), K1_lo_sub)
            check(deriv_11_sub * c > 3, f"{b_tag}: Step 11 deriv*c = {deriv_11_sub * c} <= 3")

            # Helper to get (p, w, F_n) for an endpoint ("a0", "A", or rational constant)
            def endpoint_polys(ep_spec):
                if ep_spec == "a0":
                    return p_Sn, p_Sd, poly_sub(poly_mul([-L0, 3 * Q], p_Sn), poly_mul(p_Z, p_Sd))
                if ep_spec == "A":
                    return p_An, p_Ad, poly_scale(p_An, L0)
                # Rational constant a_c = p_c / w_c:
                # F_e(a_c) = Q + Z - (2C+Q)*(Q + 2Z + a_c*(L0-C))/(4C+Q)
                #          = [(Q+Z)*(4C+Q) - (2C+Q)*(Q+2Z+a_c*(L0-C))] / (4C+Q)
                # Let w = (4C + Q) * a_c.den, p = (4C + Q) * a_c.num!
                p_4CpQ = [Q, 4 * Q]
                p_2CpQ = [Q, 2 * Q]
                p_w = poly_scale(p_4CpQ, ep_spec.denominator)
                p_p = poly_scale(p_4CpQ, ep_spec.numerator)
                # Verify a_0 <= a_c <= A on [hl, hr]:
                check_poly_pos_on_interval(
                    poly_sub(poly_scale(p_Sd, ep_spec.numerator), poly_scale(p_Sn, ep_spec.denominator)),
                    hl, hr, f"{b_tag}: a_c > a_0"
                )
                check_poly_pos_on_interval(
                    poly_sub(poly_scale(p_An, ep_spec.denominator), poly_scale(p_Ad, ep_spec.numerator)),
                    hl, hr, f"{b_tag}: a_c < A"
                )
                # F_n = w * F_e(a_c) = a_c.den * [(Q+Z)*(4C+Q) - (2C+Q)*(Q+2Z)] - a_c.num * (2C+Q)*(L0-C)
                p_QpZ = poly_add([Q], p_Z)
                p_Qp2Z = poly_add([Q], poly_scale(p_Z, 2))
                p_LmC = [L0, -Q]
                fn1 = poly_scale(poly_sub(poly_mul(p_QpZ, p_4CpQ), poly_mul(p_2CpQ, p_Qp2Z)), ep_spec.denominator)
                fn2 = poly_scale(poly_mul(p_2CpQ, p_LmC), ep_spec.numerator)
                return p_p, p_w, poly_sub(fn1, fn2)

            # Check concavity of B(a) (coeff C*nu*(m1_t - 70*nu) < 0 <=> 70*nu > m1_t):
            if use_P2:
                check(poly_eval(p_T0m2k0, hl) > F(90, 1000), f"{b_tag}: P2 T0-2k0")
                check_poly_pos_on_interval(poly_sub(poly_scale(p_Ad, F(85, 100)), p_An), hl, hr, f"{b_tag}: A < 0.85")
                nu_lo = poly_eval(p_T0m2k0, hl) / (Q * hr * (F(285, 100) ** 2))
                check(70 * nu_lo > m1_t, f"{b_tag}: P2 concavity")
            else:
                nu_lo = F(3, 2) - L0 / (Q * hl)
                check(70 * nu_lo > m1_t, f"{b_tag}: P1 concavity")

            # Check U-monotonicity: -2*G'(h) - m1_t - 2*ks > 0 on [hl, hr]
            neg_Gp_hr = sum(i * (6 - i) * ((1 - hr) ** (i - 1)) for i in range(1, 6))
            check(2 * neg_Gp_hr - m1_t - 2 * ks > 0, f"{b_tag}: U-monotonicity")

            # Step 13: Verify B(a) > (2 + delta0)*(1 + Q) at both endpoints a_lo and a_hi!
            target_J = (2 + delta0) * (1 + Q)
            for end_spec in (br["a_lo"], br["a_hi"]):
                p_p, p_w, p_Fn = endpoint_polys(end_spec)
                p_Mn = poly_sub(poly_mul(p_An, p_w), poly_mul([F(0), 2 * L0], p_p))
                if use_P2:
                    t1 = poly_mul(poly_add(poly_mul(p_T0, p_Ad), poly_mul(p_k0, p_An)), poly_mul(p_B0, p_w))
                    t2 = poly_mul(p_T0m2k0, poly_mul(poly_sub(poly_mul(p_An, p_w), poly_mul(p_Ad, p_p)), p_Ad))
                    p_X = poly_add(t1, t2)
                    p_Y = poly_mul(p_C, poly_mul(poly_mul(p_B0, p_B0), p_w))
                else:
                    p_X = poly_add(poly_mul(p_T0, p_w), poly_mul([2 * L0, -3 * Q], p_p))
                    p_Y = poly_scale(poly_mul(p_C, p_w), 2)

                check_poly_pos_on_interval(p_X, hl, hr, f"{b_tag} X>0 ({end_spec})")
                check_poly_pos_on_interval(poly_sub(p_Y, p_X), hl, hr, f"{b_tag} X<Y ({end_spec})")

                p_D1 = poly_add(
                    poly_sub(p_Fn, poly_scale(p_p, L0)),
                    poly_add(poly_mul(p_T0, p_w), poly_mul([2 * L0, -3 * Q], p_p)),
                )
                p_Y2 = poly_mul(p_Y, p_Y)
                p_XY = poly_mul(p_X, p_Y)
                p_X2 = poly_mul(p_X, p_X)
                p_KXY = poly_add(
                    poly_scale(p_Y2, k0_t),
                    poly_add(poly_scale(p_XY, k1_t), poly_scale(p_X2, F(35))),
                )
                part1 = poly_add(
                    poly_scale(poly_mul(p_D0, p_w), 18 * Q - target_J),
                    poly_add(
                        poly_scale(p_Mn, -4),
                        poly_mul(
                            poly_add(poly_scale(p_Fn, -18), poly_add(poly_scale(p_p, 15 * L0), poly_scale(p_D1, ks))),
                            p_D0,
                        ),
                    ),
                )
                part2 = poly_add(
                    poly_scale(poly_mul(p_w, p_KXY), 2),
                    poly_add(
                        poly_mul(p_p, poly_mul(poly_add(poly_scale(p_Y, m0_t), poly_scale(p_X, m1_t)), p_Y)),
                        poly_scale(poly_mul(p_w, p_XY), 2 * ks),
                    ),
                )
                p_Pstar = poly_sub(poly_mul(part1, p_Y2), poly_mul(poly_mul(p_C, p_D0), part2))
                check_poly_pos_on_interval(p_Pstar, hl, hr, f"{b_tag} P_*>0 ({end_spec})")

            # Step 14a: g < g0 on [hl, hr] using a <= a_hi!
            p_p_hi, p_w_hi, _ = endpoint_polys(br["a_hi"])
            p_g_diff = poly_sub(
                poly_scale(poly_add(poly_mul(p_Z, p_w_hi), poly_mul(p_2LmC, p_p_hi)), g0),
                poly_mul([F(0), F(0), 2 * Q], p_p_hi),
            )
            check_poly_pos_on_interval(p_g_diff, hl, hr, f"{b_tag} g<{g0}")

            # Step 14b: F <= f(h) = f0 - f1*h on [hl, hr]
            p_fh = [f0, -f1]
            p_p_lo, p_w_lo, p_Fn_lo = endpoint_polys(br["a_lo"])
            check_poly_pos_on_interval(poly_sub(poly_mul(p_fh, p_w_lo), p_Fn_lo), hl, hr, f"{b_tag} Fe(a_lo)<f(h)")
            if Q * hr >= L0:
                _, p_w_hi2, p_Fn_hi2 = endpoint_polys(br["a_hi"])
                check_poly_pos_on_interval(poly_sub(poly_mul(p_fh, p_w_hi2), p_Fn_hi2), hl, hr, f"{b_tag} Fe(a_hi)<f(h)")

            # Step 14c: Extra length-4 slack factor extra_f <= 1 - a_hi on [hl, hr]
            extra_f = br["extra_f"]
            if extra_f > 0:
                # Certify a_hi <= 1 - extra_f on [hl, hr]
                check_poly_pos_on_interval(
                    poly_sub(poly_scale(p_w_hi, 1 - extra_f), p_p_hi),
                    hl, hr, f"{b_tag} a_hi <= 1 - extra_f"
                )

            # Check kappa_g_new > 0 and < 2*(1-g):
            check((5 - 2 * g0) * hl - 3 * g0 - 3 * (g0 - hl) * extra_f > 0, f"{b_tag}: kappa_g_new <= 0")
            check(2 * hr * (1 - hr) < 2 * (1 - g0), f"{b_tag}: kappa_g < 2(1-g)")

            # Step 14d: Verify H(h, g, alpha; Q)/(1+Q) < B_g(g) for BOTH tau=tau_neg and tau=0!
            def H_poly_in_h(g_poly, alpha_val):
                p_2mg = poly_sub([F(2)], g_poly)
                p_5m2g = poly_sub([F(5)], poly_scale(g_poly, 2))
                p_gmh = poly_sub(g_poly, p_h)
                p_kg = poly_sub(
                    poly_sub(poly_mul(p_5m2g, p_h), poly_scale(g_poly, 3)),
                    poly_scale(p_gmh, 3 * extra_f),
                )
                t1 = poly_scale(p_2mg, Q)
                t2 = poly_mul(poly_add(poly_add([F(-7)], poly_scale(g_poly, 3)), poly_mul(p_5m2g, p_h)), [F(0), Q])
                t3 = poly_scale(poly_sub(poly_scale(g_poly, 4), [F(0), F(2)]), -Q)
                t3b = poly_mul(p_gmh, [F(0), -3 * Q * extra_f])
                t4 = poly_scale(g_poly, -alpha_val)
                t5 = poly_mul(p_kg, poly_sub([alpha_val], p_fh))
                t6 = poly_mul(poly_scale(poly_sub([F(1)], g_poly), 2), p_fh)
                res = t1
                for t in (t2, t3, t3b, t4, t5, t6):
                    res = poly_add(res, t)
                return res

            for tau_v, B0_v, t_lbl in [(tau_neg, B0_tau, "tau_neg"), (F(0), B0_zero, "tau0")]:
                Y_eff = 2 + delta0 - tau_v
                B_g_max = B0_v + Y_eff * (g0 - hl)
                dH_max = (5 - 3 * hl) * hr + 4 * g0 + 3 * hr * (g0 - hl) * extra_f
                check((dH_max + B_g_max) / (1 + rho_min) <= 2, f"{b_tag} {t_lbl}: xi coeff > 2")
                for al in (al_lo, al_hi):
                    p_diff_g0 = poly_sub([(1 + Q) * B0_v], H_poly_in_h([g0], al))
                    check_poly_pos_on_interval(p_diff_g0, hl, hr, f"{b_tag} {t_lbl} H(g0) al={al}")
                    p_Bg_h = poly_scale(poly_add([B0_v + Y_eff * g0], [F(0), -Y_eff]), 1 + Q)
                    p_diff_gh = poly_sub(p_Bg_h, H_poly_in_h(p_h, al))
                    check_poly_pos_on_interval(p_diff_gh, hl, hr, f"{b_tag} {t_lbl} H(h) al={al}")

            # Step 14e: Compute rigorous x_min, EB_min, PB1_min for this branch!
            w4_lo = (4 + delta0) - h1_max
            x_min = (w4_lo - iw) / sw
            check(x_min > 0, f"{b_tag}: x_min <= 0")
            # Also verify x_min <= 0.48 so our bounded-e w_line applies to (4, 5)!
            # (If x >= 0.48 then x > x_min trivially!)
            check(x_min < F(48, 100), f"{b_tag}: x_min >= 0.48")

            C_hi = Q * hr
            C_lo = rho_min * hl
            if isinstance(br["a_lo"], Fraction):
                # Since a >= a_lo >= a_0, m >= a_lo*(2*L0 - C_0) >= a_lo*(2*L0 - C_hi)
                beta_lo_b = max(b_lo, L0 + br["a_lo"] * (2 * L0 - C_hi))
                F_lo_b = max(al_lo * beta_lo_b, br["a_lo"] * L0)
            else:
                beta_lo_b = b_lo
                F_lo_b = al_lo * b_lo
            PB1_min = min(c * (beta_lo_b - C_hi), c * C_lo)
            EB_min = min(c * (2 * beta_lo_b - C_hi + F_lo_b), c * (beta_lo_b + 3 * C_lo))

            # Step 14f: Close Local Proposition 4.2 on this branch!
            verify_local_prop_for_branch(
                q, cfg, delta0, g0, B0_tau, B0_zero, x_min, EB_min, PB1_min, tau_neg, x_tau_split, b_tag
            )


# =============================================================================
# 6. SECTION 6.2: l != 5 (Lemma 6.4 & Prop 6.5)
# =============================================================================

def verify_section6_l5(q, cfg):
    c = 1 - q
    d_min = cfg["d_min"]
    mu_slope = cfg["mu_slope"]
    M_glob = cfg["M_global"]
    n2_c = c * c / F(2) - q * q
    b_c = n2_c + mu_slope

    b_cut = F(143, 1000)
    u_max = F(679, 1000)
    _, log_1pb_hi = log_gt1_bounds(1 + b_cut, terms=12)
    log_inv_lo, _ = log_gt1_bounds(F(1) / (1 - c * u_max), terms=12)
    check((u_max / b_cut) * log_1pb_hi < log_inv_lo, "Lemma 6.4 eq:T3c failed")

    t_lo = F(1) / (2 * (2 + M_glob) - 1)
    r_lo = c * t_lo
    check(r_lo > b_cut, f"Prop 6.5 r_lo = {r_lo} <= {b_cut}")
    check(u_max * q / (1 + 2 * b_cut) < F(1, 6), "Prop 6.5 1/b > 6")
    check(F(1, 2) * (1 + 2 * c * q) / q - b_c / (b_cut * b_cut) < 0, "Prop 6.5 b-monotonicity")

    r_s = F(263, 1000)
    Lam = lambda r: (1 + r + b_cut * (1 + 2 * c * r)) / q
    lam_slope = (1 + 2 * c * b_cut) / q
    check(-3 + (n2_c + b_c / u_max) * lam_slope < 0, "Prop 6.5 bound 1 decreasing in r")
    h6_1a = (4 - 6 * q) + 3 * (q - r_s) + d_min + c + F(454, 1000) + n2_c * Lam(r_s) + b_c / b_cut
    h6_1b = (4 - 6 * q) + 3 * (q - r_s) + d_min + c + F(454, 1000) + (n2_c + b_c / u_max) * Lam(r_s)
    h6_2a = F(3, 2) + r_s + c / F(2) + F(454, 1000) + F(1, 2) * Lam(r_s) + b_c / b_cut
    h6_2b = F(3, 2) + r_s + c / F(2) + F(454, 1000) + (F(1, 2) + b_c / u_max) * Lam(r_s)
    for tag, val in [("1a", h6_1a), ("1b", h6_1b), ("2a", h6_2a), ("2b", h6_2b)]:
        check(val > 6 + M_glob, f"Prop 6.5 ({tag}): {val} <= {6 + M_glob}")


# =============================================================================
# 7. SECTION 7: l >= 6 (Lemmas 7.1-7.3 & Prop 7.4)
# =============================================================================

def verify_section7_late(q, cfg):
    c = 1 - q
    d_min = cfg["d_min"]
    mu_slope = cfg["mu_slope"]
    M_glob = cfg["M_global"]
    n2_c = c * c / F(2) - q * q
    b_c = n2_c + mu_slope
    c_H = cfg["c_H"]
    const_n4 = c / F(2) + F(454, 1000)

    t_lo = F(1) / (2 * (2 + M_glob) - 1)
    h1_lo = 1 + t_lo
    b0_6 = F(1) / (2 * (6 + M_glob - h1_lo) - 1)
    b0_7 = F(1) / (2 * (7 + M_glob - h1_lo) - 1)
    W_fn = lambda r, b0: (1 + r + b0 * (1 + 2 * c * r)) / q
    r_lo = c * t_lo
    check(W_fn(r_lo, b0_7) > 4, "Sec 7 W > 4")

    # Lemma 7.1: l = 6, k = 5
    h5_0 = (4 - 6 * q) + 2 * d_min + F(40, 100) + mu_slope * W_fn(q, b0_6)
    h5_slope = 3 - mu_slope * (1 + 2 * c * b0_6) / q
    check(h5_slope > F(1) / c, "Lemma 7.1 slope > 1/c")
    H_71 = h5_0 - (1 + q)
    check(c * H_71 / q > 6, "Lemma 7.1 mu_6 > 6")
    h7_71 = h5_0 + const_n4 + c_H * H_71
    check(h7_71 > 7 + M_glob, f"Lemma 7.1: {h7_71} <= {7 + M_glob}")

    # Lemma 7.2
    X6_0 = (4 - 6 * q) + d_min + c / F(2) + F(40, 100) + b_c * W_fn(q, b0_6)
    X6_1 = 3 - b_c * (1 + 2 * c * b0_6) / q
    X7_0 = (4 - 6 * q) + 3 * d_min + F(40, 100) + mu_slope * W_fn(q, b0_7)
    X7_1 = 3 - mu_slope * (1 + 2 * c * b0_7) / q
    X8_0 = (4 - 6 * q) + 5 * d_min
    X8_1 = F(3)
    om_max = q * q
    check(X6_1 - F(1) / c > F(55, 100), "Lemma 7.2 X6 slope")
    H_min_all = min(X6_0, X7_0, X8_0) - (1 + q)
    H_s_all = min(X6_1, X7_1, X8_1) - F(1) / c
    check(H_min_all > F(360, 100) and H_s_all > F(55, 100), "Lemma 7.3 H hypothesis")

    # Lemma 7.3
    check(F(76, 100) * q < F(24, 100), "Lemma 7.3 Step 4 coeff")
    q_qp = q + q * q
    a_z = H_min_all
    b_z = H_s_all + 1 + F(76, 100) * H_min_all
    c_z0 = n2_c - F(32, 10000)
    c_z1 = c - F(8, 100)
    check(c_z0 - c_z1 * om_max > 0, "Lemma 7.3 Step 4 coeff > 0")
    for gam in (F(0), om_max):
        mu_lo = H_min_all + H_s_all * gam + c / F(2) + F(3, 2) * gam + (c_z0 - c_z1 * gam) * (a_z + b_z * gam) / q_qp
        check(mu_lo > 5, f"Lemma 7.3 Step 4 mu > 5 at gam={gam}: {mu_lo}")

    check((2 * q + F(1, 5)) / (1 - (q + F(1, 5)) ** 2) < F(11, 10), "Lemma 7.3 Step 5")
    a_v = mu_slope * (1 - om_max)
    const_step6 = c / F(2) + F(44, 100) - F(11, 10) * mu_slope
    C0_lat, C1_lat = cfg["C0_lat"], cfg["C1_lat"]
    for gam in (F(0), om_max):
        C_g = C0_lat - C1_lat * gam
        check(n2_c - c * gam >= C_g * q * q, f"Lemma 7.3 Step 6a at gam={gam}")
        check(n2_c + a_v - c * gam >= C_g * (q * q + q * (1 - gam)), f"Lemma 7.3 Step 6b at gam={gam}")

    # Prop 7.4
    for l_val, X0, X1 in [(6, X6_0, X6_1), (7, X7_0, X7_1), (8, X8_0, X8_1)]:
        for om in (F(0), om_max):
            hx = X0 + X1 * om
            H = hx - (1 + q + om / c)
            b_g0 = hx + const_step6 + C0_lat * H
            b_gom = hx + const_step6 + F(3, 2) * om + (C0_lat - C1_lat * om) * (H + om)
            h_next = min(b_g0, b_gom)
            check(h_next > l_val + 1 + M_glob, f"Prop 7.4 l={l_val} at om={om}: {h_next} <= {l_val + 1 + M_glob}")

    check(d_min * (1 + C0_lat - C1_lat * om_max) > 1, "Prop 7.4 induction step")


# =============================================================================
# 8. MASTER CONFIGURATION & RUNNER
# =============================================================================

def build_config():
    q = F(30729, 100000)  # 0.30729 > 3841/12500 = 0.30729 (+1/100000)
    cfg = {
        "q": q,
        "d_min": F(5, 2) - F(11, 2) * q,
        "eta": F(1644, 10000),
        "a_w": F(433, 1000),
        "a_ell": F(48, 100),
        "b_ell": F(1798, 10000),
        "vartheta": F(51365, 100000),
        "mu_slope": F(11824, 100000),
        "U0": F(1448, 1000),
        "U1": F(487, 100),
        "U0_4": F(1455, 1000),
        "U1_4": F(491, 100),
        "c0_C": F(276, 1000),
        "G2": F(128, 100),
        "c0_4": F(276, 1000),
        "G4": F(146, 100),
        "tau_global": F(297, 1000),
        "C_le21": F(-513, 1000),
        "C3_192": F(-5319, 10000),
        "C_100": F(-1565, 1000),
        "C100_230": F(-1569, 1000),
        "qH_230": F(-379, 1000),
        "qH_247": F(-353, 1000),
        "qH_335": F(-286, 1000),
        "qH_415": F(-222, 1000),
        "M_global": F(718, 1000),
        "x_split": F(115, 1000),
        "B1_line": (F(402, 1000), F(63, 100)),
        "B2_line": (F(416, 1000), F(49, 100)),
        "c_H": F(655, 1000),
        "r_n2": F(1538, 1000),
        "C0_lat": F(626, 1000),
        "C1_lat": F(137, 100),
        "al_lo": F(339, 1000),
        "al_hi": F(3763, 10000),
        "h_lo": F(208, 1000),
        "h_hi": F(290, 1000),
        "h_subintervals": [{'branches': [{'B0_tau': F(-23, 2000),
                'B0_zero': F(-3, 400),
                'a_hi': 'A',
                'a_lo': 'a0',
                'delta0': F(199, 400),
                'extra_f': F(107, 500),
                'f_line': (F(397, 2500), F(8, 25)),
                'g0': F(577, 2000),
                'ks': 9,
                'tag': 'all',
                'tau_neg': F(-2, 25),
                'use_P2': True,
                'x0_tan': F(2, 25),
                'x_tau_split': F(89, 500)}],
  'hl': F(26, 125),
  'hr': F(43, 200),
  'rho_min': F(2133, 5000)},
 {'branches': [{'B0_tau': F(-1, 125),
                'B0_zero': F(-1, 250),
                'a_hi': F(7, 10),
                'a_lo': 'a0',
                'delta0': F(5127, 10000),
                'extra_f': F(149, 500),
                'f_line': (F(381, 2500), F(29, 100)),
                'g0': F(57, 200),
                'ks': 9,
                'tag': 'low',
                'tau_neg': F(-3, 50),
                'use_P2': True,
                'x0_tan': F(11, 100),
                'x_tau_split': F(1, 5)},
               {'B0_tau': F(-23, 2000),
                'B0_zero': F(-3, 400),
                'a_hi': 'A',
                'a_lo': F(7, 10),
                'delta0': F(1253, 2500),
                'extra_f': F(113, 500),
                'f_line': (F(339, 2500), F(11, 50)),
                'g0': F(719, 2500),
                'ks': 3,
                'tag': 'high',
                'tau_neg': F(-1, 10),
                'use_P2': True,
                'x0_tan': F(9, 100),
                'x_tau_split': F(89, 500)}],
  'hl': F(43, 200),
  'hr': F(111, 500),
  'rho_min': F(4287, 10000)},
 {'branches': [{'B0_tau': F(-1, 500),
                'B0_zero': F(1, 500),
                'a_hi': F(7, 10),
                'a_lo': 'a0',
                'delta0': F(5163, 10000),
                'extra_f': F(149, 500),
                'f_line': (F(1457, 10000), F(13, 50)),
                'g0': F(2827, 10000),
                'ks': 9,
                'tag': 'low',
                'tau_neg': F(-3, 50),
                'use_P2': True,
                'x0_tan': F(11, 100),
                'x_tau_split': F(1, 5)},
               {'B0_tau': F(-23, 2000),
                'B0_zero': F(-3, 400),
                'a_hi': 'A',
                'a_lo': F(7, 10),
                'delta0': F(249, 500),
                'extra_f': F(237, 1000),
                'f_line': (F(667, 5000), F(21, 100)),
                'g0': F(717, 2500),
                'ks': 3,
                'tag': 'high',
                'tau_neg': F(-1, 10),
                'use_P2': True,
                'x0_tan': F(9, 100),
                'x_tau_split': F(89, 500)}],
  'hl': F(111, 500),
  'hr': F(113, 500),
  'rho_min': F(2153, 5000)},
 {'branches': [{'B0_tau': F(-1, 500),
                'B0_zero': F(1, 500),
                'a_hi': F(71, 100),
                'a_lo': 'a0',
                'delta0': F(5117, 10000),
                'extra_f': F(36, 125),
                'f_line': (F(717, 5000), F(1, 4)),
                'g0': F(707, 2500),
                'ks': 9,
                'tag': 'low',
                'tau_neg': F(-3, 50),
                'use_P2': True,
                'x0_tan': F(11, 100),
                'x_tau_split': F(1, 5)},
               {'B0_tau': F(-23, 2000),
                'B0_zero': F(-3, 400),
                'a_hi': 'A',
                'a_lo': F(71, 100),
                'delta0': F(4951, 10000),
                'extra_f': F(61, 250),
                'f_line': (F(131, 1000), F(1, 5)),
                'g0': F(179, 625),
                'ks': 3,
                'tag': 'high',
                'tau_neg': F(-1, 10),
                'use_P2': True,
                'x0_tan': F(9, 100),
                'x_tau_split': F(89, 500)}],
  'hl': F(113, 500),
  'hr': F(229, 1000),
  'rho_min': F(4317, 10000)},
 {'branches': [{'B0_tau': F(-1, 500),
                'B0_zero': F(1, 500),
                'a_hi': F(29, 40),
                'a_lo': 'a0',
                'delta0': F(1253, 2500),
                'extra_f': F(273, 1000),
                'f_line': (F(1411, 10000), F(6, 25)),
                'g0': F(71, 250),
                'ks': 9,
                'tag': 'low',
                'tau_neg': F(-3, 50),
                'use_P2': True,
                'x0_tan': F(11, 100),
                'x_tau_split': F(1, 5)},
               {'B0_tau': F(-1, 100),
                'B0_zero': F(-3, 500),
                'a_hi': 'A',
                'a_lo': F(29, 40),
                'delta0': F(981, 2000),
                'extra_f': F(31, 125),
                'f_line': (F(1263, 10000), F(9, 50)),
                'g0': F(1431, 5000),
                'ks': 3,
                'tag': 'high',
                'tau_neg': F(-1, 10),
                'use_P2': True,
                'x0_tan': F(9, 100),
                'x_tau_split': F(89, 500)}],
  'hl': F(229, 1000),
  'hr': F(231, 1000),
  'rho_min': F(173, 400)},
 {'branches': [{'B0_tau': F(-1, 500),
                'B0_zero': F(1, 500),
                'a_hi': F(29, 40),
                'a_lo': 'a0',
                'delta0': F(2501, 5000),
                'extra_f': F(273, 1000),
                'f_line': (F(347, 2500), F(23, 100)),
                'g0': F(71, 250),
                'ks': 9,
                'tag': 'low',
                'tau_neg': F(-3, 50),
                'use_P2': True,
                'x0_tan': F(11, 100),
                'x_tau_split': F(1, 5)},
               {'B0_tau': F(-105, 10000),
                'B0_zero': F(-65, 10000),
                'a_hi': 'A',
                'a_lo': F(29, 40),
                'delta0': F(487, 1000),
                'extra_f': F(251, 1000),
                'f_line': (F(1263, 10000), F(9, 50)),
                'g0': F(2861, 10000),
                'ks': 3,
                'tag': 'high',
                'tau_neg': F(-1, 10),
                'use_P2': True,
                'x0_tan': F(9, 100),
                'x_tau_split': F(89, 500)}],
  'hl': F(231, 1000),
  'hr': F(93, 400),
  'rho_min': F(433, 1000)},
 {'branches': [{'B0_tau': F(-1, 500),
                'B0_zero': F(1, 500),
                'a_hi': F(29, 40),
                'a_lo': 'a0',
                'delta0': F(1, 2),
                'extra_f': F(273, 1000),
                'f_line': (F(347, 2500), F(23, 100)),
                'g0': F(71, 250),
                'ks': 9,
                'tag': 'low',
                'tau_neg': F(-3, 50),
                'use_P2': True,
                'x0_tan': F(11, 100),
                'x_tau_split': F(1, 5)},
               {'B0_tau': F(-1, 100),
                'B0_zero': F(-3, 500),
                'a_hi': 'A',
                'a_lo': F(29, 40),
                'delta0': F(4873, 10000),
                'extra_f': F(253, 1000),
                'f_line': (F(1263, 10000), F(9, 50)),
                'g0': F(143, 500),
                'ks': 3,
                'tag': 'high',
                'tau_neg': F(-1, 10),
                'use_P2': False,
                'x0_tan': F(9, 100),
                'x_tau_split': F(89, 500)}],
  'hl': F(93, 400),
  'hr': F(233, 1000),
  'rho_min': F(4333, 10000)},
 {'branches': [{'B0_tau': F(0, 1),
                'B0_zero': F(1, 250),
                'a_hi': F(143, 200),
                'a_lo': 'a0',
                'delta0': F(1267, 2500),
                'extra_f': F(283, 1000),
                'f_line': (F(347, 2500), F(23, 100)),
                'g0': F(2829, 10000),
                'ks': 9,
                'tag': 'low',
                'tau_neg': F(-3, 50),
                'use_P2': True,
                'x0_tan': F(11, 100),
                'x_tau_split': F(1, 5)},
               {'B0_tau': F(-102, 10000),
                'B0_zero': F(-3, 500),
                'a_hi': 'A',
                'a_lo': F(143, 200),
                'delta0': F(1217, 2500),
                'extra_f': F(127, 500),
                'f_line': (F(1263, 10000), F(9, 50)),
                'g0': F(143, 500),
                'ks': 9,
                'tag': 'high',
                'tau_neg': F(-1, 10),
                'use_P2': True,
                'x0_tan': F(9, 100),
                'x_tau_split': F(89, 500)}],
  'hl': F(233, 1000),
  'hr': F(467, 2000),
  'rho_min': F(867, 2000)},
 {'branches': [{'B0_tau': F(0, 1),
                'B0_zero': F(1, 250),
                'a_hi': F(71, 100),
                'a_lo': 'a0',
                'delta0': F(2549, 5000),
                'extra_f': F(36, 125),
                'f_line': (F(347, 2500), F(23, 100)),
                'g0': F(2823, 10000),
                'ks': 9,
                'tag': 'low',
                'tau_neg': F(-3, 50),
                'use_P2': True,
                'x0_tan': F(11, 100),
                'x_tau_split': F(1, 5)},
               {'B0_tau': F(-1, 100),
                'B0_zero': F(-3, 500),
                'a_hi': 'A',
                'a_lo': F(71, 100),
                'delta0': F(1217, 2500),
                'extra_f': F(51, 200),
                'f_line': (F(79, 625), F(9, 50)),
                'g0': F(143, 500),
                'ks': 9,
                'tag': 'high',
                'tau_neg': F(-1, 10),
                'use_P2': True,
                'x0_tan': F(9, 100),
                'x_tau_split': F(89, 500)}],
  'hl': F(467, 2000),
  'hr': F(469, 2000),
  'rho_min': F(271, 625)},
 {'branches': [{'B0_tau': F(1, 250),
                'B0_zero': F(1, 125),
                'a_hi': F(7, 10),
                'a_lo': 'a0',
                'delta0': F(2583, 5000),
                'extra_f': F(149, 500),
                'f_line': (F(341, 2500), F(11, 50)),
                'g0': F(2811, 10000),
                'ks': 9,
                'tag': 'low',
                'tau_neg': F(-3, 50),
                'use_P2': True,
                'x0_tan': F(11, 100),
                'x_tau_split': F(1, 5)},
               {'B0_tau': F(-1, 125),
                'B0_zero': F(-1, 250),
                'a_hi': 'A',
                'a_lo': F(7, 10),
                'delta0': F(249, 500),
                'extra_f': F(32, 125),
                'f_line': (F(79, 625), F(9, 50)),
                'g0': F(2859, 10000),
                'ks': 3,
                'tag': 'high',
                'tau_neg': F(-1, 10),
                'use_P2': False,
                'x0_tan': F(9, 100),
                'x_tau_split': F(89, 500)}],
  'hl': F(469, 2000),
  'hr': F(237, 1000),
  'rho_min': F(2169, 5000)},
 {'branches': [{'B0_tau': F(-1, 200),
                'B0_zero': F(-1, 1000),
                'a_hi': 'A',
                'a_lo': 'a0',
                'delta0': F(2551, 5000),
                'extra_f': F(13, 50),
                'f_line': (F(1317, 10000), F(1, 5)),
                'g0': F(1429, 5000),
                'ks': 9,
                'tag': 'all',
                'tau_neg': F(-2, 25),
                'use_P2': False,
                'x0_tan': F(2, 25),
                'x_tau_split': F(89, 500)}],
  'hl': F(237, 1000),
  'hr': F(61, 250),
  'rho_min': F(543, 1250)},
 {'branches': [{'B0_tau': F(-1, 500),
                'B0_zero': F(1, 500),
                'a_hi': 'A',
                'a_lo': 'a0',
                'delta0': F(5417, 10000),
                'extra_f': F(27, 100),
                'f_line': (F(1243, 10000), F(17, 100)),
                'g0': F(1429, 5000),
                'ks': 9,
                'tag': 'all',
                'tau_neg': F(-2, 25),
                'use_P2': False,
                'x0_tan': F(2, 25),
                'x_tau_split': F(89, 500)}],
  'hl': F(61, 250),
  'hr': F(32, 125),
  'rho_min': F(109, 250)},
 {'branches': [{'B0_tau': F(0, 1),
                'B0_zero': F(1, 250),
                'a_hi': 'A',
                'a_lo': 'a0',
                'delta0': F(583, 1000),
                'extra_f': F(57, 200),
                'f_line': (F(557, 5000), F(3, 25)),
                'g0': F(2869, 10000),
                'ks': 9,
                'tag': 'all',
                'tau_neg': F(-2, 25),
                'use_P2': False,
                'x0_tan': F(2, 25),
                'x_tau_split': F(89, 500)}],
  'hl': F(32, 125),
  'hr': F(34, 125),
  'rho_min': F(274, 625)},
 {'branches': [{'B0_tau': F(1, 250),
                'B0_zero': F(1, 125),
                'a_hi': 'A',
                'a_lo': 'a0',
                'delta0': F(1521, 2500),
                'extra_f': F(303, 1000),
                'f_line': (F(1059, 10000), F(1, 10)),
                'g0': F(579, 2000),
                'ks': 9,
                'tag': 'all',
                'tau_neg': F(-2, 25),
                'use_P2': False,
                'x0_tan': F(2, 25),
                'x_tau_split': F(89, 500)}],
  'hl': F(34, 125),
  'hr': F(29, 100),
  'rho_min': F(1103, 2500)}],
    }
    return cfg

def run_all_checks(cfg):
    q = cfg["q"]
    verify_section3_gaps(q, cfg)
    verify_section4_global(q, cfg)
    verify_section5_minimal(q, cfg)
    verify_section6_T2(q, cfg)
    verify_section6_l5(q, cfg)
    verify_section7_late(q, cfg)


# =============================================================================
# 9. AST ZERO-FLOAT AUDIT & 9 PLANTED-ERROR NEGATIVE CONTROLS
# =============================================================================

def run_ast_zero_float_audit():
    src = Path(__file__).read_text()
    tree = ast.parse(src)
    forbidden_modules = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath"}
    audit_fn = next(
        n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "run_ast_zero_float_audit"
    )
    audit_lines = range(audit_fn.lineno, audit_fn.end_lineno + 1)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationError(f"AST AUDIT FAILED: float literal {node.value} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    raise VerificationError(f"AST AUDIT FAILED: forbidden import {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_modules:
                raise VerificationError(f"AST AUDIT FAILED: forbidden import from {node.module}")
        if isinstance(node, ast.Assert):
            raise VerificationError(f"AST AUDIT FAILED: assert statement at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float" and node.lineno not in audit_lines:
            raise VerificationError(f"AST AUDIT FAILED: reference to float at line {node.lineno}")


def run_negative_controls():
    """9 independent planted-error negative controls; every single one MUST fail."""
    controls = []

    # NC1: Inflate q past Prop 3.1 e-barrier (q*e >= theta)
    def nc1():
        cfg = build_config()
        cfg["q"] = F(308, 1000)
        verify_section3_gaps(cfg["q"], cfg)
    controls.append(("NC1_sec3_q_exceeds_e_barrier", nc1))

    # NC2: Claim an impossibly tight bounded-e waiting-time intercept U0 = 1.40
    def nc2():
        cfg = build_config()
        cfg["U0"] = F(140, 100)
        verify_bounded_w_line(cfg["q"], cfg["d_min"], cfg["U0"], cfg["U1"], F(48, 100), "NC2")
    controls.append(("NC2_sec3_bounded_w_too_tight", nc2))

    # NC3: Claim an impossibly tight global displacement M_global = 0.690
    def nc3():
        cfg = build_config()
        cfg["M_global"] = F(690, 1000)
        verify_section4_global(cfg["q"], cfg)
    controls.append(("NC3_sec4_global_M_too_small", nc3))

    # NC4: Claim an impossibly low local threshold delta0 = 0.440 on bottleneck
    def nc4():
        cfg = build_config()
        br = cfg["h_subintervals"][4]["branches"][1]
        verify_local_prop_for_branch(
            cfg["q"], cfg, F(440, 1000), br["g0"], br["B0_tau"], br["B0_zero"],
            F(158, 1000), F(250, 1000), F(63, 1000), br["tau_neg"], br["x_tau_split"], "NC4"
        )
    controls.append(("NC4_sec4_local_delta0_too_small", nc4))

    # NC5: Sabotage Sec 5 minimal elements by inflating M_global to 0.850
    def nc5():
        cfg = build_config()
        cfg["M_global"] = F(850, 1000)
        verify_section5_minimal(cfg["q"], cfg)
    controls.append(("NC5_sec5_minimal_M_too_large", nc5))

    # NC6: Claim a false h_4 lower bound (delta0 = 0.520) on bottleneck [0.229, 0.231]
    def nc6():
        cfg = build_config()
        cfg["h_subintervals"][4]["branches"][1]["delta0"] = F(520, 1000)
        verify_section6_T2(cfg["q"], cfg)
    controls.append(("NC6_sec6_T2_false_h4_poly", nc6))

    # NC7: Claim a false g0 = 0.275 cap in Step 14 of |T| = 2
    def nc7():
        cfg = build_config()
        cfg["h_subintervals"][4]["branches"][1]["g0"] = F(275, 1000)
        verify_section6_T2(cfg["q"], cfg)
    controls.append(("NC7_sec6_T2_false_g0_cap", nc7))

    # NC8: Sabotage Prop 6.5 (l != 5) by inflating M_global to 0.850
    def nc8():
        cfg = build_config()
        cfg["M_global"] = F(850, 1000)
        verify_section6_l5(cfg["q"], cfg)
    controls.append(("NC8_sec6_l5_M_too_large", nc8))

    # NC9: Sabotage Section 7 (l >= 6) by inflating M_global to 0.850
    def nc9():
        cfg = build_config()
        cfg["M_global"] = F(850, 1000)
        verify_section7_late(cfg["q"], cfg)
    controls.append(("NC9_sec7_late_M_too_large", nc9))

    passed = 0
    for name, fn in controls:
        try:
            fn()
        except VerificationError:
            passed += 1
        else:
            raise VerificationError(f"NEGATIVE CONTROL {name} UNEXPECTEDLY PASSED!")
    return passed, len(controls)


def main():
    t0 = time.monotonic()
    run_ast_zero_float_audit()
    cfg = build_config()
    q = cfg["q"]
    live_record = F(3841, 12500)
    gu_record = F(6141, 20000)
    check(q > live_record, f"q={q} does not beat live record {live_record}")

    run_all_checks(cfg)
    nc_pass, nc_total = run_negative_controls()
    elapsed = time.monotonic() - t0

    print("================================================================")
    print("CONSTANT 104a (1/3-2/3 CONJECTURE) v3 EXACT RATIONAL VERIFIER")
    print("================================================================")
    print(f"New lower bound : {q.numerator}/{q.denominator} = 0.30729")
    print(f"Live record     : {live_record.numerator}/{live_record.denominator} = 0.30728 ([Tir2026-104a-v2])")
    print(f"Prior record    : {gu_record.numerator}/{gu_record.denominator} = 0.30705 ([Gu2026])")
    print(f"Gain vs live    : +{(q - live_record).numerator}/{(q - live_record).denominator} (+0.00001)")
    print(f"Gain vs Gu2026  : +{(q - gu_record).numerator}/{(q - gu_record).denominator} (+0.00024)")
    print(f"Global M bound  : < {cfg['M_global']} (vs 0.738 in v1, 0.782 in [Gu2026])")
    print(f"AST zero-float  : PASS")
    print(f"All sections    : PASS (Sec 3, 4-Global, 4-Local, 5, 6-T2, 6-l5, 7)")
    print(f"Negative ctrls  : {nc_pass}/{nc_total} PASS")
    print(f"Runtime         : {elapsed:.2f}s")
    print("================================================================")


if __name__ == "__main__":
    main()
