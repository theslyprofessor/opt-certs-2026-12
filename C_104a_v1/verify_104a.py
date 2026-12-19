#!/usr/bin/env python3
"""
Zero-float exact rational verifier for the new lower bound on the balance constant
of finite posets (1/3-2/3 conjecture, constant 104a):

    delta(P) > 3839 / 12500 = 0.30712

strictly improving the live record 6141 / 20000 = 0.30705 ([Gu2026]).

Built on the exact same 7 literature axioms (OneThird.Inputs: Kahn-Saks + 6 results
of Bai-Chan [BC26]) as [Gu2026], with two rigorous improvements:
  1. Tighter Global Displacement Bound M < 0.738 (vs 0.782 in [Gu2026]):
     uses L_4(2.29) > 1 (forcing ell < 2.29 when d_1 <= 1 instead of ell < 2.88)
     and the opposite Gamma_0 split F_0 <= 1 - tau/ell for all ell >= 1, giving
     B_*(x) <= 0.409 + 0.60*x (vs 0.450 + 0.630*x in [Gu2026]).
  2. h-Partitioned Coupling of |T| = 2 (Proposition 6.3) with Local Proposition 4.2:
     partitions h in [0.208, 0.282] into 4 subintervals ([0.208, 0.224],
     [0.224, 0.232], [0.232, 0.242], [0.242, 0.282]) mapped to two tight Local
     Prop 4.2 regimes (Regime A on [0.208, 0.242], Regime B on [0.242, 0.282])
     with sharper f(h), g_0, B_0, E[B], and Pr(B>1) bounds.

100% ZERO-FLOAT: uses ONLY Python `fractions.Fraction` and `int`.
Includes an AST zero-float self-audit and 7 planted-error negative controls.
"""

import ast
import sys
import time
from fractions import Fraction
from pathlib import Path

F = Fraction


# =============================================================================
# 0. EXACT RATIONAL HELPERS (ZERO-FLOAT)
# =============================================================================

def check(cond, msg):
    if not cond:
        raise AssertionError(f"FAILED: {msg}")


def e_upper(terms=14):
    """Exact rational upper bound on Euler's number e = sum_{k>=0} 1/k!."""
    s = F(0)
    fact = 1
    for k in range(terms):
        if k > 0:
            fact *= k
        s += F(1, fact)
    # Remainder: sum_{k>=terms} 1/k! < (1/terms!) * (1 / (1 - 1/terms)) = 1 / ((terms-1)! * (terms-1))
    fact_last = fact * terms
    rem = F(1, fact_last) * F(terms, terms - 1)
    return s + rem


def log_gt1_bounds(x, terms=12):
    """
    For exact rational x > 1, return (lo, hi) with lo < log(x) < hi,
    using log(x) = 2 * artanh(z) where z = (x - 1)/(x + 1) in (0, 1).
    """
    check(x > 1, f"log_gt1_bounds requires x > 1, got {x}")
    z = (x - 1) / (x + 1)
    z2 = z * z
    s = F(0)
    zp = z
    for k in range(terms):
        s += zp / (2 * k + 1)
        zp *= z2
    lo = 2 * s
    # Tail: 2 * sum_{k>=terms} z^{2k+1}/(2k+1) < 2 * z^{2*terms+1} / ((2*terms+1)*(1 - z^2))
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
    """
    Compute exact coefficients of (1 + z)^n * P((l + r*z)/(1 + z)) for z >= 0.
    If every coefficient is > 0, then P(h) > 0 on the entire closed interval [l, r].
    """
    n = len(poly) - 1 if deg is None else deg
    check(n >= len(poly) - 1, "deg too small for polynomial")
    # Expand sum_i poly[i] * (l + r*z)^i * (1 + z)^(n - i)
    coeffs = [F(0)] * (n + 1)
    for i, pi in enumerate(poly):
        if pi == 0:
            continue
        # (l + r*z)^i
        p1 = [F(comb(i, j)) * (l ** (i - j)) * (r ** j) for j in range(i + 1)]
        # (1 + z)^(n - i)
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
    """Verify A*x^2 + B*x + C > 0 for all real x via A > 0 and B^2 - 4*A*C < 0."""
    check(A > 0, f"{msg}: leading coeff A = {A} <= 0")
    disc = B * B - 4 * A * C
    check(disc < 0, f"{msg}: discriminant = {disc} >= 0")


def check_quad_pos_on_interval(p, l, r, msg):
    """Verify quadratic p[2]*x^2 + p[1]*x + p[0] > 0 on [l, r] (exact!)."""
    C, B, A = p[0], p[1], p[2]
    check(A > 0, f"{msg}: A = {A} <= 0")
    check(poly_eval(p, l) > 0, f"{msg}: P({l}) <= 0")
    check(poly_eval(p, r) > 0, f"{msg}: P({r}) <= 0")
    x_v = -B / (2 * A)
    if l < x_v < r:
        check(B * B - 4 * A * C < 0, f"{msg}: vertex at {x_v} has P <= 0")


# =============================================================================
# 1. SECTION 3: GAPS BETWEEN HEIGHTS (Prop 3.1 & Prop 3.2)
# =============================================================================

def verify_section3_gaps(q, cfg):
    c = 1 - q
    d_min = cfg["d_min"]
    eta = cfg["eta"]
    theta = 1 - eta
    a_w = cfg["a_w"]
    a_ell = cfg["a_ell"]
    b_ell = cfg["b_ell"]

    # Prop 3.1 (1): L_0(1) = L_0(2) = 5/2 - (11/2)*q >= d_min
    L0_end = F(5, 2) - F(11, 2) * q
    check(L0_end >= d_min, f"L_0(1) = {L0_end} < d_min = {d_min}")

    # Prop 3.1 (3): max_{j>=1} L_j(ell) >= a_ell + b_ell * ell
    # Check at ell = 1: L_2(1) = 2 - 4*q >= a_ell + b_ell
    check(2 - 4 * q >= a_ell + b_ell, "L_2(1) < a_ell + b_ell")
    # Check Lambda = log(1/q) > 1 + b_ell
    lam_lo, _ = log_gt1_bounds(1 / q)
    check(lam_lo > 1 + b_ell, f"log(1/q) lo={lam_lo} <= 1 + b_ell={1+b_ell}")
    # Check at j = 2: 2 - (1 + b_ell)*ell_2 >= a_ell, where ell_2 = 1/(q^(-1/2) - 1)
    # Equivalently ell_2 <= (2 - a_ell)/(1 + b_ell) =: E2_ub
    # <=> q^(-1/2) - 1 >= 1/E2_ub <=> q <= (1 + 1/E2_ub)^(-2)
    E2_ub = (2 - a_ell) / (1 + b_ell)
    check(q <= 1 / ((1 + 1 / E2_ub) ** 2), "j=2 vertex bound failed")
    # For ell >= 2: a_ell + 2*b_ell >= d_min
    check(a_ell + 2 * b_ell >= d_min, "a_ell + 2*b_ell < d_min")

    # Prop 3.1 (2): d >= a_w + eta * w
    # Need q * e < theta
    e_hi = e_upper(14)
    check(q * e_hi < theta, f"q*e_hi = {q*e_hi} >= theta = {theta}")

    # Case 1 <= ell <= 1.48, j=2, v=1/20, chi=49/20:
    # Concave in ell, check endpoints ell=1 and ell=37/25 (=1.48)
    v = F(1, 20)
    chi = F(49, 20)
    b2_c = (1 - v) ** 2 / 4  # 0.95^2 / 4
    for ell in [F(1), F(37, 25)]:
        R = 1 + 1 / ell
        # Verify numerator increasing in p: ell + 2 + 1/ell + 0.45*R - eta > b2_c
        check(ell + 2 + 1 / ell + F(9, 20) * R - eta > b2_c, "Case 1 p-monotonicity")
        num = q * (ell + 2 + 1 / ell + F(9, 20) * R - eta) + c * b2_c
        val = chi - eta / 2 - num / theta
        check(val > a_w, f"Prop 3.1 Case 1 at ell={ell}: {val} <= {a_w}")

    # Case ell >= 1.48: r = log(1 + 1/1.48) = log(62/37)
    _, r_hi = log_gt1_bounds(F(62, 37), terms=12)
    check(r_hi < F(51623, 100000), f"r_hi = {r_hi}")
    check(1 / r_hi > F(1937, 1000), "1/r_hi <= 1.937")
    # sinh error term: beta0 = r_hi / 2, t(1-t^2) <= 2/(3*sqrt(3)) < 385/1000
    check(F(4, 27) < F(385, 1000) ** 2, "2/(3*sqrt(3)) < 0.385")
    beta0 = r_hi / 2
    ratio_bound = beta0 * beta0 / 10
    check(ratio_bound < F(7, 1000), "sinh ratio bound")
    sinh_err = (F(385, 1000) / 2) * (beta0 * beta0 / 6) / (1 - F(7, 1000))
    val2 = (1 / r_hi - F(37, 25)) - eta * (F(1, 2) - q / theta) - sinh_err
    check(val2 > a_w, f"Prop 3.1 Case 2: {val2} <= {a_w}")

    # Prop 3.2 (mu-gaps): d >= mu_slope * mu + {0.40, 0.44, 0.454}
    vartheta = cfg["vartheta"]        # 5132/10000
    mu_slope = cfg["mu_slope"]        # 11848/100000
    check((1 - vartheta) ** 2 / 2 > mu_slope, "mu_slope too large")
    log_vq_lo, _ = log_gt1_bounds(vartheta / q, terms=12)
    check(log_vq_lo > vartheta, f"log(vartheta/q) lo={log_vq_lo} <= vartheta={vartheta}")

    # j = 0 bound (3.11): d >= (c^2/2)*mu + c/2 - q*ell
    # Check at (mu, ell) = (4, 1.4), (5, 1.65), (6, 2.0)
    for mu0, ell0, target in [
        (F(4), F(7, 5), F(40, 100)),
        (F(5), F(33, 20), F(44, 100)),
        (F(6), F(2), F(454, 1000)),
    ]:
        val = (c * c / 2 - mu_slope) * mu0 + c / 2 - q * ell0
        check(val > target, f"Prop 3.2 j=0 at ({mu0},{ell0}): {val} <= {target}")

    # Table for ell >= 1.4:
    # d >= mu_slope*mu + 1/2 - ( (vartheta/12 + 1/8)/ell - zeta/ell^2 )
    coeff_inv_ell = vartheta / 12 + F(1, 8)
    # Check U_1 < vartheta for ell >= 1.65 and U_2 > vartheta for ell <= 3
    check(q * (1 + 1 / F(33, 20)) < vartheta, "U_1(1.65) >= vartheta")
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
        # Verify v_lo is a valid lower bound on v
        if ell_r is not None:
            check(q * (1 + 1 / ell_r) >= v_lo, f"v_lo failed for ell_r={ell_r}")
        elif ell_l > F(7, 5):
            check(vartheta / (1 + 1 / ell_l) >= v_lo, f"v_lo failed for ell_l={ell_l}")
        else:
            check(q >= v_lo, "v_lo failed for q")
        # Conditions on zeta at left endpoint ell_l:
        rhs1 = mu0 * v_lo * v_lo + 2 * (ell_l + F(1, 2)) / (3 * (ell_l + 1)) - F(1, 2)
        check(8 * zeta <= rhs1, f"8*zeta <= rhs1 failed for mu={mu0}, ell_l={ell_l}")
        check(8 * zeta <= ell_l, f"8*zeta <= ell_l failed for mu={mu0}, ell_l={ell_l}")
        # Decreasing in ell: coeff_inv_ell * ell_l > 2 * zeta
        check(coeff_inv_ell * ell_l > 2 * zeta, f"bracket monotonicity failed for ell_l={ell_l}")
        brk = coeff_inv_ell / ell_l - zeta / (ell_l * ell_l)
        check(brk < brk_ub, f"Prop 3.2 bracket {brk} >= {brk_ub}")


# =============================================================================
# 2. SECTION 4: GLOBAL DISPLACEMENT M < 0.738 (Prop 4.1)
# =============================================================================

def Ck_fn(q, k, ell):
    R = 1 + 1 / ell
    return q * ell - 1 + q + k * q / ell - k + q * ell * (R ** k)


def Hk_fn(q, k, ell):
    return Ck_fn(q, k, ell) - q * ell + (k - 1) * q / (ell * ell)


def Lj_fn(q, j, ell):
    return j - q * ell * ((1 + 1 / ell) ** j)


def L0_fn(q, ell):
    return F(5, 2) - q * (ell + F(5, 2) + 2 / ell)


def verify_Cktables(q, cfg):
    d_min = cfg["d_min"]
    tau = cfg["tau_global"]  # 298/1000

    # Table (4.7): C_k + nu * H_k convex in ell -> check endpoints
    # Need:
    #   nu=0 on [1, 2.1]: C_k <= C_le21 (so d_min + C_le21 <= tau)
    #   nu=0.34 on [2.1, 5.45]: C_k + 0.34*H_k <= C_34 (so 1.34*d_min + C_34 <= tau)
    #   nu=0.50 on [4.9, 9.6]: C_k + 0.5*H_k <= C_50 (so 1.5*d_min + C_50 <= tau)
    #   nu=1.0 on [2.1, 4.15]: C_k + H_k <= C_100
    C_le21 = cfg["C_le21"]   # -516/1000
    C_34 = cfg["C_34"]       # -789/1000
    C_50 = cfg["C_50"]       # -958/1000
    C_100 = cfg["C_100"]     # -1570/1000

    check(d_min + C_le21 <= tau, f"d_min + C_le21 = {d_min + C_le21} > tau")
    check(F(134, 100) * d_min + C_34 <= tau, f"1.34*d_min + C_34 > tau")
    check(F(3, 2) * d_min + C_50 <= tau, f"1.5*d_min + C_50 > tau")

    rows_0 = [(F(1), F(8, 5), 2), (F(8, 5), F(21, 10), 3)]
    for l, r, k in rows_0:
        check(Ck_fn(q, k, l) <= C_le21 and Ck_fn(q, k, r) <= C_le21, f"C_k nu=0 on [{l},{r}]")

    rows_34 = [
        (F(21, 10), F(247, 100), 3),
        (F(247, 100), F(335, 100), 4),
        (F(335, 100), F(415, 100), 5),
        (F(415, 100), F(49, 10), 6),
        (F(49, 10), F(545, 100), 7),
    ]
    for l, r, k in rows_34:
        for ep in (l, r):
            check(Ck_fn(q, k, ep) + F(34, 100) * Hk_fn(q, k, ep) <= C_34, f"C_34 on [{l},{r}]")

    rows_50 = [
        (F(49, 10), F(575, 100), 7),
        (F(575, 100), F(66, 10), 8),
        (F(66, 10), F(736, 100), 9),
        (F(736, 100), F(81, 10), 10),
        (F(81, 10), F(9), 11),
        (F(9), F(96, 10), 12),
    ]
    for l, r, k in rows_50:
        for ep in (l, r):
            check(Ck_fn(q, k, ep) + F(1, 2) * Hk_fn(q, k, ep) <= C_50, f"C_50 on [{l},{r}]")

    for l, r, k in [(F(21, 10), F(247, 100), 3), (F(247, 100), F(335, 100), 4), (F(335, 100), F(415, 100), 5)]:
        for ep in (l, r):
            check(Ck_fn(q, k, ep) + Hk_fn(q, k, ep) <= C_100, f"C_100 on [{l},{r}]")

    # Table (4.11): q*ell + H_k on [2.1, 2.29], [2.1, 2.47], [2.47, 3.35], [3.35, 4.15]
    for l, r, k, ub in [
        (F(21, 10), F(229, 100), 3, F(-383, 1000)),
        (F(21, 10), F(247, 100), 3, F(-356, 1000)),
        (F(247, 100), F(335, 100), 4, F(-289, 1000)),
        (F(335, 100), F(415, 100), 5, F(-225, 1000)),
    ]:
        for ep in (l, r):
            check(q * ep + Hk_fn(q, k, ep) <= ub, f"q*ell+H_k on [{l},{r}] at {ep}")


def verify_section4_global(q, cfg):
    c = 1 - q
    d_min = cfg["d_min"]
    eta = cfg["eta"]
    a_w = cfg["a_w"]
    a_ell = cfg["a_ell"]
    b_ell = cfg["b_ell"]
    tau = cfg["tau_global"]    # 298/1000
    C_100 = cfg["C_100"]
    M_glob = cfg["M_global"]   # 738/1000
    xmax = 1 - d_min           # 0.189325

    verify_Cktables(q, cfg)

    # Check max ell for j<=3 and j<=7 in Lemma 4.4 (using M_global < 0.738 and local eps <= 0.215):
    # Global: e_j <= xmax*j, local: e_j <= xmax*j + eps_max - x_min_local
    eps_max = M_glob - F(525, 1000)  # <= 0.213
    d_max_3 = d_min + 3 * xmax + eps_max - F(150, 1000)
    d_max_7 = d_min + 7 * xmax + eps_max - F(150, 1000)
    check((d_max_3 - a_ell) / b_ell < F(545, 100), "j<=3 ell_max >= 5.45")
    check((d_max_7 - a_ell) / b_ell < F(96, 10), "j<=7 ell_max >= 9.6")

    # Prove ell < 2.29 when d_1 <= 1 (global case):
    # L_4(ell) is increasing on [1, 3] (since L_4'(ell) = q(1+1/ell)^3*(3/ell - 1) > 0 for ell < 3),
    # L_4(2.29) > 1, and for ell >= 3, a_ell + 3*b_ell > 1.
    check(Lj_fn(q, 4, F(229, 100)) > 1, "L_4(2.29) <= 1")
    check(a_ell + 3 * b_ell > 1, "a_ell + 3*b_ell <= 1")

    # Lemma 4.5 (Global B_*): prove 2-piece linear upper bound:
    #   B_*(x) <= b10 + b11*x   on [0, x_split]
    #   B_*(x) <= b20 + b21*x   on [x_split, xmax]
    x_split = cfg["x_split"]   # 114/1000
    b10, b11 = cfg["B1_line"]  # (380/1000, 82/100)
    b20, b21 = cfg["B2_line"]  # (424/1000, 47/100)
    # Check continuity / dominance at x_split (not required, just clean)
    check(b10 > tau, "b10 <= tau (handles lambda_1 = 0)")

    # Subcase B (p*ell <= tau):
    # - On [1, 2.10]: B_* <= tau + x / (d_min + tau + 2*x) (since d_1 + C_le21 <= tau + x)
    # - On [2.10, 2.29]: x >= x_lo_21; nu=1 gives F_1 <= p + lam*(2*d_1 + C100_229 - tau) <= p + lam*(2 - 1.574 - tau)
    #   and F_1 <= 1 - lam*(d_1 + tau), so B_* <= tau + (2 - 1.574 - tau) / (3*d_min + C100_229) < b20 + b21*x_lo_21!
    x_lo_21_pre = Lj_fn(q, 4, F(21, 10)) - d_min
    C100_229_pre = F(-1574, 1000)
    check(Ck_fn(q, 3, F(21, 10)) + Hk_fn(q, 3, F(21, 10)) <= C100_229_pre, "Subcase B C3+H3 at 2.10")
    check(Ck_fn(q, 3, F(229, 100)) + Hk_fn(q, 3, F(229, 100)) <= C100_229_pre, "Subcase B C3+H3 at 2.29")
    subB_229 = tau + (2 + C100_229_pre - tau) / (3 * (d_min + x_lo_21_pre) + C100_229_pre)
    check(subB_229 < b20 + b21 * x_lo_21_pre, f"Subcase B [2.10,2.29]: {subB_229}")
    # Concave in x, check at x=0, x_split, xmax:
    # Actually at x=0: tau < b10; at x_split: tau + x_split/(d_min+tau+2*x_split) < b10 + b11*x_split
    # and slope at x=0 is 1/(d_min+tau) = 0.902; since tau = 0.298 << 0.380, check quadratic
    # (b0 + b1*x - tau)*(d_min + tau + 2*x) - x > 0 on each interval!
    for (b0, b1, xl, xr) in [(b10, b11, F(0), x_split), (b20, b21, x_split, xmax)]:
        # Poly in x: 2*b1*x^2 + (2*(b0-tau) + b1*(d_min+tau) - 1)*x + (b0-tau)*(d_min+tau)
        p_subB = [(b0 - tau) * (d_min + tau), 2 * (b0 - tau) + b1 * (d_min + tau) - 1, 2 * b1]
        check_poly_pos_on_interval(p_subB, xl, xr, f"Subcase B on [{xl},{xr}]")

    # Subcase A (p*ell > tau): F_0 <= 1 - tau/ell => tau + F_0 - 1 <= tau*(1 - 1/ell).
    # For ell in [1, 2.1]: F_1 <= min(q + lam*x, 1 - lam*(d_min + tau + x))
    #   => F_1 <= q + c*x / (d_min + tau + 2*x) <= q + (c/(d_min+tau))*x
    # Note: c/(d_min + tau) < 626/1000.
    f1_slope = F(626, 1000)
    check(c / (d_min + tau) < f1_slope, "f1_slope check")
    # Partition [1, 2.1] into fine intervals [ell_i, ell_{i+1}]; on each interval we have a
    # rigorous lower bound x >= x_lo(ell_i, ell_{i+1}) from d_min + x >= max(L_0(ell), L_3(ell)):
    # - On [1, 2], L_0 is concave => min on [a, b] is min(L_0(a), L_0(b)).
    # - On [1, 2], L_3 is increasing => min on [a, b] is L_3(a).
    # - On [2, 2.1], L_3 is decreasing => min on [2, 2.1] is L_3(2.1).
    # On [ell_i, ell_{i+1}], tau*(1 - 1/ell) <= tau*(1 - 1/ell_{i+1}), so
    #   B_*(x) <= tau*(1 - 1/ell_{i+1}) + q + f1_slope * x.
    ell_grid = [F(100 + 2 * k, 100) for k in range(56)]  # 1.00, 1.02, ..., 2.10
    for i in range(len(ell_grid) - 1):
        ea, eb = ell_grid[i], ell_grid[i + 1]
        # Rigorous lower bound on d_1 on [ea, eb]:
        if eb <= 2:
            d1_lo = max(min(L0_fn(q, ea), L0_fn(q, eb)), Lj_fn(q, 3, ea))
        else:
            d1_lo = min(Lj_fn(q, 3, ea), Lj_fn(q, 3, eb))
        x_lo = max(F(0), d1_lo - d_min)
        # Convex C_k and C_k + H_k upper bounds on [ea, eb]:
        c0_hi = min(max(Ck_fn(q, 2, ea), Ck_fn(q, 2, eb)), max(Ck_fn(q, 3, ea), Ck_fn(q, 3, eb)))
        c1_hi = min(
            max(Ck_fn(q, 2, ea) + Hk_fn(q, 2, ea), Ck_fn(q, 2, eb) + Hk_fn(q, 2, eb)),
            max(Ck_fn(q, 3, ea) + Hk_fn(q, 3, ea), Ck_fn(q, 3, eb) + Hk_fn(q, 3, eb)),
        )
        qH_hi = min(
            max(q * ea + Hk_fn(q, 2, ea), q * eb + Hk_fn(q, 2, eb)),
            max(q * ea + Hk_fn(q, 3, ea), q * eb + Hk_fn(q, 3, eb)),
        )
        A_i = tau * (1 - 1 / eb) + q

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
                    # Need slope of 4.10 line to be negative: x - K10 < 0 on [ql, seg_r]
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
            check(ok, f"Global B_* {tag} failed all 4 bounds on ell in [{ea},{eb}]")

    # Subcase A, ell in [2.10, 2.29]:
    # L_4 is increasing on [1, 3], so d_1 >= L_4(2.10) => x >= L_4(2.10) - d_min > x_split!
    x_lo_21 = Lj_fn(q, 4, F(21, 10)) - d_min
    check(x_lo_21 > x_split, f"x_lo_21 = {x_lo_21} <= x_split = {x_split}")
    # Here tau*(1 - 1/ell) <= tau*(1 - 1/2.29)
    # F_1 - q <= lam*(2*d_1 + C_100 - tau) = lam*(2*x + 2*d_min + C_100 - tau)
    # and F_1 - q <= q/2.10 + lam*(d_1 - 0.383 - c - tau) = q/2.10 + lam*(x - K_g)
    C100_229 = F(-1574, 1000)
    check(Ck_fn(q, 3, F(21, 10)) + Hk_fn(q, 3, F(21, 10)) <= C100_229, "C3+H3 at 2.1")
    check(Ck_fn(q, 3, F(229, 100)) + Hk_fn(q, 3, F(229, 100)) <= C100_229, "C3+H3 at 2.29")
    c_2x = 2 * d_min + C100_229 - tau
    K_g = F(383, 1000) + c + tau - d_min  # ~ 0.563175
    check(c_2x < 0 and K_g > 0, "Sign check for [2.1, 2.29]")
    # Intersection of lam*(2*x + c_2x) and q/2.10 + lam*(x - K_g):
    # If 2*x + c_2x <= 0, F_1 - q <= 0 => B_* <= tau*(1 - 1/2.29) + q <= b20 + b21*x
    f0_229 = tau * (1 - F(100, 229))
    check(f0_229 + q <= b20 + b21 * x_lo_21, "ell in [2.1,2.29], F_1<=q check")
    # If 2*x + c_2x > 0: B_* <= f0_229 + q + (q/2.10)*(2*x + c_2x)/(x + c_2x + K_g)
    # Need (b20 + b21*x - f0_229 - q)*(x + c_2x + K_g) - (q/2.10)*(2*x + c_2x) > 0 on [x_lo_21, xmax]
    p_229 = poly_sub(
        poly_mul([b20 - f0_229 - q, b21], [c_2x + K_g, F(1)]),
        poly_scale([c_2x, F(2)], q / F(21, 10)),
    )
    check_poly_pos_on_interval(p_229, x_lo_21, xmax, "Global B_* on ell in [2.1, 2.29]")

    # Now verify Prop 4.1 (Global M < M_glob = 0.738) for ALL cases of largest j with F_j > 0!
    # u_j - d <= U0 + U1 * min(e_j, e_{j+1})
    U0 = F(1480, 1000)
    U1 = F(5061, 1000)
    check((d_min - a_w) / eta - d_min <= U0, "U0 bound")
    check(1 / eta - 1 <= U1, "U1 bound")
    # C <= tau + g_j * e_j (g_j = 1.34 for j<=3, 1.5 for 4<=j<=7)
    G2 = F(134, 100)
    G4 = F(3, 2)
    A0 = U0 - tau    # 1.181
    A1 = U1 - G2     # 3.721

    # Case 1: F_j <= 0 for all j >= 3.
    # First choice for F_2: U = U0 + 0.5*U1*(3*xmax - x), R_2 = d_min + tau + x, C = tau + G2*(2*xmax - x)
    # Check R_2 > C: d_min > G2*(2*xmax)
    check(d_min > G2 * 2 * xmax, "Global F_2 R_2 > C")
    # F_2 <= q * (num_f2(x)) / (den_f2(x)), concave in x (since num/den has negative 2nd deriv when slope_num*den - num*slope_den... check via exact poly!)
    # Check directly: (M_glob - B_piece(x)) * den_f2(x) - q * num_f2(x) > 0 on [0, x_split] and [x_split, xmax]!
    num_f2 = [U0 + F(3, 2) * U1 * xmax - d_min - tau, -(F(1, 2) * U1 + 1)]
    den_f2 = [A0 + (F(3, 2) * U1 - 2 * G2) * xmax, -(F(1, 2) * U1 - G2)]
    check(poly_eval(den_f2, xmax) > 0, "den_f2 > 0")
    for (b0, b1, xl, xr, name) in [
        (b10, b11, F(0), x_split, "Global j<=2 piece1"),
        (b20, b21, x_split, xmax, "Global j<=2 piece2"),
    ]:
        p_j2 = poly_sub(poly_mul([M_glob - b0, -b1], den_f2), poly_scale(num_f2, q))
        check_poly_pos_on_interval(p_j2, xl, xr, name)

    # Case 2: largest is j = 3, F_2 <= 0.
    # Joint F_3 at E = x + y >= x:
    # w = 2*xmax, r3 = U0 - 2*d_min - tau + U1*w, t3 = A0 + A1*w
    w_g = 2 * xmax
    r3 = U0 - 2 * d_min - tau + U1 * w_g
    t3 = A0 + A1 * w_g
    cE_num = F(1, 2) * U1 + 1   # 3.5305
    cE_den = F(1, 2) * A1       # 1.8605
    # Verify R_3 > C in joint F_3: 2*d_min + tau > tau + G2 * 2*w_g
    check(2 * d_min > G2 * 2 * w_g, "Global F_3 joint R_3 > C")
    # Verify F_3 joint decreasing in E: cE_num * t3 > r3 * cE_den
    check(cE_num * t3 > r3 * cE_den, "Global F_3 joint decreasing in E")
    f3_at_0 = q * r3 / t3
    check(b10 + b11 * x_split + f3_at_0 < M_glob, "Global j=3, F_2<=0 piece1")
    check(b20 + b21 * xmax + f3_at_0 < M_glob, "Global j=3, F_2<=0 piece2")

    # Case 3: largest is j = 3, F_2 > 0 (Merged Cauchy-Schwarz!).
    # Y_2 = A0 + A1*y, Y_3 = t3 - cE_den*(x + y) => Y_2 + 2*Y_3 = A0 + 2*t3 - A1*x
    r2 = U0 - d_min - tau
    k2 = q * (U1 * A0 / A1 - r2)
    k3 = q * (cE_num * t3 / cE_den - r3)
    const_sum = q * (U1 / A1 + cE_num / cE_den)
    check(k2 > 0 and k3 > 0, "Global k2, k3 > 0")
    # For each piece [xl, xr] of x, find affine lower bound S(x) = s0 + s1*x <= sqrt(2*(k2 + q*x)*k3)
    # Concave sqrt => check S(x)^2 <= 2*(k2 + q*x)*k3 at xl and xr!
    for (b0, b1, xl, xr, s0, s1, name) in [
        (b10, b11, F(0), x_split, F(8955, 10000), F(354, 1000), "Global merged F2+F3 piece1"),
        (b20, b21, x_split, xmax, F(8968, 10000), F(342, 1000), "Global merged F2+F3 piece2"),
    ]:
        for xv in (xl, xr):
            sx = s0 + s1 * xv
            check(sx > 0 and sx * sx <= 2 * (k2 + q * xv) * k3, f"{name} sqrt LB at x={xv}")
        # Need: k2 + 2*k3 + q*x + 2*(s0 + s1*x) - (b0 + b1*x + const_sum - M_glob)*(A0 + 2*t3 - A1*x) > 0
        lhs_poly = [k2 + 2 * k3 + 2 * s0, q + 2 * s1]
        H_poly = [b0 + const_sum - M_glob, b1]
        D_poly = [A0 + 2 * t3, -A1]
        check(poly_eval(D_poly, xr) > 0, f"{name} denom > 0")
        diff_poly = poly_sub(lhs_poly, poly_mul(H_poly, D_poly))
        check_quad_pos_on_interval(diff_poly, xl, xr, name)

    # Case 4: largest is j >= 4.
    # F_j > 0 requires A_j - cE_num * E_{j-1} > 0, where
    # A_j = U0 + 0.5*U1*xmax*(j+1) - d_min*(j-1) - tau
    # Wait: check j = 8:
    A_j = lambda j: U0 + F(1, 2) * U1 * xmax * (j + 1) - d_min * (j - 1) - tau
    check(A_j(8) <= 0, f"Global A_8 = {A_j(8)} > 0")
    # For 4 <= j <= 7, E_{j-1} < A_4 / cE_num, so U - C >= A0 + 0.5*U1*xmax*(j+1) - G4*xmax*j - (0.5*U1 - G4)*E_{j-1}
    # Lower bound at j=4 and E_3 = A_4 / cE_num:
    E3_max = A_j(4) / cE_num
    UC_min = A0 + F(5, 2) * U1 * xmax - 4 * G4 * xmax - (F(1, 2) * U1 - G4) * E3_max
    check(UC_min > F(207, 100), f"Global UC_min = {UC_min}")
    c_stack = F(15, 100)
    check(q / UC_min <= c_stack, "q/UC_min <= 0.15")
    # For 4 <= i < j, F_i <= q*(U1*e_i - (3*d_min - A0))/(A0 + (U1 - G4)*e_i) <= 0.31*e_i
    # Check quadratic: 0.31*e*(A0 + (U1-G4)*e) - q*(U1*e - (3*d_min - A0)) > 0 everywhere!
    check(c_stack * cE_num > F(31, 100), "stack coeff > 0.31")
    check_quad_pos_everywhere(
        F(31, 100) * (U1 - G4),
        F(31, 100) * A0 - q * U1,
        q * (3 * d_min - A0),
        "Global F_i <= 0.31*e_i",
    )
    # Second choice for F_2, F_3:
    # F_2 <= q*(r2 + U1*y)/(A0 + A1*y) <= f2_0 + f2_1*y (tangent at y = 0.13)
    # F_3 <= q*(r2 - d_min + U1*z)/(A0 + A1*z) <= 0 + f3_1*z (tangent at z = 0.26)
    f2_0, f2_1 = F(125, 1000), F(512, 1000)
    f3_1 = F(510, 1000)
    # Verify (f2_0 + f2_1*y)*(A0 + A1*y) - q*(r2 + U1*y) > 0 everywhere (and same for F_3)
    check_quad_pos_everywhere(f2_1 * A1, f2_0 * A1 + f2_1 * A0 - q * U1, f2_0 * A0 - q * r2, "Global F_2 tangent")
    check_quad_pos_everywhere(f3_1 * A1, f3_1 * A0 - q * U1, -q * (r2 - d_min), "Global F_3 tangent")
    # Check coefficients of y and z become negative when adding c_stack*(A_4 - cE_num*(x+y+z)):
    check(f2_1 <= c_stack * cE_num and f3_1 <= c_stack * cE_num, "Global y,z coeffs <= 0")
    # Remaining bound in x: B_piece(x) + f2_0 + c_stack*(A_4 - cE_num*x) < M_glob
    for (b0, b1, xl, xr, name) in [
        (b10, b11, F(0), x_split, "Global j>=4 piece1"),
        (b20, b21, x_split, xmax, "Global j>=4 piece2"),
    ]:
        for xv in (xl, xr):
            val = b0 + b1 * xv + f2_0 + c_stack * (A_j(4) - cE_num * xv)
            check(val < M_glob, f"{name} at x={xv}: {val} >= {M_glob}")


# =============================================================================
# 3. SECTION 4: LOCAL PROPOSITION 4.2 (Parametric for Regime A & Regime B)
# =============================================================================

def verify_local_prop(q, cfg, regime):
    c = 1 - q
    d_min = cfg["d_min"]
    eta = cfg["eta"]
    a_w = cfg["a_w"]
    tau_g = cfg["tau_global"]
    M_glob = cfg["M_global"]
    C_le21 = cfg["C_le21"]
    C_100 = cfg["C_100"]

    name = regime["name"]
    delta0 = regime["delta0"]
    g0 = regime["g0"]
    B0 = regime["B0"]
    x_min = regime["x_min"]
    EB_min = regime["EB_min"]
    PB1_min = regime["PB1_min"]
    j0, j1 = regime["J_line"]   # F_1 - q <= j0 + j1 * x

    # Check xi condition: (1 - g0)*3 > 2 (so hat_Delta_m >= delta0)
    check((1 - g0) * 3 > 2, f"{name}: (1-g0)*3 <= 2")

    eps = M_glob - delta0
    xmax_g = 1 - d_min
    xmax_l = xmax_g + eps

    # Step 1: Verify F_1 - q <= J(x) = j0 + j1*x on [x_min, xmax_l]
    # Subcase 1a: 1 <= ell <= 1.92
    # F_1 - q <= min(lam*(q*ell - EB_min), q/ell + lam*(q*ell - c - PB1_min))
    # Intersect: q*(q - EB_min/ell) / (c + PB1_min - EB_min) <= at ell = 1.92
    den_1a = c + PB1_min - EB_min
    check(den_1a > 0, f"{name}: den_1a <= 0")
    val_1a = q * (q - EB_min / F(192, 100)) / den_1a
    check(val_1a <= j0 + j1 * x_min, f"{name}: 1a {val_1a} > J(x_min)={j0 + j1*x_min}")

    # Subcase 1b: 1.92 <= ell <= 2.10
    # C_3(ell) <= C3_192 on [1.92, 2.10]
    C3_192 = F(-534, 1000)
    check(Ck_fn(q, 3, F(192, 100)) <= C3_192 and Ck_fn(q, 3, F(21, 10)) <= C3_192, "C3 on [1.92, 2.10]")
    # E B >= q*ell - d_1 - C3_192 + PB1_min => F_1 - q <= lam*(d_1 + C3_192 - PB1_min) = lam*(a_1b + x)
    # Intersect with q/ell + lam*(q*ell - c - PB1_min):
    # F_1 - q <= q*(a_1b + x) / (ell * (a_1b + c + PB1_min + x - q*ell))
    # Denom is concave in ell => min at endpoints ell = 1.92 and ell = 2.10.
    a_1b = d_min + C3_192 - PB1_min
    for ell_ep in (F(192, 100), F(21, 10)):
        # Need (j0 + j1*x)*ell*(a_1b + c + PB1_min - q*ell + x) - q*(a_1b + x) > 0 on [x_min, xmax_l]
        c_den = a_1b + c + PB1_min - q * ell_ep
        check(c_den + x_min > 0, f"{name}: 1b denom <= 0")
        p_1b = poly_sub(
            poly_scale(poly_mul([j0, j1], [c_den, F(1)]), ell_ep),
            poly_scale([a_1b, F(1)], q),
        )
        check_poly_pos_on_interval(p_1b, x_min, xmax_l, f"{name} F_1 1b at ell={ell_ep}")

    # Subcase 1c: 2.10 <= ell <= 4.15 (split [2.10, 2.29] and [2.29, 2.47] using L_4(2.29) > 1!)
    # Verify max(L_4, L_5) >= L_4(2.47) on [2.47, 3.35] (L_4 inc on [2.47, 3], L_5 inc on [3, 3.35]):
    check(Lj_fn(q, 5, F(3)) >= Lj_fn(q, 4, F(247, 100)), "L_5(3) >= L_4(2.47) for [2.47, 3.35]")
    C100_229 = F(-1574, 1000)
    rows_1c = [
        (F(21, 10), F(-383, 1000), C100_229, x_min),
        (F(229, 100), F(-356, 1000), C_100, max(x_min, Lj_fn(q, 4, F(229, 100)) - d_min)),
        (F(247, 100), F(-289, 1000), C_100, max(x_min, Lj_fn(q, 4, F(247, 100)) - d_min)),
        (F(335, 100), F(-225, 1000), C_100, max(x_min, cfg["a_ell"] + cfg["b_ell"] * F(335, 100) - d_min)),
    ]
    for ell_l, qH_ub, c100_row, x_lo_ell in rows_1c:
        c_2x_l = 2 * d_min + c100_row
        Ap = q / ell_l
        Kp = c - d_min - qH_ub
        if x_lo_ell < Kp:
            p_lt = poly_sub(
                poly_mul([j0, j1], [c_2x_l + Kp, F(1)]),
                poly_scale([c_2x_l, F(2)], Ap),
            )
            check_quad_pos_on_interval(p_lt, x_lo_ell, min(Kp, xmax_l), f"{name} F_1 1c<Kp ell={ell_l}")
        if xmax_l >= max(x_lo_ell, Kp):
            p_ge = poly_sub(
                poly_mul([j0 - Ap, j1], [d_min - Kp, F(2)]),
                poly_scale([-Kp, F(1)], c - Ap),
            )
            check_quad_pos_on_interval(p_ge, max(x_lo_ell, Kp), xmax_l, f"{name} F_1 1c>=Kp ell={ell_l}")

    # Hat B bound: hat_B <= B_base + j1 * x
    B_base = g0 * (2 + delta0) + B0 - 1 + q + j0

    # Step 2: Terms j >= 2 in local case (tau = 0, bar_tau = tau_g)
    U0 = F(1480, 1000)
    U1 = F(5061, 1000)
    G2 = F(134, 100)
    G4 = F(3, 2)
    A0 = U0 - tau_g
    A1 = U1 - G2
    cE_num = F(1, 2) * U1 + 1
    cE_den = F(1, 2) * A1
    Theta = F(1, 2) * U1 * eps

    # Check largest j with F_j > 0: A_j_loc(j) = U0 + 0.5*U1*(xmax_g*(j+1) + eps) - d_min*(j-1)
    A_j_loc = lambda j: U0 + F(1, 2) * U1 * (xmax_g * (j + 1) + eps) - d_min * (j - 1)
    check(A_j_loc(9) - cE_num * x_min <= 0, f"{name}: F_9 could be positive")

    # Case 1: F_j <= 0 for all j >= 3.
    # First choice F_2: U = U0 + 0.5*U1*(3*xmax_g + eps - x), R_2 = d_min + x, C = tau_g + G2*(2*xmax_g + eps - x)
    check(d_min + x_min > tau_g + G2 * (2 * xmax_g + eps - x_min), f"{name}: local F_2 R_2 > C")
    num_f2 = [U0 + F(1, 2) * U1 * (3 * xmax_g + eps) - d_min, -cE_num]
    den_f2 = [A0 + F(1, 2) * U1 * (3 * xmax_g + eps) - G2 * (2 * xmax_g + eps), -(F(1, 2) * U1 - G2)]
    check(poly_eval(den_f2, xmax_l) > 0, f"{name}: local den_f2 > 0")
    p_j2 = poly_sub(poly_mul([delta0 - B_base, -j1], den_f2), poly_scale(num_f2, q))
    check_poly_pos_on_interval(p_j2, x_min, xmax_l, f"{name} local j<=2")

    # Case 2: largest is j = 3, F_2 <= 0.
    w_l = 2 * xmax_g + F(1, 2) * eps
    r3 = U0 - 2 * d_min + U1 * w_l
    t3 = A0 + A1 * w_l
    check(2 * d_min + x_min > tau_g + G2 * (2 * w_l - x_min), f"{name}: local F_3 joint R_3 > C")
    check(cE_num * t3 > r3 * cE_den, f"{name}: local F_3 joint decreasing in E")
    f3_at_xmin = q * (r3 - cE_num * x_min) / (t3 - cE_den * x_min)
    check(B_base + j1 * xmax_l + f3_at_xmin < delta0, f"{name}: local j=3 F_2<=0")

    # Case 3: largest is j = 3, F_2 > 0 (Merged Cauchy-Schwarz!).
    r2 = U0 - d_min
    k2 = q * (U1 * A0 / A1 - r2)
    k3 = q * (cE_num * t3 / cE_den - r3)
    const_sum = q * (U1 / A1 + cE_num / cE_den)
    check(k2 + q * x_min > 0 and k3 > 0, f"{name}: local k2, k3 > 0")
    s0, s1 = regime["S_line"]
    for xv in (x_min, xmax_l):
        sx = s0 + s1 * xv
        check(sx > 0 and sx * sx <= 2 * (k2 + q * xv) * k3, f"{name} sqrt LB at x={xv}")
    lhs_poly = [k2 + 2 * k3 + 2 * s0, q + 2 * s1]
    H_poly = [B_base + const_sum - delta0, j1]
    D_poly = [A0 + 2 * t3, -A1]
    check(poly_eval(D_poly, xmax_l) > 0, f"{name} local denom > 0")
    diff_poly = poly_sub(lhs_poly, poly_mul(H_poly, D_poly))
    check_quad_pos_on_interval(diff_poly, x_min, xmax_l, f"{name} local merged F2+F3")

    # Case 4: largest is j >= 4 (4 <= j <= 8).
    E3_max = A_j_loc(4) / cE_num
    UC_min = A0 + F(1, 2) * U1 * (5 * xmax_g + eps) - G4 * (4 * xmax_g + eps) - (F(1, 2) * U1 - G4) * E3_max
    check(UC_min > F(206, 100), f"{name}: local UC_min = {UC_min}")
    c_stack = F(15, 100)
    check(q / UC_min <= c_stack, f"{name}: q/UC_min <= 0.15")
    # For 4 <= i < j (i <= 7): E_{i-1} >= x_min, so R_i >= 3*d_min + x_min
    check_quad_pos_everywhere(
        F(31, 100) * (U1 - G4),
        F(31, 100) * A0 - q * U1,
        q * (3 * d_min + x_min - U0),
        f"{name} local F_i <= 0.31*e_i",
    )
    # Check j = 8: Z_8 = A_j_loc(8) - cE_num * E_7 <= A_j_loc(8) - cE_num * x_min
    Z8_max = A_j_loc(8) - cE_num * x_min
    if Z8_max > 0:
        # Need Z8_max < 0.15 * (Z8_max + A_j_loc(4) - A_j_loc(8))
        check(Z8_max < c_stack * (Z8_max + A_j_loc(4) - A_j_loc(8)), f"{name}: j=8 absorption")
    # Second choice for F_2, F_3 in local case (using x >= x_min):
    f2_0, f2_1 = F(152, 1000), F(520, 1000)
    f3_0, f3_1 = F(14, 1000), F(518, 1000)
    check_quad_pos_everywhere(
        f2_1 * A1, f2_0 * A1 + f2_1 * A0 - q * U1, f2_0 * A0 - q * (r2 - x_min), f"{name} local F_2 tangent"
    )
    check_quad_pos_everywhere(
        f3_1 * A1, f3_0 * A1 + f3_1 * A0 - q * U1, f3_0 * A0 - q * (r2 - d_min - x_min), f"{name} local F_3 tangent"
    )
    check(f2_1 <= c_stack * cE_num and f3_1 <= c_stack * cE_num, f"{name} local y,z coeffs <= 0")
    for xv in (x_min, xmax_l):
        val = B_base + j1 * xv + f2_0 + f3_0 + c_stack * (A_j_loc(4) - cE_num * xv)
        check(val < delta0, f"{name} local j>=4 at x={xv}: {val} >= {delta0}")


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

    n2_c = c * c / 2 - q * q     # ~ 0.14568
    c_half = c / 2               # 0.346425
    q_half = q / 2               # 0.153575
    check(q < F(1, 3) + F(1, 1500000), "BC 12.4 hypothesis")

    # Lemma 5.1 (5.4): coefficient of H when mu >= 6
    c_H = F(657, 1000)
    check(n2_c - c_H * q * q > 0, "Lemma 5.1 coeff check 1")
    check(n2_c + mu_slope - c_H * q * q - c_H * q >= 0, "Lemma 5.1 coeff check 2")
    const_n4 = c_half + F(454, 1000)
    kappa_n4 = (1 + c_H) * q_half

    # Case 1: 3 minimal and 1 < 2
    h3_c1 = 2 + q + 2 * n2_c / q + c_half + q_half
    # c <= (1 - p_3)^2 => p_3 <= 1 - sqrt(c); check p_3 < 168/1000 <=> (1 - 168/1000)^2 < c
    check((1 - F(168, 1000)) ** 2 < c, "Case 1 p_3 bound")
    mu3_c1 = F(1000, 168)  # > 5.95 > 5
    check(mu3_c1 > 5, "Case 1 mu_3 > 5")
    h4_c1 = h3_c1 + mu_slope * mu3_c1 + F(44, 100)
    check(h4_c1 > 4 + M_glob, f"Prop 5.2 Case 1: {h4_c1} <= {4 + M_glob}")

    # Case 2: 1, 2, 3 all minimal
    H0 = lambda z: 4 - 6 * q / (1 + z)
    r_n2 = F(1544, 1000)
    check(n2_c / (q * q) > r_n2, "Case 2 r_n2 check")
    S_fn = lambda z: H0(z) + c_half + r_n2 * (H0(z) - q / z)
    z0 = F(1000, 6065)
    # z <= z0: check derivative 6*q/(1+z)^2 - n2_c/z^2 < 0 at z = z0 (and 6*q - n2_c/z0^2 < 0)
    check(6 * q - n2_c / (z0 * z0) < 0, "Case 2a monotonicity")
    h3_2a = H0(z0) + c_half + n2_c / z0
    h4_2a = h3_2a + F(454, 1000) + mu_slope / z0
    check(h4_2a > 4 + M_glob, f"Prop 5.2 Case 2a: {h4_2a}")
    # z0 <= z <= 1/6: S(z) + 0.454 + mu_slope/z is increasing since r_n2*q > mu_slope
    check(r_n2 * q > mu_slope, "Case 2b monotonicity")
    h4_2b = S_fn(z0) + F(454, 1000) + mu_slope / z0
    check(h4_2b > 4 + M_glob, f"Prop 5.2 Case 2b: {h4_2b}")
    # 1/6 <= z <= 1715/10000:
    z1 = F(1715, 10000)
    check(1 / z1 > 5, "Case 2c mu_3 > 5")
    h4_2c = S_fn(F(1, 6)) + F(44, 100) + mu_slope / z1
    check(h4_2c > 4 + M_glob, f"Prop 5.2 Case 2c: {h4_2c}")
    # z >= 1715/10000:
    h3_2d = S_fn(z1)
    h4_2d = h3_2d + a_w + eta * h3_2d
    check(h4_2d > 4 + M_glob, f"Prop 5.2 Case 2d: {h4_2d}")

    # Case 3: 3 is not minimal, m >= 4 smallest minimal after 2
    # m = 4: mu_4 <= 2*(4 + M_glob) - 1 => h_2 >= 2 + 1/(2*(4+M_glob)-1)
    h2_m4 = 2 + 1 / (2 * (4 + M_glob) - 1)
    H_m4 = h2_m4 + d_min
    check(c * (H_m4 + q_half) / q > 6, "Case 3 m=4 mu_4 > 6")
    h5_m4 = (1 + c_H) * H_m4 + const_n4 + kappa_n4
    check(h5_m4 > 5 + M_glob, f"Prop 5.2 Case 3 m=4: {h5_m4}")
    # m >= 5: H >= 2 + d_min*(m - 3)
    H_m5 = 2 + 2 * d_min
    check(c * (H_m5 + q_half) / q > 6, "Case 3 m=5 mu_m > 6")
    h6_m5 = (1 + c_H) * H_m5 + const_n4 + kappa_n4
    check(h6_m5 > 6 + M_glob, f"Prop 5.2 Case 3 m=5: {h6_m5}")
    check((1 + c_H) * d_min > 1, "Case 3 induction step")


# =============================================================================
# 5. SECTION 6.1: |T| = 2 (Prop 6.3, h-partitioned into Regime A & Regime B)
# =============================================================================

def verify_section6_T2(q, cfg, regimes):
    c = 1 - q
    Q = q / c
    L0 = 1 - 2 * Q
    d_min = cfg["d_min"]
    eta = cfg["eta"]
    a_w = cfg["a_w"]
    M_glob = cfg["M_global"]

    # Step 3: alpha > 0.34
    # If alpha <= 0.34: beta >= 1 - 0.34 - Q = 0.66 - Q
    b_lo3 = F(66, 100) - Q
    # Check beta*(2.32 - 2*beta) at beta = 0.25 > Q (and increasing on [b_lo3, Q])
    check(F(1, 4) * (F(232, 100) - F(1, 2)) > Q, "Step 3 beta < 0.25")
    # Cubic 2.96*beta - 4.64*beta^2 + 2*beta^3 at b_lo3 > Q, deriv > 0 at 0.25
    check(F(296, 100) - F(928, 100) * F(1, 4) + 6 * F(1, 16) > 0, "Step 3 cubic deriv > 0")
    cub3 = F(296, 100) * b_lo3 - F(464, 100) * (b_lo3 ** 2) + 2 * (b_lo3 ** 3)
    check(cub3 > Q, f"Step 3 cubic at b_lo3: {cub3} <= {Q}")

    # Step 4: alpha < 0.376
    al_hi = F(376, 1000)
    check(al_hi * (2 - Q - al_hi) > Q, "Step 4 alpha < 0.376")

    # Step 5: b = 1 - Q - alpha in (b_lo, b_hi); beta < 0.262; rho > 0.362; h < 0.363; j=3, k=4
    b_lo = 1 - Q - al_hi
    check(b_lo > F(180, 1000), "Step 5 b_lo > 0.180")
    check(F(262, 1000) * (3 - 2 * al_hi - 2 * F(262, 1000)) > Q, "Step 5 beta < 0.262")
    rho_lo5 = 1 - al_hi - F(262, 1000)
    check((Q - b_lo) / (2 * rho_lo5) < F(363, 1000), "Step 5 h < 0.363")
    # j = 3, k = 4: beta*(1.34 + 3.02*(1 - al_hi - beta)) > Q at b_lo and increasing on [b_lo, 0.262]
    check(F(134, 100) + F(302, 100) * (1 - al_hi) - 2 * F(302, 100) * F(262, 1000) > 0, "Step 5 j=3,k=4 deriv")
    check(b_lo * (F(134, 100) + F(302, 100) * (1 - al_hi - b_lo)) > Q, "Step 5 j=3,k=4")

    # Step 8: h >= L0/(1-Q) > 0.203, a >= d > 0.35
    h_min8 = L0 / (1 - Q)
    check(h_min8 > F(203, 1000), f"Step 8 h_min8 = {h_min8}")
    d_lo8 = 2 - F(203, 1000) - (Q - b_lo) / (2 * Q * F(203, 1000))
    check(d_lo8 > F(337, 1000), f"Step 8 d_lo8 = {d_lo8}")

    # Step 10: h > 0.208 (using M_glob = 0.738, so h_4 - 2 < 2.738!)
    h_cut = cfg["h_lo"]  # 208/1000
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
    a10b = 2 - F(203, 1000) - (3 * Q - 1 - m10) / (2 * Q * F(203, 1000))
    slope_m = 1 / (2 * Q * F(208, 1000))
    check(slope_m > 5, "Step 10b slope > 5")
    m_max10 = Q - F(34, 100)
    # F <= m - LmC_10*(a10b + 5*(m - 0.095)), increasing in m since 5*LmC_10 < 1
    check(5 * LmC_10 < 1, "Step 10b F monotonicity")
    F10b = m_max10 - LmC_10 * (a10b + 5 * (m_max10 - m10))
    v10b = a10b * LmC_10 / F10b
    V0b = G5_fn(v10b)
    h4m2_10b = c * (2 * rho_10 * (7 - h_cut * Gu10) + 7 * F(34, 100) - (6 + V0b) * F10b + a10b * (L0 * V0b - C_10 * G5u10))
    check(h4m2_10b > 2 + M_glob, f"Step 10b: {h4m2_10b} <= {2 + M_glob}")

    # Step 11: h < h_hi = 0.283 (from (Q + 3*L0 - C0)*Z <= Q*(3*C0 - 2*L0), concave in h on [0.283, 0.362])
    h_hi = cfg["h_hi"]  # 283/1000
    for ep in (h_hi, F(363, 1000)):
        C0 = Q * ep
        Z = 2 * C0 * (2 - ep) - (Q - L0)
        check((Q + 3 * L0 - C0) * Z > Q * (3 * C0 - 2 * L0), f"Step 11 h < {h_hi} at {ep}")
    # Check partial(rho*d) = 1/(2h) - (2 - h) > 0.029 at h = h_hi
    check(1 / (2 * h_hi) - (2 - h_hi) > F(29, 1000), "Step 11 partial(rho*d) > 0.029")
    # Check derivative of LHS of (6.16) wrt beta' >= 4.5:
    # At h > 0.208: a >= 2 - 0.208 - (Q - b_lo)/(2*Q*0.208) > 0.37
    a_lo11 = 2 - h_cut - (Q - b_lo) / (2 * Q * h_cut)
    check(a_lo11 > F(367, 1000), f"Step 11 a_lo11 = {a_lo11}")
    check(L0 > F(89, 100) * Q * h_hi, "Step 11 L0 > 0.89*C")
    # -G'(h_hi) = sum_{i=1}^5 i*(6-i)*(1-h_hi)^(i-1)
    neg_Gp = sum(i * (6 - i) * ((1 - h_hi) ** (i - 1)) for i in range(1, 6))
    check(neg_Gp > F(195, 10), f"Step 11 -G'(h_hi) = {neg_Gp}")
    # R(h, h) <= sum_{i=0}^6 (1 - h_cut)^i
    R_hh = sum((1 - h_cut) ** i for i in range(7))
    # C * partial U >= b_lo / (2 * Q)
    CpU = b_lo / (2 * Q)
    check(CpU > F(203, 1000), f"Step 11 C*dU = {CpU}")
    K1_lo = F(19, 100) - F(678, 100) * F(11, 100)
    deriv_11 = -2 * R_hh + (2 * neg_Gp - F(678, 100)) * CpU + 18 * F(29, 1000) + 15 * a_lo11 + h_hi * K1_lo
    check(deriv_11 > F(45, 10), f"Step 11 deriv = {deriv_11} <= 4.5")
    check(F(45, 10) * c > 3, "Step 11 4.5*c > 3")

    # Step 12: Verify K(x, 1) >= G(x) and K1(x) >= G5(x) - 3*S5(x) on [0, 1]
    # G_5(x) - 3*S_5(x) = 10x - 15x^2 + 9x^3 - 2x^4; K1(x) - (G5 - 3*S5) = 0.19 - 3.22x + 15x^2 - 9x^3 + 2x^4 > 0 on [0, 1]
    p_K1 = [F(19, 100), F(-322, 100), F(15), F(-9), F(2)]
    check_poly_pos_on_interval(p_K1, F(0), F(12, 100), "Step 10 K1(x) > G5(x) - 3*S5(x) [0,0.12]")
    check_poly_pos_on_interval(p_K1, F(12, 100), F(1), "Step 10 K1(x) > G5(x) - 3*S5(x) [0.12,1]")
    p_K = [F(86425, 1000000), F(-1004612, 1000000), F(0), F(21), F(-7), F(1)]
    check_poly_pos_on_interval(p_K, F(0), F(13, 100), "Step 12 K(x,1) > G(x) [0,0.13]")
    check_poly_pos_on_interval(p_K, F(13, 100), F(1), "Step 12 K(x,1) > G(x) [0.13,1]")

    # Step 13 & Step 14: Exact rational polynomial positivity on EACH h-subinterval!
    # Build polynomials in h:
    # C = Q*h, Z = 4*Q*h - 2*Q*h^2 - (Q - L0), A_n = 2*Q*h - Z, A_d = (1+2h)*(2L0 - C) + 2*h*L0
    # S_n = Q + 2*Z, S_d = 5*C + Q - L0, D_0 = 1 + 2*h, B_0 = 2*A_d + A_n
    # T_0 = 2*C*h + Z, k_0 = 3*L0 - 4*C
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

    # Check rho > rho_min = 0.426 on [h_lo, h_hi]:
    rho_min = cfg["rho_min"]  # 426/1000
    tL = 1 - Q - rho_min
    for ep in (h_cut, h_hi):
        tC = rho_min * ep
        tZ = 2 * tC * (2 - ep) - (Q - tL)
        check(3 * tC - 2 * tL > 0, "rho_min 3*tC - 2*tL > 0")
        check((1 - Q + 2 * tL - tC) * tZ > Q * (3 * tC - 2 * tL), f"rho > {rho_min} at h={ep}")

    # h_1 upper bound from rho > rho_min:
    om_max = q - c * rho_min
    h1_max = 1 + q + om_max / c

    # Verify each h-subinterval against its assigned regime!
    # Subintervals must partition [h_lo, h_hi] = [0.208, 0.283] seamlessly!
    h_splits = cfg["h_subintervals"]
    check(h_splits[0]["hl"] == h_cut and h_splits[-1]["hr"] == h_hi, "h-subintervals endpoints")
    for idx in range(len(h_splits) - 1):
        check(h_splits[idx]["hr"] == h_splits[idx + 1]["hl"], "h-subintervals contiguous")

    for sub in h_splits:
        hl, hr = sub["hl"], sub["hr"]
        reg = regimes[sub["regime"]]
        delta0 = reg["delta0"]
        g0 = reg["g0"]
        B0 = reg["B0"]
        f0, f1 = sub["f_line"]  # F <= f0 - f1*h on [hl, hr]
        use_P2 = sub["use_P2"]

        # 1) Step 13: B(a) > (2 + delta0)*(1 + Q) for a = a_0 and a = A on [hl, hr]
        #    Check concavity of B(a) (nu > 0.10):
        #    For P2: T0 - 2*k0 > 0.10, A < 0.85, C < 0.105
        #    For P1: 1.5 - L0/C > 0.10
        if use_P2:
            check(poly_eval(p_T0m2k0, hl) > F(95, 1000), "P2 concavity T0-2k0")
            check(poly_eval(p_T0m2k0, hl) / (Q * hr * F(285, 100) ** 2) > F(1, 10), "P2 concavity nu > 0.10")
            # A < 0.85 <=> 0.85*A_d - A_n > 0 on [hl, hr]
            check_poly_pos_on_interval(poly_sub(poly_scale(p_Ad, F(85, 100)), p_An), hl, hr, f"A < 0.85 on [{hl},{hr}]")
        else:
            check(F(3, 2) - L0 / (Q * hl) > F(1, 10), f"P1 concavity on [{hl},{hr}]")

        target_J = (2 + delta0) * (1 + Q)
        for end_name, p_p, p_w, p_Fn in [
            ("a0", p_Sn, p_Sd, poly_sub(poly_mul([-L0, 3 * Q], p_Sn), poly_mul(p_Z, p_Sd))),
            ("A", p_An, p_Ad, poly_scale(p_An, L0)),
        ]:
            p_Mn = poly_sub(poly_mul(p_An, p_w), poly_mul([F(0), 2 * L0], p_p))
            if use_P2:
                # X = (T0*A_d + k0*A_n)*B0*w + (T0 - 2*k0)*(A_n*w - A_d*p)*A_d
                # Y = C * B0^2 * w
                t1 = poly_mul(poly_add(poly_mul(p_T0, p_Ad), poly_mul(p_k0, p_An)), poly_mul(p_B0, p_w))
                t2 = poly_mul(p_T0m2k0, poly_mul(poly_sub(poly_mul(p_An, p_w), poly_mul(p_Ad, p_p)), p_Ad))
                p_X = poly_add(t1, t2)
                p_Y = poly_mul(p_C, poly_mul(poly_mul(p_B0, p_B0), p_w))
            else:
                # X = T0*w + (2*L0 - 3*C)*p, Y = 2*C*w
                p_X = poly_add(poly_mul(p_T0, p_w), poly_mul([2 * L0, -3 * Q], p_p))
                p_Y = poly_scale(poly_mul(p_C, p_w), 2)

            check_poly_pos_on_interval(p_X, hl, hr, f"Step 13 X>0 on [{hl},{hr}] {end_name}")
            # Also check X < Y (so P(a) < 1)
            check_poly_pos_on_interval(poly_sub(p_Y, p_X), hl, hr, f"Step 13 X<Y on [{hl},{hr}] {end_name}")

            # D_1 = F_n - L0*p + T0*w + (2*L0 - 3*C)*p
            p_D1 = poly_add(
                poly_sub(p_Fn, poly_scale(p_p, L0)),
                poly_add(poly_mul(p_T0, p_w), poly_mul([2 * L0, -3 * Q], p_p)),
            )
            # P_* = [ (18Q - target_J)*D0*w - 4*M_n + (-18*F_n + 15*L0*p + 9*D1)*D0 ] * Y^2
            #       - C*D0 * [ 2*w*K(X,Y) + p*(0.19*Y + 6.78*X)*Y + 18*w*X*Y ]
            p_Y2 = poly_mul(p_Y, p_Y)
            p_XY = poly_mul(p_X, p_Y)
            p_X2 = poly_mul(p_X, p_X)
            p_KXY = poly_add(
                poly_scale(p_Y2, F(21086425, 1000000)),
                poly_add(poly_scale(p_XY, F(-36004612, 1000000)), poly_scale(p_X2, F(35))),
            )
            part1 = poly_add(
                poly_scale(poly_mul(p_D0, p_w), 18 * Q - target_J),
                poly_add(
                    poly_scale(p_Mn, -4),
                    poly_mul(
                        poly_add(poly_scale(p_Fn, -18), poly_add(poly_scale(p_p, 15 * L0), poly_scale(p_D1, 9))),
                        p_D0,
                    ),
                ),
            )
            part2 = poly_add(
                poly_scale(poly_mul(p_w, p_KXY), 2),
                poly_add(
                    poly_mul(p_p, poly_mul(poly_add(poly_scale(p_Y, F(19, 100)), poly_scale(p_X, F(678, 100))), p_Y)),
                    poly_scale(poly_mul(p_w, p_XY), 18),
                ),
            )
            p_Pstar = poly_sub(poly_mul(part1, p_Y2), poly_mul(poly_mul(p_C, p_D0), part2))
            check_poly_pos_on_interval(p_Pstar, hl, hr, f"Step 13 P_*>0 on [{hl},{hr}] {end_name}")

        # 2) Step 14: g < g0 on [hl, hr]
        #    g0 * [Z*A_d + (2*L0 - C)*A_n] - 2*C*h*A_n > 0
        p_g_diff = poly_sub(
            poly_scale(poly_add(poly_mul(p_Z, p_Ad), poly_mul(p_2LmC, p_An)), g0),
            poly_mul([F(0), F(0), 2 * Q], p_An),
        )
        check_poly_pos_on_interval(p_g_diff, hl, hr, f"Step 14 g<{g0} on [{hl},{hr}]")

        # 3) Step 14: F <= f(h) = f0 - f1*h on [hl, hr]
        p_fh = [f0, -f1]
        # (f(h) + Z)*S_d - (3*C - L0)*S_n > 0 on [hl, hr]
        p_F1 = poly_sub(poly_mul(poly_add(p_fh, p_Z), p_Sd), poly_mul([-L0, 3 * Q], p_Sn))
        check_poly_pos_on_interval(p_F1, hl, hr, f"Step 14 Fe(a0)<f(h) on [{hl},{hr}]")
        # If C0 > L0 can occur on [hl, hr], also check f(h)*A_d - L0*A_n > 0 on [hl, hr]
        if Q * hr >= L0:
            p_F2 = poly_sub(poly_mul(p_fh, p_Ad), poly_scale(p_An, L0))
            check_poly_pos_on_interval(p_F2, hl, hr, f"Step 14 L0*A<f(h) on [{hl},{hr}]")

        # 4) Step 14: Verify Gamma_0 - S <= g0*(2 + Delta_m) + B0 + 2*xi
        #    Use r_* = Q (exact!) so (r_* - rho)_+ = Q - rho = xi.
        #    Verify |dH/drho| <= 2.55 and (2.55 + B_g_max)/(1 + rho_min) <= 2!
        #    Let B_g(g) = B0 + (2 + delta0)*(g0 - g).
        #    Check for g = g0 and g = h that H(h, g, alpha; Q)/(1 + Q) < B_g(g) on [hl, hr], alpha in [0.34, 0.375].
        Y_min = 2 + delta0
        B_g_max = B0 + Y_min * (g0 - hl)
        dH_max = (5 - 3 * hl) * hr + 4 * g0
        check((dH_max + B_g_max) / (1 + rho_min) <= 2, f"Step 14 xi coeff > 2 on [{hl},{hr}]")

        # Check kappa_g > 0 and kappa_g < 2*(1-g) on [hl, hr] for g in [h, g0]:
        check((5 - 2 * g0) * hl - 3 * g0 > 0, f"Step 14 kappa_g > 0 on [{hl},{hr}]")
        check(2 * hr * (1 - hr) < 2 * (1 - g0), f"Step 14 kappa_g < 2(1-g) on [{hl},{hr}]")

        # Exact polynomial check for H(h, g, alpha; Q) < (1 + Q) * B_g(g):
        # Case g = g0: quadratic in h (convex since coeff of h^2 is (5-2*g0)*Q > 0), affine in alpha -> check all 4 corners!
        # Case g = h: cubic in h; coeff of alpha is h - 2*h^2 > 0 on [0.208, 0.283] -> worst alpha = 0.375!
        # Verify exact Mobius positivity of (1+Q)*B_g(g) - H(h, g, alpha; Q) on [hl, hr]!
        def H_poly_in_h(g_poly, alpha_val):
            # H = (2-g)*Q + (-7+3g+(5-2g)h)*Q*h - (4g-2h)*Q - g*alpha + ((5-2g)h - 3g)*(alpha - f(h)) + 2*(1-g)*f(h)
            p_2mg = poly_sub([F(2)], g_poly)
            p_5m2g = poly_sub([F(5)], poly_scale(g_poly, 2))
            p_kg = poly_sub(poly_mul(p_5m2g, p_h), poly_scale(g_poly, 3))
            t1 = poly_scale(p_2mg, Q)
            t2 = poly_mul(poly_add(poly_add([F(-7)], poly_scale(g_poly, 3)), poly_mul(p_5m2g, p_h)), [F(0), Q])
            t3 = poly_scale(poly_sub(poly_scale(g_poly, 4), [F(0), F(2)]), -Q)
            t4 = poly_scale(g_poly, -alpha_val)
            t5 = poly_mul(p_kg, poly_sub([alpha_val], p_fh))
            t6 = poly_mul(poly_scale(poly_sub([F(1)], g_poly), 2), p_fh)
            res = t1
            for t in (t2, t3, t4, t5, t6):
                res = poly_add(res, t)
            return res

        for al in (F(34, 100), al_hi):
            # g = g0:
            p_diff_g0 = poly_sub([(1 + Q) * B0], H_poly_in_h([g0], al))
            check_poly_pos_on_interval(p_diff_g0, hl, hr, f"Step 14 H(g0) on [{hl},{hr}] al={al}")
            # g = h:
            p_Bg_h = poly_scale(poly_add([B0 + Y_min * g0], [F(0), -Y_min]), 1 + Q)
            p_diff_gh = poly_sub(p_Bg_h, H_poly_in_h(p_h, al))
            check_poly_pos_on_interval(p_diff_gh, hl, hr, f"Step 14 H(h) on [{hl},{hr}] al={al}")

        # 5) Step 14: Verify x >= reg["x_min"], E[B] >= reg["EB_min"], Pr(B>1) >= reg["PB1_min"]
        w4_lo = (4 + delta0) - h1_max
        x_lo = a_w + eta * w4_lo - d_min
        check(x_lo >= reg["x_min"], f"Step 14 x_lo={x_lo} < {reg['x_min']} on [{hl},{hr}]")

        C_hi = Q * hr
        C_lo = rho_min * hl
        # 2 in D_5:
        check(c * (b_lo - C_hi) >= reg["PB1_min"], f"Step 14 PB1 (2 in D5) on [{hl},{hr}]")
        check(c * (2 * b_lo - C_hi + F(34, 100) * b_lo) >= reg["EB_min"], f"Step 14 EB (2 in D5) on [{hl},{hr}]")
        # 3 in D_5:
        check(c * C_lo >= reg["PB1_min"], f"Step 14 PB1 (3 in D5) on [{hl},{hr}]")
        check(c * (b_lo + 3 * C_lo) >= reg["EB_min"], f"Step 14 EB (3 in D5) on [{hl},{hr}]")


# =============================================================================
# 6. SECTION 6.2: l != 5 (Lemma 6.4 & Prop 6.5)
# =============================================================================

def verify_section6_l5(q, cfg):
    c = 1 - q
    d_min = cfg["d_min"]
    mu_slope = cfg["mu_slope"]
    M_glob = cfg["M_global"]
    n2_c = c * c / 2 - q * q
    b_c = n2_c + mu_slope

    # Lemma 6.4 (6.24): if b >= b_cut = 0.143, then b < u_max * a with u_max = 0.677
    # Equivalently (1 - (1 + b_cut)^(-u_max / b_cut)) / u_max < c
    # <=> (1 + b_cut)^(-u_max / b_cut) > 1 - c * u_max
    # <=> (u_max / b_cut) * log(1 + b_cut) < log(1 / (1 - c * u_max))
    b_cut = F(143, 1000)
    u_max = F(677, 1000)
    _, log_1pb_hi = log_gt1_bounds(1 + b_cut, terms=12)
    log_inv_lo, _ = log_gt1_bounds(1 / (1 - c * u_max), terms=12)
    check((u_max / b_cut) * log_1pb_hi < log_inv_lo, "Lemma 6.4 eq:T3c failed")

    # Prop 6.5: r >= c / (2*(2+M_glob) - 1) > 0.143, and 1/b > 6
    t_lo = 1 / (2 * (2 + M_glob) - 1)
    r_lo = c * t_lo
    check(r_lo > b_cut, f"Prop 6.5 r_lo = {r_lo} <= {b_cut}")
    check(u_max * q / (1 + 2 * b_cut) < F(1, 6), "Prop 6.5 1/b > 6")

    # Check derivative of K*(1 + r + (1 + 2*c*r)*b)/q + b_c/b < 0 for b <= b_cut, K <= 0.5, r <= q
    check(F(1, 2) * (1 + 2 * c * q) / q - b_c / (b_cut * b_cut) < 0, "Prop 6.5 b-monotonicity")

    # Evaluate at r_split = 263/1000:
    r_s = F(263, 1000)
    Lam = lambda r: (1 + r + b_cut * (1 + 2 * c * r)) / q
    lam_slope = (1 + 2 * c * b_cut) / q
    # Check bound 1 is decreasing in r in both cases:
    check(-3 + (n2_c + b_c / u_max) * lam_slope < 0, "Prop 6.5 bound 1 decreasing in r")
    # Evaluate all 4 bounds at r_s:
    h6_1a = (4 - 6 * q) + 3 * (q - r_s) + d_min + c + F(454, 1000) + n2_c * Lam(r_s) + b_c / b_cut
    h6_1b = (4 - 6 * q) + 3 * (q - r_s) + d_min + c + F(454, 1000) + (n2_c + b_c / u_max) * Lam(r_s)
    h6_2a = F(3, 2) + r_s + c / 2 + F(454, 1000) + F(1, 2) * Lam(r_s) + b_c / b_cut
    h6_2b = F(3, 2) + r_s + c / 2 + F(454, 1000) + (F(1, 2) + b_c / u_max) * Lam(r_s)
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
    n2_c = c * c / 2 - q * q
    b_c = n2_c + mu_slope
    c_H = F(657, 1000)
    const_n4 = c / 2 + F(454, 1000)

    # Lower bounds on t, h_1, b_0 for l=6, 7:
    t_lo = 1 / (2 * (2 + M_glob) - 1)
    h1_lo = 1 + t_lo
    b0_6 = 1 / (2 * (6 + M_glob - h1_lo) - 1)
    b0_7 = 1 / (2 * (7 + M_glob - h1_lo) - 1)
    W_fn = lambda r, b0: (1 + r + b0 * (1 + 2 * c * r)) / q
    # Check W(r, b0) > 4 at r = c * t_lo
    r_lo = c * t_lo
    check(W_fn(r_lo, b0_7) > 4, "Sec 7 W > 4")

    # Lemma 7.1: l = 6, k = 5
    # h_5 >= (4 - 6q) + 3*(q - r) + 2*d_min + 0.40 + mu_slope*W(r, b0_6)
    # Affine in (q - r) >= 0: check value at q-r = 0 and slope > 1/c
    h5_0 = (4 - 6 * q) + 2 * d_min + F(40, 100) + mu_slope * W_fn(q, b0_6)
    h5_slope = 3 - mu_slope * (1 + 2 * c * b0_6) / q
    check(h5_slope > 1 / c, "Lemma 7.1 slope > 1/c")
    H_71 = h5_0 - (1 + q)
    check(c * H_71 / q > 6, "Lemma 7.1 mu_6 > 6")
    h7_71 = h5_0 + const_n4 + c_H * H_71
    check(h7_71 > 7 + M_glob, f"Lemma 7.1: {h7_71} <= {7 + M_glob}")

    # Lemma 7.2: X(omega) = X0 + X1*omega for (l=6, k=4), (l=7), (l=8)
    X6_0 = (4 - 6 * q) + d_min + c / 2 + F(40, 100) + b_c * W_fn(q, b0_6)
    X6_1 = 3 - b_c * (1 + 2 * c * b0_6) / q
    X7_0 = (4 - 6 * q) + 3 * d_min + F(40, 100) + mu_slope * W_fn(q, b0_7)
    X7_1 = 3 - mu_slope * (1 + 2 * c * b0_7) / q
    X8_0 = (4 - 6 * q) + 5 * d_min
    X8_1 = F(3)
    # Check H >= H_min + H_s*omega for all 3 cases
    om_max = q * q
    check(X6_1 - 1 / c > F(55, 100), "Lemma 7.2 X6 slope")
    H_min_all = min(X6_0, X7_0, X8_0) - (1 + q)
    H_s_all = min(X6_1, X7_1, X8_1) - 1 / c
    check(H_min_all > F(364, 100) and H_s_all > F(55, 100), "Lemma 7.3 H hypothesis")

    # Lemma 7.3 (late insertion):
    # Step 4: mu > 5 for gamma in [0, om_max]
    # (q*(1-gamma) + q^2)*(1 + 0.76*gamma) <= q + q^2
    check(F(76, 100) * q < F(24, 100), "Lemma 7.3 Step 4 coeff")
    q_qp = q + q * q
    # z >= (H_min_all + (H_s_all + 1)*gamma)*(1 + 0.76*gamma) / q_qp >= (a_z + b_z*gamma) / q_qp
    a_z = H_min_all
    b_z = H_s_all + 1 + F(76, 100) * H_min_all
    # coeff of z in Step 3: n2_c - c*gamma + gamma^2/2 >= n2_c - c*gamma + (0.08*gamma - 0.0032)
    # Check gamma^2/2 - 0.08*gamma + 0.0032 = 0.5*(gamma - 0.08)^2 >= 0!
    c_z0 = n2_c - F(32, 10000)
    c_z1 = c - F(8, 100)
    check(c_z0 - c_z1 * om_max > 0, "Lemma 7.3 Step 4 coeff > 0")
    # Concave quadratic in gamma, check endpoints 0 and om_max:
    for gam in (F(0), om_max):
        mu_lo = H_min_all + H_s_all * gam + c / 2 + F(3, 2) * gam + (c_z0 - c_z1 * gam) * (a_z + b_z * gam) / q_qp
        check(mu_lo > 5, f"Lemma 7.3 Step 4 mu > 5 at gam={gam}: {mu_lo}")

    # Step 5: mu >= (1 - om_max)*v - 1.1
    # Check (2*q + 1/5) / (1 - (q + 1/5)^2) < 11/10
    check((2 * q + F(1, 5)) / (1 - (q + F(1, 5)) ** 2) < F(11, 10), "Lemma 7.3 Step 5")

    # Step 6: h_{y+1} - h_y >= mu_slope*(1 - om_max)*v + (0.44 - 1.1*mu_slope)
    a_v = mu_slope * (1 - om_max)
    const_step6 = c / 2 + F(44, 100) - F(11, 10) * mu_slope
    C0_lat, C1_lat = F(629, 1000), F(137, 100)
    # Check n2_c - c*gam >= (C0 - C1*gam)*q^2 and n2_c + a_v - c*gam >= (C0 - C1*gam)*(q^2 + q*(1-gam))
    # First is affine, second is concave in gam -> check endpoints 0 and om_max!
    for gam in (F(0), om_max):
        C_g = C0_lat - C1_lat * gam
        check(n2_c - c * gam >= C_g * q * q, f"Lemma 7.3 Step 6a at gam={gam}")
        check(n2_c + a_v - c * gam >= C_g * (q * q + q * (1 - gam)), f"Lemma 7.3 Step 6b at gam={gam}")

    # Prop 7.4: check l = 6, 7, 8 at omega = 0 and omega = om_max (concave in omega)
    for l_val, X0, X1 in [(6, X6_0, X6_1), (7, X7_0, X7_1), (8, X8_0, X8_1)]:
        for om in (F(0), om_max):
            hx = X0 + X1 * om
            H = hx - (1 + q + om / c)
            b_g0 = hx + const_step6 + C0_lat * H
            b_gom = hx + const_step6 + F(3, 2) * om + (C0_lat - C1_lat * om) * (H + om)
            h_next = min(b_g0, b_gom)
            check(h_next > l_val + 1 + M_glob, f"Prop 7.4 l={l_val} at om={om}: {h_next} <= {l_val + 1 + M_glob}")

    # Induction step for l >= 8: d_min * (1 + C0_lat - C1_lat * om_max) > 1
    check(d_min * (1 + C0_lat - C1_lat * om_max) > 1, "Prop 7.4 induction step")


# =============================================================================
# 8. MASTER CONFIGURATION & RUNNER
# =============================================================================

def build_config():
    q = F(3839, 12500)  # 0.30712 > 6141/20000 = 0.30705!
    cfg = {
        "q": q,
        "d_min": F(5, 2) - F(11, 2) * q,  # 0.81084
        "eta": F(165, 1000),              # 0.165
        "a_w": F(433, 1000),              # 0.433
        "a_ell": F(48, 100),              # 0.48
        "b_ell": F(1804, 10000),          # 0.1804
        "vartheta": F(5132, 10000),       # 0.5132
        "mu_slope": F(11848, 100000),     # 0.11848
        "tau_global": F(298, 1000),       # 0.298
        "C_le21": F(-516, 1000),
        "C_34": F(-789, 1000),
        "C_50": F(-958, 1000),
        "C_100": F(-1570, 1000),
        "M_global": F(738, 1000),         # 0.738 (vs 0.782 in Gu2026!)
        "x_split": F(114, 1000),
        "B1_line": (F(409, 1000), F(60, 100)),
        "B2_line": (F(409, 1000), F(60, 100)),
        "h_lo": F(208, 1000),
        "h_hi": F(282, 1000),
        "rho_min": F(426, 1000),
        "h_subintervals": [
            {"hl": F(208, 1000), "hr": F(224, 1000), "regime": "A", "use_P2": True, "f_line": (F(1538, 10000), F(30, 100))},
            {"hl": F(224, 1000), "hr": F(232, 1000), "regime": "A", "use_P2": True, "f_line": (F(136, 1000), F(22, 100))},
            {"hl": F(232, 1000), "hr": F(242, 1000), "regime": "A", "use_P2": False, "f_line": (F(136, 1000), F(22, 100))},
            {"hl": F(242, 1000), "hr": F(282, 1000), "regime": "B", "use_P2": False, "f_line": (F(1425, 10000), F(23, 100))},
        ],
    }
    regimes = {
        "A": {
            "name": "RegimeA",
            "delta0": F(536, 1000),
            "g0": F(2827, 10000),
            "B0": F(111, 10000),
            "x_min": F(152, 1000),
            "EB_min": F(218, 1000),
            "PB1_min": F(50, 1000),
            "J_line": (F(38, 1000), F(52, 100)),
            "S_line": (F(774, 1000), F(360, 1000)),
        },
        "B": {
            "name": "RegimeB",
            "delta0": F(585, 1000),
            "g0": F(2835, 10000),
            "B0": F(155, 10000),
            "x_min": F(160, 1000),
            "EB_min": F(206, 1000),
            "PB1_min": F(38, 1000),
            "J_line": (F(44, 1000), F(52, 100)),
            "S_line": (F(768, 1000), F(362, 1000)),
        },
    }
    return cfg, regimes


def run_all_checks(cfg, regimes):
    q = cfg["q"]
    verify_section3_gaps(q, cfg)
    verify_section4_global(q, cfg)
    for reg in regimes.values():
        verify_local_prop(q, cfg, reg)
    verify_section5_minimal(q, cfg)
    verify_section6_T2(q, cfg, regimes)
    verify_section6_l5(q, cfg)
    verify_section7_late(q, cfg)


# =============================================================================
# 9. AST ZERO-FLOAT AUDIT & 7 PLANTED-ERROR NEGATIVE CONTROLS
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
            raise AssertionError(f"AST AUDIT FAILED: float literal {node.value} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    raise AssertionError(f"AST AUDIT FAILED: forbidden import {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_modules:
                raise AssertionError(f"AST AUDIT FAILED: forbidden import from {node.module}")
        if isinstance(node, ast.Name) and node.id == "float" and node.lineno not in audit_lines:
            raise AssertionError(f"AST AUDIT FAILED: reference to float at line {node.lineno}")


def run_negative_controls():
    """7 independent planted-error negative controls; every single one MUST fail."""
    controls = []

    # NC1: Inflate q past the Prop 3.1 e-barrier (q*e >= theta)
    def nc1():
        cfg, regs = build_config()
        cfg["q"] = F(308, 1000)
        verify_section3_gaps(cfg["q"], cfg)
    controls.append(("NC1_sec3_q_exceeds_e_barrier", nc1))

    # NC2: Claim an impossibly tight global displacement M_global = 0.700
    def nc2():
        cfg, regs = build_config()
        cfg["M_global"] = F(700, 1000)
        verify_section4_global(cfg["q"], cfg)
    controls.append(("NC2_sec4_global_M_too_small", nc2))

    # NC3: Claim a too-low local threshold delta0 = 0.500 in Regime A
    def nc3():
        cfg, regs = build_config()
        regs["A"]["delta0"] = F(500, 1000)
        verify_local_prop(cfg["q"], cfg, regs["A"])
    controls.append(("NC3_sec4_local_delta0_too_small", nc3))

    # NC4: Sabotage Case 2 of Prop 5.2 by inflating M_global to 0.850
    def nc4():
        cfg, regs = build_config()
        cfg["M_global"] = F(850, 1000)
        verify_section5_minimal(cfg["q"], cfg)
    controls.append(("NC4_sec5_minimal_M_too_large", nc4))

    # NC5: Claim a false h_4 lower bound (delta0 = 0.560) on the bottleneck [0.224, 0.242]
    def nc5():
        cfg, regs = build_config()
        regs["A"]["delta0"] = F(560, 1000)
        verify_section6_T2(cfg["q"], cfg, regs)
    controls.append(("NC5_sec6_T2_false_h4_poly", nc5))

    # NC6: Claim a false g0 = 0.275 cap in Step 14 of |T|=2
    def nc6():
        cfg, regs = build_config()
        regs["A"]["g0"] = F(275, 1000)
        verify_section6_T2(cfg["q"], cfg, regs)
    controls.append(("NC6_sec6_T2_false_g0_cap", nc6))

    # NC7: Sabotage Prop 6.5 (l=5) by inflating M_global to 0.820
    def nc7():
        cfg, regs = build_config()
        cfg["M_global"] = F(820, 1000)
        verify_section6_l5(cfg["q"], cfg)
    controls.append(("NC7_sec6_l5_M_too_large", nc7))

    passed = 0
    for name, fn in controls:
        try:
            fn()
        except AssertionError:
            passed += 1
        else:
            raise AssertionError(f"NEGATIVE CONTROL {name} UNEXPECTEDLY PASSED!")
    return passed, len(controls)


def main():
    t0 = time.monotonic()
    run_ast_zero_float_audit()
    cfg, regimes = build_config()
    q = cfg["q"]
    live_record = F(6141, 20000)
    check(q > live_record, f"q={q} does not beat live record {live_record}")

    run_all_checks(cfg, regimes)
    nc_pass, nc_total = run_negative_controls()
    elapsed = time.monotonic() - t0

    print("============================================================")
    print("CONSTANT 104a (1/3-2/3 CONJECTURE) EXACT RATIONAL VERIFIER")
    print("============================================================")
    print(f"New lower bound : {q.numerator}/{q.denominator} = 0.30712")
    print(f"Live record     : {live_record.numerator}/{live_record.denominator} = 0.30705 ([Gu2026])")
    print(f"Strict gain     : +{(q - live_record).numerator}/{(q - live_record).denominator}")
    print(f"Global M bound  : < {cfg['M_global']} (vs 0.782 in [Gu2026])")
    print(f"AST zero-float  : PASS")
    print(f"All sections    : PASS (Sec 3, 4-Global, 4-Local A/B, 5, 6-T2, 6-l5, 7)")
    print(f"Negative ctrls  : {nc_pass}/{nc_total} PASS")
    print(f"Runtime         : {elapsed:.2f}s")
    print("============================================================")


if __name__ == "__main__":
    main()
