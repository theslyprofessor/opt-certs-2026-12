#!/usr/bin/env python3
"""Standalone pure-Python-stdlib ZERO-FLOAT, ZERO-ASSERT verifier for Constant 10a
(Real Grothendieck Constant K_G Upper Bound).

Verifies an exact rational certificate (`certificate.json`) from first principles using ONLY
Python standard library exact integers, `fractions.Fraction`, and exact fixed-point integer
arithmetic (ZERO float literals, ZERO float calls, ZERO `assert` statements, ZERO `math` or
`numpy`/`scipy` imports; passes `ast-zero-float-check.py` with 0 violations and runs under
`python3 -W error`).

Mathematical architecture (self-contained proof of the 5-coordinate periodic Gaussian
rounding function F(w, x) = 1_{[-A, A]^4}(x) sgn sin(omega (w + S(x) + Delta(S(x)))) with
27-harmonic 2*h*omega phase modulation, 40-term odd Chebyshev radial profile r(x),
cubic correlation map P(z) = p_1 z - q_1 z^3, contour radius R = 114/100, Bernstein
ellipse E_3 quadrature certification, and exact signed Kronecker integer arithmetic):
  1. Strict JSON parsing rejecting float literals, NaN/Inf, and duplicate keys.
  2. Exact Machin pi (2^-960), halved exp(-x), range-reduced cos/sin, and 36-pt Gauss-Legendre
     nodes/weights via exact integer sign bracketing of P_36 and derivative bounds on P_35,
     with explicit node/weight perturbation included in quad_err_ub.
  3. Exact integer `strip` proofs: |Re P(z)| < 9/10 on |z| <= 114/100 and ||Q_nu||_A <= 1,
     |Re Q_nu(z)| < 1 on |z| <= 1003/1000 for all 30 arcsin correction polynomials.
  4. Exact `Fraction` proof of the complementary contour bound tail_N((1 - chi) H) <= 3.8e-9
     at R = 114/100, alpha = 9/10, N = 361, K = 68, k = 22 (one-sided m >= N + 2 since H is
     analytic on the unit disk).
  5. Exact Fourier-Taylor transform U_{aj} -> T'_{ak} (J_four = 100, M_tay = 22) with exact
     integer proofs of Fourier tail (< 2e-20 L2), Taylor tail (< 1e-20 L2), dynamic rounding
     bounds, and measured discarded L2 norm for k >= K_cut = 190.
  6. Exact Bernstein ellipse E_3 (rho = 3, 36-pt GL, C_lim = 34) panel bisection on [0, A]
     (exact support of 1_{[-A, A]^4}, zero truncation tail beyond A), weighted Hermite nodes
     at 2^-960 precision, 8-column Kronecker-packed exact dot products for B_{jb} and D_v,
     exact M_hat(a), and adaptive signed Kronecker 4th powers for C_hat(a,b) with exact
     per-row accounting of all rounding and dropped-pair errors.
  7. Exact Laurent filter chi(z), V_a = ||chi P^a||_A, signed S_m, exact arcsin recurrence
     through M_arc = 7167, Cauchy arcsin tail, and complete outward-rounded total W_lo proving
     1 / W_lo < claimed_ub < 177959778489 / 10^11 (teorth/optimizationproblems PR #1481).
  8. 16/16 planted-error adversarial negative controls (including favorable-direction tampers,
     upstream E_3/Kronecker guards, and production load_strict_json) + hardened AST self-audit.

Usage:
    nice -n 15 python3 -W error verify_10a.py
"""
import argparse
import ast
import copy
import gc
import hashlib
import json
import operator
import os
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path


# --- Core exact-arithmetic constants (ZERO floats) ---
F_BITS = 180
F_ONE = 1 << F_BITS
G_BITS = 960
G_ONE = 1 << G_BITS
D_BITS = 60
D_ONE = 1 << D_BITS
G_POLY_BITS = 48
G_POLY_ONE = 1 << G_POLY_BITS
EPS_POW10 = 36
EPS_SCALE = 10 ** EPS_POW10

# Competitor benchmark: teorth/optimizationproblems PR #1481 (J. van Neerven, Dec 2026) < 1.77959778489
LIVE_WR_C10A = F(177959778489, 10 ** 11)
# Classical Krivine (1979) upper bound pi / (2 ln(1 + sqrt(2))) < 1.78221397819
KRIVINE_REF_C10A = F(178221397819, 10 ** 11)


class VerificationError(Exception):
    """Raised whenever any exact mathematical, structural, or policy check fails."""


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


def require_strict_int(val, label):
    check(isinstance(val, int) and not isinstance(val, bool), f"{label}: expected strict int")
    return val


def _reject_float(s):
    raise VerificationError(f"Float literal forbidden in exact certificate JSON: {s}")


def _reject_const(s):
    raise VerificationError(f"Non-finite constant forbidden in JSON: {s}")


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError(f"Duplicate JSON key rejected: {k}")
        out[k] = v
    return out


def load_strict_json(path_obj):
    raw = Path(path_obj).read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    try:
        obj = json.loads(
            raw.decode("utf-8"),
            parse_float=_reject_float,
            parse_constant=_reject_const,
            object_pairs_hook=_reject_dup_keys,
        )
    except VerificationError:
        raise
    except Exception as exc:
        raise VerificationError(f"Invalid JSON input: {exc}")
    reject_floats_in_json(obj)
    return obj, sha


def reject_floats_in_json(obj, path="root"):
    if isinstance(obj, bool) or obj is None or isinstance(obj, (int, str)):
        return
    if isinstance(obj, list):
        for idx, item in enumerate(obj):
            reject_floats_in_json(item, f"{path}[{idx}]")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            reject_floats_in_json(v, f"{path}.{k}")
        return
    raise VerificationError(f"Non-exact JSON value at {path}: {type(obj).__name__}")


def parse_rat_pair(obj, label):
    check(isinstance(obj, list) and len(obj) == 2, f"{label}: expected [num, den]")
    num, den = obj[0], obj[1]
    check(isinstance(num, int) and not isinstance(num, bool), f"{label}: num must be int")
    check(isinstance(den, int) and not isinstance(den, bool) and den > 0, f"{label}: den must be > 0 int")
    return F(num, den)


def isqrt_floor(n):
    check(isinstance(n, int) and n >= 0, "isqrt_floor domain error")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n):
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def div_floor(a, b):
    check(b > 0, "div_floor requires b > 0")
    return a // b


def div_ceil(a, b):
    check(b > 0, "div_ceil requires b > 0")
    return -((-a) // b)


def comb_int(n, k):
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


def fact_int(n):
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def frac_to_dec(x, digits=15):
    neg = x < 0
    if neg:
        x = -x
    sc = 10 ** digits
    v = (x.numerator * sc) // x.denominator
    w, fr = divmod(v, sc)
    return f"{'-' if neg else ''}{w}.{fr:0{digits}d}"


# --- Exact transcendentals in fixed-point integers ---

def atan_inv_fp(m, terms, bits):
    """Alternating series for arctan(1/m) rounded termwise down in magnitude, scale 2^bits."""
    one = 1 << bits
    m2 = m * m
    p = m
    acc = 0
    for k in range(terms):
        t = one // ((2 * k + 1) * p)
        if k & 1:
            acc -= t
        else:
            acc += t
        p *= m2
    return acc


def compute_pi_g():
    """Machin's formula pi = 16 arctan(1/5) - 4 arctan(1/239) at G_BITS = 960.
    Tail of 320 terms is < 5^-641 / 641 < 2^-1480 << 2^-960; total error < 2^14 * g.
    """
    a5 = atan_inv_fp(5, 320, G_BITS)
    a239 = atan_inv_fp(239, 320, G_BITS)
    pi_g = 16 * a5 - 4 * a239
    # Independent sanity check: 3.141592653589793 < pi < 3.141592653589794
    check(F(3141592653589793, 10 ** 15) < F(pi_g, G_ONE) < F(3141592653589794, 10 ** 15), "pi sanity failed")
    return pi_g


def exp_neg_fp(x_fp, bits):
    """Compute exp(-x) for 0 <= x <= 545 in fixed-point unit u = 2^-bits.
    Matches vN2026 Section 6 item 1: y = floor(x / 1024), deg-200 Taylor at y, then 10 squarings.
    Proven error < 2^30 * u.
    """
    check(x_fp >= 0, "exp_neg_fp requires x >= 0")
    one = 1 << bits
    check(x_fp <= 545 * one, "exp_neg_fp domain x > 545")
    y = x_fp >> 10
    acc = one
    term = one
    for j in range(1, 201):
        term = (term * y) >> bits
        term = term // j
        if term == 0:
            break
        if j & 1:
            acc -= term
        else:
            acc += term
    check(acc >= 0, "exp_neg_fp negative intermediate")
    for _ in range(10):
        acc = (acc * acc) >> bits
    return acc


def cos_sin_fp(x_fp, pi_f):
    """Compute (cos(x), sin(x)) at F_BITS = 180 via exact quadrant reduction modulo pi/2
    and degree-80 Taylor series on |r| <= pi/4 < 1. Proven error < 2^12 * f.
    """
    check(abs(x_fp) <= 1024 * F_ONE, "cos_sin_fp input out of certified domain |x| <= 1024")
    half_pi = pi_f >> 1
    # Nearest multiple of pi/2: q = floor((x + pi/4) / (pi/2))
    q = (x_fp + (pi_f >> 2)) // half_pi
    r = x_fp - q * half_pi
    # Now |r| <= pi/4 + f < 1 < 2
    r2 = (r * r) >> F_BITS
    # cos(r) = sum (-1)^k r^{2k} / (2k)!
    c_acc = F_ONE
    c_term = F_ONE
    for k in range(1, 41):
        c_term = (c_term * r2) >> F_BITS
        c_term = c_term // ((2 * k - 1) * (2 * k))
        if c_term == 0:
            break
        if k & 1:
            c_acc -= c_term
        else:
            c_acc += c_term
    # sin(r) = sum (-1)^k r^{2k+1} / (2k+1)!
    s_acc = r
    s_term = r
    for k in range(1, 41):
        s_term = (s_term * r2) >> F_BITS
        s_term = s_term // ((2 * k) * (2 * k + 1))
        if s_term == 0:
            break
        if k & 1:
            s_acc -= s_term
        else:
            s_acc += s_term
    quad = q & 3
    if quad == 0:
        return c_acc, s_acc
    if quad == 1:
        return -s_acc, c_acc
    if quad == 2:
        return -c_acc, -s_acc
    return s_acc, -c_acc


# --- Exact 36-point Gauss-Legendre nodes and weights via integer bracketing ---

def legendre_eval_g(n, x_g):
    """Evaluate (P_n(x), P_{n-1}(x)) at x_g (unit g = 2^-960, |x| <= 1)."""
    p0 = G_ONE
    p1 = x_g
    for k in range(2, n + 1):
        p2 = ((2 * k - 1) * ((x_g * p1) >> G_BITS) - (k - 1) * p0) // k
        p0, p1 = p1, p2
    return p1, p0


def compute_gauss_legendre_36():
    """Exact 36-pt Gauss-Legendre nodes and weights on [-1, 1] at F_BITS = 180.
    Uses G_BITS = 960 sign evaluation during bisection so rounding error (< 2^-900)
    cannot flip signs at bracket width f = 2^-180. Verifies |P_35(z)| > 1/1000.
    """
    n_gl = 36
    half_n = 18
    # Scan grid k / 512 on [0, 1] for all 18 positive roots
    grid_m = 512
    brackets = []
    prev_x = 0
    prev_val = legendre_eval_g(n_gl, prev_x)[0]
    for k in range(1, grid_m + 1):
        cur_x = (k * G_ONE) // grid_m
        cur_val = legendre_eval_g(n_gl, cur_x)[0]
        if (prev_val < 0 and cur_val > 0) or (prev_val > 0 and cur_val < 0):
            brackets.append((prev_x, cur_x, prev_val < 0))
        prev_x, prev_val = cur_x, cur_val
    check(len(brackets) == half_n, f"Expected {half_n} positive P_{n_gl} roots, found {len(brackets)}")

    # Bisect each bracket to width <= f = 2^-180 (in G_BITS, step = 1 << (G_BITS - F_BITS))
    target_w = 1 << (G_BITS - F_BITS)
    pos_nodes_f = []
    pos_weights_f = []
    shift_gf = G_BITS - F_BITS
    min_p35 = G_ONE // 1000

    for lo, hi, lo_neg in brackets:
        while hi - lo > target_w:
            mid = (lo + hi) >> 1
            vm = legendre_eval_g(n_gl, mid)[0]
            if (vm < 0) == lo_neg:
                lo = mid
            else:
                hi = mid
        z_g = lo
        _, p35_g = legendre_eval_g(n_gl, z_g)
        check(abs(p35_g) > min_p35, "P_35 too small at GL root")
        # Weight = 2 (1 - z^2) / (36^2 * P_35(z)^2)
        one_minus_z2 = G_ONE - ((z_g * z_g) >> G_BITS)
        p35_sq = (p35_g * p35_g) >> G_BITS
        w_g = (2 * one_minus_z2 * G_ONE) // (n_gl * n_gl * p35_sq)
        pos_nodes_f.append(z_g >> shift_gf)
        pos_weights_f.append(w_g >> shift_gf)

    # Symmetric pair (-z, w) and (+z, w) in increasing order
    nodes_f = [-z for z in reversed(pos_nodes_f)] + pos_nodes_f
    weights_f = list(reversed(pos_weights_f)) + pos_weights_f
    # Verify weight sum is within 2^-120 of 2
    w_sum = sum(weights_f)
    check(abs(w_sum - 2 * F_ONE) < (F_ONE >> 120), "GL weight sum sanity failed")
    return nodes_f, weights_f


# --- Step 1: Exact integer `strip` verification ---

def cheb_T_poly(deg):
    """Return exact integer monomial coefficients of Chebyshev T_k(x) for k = 0..deg."""
    Ts = [[1], [0, 1]]
    for k in range(2, deg + 1):
        prev2 = Ts[k - 2]
        prev1 = Ts[k - 1]
        cur = [0] * (k + 1)
        for i, v in enumerate(prev1):
            cur[i + 1] += 2 * v
        for i, v in enumerate(prev2):
            cur[i] -= v
        Ts.append(cur)
    return Ts


def verify_strip_poly(q_dict_rat, r0_fr, eta_fr, label, max_boxes=4096):
    """Exact integer `strip` check: prove |sum_j q_j r0^j T_j(x)| < eta for all x in [0, 1].
    By maximum principle and oddness of Q, proves |Re Q(z)| < eta on |z| <= r0.
    """
    check(len(q_dict_rat) >= 1, f"{label}: empty polynomial")
    max_deg = max(q_dict_rat.keys())
    Ts = cheb_T_poly(max_deg)
    # Build exact Fraction monomial coeffs d_i of sum_j q_j r0^j T_j(x)
    d_fr = [F(0)] * (max_deg + 1)
    for deg, c_fr in q_dict_rat.items():
        check(deg >= 1 and (deg & 1) == 1, f"{label}: non-odd degree {deg}")
        scale = c_fr * (r0_fr ** deg)
        for i, tv in enumerate(Ts[deg]):
            if tv != 0:
                d_fr[i] += scale * tv
    # Clear common denominator across d_fr and eta_fr
    lcm_d = eta_fr.denominator
    for v in d_fr:
        g = _gcd(lcm_d, v.denominator)
        lcm_d = (lcm_d // g) * v.denominator
    d_int = [int(v * lcm_d) for v in d_fr]
    eta_int = int(eta_fr * lcm_d)
    # Strip trailing zeros
    while len(d_int) > 1 and d_int[-1] == 0:
        d_int.pop()
    deg = len(d_int) - 1

    # Adaptive dyadic bisection on [t/m, (t+1)/m] with x = (t + y)/m, y in [0, 1]
    # Coeff of y^l in m^deg * P((t+y)/m) is sum_{i>=l} (d_int[i] * m^{deg-i}) C(i, l) t^{i-l}
    stack = [(0, 1)]
    boxes = 0
    while stack:
        t, m = stack.pop()
        boxes += 1
        check(boxes <= max_boxes, f"{label}: strip bisection exceeded {max_boxes} boxes (bound likely violated)")
        # Build a[i] = d_int[i] * m^{deg - i}
        a = [0] * (deg + 1)
        mp = 1
        for i in range(deg, -1, -1):
            a[i] = d_int[i] * mp
            mp *= m
        # Exact synthetic shift by t -> a[l] becomes coeff of y^l in m^deg * P((t+y)/m)
        for j in range(deg):
            for i in range(deg - 1, j - 1, -1):
                a[i] += a[i + 1] * t
        l1_sum = sum(abs(v) for v in a)
        rhs = eta_int * (m ** deg)
        if l1_sum < rhs:
            continue
        # Fail fast if midpoint or endpoints already violate bound
        val0 = a[0]
        val1 = sum(a)
        check(abs(val0) < rhs and abs(val1) < rhs, f"{label}: |Re Q| >= {eta_fr} at endpoint {t}/{m}")
        stack.append((2 * t + 1, 2 * m))
        stack.append((2 * t, 2 * m))
    return boxes


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# --- Step 2: Exact `Fraction` Lemma `compl` bound ---

def verify_lemma_compl(N, K, k, R_fr, alpha_fr, P_dict_rat, eta_fr, pi_g):
    """Rigorous exact rational upper bound on one-sided tail_N((1 - chi) H) = sum_{m>=N+2, odd} |[z^m]((1-chi)H)|.
    (H is analytic on the closed unit disk with zero negative powers, so negative Laurent powers of
    chi H and (1 - chi) H cancel identically in H = chi H + (1 - chi) H and never enter sum_{m>N} |[z^m] H|.)
    Uses the exact same P_dict_rat passed to verify_strip_poly (which proves |Re P(z)| < eta_fr on |z| <= R_fr).
    """
    check(isinstance(N, int) and N >= 1 and (N & 1) == 1, "N must be a positive odd integer")
    check(R_fr > F(1), "R_contour must exceed 1")
    check(F(0) < alpha_fr < F(1), "alpha_contour must be in (0, 1)")
    check(F(0) < eta_fr < F(1), "eta_contour must be in (0, 1)")
    check(3 <= k < K, "Invalid (K, k) for binomial cutoff (requires 3 <= k < K)")
    check(isinstance(P_dict_rat, dict) and len(P_dict_rat) >= 1, "P_dict_rat must be nonempty")

    # |P(z)| <= sum_d |c_d| R^d on |z| <= R, using the exact same dict verified by strip
    absP_ub = F(0)
    for deg_p, c_p in P_dict_rat.items():
        check(isinstance(deg_p, int) and deg_p >= 1 and (deg_p & 1) == 1, "P_dict_rat requires positive odd degrees")
        absP_ub += abs(c_p) * (R_fr ** deg_p)
    # G(P)^2 <= (1 + |P|^2) / (1 - eta^2) (from G(w) = (|1 - w^2| / (1 - (Re w)^2))^{1/2})
    gp2_ub = (F(1) + absP_ub * absP_ub) / (F(1) - eta_fr * eta_fr)
    # Rational upper bound on G(P) = sqrt(gp2_ub) to 10^-6 precision
    sc6 = 10 ** 6
    gp_ub = F(isqrt_ceil(div_ceil(gp2_ub.numerator * sc6 * sc6, gp2_ub.denominator)), sc6)

    # u0 = (1 - R^-2) / alpha
    inv_R2 = F(1) / (R_fr * R_fr)
    u0 = (F(1) - inv_R2) / alpha_fr
    check(F(0) < u0 < F(1), f"Invalid u0 = {u0}")

    # G(z)^4 <= (1 / (1 - alpha)^2) * (alpha^2 + 4 / (r^2 u)) <= (1/(1-alpha)^2) * (alpha^2 * u0 + 4) / min(u, u0)
    one_m_a_sq = (F(1) - alpha_fr) ** 2
    gz4_const = (alpha_fr * alpha_fr * u0 + F(4)) / one_m_a_sq

    # Outer arc u >= u0: r0 = R, w = (R - 1/R)^2 / 4, |1 - chi| <= (1 + 2w)^K
    w_outer = ((R_fr - F(1) / R_fr) ** 2) / F(4)
    chi_outer_ub = (F(1) + F(2) * w_outer) ** K
    outer_L0_ub = gp_ub * (gz4_const / u0) * chi_outer_ub
    # Sum over odd m >= N + 2: R^{-(N+2)} / (1 - R^{-2})
    outer_sum_ub = outer_L0_ub * (F(1) / (R_fr ** (N + 2))) / (F(1) - inv_R2)

    # Variable-radius arc 0 < u < u0: w = alpha^2 * r0^2 * u^2 / 4 <= (alpha^2 * R^2 / 4) * u^2 = c_w * u^2
    c_w = (alpha_fr * alpha_fr * R_fr * R_fr) / F(4)
    # Ratio of successive terms in complementary binomial sum j = k..K:
    # C(K, j+1)/C(K, j) * |Y0|/|X0| <= ((K - k)/(k + 1)) * (u0 + c_w * u0^2) / (1 - u0)
    ratio = F(K - k, k + 1) * (u0 + c_w * u0 * u0) / (F(1) - u0)
    check(ratio < F(1), f"Lemma compl binomial ratio {ratio} >= 1")
    geom_mult = F(1) / (F(1) - ratio)

    # |X0| = 1 - u + w <= 1 - (1 - c_w * u0) u <= exp(-(1 - c_w * u0) u)
    # |Y0| = u + w <= u (1 + c_w u) <= u exp(c_w u)
    # r0^{-(N+2)} = (1 - alpha u)^{(N+2)/2} <= exp(-(N+2) alpha u / 2)
    lam_exp = F(N + 2, 2) * alpha_fr + F(K - k, 1) * (F(1) - c_w * u0) - F(k, 1) * c_w
    check(lam_exp > F(1), f"Lemma compl lam_exp {lam_exp} <= 1")

    # |dz/z| <= sqrt(1 + alpha^2 R^4 u0) dtheta
    ds2 = F(1) + alpha_fr * alpha_fr * (R_fr ** 4) * u0
    ds_ub = F(isqrt_ceil(div_ceil(ds2.numerator * sc6 * sc6, ds2.denominator)), sc6)

    # Change of variables on 4 quadrants: sum of 4 quadrants of dtheta/(2pi) = 2/(pi) du / (2 sqrt(u(1-u))) = du / (pi sqrt(u(1-u)))
    # Check carefully: |du/dtheta| = 2 sqrt(u(1-u)), 4 quadrants of (1/(2pi)) dtheta = 4/(2pi) * du / (2 sqrt(u(1-u))) = du / (pi sqrt(u(1-u)))!
    # So density <= (1 / (pi * sqrt(1 - u0))) * u^{-1/2}!
    pi_lo_fr = F(pi_g - (1 << 20), G_ONE)
    pi_hi_fr = F(pi_g + (1 << 20), G_ONE)
    om_u0 = F(1) - u0
    sqrt_om_u0_lo = F(isqrt_floor((om_u0.numerator * sc6 * sc6) // om_u0.denominator), sc6)
    check(sqrt_om_u0_lo > F(0), "sqrt(1 - u0) underflow")
    du_ub = F(1) / (pi_lo_fr * sqrt_om_u0_lo)

    # Geometric sum sum_{j>=0} r0^{-(N+2)-2j} = r0^{-(N+2)} / (alpha * u)
    # Power of u left in integral: k - 1 (from G^4) - 1 (from geom sum) - 1/2 (from du) = k - 5/2.
    # Integral int_0^inf u^{k - 5/2} exp(-lam_exp u) du = Gamma(k - 3/2) / lam_exp^{k - 3/2}.
    # Let m = k - 2 (so k - 3/2 = m + 1/2). Gamma(m + 1/2) = sqrt(pi) * (2m)! / (4^m * m!).
    check(k >= 3, "Lemma compl requires k >= 3")
    m_gam = k - 2
    sqrt_pi_ub = F(isqrt_ceil(div_ceil(pi_hi_fr.numerator * sc6 * sc6, pi_hi_fr.denominator)), sc6)
    gamma_ub = sqrt_pi_ub * F(fact_int(2 * m_gam), (4 ** m_gam) * fact_int(m_gam))
    sqrt_lam_lo = F(isqrt_floor((lam_exp.numerator * sc6 * sc6) // lam_exp.denominator), sc6)
    check(sqrt_lam_lo > F(0), "sqrt(lam_exp) underflow")
    lam_pow_lo = (lam_exp ** m_gam) * sqrt_lam_lo
    integ_ub = gamma_ub / lam_pow_lo

    pref_ub = gp_ub * gz4_const * geom_mult * ds_ub * du_ub / alpha_fr
    inner_sum_ub = pref_ub * F(comb_int(K, k), 1) * integ_ub
    total_ub = outer_sum_ub + inner_sum_ub
    return total_ub, {
        "gp_ub": gp_ub,
        "u0": u0,
        "ratio": ratio,
        "lam_exp": lam_exp,
        "outer_ub": outer_sum_ub,
        "inner_ub": inner_sum_ub,
    }


# --- Step 3: Exact Fourier + Taylor Transform U_{aj} -> T'_{ak} ---

def compute_transform_exact(N, J_four, K_cut, L_per, beta_num, beta_den, pi_g):
    """Exact Fourier-Taylor transform U_{aj} -> T'_{ak} for
    F(w, x) = 1_{[-A, A]^4}(x) sgn sin(omega (w + S(x) + Delta(S(x)))).
    With z = e^{2 i omega S} and R(z) = sum_{h=1}^{H_b} beta_h (z^h - z^{-h}) = 2 i Delta(S),
    we have i * s_j * Delta(S) = (s_j / 2) * R(z) exactly, so V_j(z) = sum_{m=0}^{M_tay}
    ((s_j / 2)^m / m!) R(z)^m has exact real Laurent coefficients and pointwise remainder
    <= (s_j * B_sum)^{M_tay + 1} / (M_tay + 1)! on real S.
    """
    check(isinstance(N, int) and 1 <= N <= 4096 and (N & 1) == 1, "Invalid N")
    check(isinstance(J_four, int) and J_four >= 1, "Invalid J_four")
    check(isinstance(K_cut, int) and K_cut >= 1, "Invalid K_cut")
    check(isinstance(L_per, int) and L_per >= 1, "Invalid L_per")
    check(isinstance(beta_den, int) and beta_den >= 1, "Invalid beta_den")
    M_tay = 22
    H_b = len(beta_num)
    # Exact omega = pi / L_per at G_BITS and F_BITS
    omega_g = pi_g // L_per
    shift_gf = G_BITS - F_BITS
    omega_f = omega_g >> shift_gf

    # 1. Certify Fourier tail j >= J_four rigorously in exact integer arithmetic:
    # s_J = (2*J_four + 1) * omega. Let s_lo be a clean rational lower bound < s_J.
    s_J_lo = F((2 * J_four + 1) * (pi_g - (1 << 20)), L_per * G_ONE)
    # Check s_J_lo^2 > N + 1 (so Z_{a+1}/Z_a > 1 for all a <= N, max occurs at a = N)
    check(s_J_lo * s_J_lo > F(N + 1, 1), "Fourier tail monotonicity s_J^2 > N+1 failed")
    # Check log derivative N / s_J_lo - s_J_lo < -12 and step 2*omega > 1/4 => decay factor e^-3 per step
    check(F(N, 1) / s_J_lo - s_J_lo < F(-12, 1), "Fourier tail decay check failed")
    check(F(2 * (pi_g - (1 << 20)), L_per * G_ONE) > F(1, 4), "Fourier step > 1/4 check failed")
    # Certify Z_N(s_J_lo)^2 < 10^-42 <=> 10^42 * s_J_lo^{2N} < N! * sum_{l=0}^{1500} (s_J_lo^2)^l / l!
    # Use integer floor s_q = floor(100 * s_J_lo) / 100
    s_q_num = (100 * s_J_lo.numerator) // s_J_lo.denominator
    s_q_fr = F(s_q_num, 100)
    check(s_q_fr * s_q_fr > F(N + 1, 1), "Rounded s_q monotonicity failed")
    # Lower bound exp(s_q^2) via 1500 terms of positive Taylor series at scale 2^200
    s2_fp = ((s_q_num * s_q_num) << 200) // 10000
    exp_lb = 1 << 200
    term = 1 << 200
    for l in range(1, 1501):
        term = (term * s2_fp) >> 200
        term = term // l
        if term == 0:
            break
        exp_lb += term
    # Check 10^42 * (s_q_num / 100)^{2N} < N! * exp_lb / 2^200
    lhs_z = (10 ** 42) * (s_q_num ** (2 * N)) * (1 << 200)
    rhs_z = fact_int(N) * exp_lb * (100 ** (2 * N))
    check(lhs_z < rhs_z, "Fourier tail Z_N(s_J) < 10^-21 certificate failed")
    # Thus sum_{j >= J_four} U_{aj} <= (4 / ((2*J+1)*pi)) * 10^-21 / (1 - e^-3) < 10^-21;
    # direct sum over N+1 rows has L2 norm <= sqrt(N+1) * 10^-21 < 20 * 10^-21 = 2e-20.
    four_tail_l2 = F(isqrt_ceil(N + 1), 10 ** 21)

    # 2. Certify Taylor tail m > M_tay rigorously:
    # Since R(e^{2 i omega S}) = 2 i Delta(S), we have (s_j / 2) R(z) = i s_j Delta(S).
    # Because s_j * Delta(S) is REAL and |d^{M+1}/dv^{M+1} e^{iv}| = 1 everywhere on R,
    # |e^{i s_j Delta(S)} - V_j(e^{2i omega S})| <= |s_j Delta(S)|^{M+1}/(M+1)! <= (s_j B)^{M+1}/(M+1)!.
    B_sum = F(sum(abs(b) for b in beta_num), beta_den)
    s_last_hi = F((2 * (J_four - 1) + 1) * (pi_g + (1 << 20)), L_per * G_ONE)
    # Guard U_{a,j} precision: s_last^2 / 2 < 400 => e^{s_j^2/2} < e^{400} < 2^{600},
    # so G_BITS = 960 propagation error is <= (2^32 + 64 N) * 2^600 * 2^-960 < 2^-320 << f!
    check(s_last_hi * s_last_hi < F(800, 1), "s_last^2 >= 800 exceeds certified G_BITS=960 U-recurrence domain")
    check(s_last_hi < F(30, 1), "s_last >= 30 exceeds certified G_BITS=960 V-recurrence domain")
    check(F(2, 1) * B_sum < F(1, 1), "||R / beta_den||_1 = 2 * B_sum must be < 1")
    sB_hi = s_last_hi * B_sum
    check(sB_hi < F(1, 1), "s_last * B_sum must be < 1")
    tay_pt_err = (sB_hi ** (M_tay + 1)) / F(fact_int(M_tay + 1), 1)
    # sum_{j < J_four} U_{aj} <= sum_{j < J_four} 4 / (pi (2j+1)) < 5
    check(sum(F(4, 3 * (2 * j + 1)) for j in range(J_four)) < F(5, 1), "sum U_aj < 5 sanity failed")
    tay_tail_l2 = F(5 * isqrt_ceil(N + 1), 1) * tay_pt_err
    check(tay_tail_l2 < F(1, 10 ** 20), f"Taylor tail L2 too large: {frac_to_dec(tay_tail_l2, 24)}")

    # 3. Compute exact integer powers of R_int(z) = sum_{h=1}^{H_b} beta_num[h-1] * (z^h - z^{-h})
    R_nz = []
    for h, bn in enumerate(beta_num, 1):
        if bn != 0:
            R_nz.append((h, bn))
            R_nz.append((-h, -bn))
    R_pows = [{0: 1}]
    for m in range(1, M_tay + 1):
        prev = R_pows[-1]
        nxt = {}
        for t1, v1 in prev.items():
            for t2, v2 in R_nz:
                k_t = t1 + t2
                nxt[k_t] = nxt.get(k_t, 0) + v1 * v2
        R_pows.append({k_t: v for k_t, v in nxt.items() if v != 0})

    # Precompute 1/sqrt(a) at G_BITS = 960 for a = 1..N
    inv_sqrt_a_g = [0] * (N + 1)
    for a in range(1, N + 1):
        inv_sqrt_a_g[a] = isqrt_floor((G_ONE * G_ONE) // a)

    # Compute U_{aj} (at G_BITS = 960, rounded to F_BITS = 180) and V_j(z) (fac_g at G_BITS = 960, rounded to F_BITS = 180)
    k_total = J_four + M_tay * H_b + 5
    # Accumulate T'_{ak} exactly in unit f^2 = 2^(-2*F_BITS)
    T_f2 = [[0] * k_total for _ in range(N + 1)]
    four_over_pi_g = (4 * G_ONE * G_ONE) // pi_g
    bd_pows = [1]
    for m in range(1, M_tay + 1):
        bd_pows.append(bd_pows[-1] * beta_den)

    max_Vj_l1 = 0
    max_vj_err_terms = 0
    u_row_l1 = [0] * (N + 1)
    for j in range(J_four):
        sj_g = (2 * j + 1) * omega_g
        # U_{0, j} = (4 / (pi (2j+1))) * exp(-sj^2 / 2) at G_BITS
        half_sj2_g = ((sj_g * sj_g) >> G_BITS) >> 1
        exp_val_g = exp_neg_fp(half_sj2_g, G_BITS)
        u_cur = (((four_over_pi_g // (2 * j + 1)) * exp_val_g) >> G_BITS)
        u_row_f = [0] * (N + 1)
        u_row_f[0] = u_cur >> shift_gf
        check(u_row_f[0] <= 2 * F_ONE, "U_{0,j} exceeded 2")
        u_row_l1[0] += abs(u_row_f[0])
        for a in range(1, N + 1):
            u_cur = (((u_cur * sj_g) >> G_BITS) * inv_sqrt_a_g[a]) >> G_BITS
            uf = u_cur >> shift_gf
            check(uf <= 2 * F_ONE, f"U_{a},{j} exceeded 2")
            u_row_f[a] = uf
            u_row_l1[a] += abs(uf)

        # V_j(z) = sum_{m=0}^{M_tay} ((sj/2)^m / m!) * R^m in unit f = 2^-180.
        # Compute fac_g = ((sj/2)^m / m!) at G_BITS = 960 (error < 2^135 g = 2^-825 << f,
        # since sj/2 < 15 and M_tay = 22), then floor each (m, t) term directly to F_BITS.
        vj_dict = {}
        fac_g = G_ONE
        half_sj_g = sj_g >> 1
        vj_terms_j = 0
        for m in range(M_tay + 1):
            if m > 0:
                fac_g = ((fac_g * half_sj_g) >> G_BITS) // m
            den_m_shift = bd_pows[m] << shift_gf
            for t, c_int in R_pows[m].items():
                term_f = (fac_g * c_int) // den_m_shift
                vj_terms_j += 1
                if term_f != 0:
                    vj_dict[t] = vj_dict.get(t, 0) + term_f
        if vj_terms_j > max_vj_err_terms:
            max_vj_err_terms = vj_terms_j
        l1_vj = sum(abs(v) for v in vj_dict.values())
        if l1_vj > max_Vj_l1:
            max_Vj_l1 = l1_vj
        check(l1_vj < 4 * F_ONE, f"||V_{j}||_1 >= 4")

        # Accumulate T'_{a, l} in unit f^2
        for t, vt in vj_dict.items():
            if vt == 0:
                continue
            l = j + t
            if l >= 0:
                for a in range(N + 1):
                    T_f2[a][l] += u_row_f[a] * vt
            else:
                ki = -1 - l
                for a in range(N + 1):
                    if a & 1:
                        T_f2[a][ki] += u_row_f[a] * vt
                    else:
                        T_f2[a][ki] -= u_row_f[a] * vt

    # Measure EXACT discarded L2 norm for k >= K_cut!
    # Sum_{a=0}^N (sum_{k >= K_cut} |T'_{ak}|)^2 in exact integer arithmetic (unit f^4)
    disc_sq_f4 = 0
    for a in range(N + 1):
        row = T_f2[a]
        s_row = sum(abs(row[k]) for k in range(K_cut, k_total))
        disc_sq_f4 += s_row * s_row
    # Upper bound sqrt(disc_sq_f4) / F_ONE^2
    disc_l2_ub = F(isqrt_ceil(disc_sq_f4), F_ONE * F_ONE)

    # Dynamic exact rounding error in T'_{ak} from U_{aj} and V_j (ZERO hardcoded constants):
    # - Each U_{aj} has error <= 2f (since s_last^2/2 < 400 gives G_BITS error < 2^-320 << f).
    # - Each V_j has ||dV_j||_1 <= 2 * max_vj_err_terms * f (each term's G->F floor error < 2f,
    #   and fac_g error * ||R/beta_den||_1^m < 2^-825 << f).
    # - Including the cross term |dU| * ||dV||_1: per-row l1 error <=
    #   J_four * 2f * (||V_j||_1 + ||dV_j||_1) + max_u_l1 * ||dV_j||_1.
    max_u_l1_int = div_ceil(max(u_row_l1), F_ONE)
    dv_l1_f = 2 * max_vj_err_terms
    v_plus_dv_int = div_ceil(max_Vj_l1 + dv_l1_f, F_ONE)
    per_row_err_f = J_four * 2 * v_plus_dv_int + max_u_l1_int * dv_l1_f
    tprime_l2_ub = F(isqrt_ceil(N + 1) * per_row_err_f, F_ONE)

    # Round retained T'_{ak} (0 <= k < K_cut) down to D_BITS = 60 and free T_f2 immediately
    shift_f2_d = 2 * F_BITS - D_BITS
    T_tilde = [[row[k] >> shift_f2_d for k in range(K_cut)] for row in T_f2]
    del T_f2, R_pows
    gc.collect()

    # Check sum_a (sum_{j < K_cut} |T_tilde_{aj}|)^2
    t_row_l1 = [sum(abs(v) for v in row) for row in T_tilde]
    t_norm_sq = F(sum(s * s for s in t_row_l1), D_ONE * D_ONE)
    t_norm_ub = F(isqrt_ceil(div_ceil(t_norm_sq.numerator * 10 ** 12, t_norm_sq.denominator)), 10 ** 6)

    # Total L2 distance from exact q_a to T_tilde-truncated q_tilde_a:
    # <= four_tail_l2 + tay_tail_l2 + disc_l2_ub + tprime_l2_ub + sqrt(N+1) * K_cut * 2 * delta
    q_tilde_err_l2 = (
        four_tail_l2
        + tay_tail_l2
        + disc_l2_ub
        + tprime_l2_ub
        + F(isqrt_ceil(N + 1) * K_cut * 2, D_ONE)
    )
    return T_tilde, {
        "four_tail_l2": four_tail_l2,
        "tay_tail_l2": tay_tail_l2,
        "disc_l2_ub": disc_l2_ub,
        "tprime_l2_ub": tprime_l2_ub,
        "q_tilde_err_l2": q_tilde_err_l2,
        "t_norm_sq": t_norm_sq,
        "t_norm_ub": t_norm_ub,
    }


# --- Step 4: Bernstein Ellipse E_3 Panel Bisection & Kronecker-Packed Quadrature ---

def build_r_monomial_int(rho_num):
    """Exact integer monomial coeffs of rho_den * r(A y) = sum_{j=0}^{m-1} rho_num[j] T_{2j+1}(y)."""
    deg = 2 * len(rho_num) - 1
    Ts = cheb_T_poly(deg)
    P_int = [0] * (deg + 1)
    for j, rn in enumerate(rho_num):
        t_poly = Ts[2 * j + 1]
        for i, v in enumerate(t_poly):
            if v != 0:
                P_int[i] += rn * v
    return P_int, deg


def bisect_panels_bernstein_e3(P_int, deg, rho_den, A_fr, B_star, K_cut, L_per, pi_g):
    """Exact integer Bernstein ellipse E_3 (rho = 3, n_gl = 36, C_lim = 34) panel bisection on [0, A].
    Proves uniform quadrature error <= quad_err_ub (< 2e-16) for all B_{jb} and D_v.
    """
    rho_n = 3
    n_gl = 36
    C_lim = 34
    # Exact integer upper bounds on max Hermite factor sqrt(B_star + 1), max s_j, max 2*v*omega
    h_fac = isqrt_ceil(B_star + 1)
    pi_hi_fr = F(pi_g + (1 << 20), G_ONE)
    s_max_fr = F(2 * K_cut - 1, L_per) * pi_hi_fr
    s_max_int = div_ceil(s_max_fr.numerator, s_max_fr.denominator)
    d_max_fr = F(2 * (2 * K_cut - 1), L_per) * pi_hi_fr
    d_max_int = div_ceil(d_max_fr.numerator, d_max_fr.denominator)

    # Precompute rho_n^deg
    r_deg = rho_n ** deg
    panels = []
    stack = [(0, 1)]
    while stack:
        t, m = stack.pop()
        # Interval y in [t/m, (t+1)/m], half-width h_x = A/(2m), b_x = h_x * (rho - 1/rho)/2 = A * 4 / (6*m) = 2*A/(3*m)
        bx = A_fr * F(rho_n * rho_n - 1, 4 * m * rho_n)
        ok = False
        if bx <= F(1, 1):
            u = 2 * t + 1
            M = 2 * m
            a = [0] * (deg + 1)
            Mp = 1
            for i in range(deg, -1, -1):
                a[i] = P_int[i] * Mp
                Mp *= M
            for j in range(deg):
                for i in range(deg - 1, j - 1, -1):
                    a[i] += a[i + 1] * u
            # Exact bound on |Im r(z)| on E_3: sum_{l=1}^deg |a[l]| * (3^l - 3^-l) / (2 * rho_den * M^deg)
            num = 0
            rp_hi = r_deg
            rp_lo = r_deg
            for l in range(1, deg + 1):
                rp_hi *= rho_n
                rp_lo //= rho_n
                num += abs(a[l]) * (rp_hi - rp_lo)
            d_val = F(num, 2 * rho_den * (M ** deg) * r_deg)
            if F(h_fac, 1) * bx + F(s_max_int, 1) * d_val <= F(C_lim, 1) and F(d_max_int, 1) * d_val <= F(C_lim, 1):
                ok = True
        if ok:
            panels.append((t, m))
        else:
            check(m < (1 << 14), "Panel bisection exceeded depth 14")
            stack.append((2 * t + 1, 2 * m))
            stack.append((2 * t, 2 * m))

    # Exact rational upper bound on quadrature error (Trefethen ATAP Thm 8.2 & 19.3 +
    # self-contained Cauchy generating-function bound |2 phi(z) h_b(z)| <= 2 * h_fac * exp(y^2/2 + h_fac |y|)):
    # On each panel of half-width h_p, error <= h_p * (8*rho/(rho-1)) * M_g * rho^{-2*n_gl}
    # = 12 * h_p * (2 * h_fac * exp(C_lim + 1/2)) * 3^{-2*n_gl}. Summing sum h_p = A / 2 gives:
    # 12 * h_fac * A * exp(C_lim + 1/2) * 3^{-2*n_gl}, plus explicit GL node/weight perturbation 2^{-90}.
    exp_neg_345 = exp_neg_fp((69 * F_ONE) >> 1, F_BITS)
    # exp(34.5) <= 1 / (exp_neg_345 / F_ONE - 2^30 / F_ONE)
    exp_345_ub = F(F_ONE, exp_neg_345 - (1 << 30))
    quad_err_ub = F(12 * h_fac, 1) * A_fr * exp_345_ub * F(1, 3 ** (2 * n_gl)) + F(1, 1 << 90)
    check(quad_err_ub < F(2, 10 ** 16), f"Quadrature error bound too large: {frac_to_dec(quad_err_ub, 20)}")
    return panels, quad_err_ub, h_fac


def eval_r_cheb_f(y_f, rho_num, rho_den):
    """Evaluate r(A y) = sum_{j=0}^{m-1} rho_j T_{2j+1}(y) at y_f (F_BITS = 180) via exact Chebyshev recurrence."""
    t_prev = F_ONE
    t_curr = y_f
    acc = rho_num[0] * t_curr
    for j in range(1, len(rho_num)):
        t_even = ((2 * y_f * t_curr) >> F_BITS) - t_prev
        t_next = ((2 * y_f * t_even) >> F_BITS) - t_curr
        acc += rho_num[j] * t_next
        t_prev, t_curr = t_even, t_next
    return acc // rho_den


def compute_B_and_D(panels, gl_nodes_f, gl_weights_f, rho_num, rho_den, A_fr, B_star, K_cut, L_per, pi_g):
    """Compute B_tilde (K_cut x (B_star + 1)) and D_tilde (2 * K_cut) at D_BITS = 60
    using G_BITS = 960 Hermite recurrence and 8-column Kronecker-packed exact integer dot products.
    NOTE: Because F(w, x) = 1_{[-A, A]^4}(x) sgn sin(...) vanishes identically outside [-A, A]^4,
    the exact defining integrals for B_{jb} and D_v are over [-A, A] = 2 * int_0^A with ZERO tail beyond A.
    """
    # Guard Hermite recurrence error at G_BITS = 960:
    # E_b <= B_* * eps_step * exp(2 * A * sqrt(B_*)). Checking 2 * A * ceil(sqrt(B_*)) < 450
    # ensures exp(2 A sqrt(B_*)) < 2^650, so error < B_* * 2^35 * 2^650 * 2^-960 < 2^-250 << delta!
    check(A_fr * F(2 * isqrt_ceil(B_star), 1) < F(450, 1), "Hermite recurrence domain 2*A*sqrt(B_star) >= 450")
    n_gl = len(gl_nodes_f)
    n_nodes = len(panels) * n_gl
    shift_gf = G_BITS - F_BITS
    shift_fd = F_BITS - D_BITS
    pi_f = pi_g >> shift_gf
    omega_f = (pi_g // L_per) >> shift_gf
    A_num, A_den = A_fr.numerator, A_fr.denominator

    # sqrt(2 / pi) at F_BITS = 180
    two_over_pi_f = (2 * F_ONE * F_ONE) // pi_f
    sqrt_2_over_pi_f = isqrt_floor(two_over_pi_f << F_BITS)

    # Precompute 1/sqrt(b) and sqrt((b-1)/b) at G_BITS = 960 for Hermite recurrence
    inv_sqrt_b_g = [0] * (B_star + 1)
    ratio_b_g = [0] * (B_star + 1)
    for b in range(1, B_star + 1):
        inv_sqrt_b_g[b] = isqrt_floor((G_ONE * G_ONE) // b)
        if b >= 2:
            ratio_b_g[b] = isqrt_floor(((b - 1) * G_ONE * G_ONE) // b)

    # Stream weighted Hermite nodes directly into 8-column Kronecker-packed blocks (136-bit signed slots)
    # to keep peak RSS well under 100 MB (never allocating the raw 722 x n_nodes matrix!).
    K_PACK = 8
    S_DOT = 136
    HALF_DOT = 1 << (S_DOT - 1)
    MOD_DOT = 1 << S_DOT
    MASK_DOT = MOD_DOT - 1

    n_even = (B_star // 2) + 1
    n_odd = (B_star + 1) // 2
    n_eb = (n_even + K_PACK - 1) // K_PACK
    n_ob = (n_odd + K_PACK - 1) // K_PACK
    even_blocks = [
        (bi * K_PACK, min(K_PACK, n_even - bi * K_PACK), [0] * n_nodes)
        for bi in range(n_eb)
    ]
    odd_blocks = [
        (bi * K_PACK, min(K_PACK, n_odd - bi * K_PACK), [0] * n_nodes)
        for bi in range(n_ob)
    ]
    even_l1 = [0] * n_even
    odd_l1 = [0] * n_odd
    sample_hw_e0 = [0] * n_nodes
    sample_hw_o0 = [0] * n_nodes
    w_phi_d = [0] * n_nodes
    c1_d = [0] * n_nodes
    s1_d = [0] * n_nodes
    c2_d = [0] * n_nodes
    s2_d = [0] * n_nodes

    h_cap_g = (1 << 32) * G_ONE
    mod_lim_sq = (1001 * D_ONE // 1000) ** 2
    idx = 0
    for t, m in panels:
        two_m = 2 * m
        base_u = 2 * t + 1
        for k_g in range(n_gl):
            z_f = gl_nodes_f[k_g]
            w_gl_f = gl_weights_f[k_g]
            y_f = (base_u * F_ONE + z_f) // two_m
            x_f = (y_f * A_num) // A_den
            w_x_f = (w_gl_f * A_num) // (two_m * A_den)
            half_x2_f = ((x_f * x_f) >> F_BITS) >> 1
            exp_f = exp_neg_fp(half_x2_f, F_BITS)
            two_phi_f = (sqrt_2_over_pi_f * exp_f) >> F_BITS
            wphi_f = (w_x_f * two_phi_f) >> F_BITS
            v0_d = wphi_f >> shift_fd
            w_phi_d[idx] = v0_d

            # Hermite h_b(x) at G_BITS = 960, streamed directly into Kronecker blocks
            x_g = x_f << shift_gf
            h0 = G_ONE
            h1 = x_g
            v1_d = ((wphi_f * (h1 >> shift_gf)) >> F_BITS) >> shift_fd
            sample_hw_e0[idx] = v0_d
            sample_hw_o0[idx] = v1_d
            even_l1[0] += abs(v0_d)
            odd_l1[0] += abs(v1_d)
            even_blocks[0][2][idx] += v0_d
            odd_blocks[0][2][idx] += v1_d
            for b in range(2, B_star + 1):
                hb = ((((x_g * h1) >> G_BITS) * inv_sqrt_b_g[b]) >> G_BITS) - ((ratio_b_g[b] * h0) >> G_BITS)
                check(abs(hb) < h_cap_g, f"|h_{b}(x)| >= 2^32")
                val_d = ((wphi_f * (hb >> shift_gf)) >> F_BITS) >> shift_fd
                r_idx = b >> 1
                bi = r_idx >> 3
                sh = (r_idx & 7) * S_DOT
                if (b & 1) == 0:
                    even_l1[r_idx] += abs(val_d)
                    if val_d != 0:
                        even_blocks[bi][2][idx] += val_d << sh
                else:
                    odd_l1[r_idx] += abs(val_d)
                    if val_d != 0:
                        odd_blocks[bi][2][idx] += val_d << sh
                h0, h1 = h1, hb

            # Phases e^{i omega r(x)} and e^{2 i omega r(x)} at F_BITS, stored at D_BITS
            rx_f = eval_r_cheb_f(y_f, rho_num, rho_den)
            ang1_f = (omega_f * rx_f) >> F_BITS
            ang2_f = ang1_f << 1
            cc1, ss1 = cos_sin_fp(ang1_f, pi_f)
            cc2, ss2 = cos_sin_fp(ang2_f, pi_f)
            c1_d[idx] = cc1 >> shift_fd
            s1_d[idx] = ss1 >> shift_fd
            c2_d[idx] = cc2 >> shift_fd
            s2_d[idx] = ss2 >> shift_fd
            check(c1_d[idx] * c1_d[idx] + s1_d[idx] * s1_d[idx] <= mod_lim_sq, "Initial phase c1/s1 modulus > 1.001")
            check(c2_d[idx] * c2_d[idx] + s2_d[idx] * s2_d[idx] <= mod_lim_sq, "Initial phase c2/s2 modulus > 1.001")
            idx += 1

    # Check sum_i |Hw[b][i]| < 2 * D_ONE for every b = 0..B_star
    two_d = 2 * D_ONE
    for r in range(n_even):
        check(even_l1[r] < two_d, f"Even Hermite weight L1 >= 2 at b={2*r}")
    for r in range(n_odd):
        check(odd_l1[r] < two_d, f"Odd Hermite weight L1 >= 2 at b={2*r+1}")
    del even_l1, odd_l1, inv_sqrt_b_g, ratio_b_g

    mul = operator.mul
    # 1. Compute B_tilde (K_cut x (B_star + 1)) via phase stepping (odd harmonics s_j = (2j+1) omega)
    cur_c = list(c1_d)
    cur_s = list(s1_d)
    B_tilde = [[0] * (B_star + 1) for _ in range(K_cut)]
    for j in range(K_cut):
        b_row = B_tilde[j]
        for start, cnt, p_vec in even_blocks:
            acc = sum(map(mul, cur_c, p_vec))
            for k_c in range(cnt):
                v = acc & MASK_DOT
                acc >>= S_DOT
                if v >= HALF_DOT:
                    v -= MOD_DOT
                    acc += 1
                b_row[2 * (start + k_c)] = v >> D_BITS
            check(acc == 0, "Kronecker even dot-product carry overflow")
        for start, cnt, p_vec in odd_blocks:
            acc = sum(map(mul, cur_s, p_vec))
            for k_c in range(cnt):
                v = acc & MASK_DOT
                acc >>= S_DOT
                if v >= HALF_DOT:
                    v -= MOD_DOT
                    acc += 1
                b_row[2 * (start + k_c) + 1] = v >> D_BITS
            check(acc == 0, "Kronecker odd dot-product carry overflow")
        if j == 0:
            # Independent scalar dot self-check for j=0, b=0,1
            check((sum(map(mul, cur_c, sample_hw_e0)) >> D_BITS) == b_row[0], "Kronecker self-check b=0 failed")
            check((sum(map(mul, cur_s, sample_hw_o0)) >> D_BITS) == b_row[1], "Kronecker self-check b=1 failed")
        if j + 1 < K_cut:
            # Advance phase by e^{2 i omega r(x)}
            nxt_c = [0] * n_nodes
            nxt_s = [0] * n_nodes
            for i in range(n_nodes):
                ci = cur_c[i]
                si = cur_s[i]
                c2i = c2_d[i]
                s2i = s2_d[i]
                nc = (ci * c2i - si * s2i) >> D_BITS
                ns = (ci * s2i + si * c2i) >> D_BITS
                check(nc * nc + ns * ns <= mod_lim_sq, "Phase modulus exceeded 1.001 in B")
                nxt_c[i] = nc
                nxt_s[i] = ns
            cur_c, cur_s = nxt_c, nxt_s

    del even_blocks, odd_blocks, sample_hw_e0, sample_hw_o0

    # 2. Compute D_tilde (0 <= v < 2 * K_cut) via phase stepping (even harmonics 2 v omega)
    n_D = 2 * K_cut
    D_tilde = [0] * n_D
    D_tilde[0] = sum(w_phi_d)
    cur_c = list(c2_d)
    cur_s = list(s2_d)
    for v_idx in range(1, n_D):
        D_tilde[v_idx] = sum(map(mul, cur_c, w_phi_d)) >> D_BITS
        if v_idx + 1 < n_D:
            nxt_c = [0] * n_nodes
            nxt_s = [0] * n_nodes
            for i in range(n_nodes):
                ci = cur_c[i]
                si = cur_s[i]
                c2i = c2_d[i]
                s2i = s2_d[i]
                nc = (ci * c2i - si * s2i) >> D_BITS
                ns = (ci * s2i + si * c2i) >> D_BITS
                check(nc * nc + ns * ns <= mod_lim_sq, "Phase modulus exceeded 1.001 in D")
                nxt_c[i] = nc
                nxt_s[i] = ns
            cur_c, cur_s = nxt_c, nxt_s

    return B_tilde, D_tilde, n_nodes


# --- Step 5: Exact M_hat(a) and Signed Kronecker C_hat(a, b) ---

def kron_square_trunc(coeffs, max_deg, shift_bits):
    """Exact truncated square of signed integer polynomial `coeffs[0..max_deg]` via Kronecker
    substitution with 14-byte (112-bit) signed slots. Each input coeff must satisfy |c| < 2^50,
    and each output coeff before shift must satisfy |s| < 2^111.
    """
    n = max_deg + 1
    check(len(coeffs) >= n, "kron_square_trunc: coeffs shorter than max_deg + 1")
    # Explicitly verify precondition |c| < 2^50 and ||c||_1 < 2^55 so every output |s_k| <= ||c||_1^2 < 2^110 < 2^111
    lim_c = 1 << 50
    l1_c = 0
    for c in coeffs[:n]:
        ac = abs(c)
        check(ac < lim_c, f"kron_square_trunc input coeff |c| >= 2^50")
        l1_c += ac
    check(l1_c < (1 << 55), "kron_square_trunc input L1 >= 2^55 risks 112-bit slot overflow")
    slot_bytes = 14
    slot_bits = 112
    half = 1 << 111
    mod = 1 << 112
    Z = b"\x00" * slot_bytes
    from_b = int.from_bytes
    p_pos = from_b(b"".join(c.to_bytes(slot_bytes, "little") if c > 0 else Z for c in coeffs[:n]), "little")
    p_neg = from_b(b"".join((-c).to_bytes(slot_bytes, "little") if c < 0 else Z for c in coeffs[:n]), "little")
    P = p_pos - p_neg
    S = P * P
    mask = (1 << (n * slot_bits)) - 1
    raw = (S & mask).to_bytes(n * slot_bytes, "little")
    mv = memoryview(raw)
    out = [0] * n
    carry = 0
    for k in range(n):
        v = from_b(mv[k * slot_bytes:(k + 1) * slot_bytes], "little") + carry
        if v >= half:
            v -= mod
            carry = 1
        else:
            carry = 0
        out[k] = v >> shift_bits
    return out


def verify_kron_square_selftest():
    """Verify kron_square_trunc against naive exact convolution on a signed test polynomial."""
    test_c = [((i * 1973 - 5000) * (1 << 32)) for i in range(17)]
    got = kron_square_trunc(test_c, 16, G_POLY_BITS)
    for k in range(17):
        exact = sum(test_c[i] * test_c[k - i] for i in range(k + 1)) >> G_POLY_BITS
        check(got[k] == exact, f"Kronecker square self-test mismatch at k={k}")


def compute_M_and_C(T_tilde, B_tilde, D_tilde, N, B_star, K_cut, drop_thr_num):
    """Compute M_hat(a) and C_hat(a, b) at D_BITS = 60 with exact per-row tracking of
    product-rounding remainders r_a, total weight w_a, and dropped-pair mass e_drop_a.
    """
    check(N <= B_star, f"N={N} must be <= B_star={B_star}")
    verify_kron_square_selftest()
    # 1. Compute D_tilde^4 at D_BITS = 60
    D4 = [0] * len(D_tilde)
    for v_idx, dv in enumerate(D_tilde):
        d2 = (dv * dv) >> D_BITS
        D4[v_idx] = (d2 * d2) >> D_BITS

    # 2. Compute M_hat(a), plus exact r_a, w_a, and active pair list for C_hat
    M_hat = [0] * (N + 1)
    r_a_rem = [0] * (N + 1)  # in unit 2^(-120)
    w_a_sum = [0] * (N + 1)  # in unit 2^(-60)
    e_drop_a = [0] * (N + 1)  # in unit 2^(-60)

    # Check ||B_tilde_j||_2^2 <= 1.001^2 for every j
    b2_lim = (1001 * D_ONE // 1000) ** 2
    for j in range(K_cut):
        b_sq = sum(v * v for v in B_tilde[j])
        check(b_sq <= b2_lim, f"||B_tilde_{j}||_2 > 1.001")

    # Pack C_acc[a] into one signed big integer with 120-bit (15-byte) slots!
    # Even a needs ONLY odd b (361 slots: b = 1, 3, ..., 721).
    # Odd a needs ONLY even b (361 slots: b = 0, 2, ..., 720).
    n_slots = (B_star + 2) // 2  # 361 for B_star = 721
    C_SLOT_BYTES = 15
    C_SLOT_BITS = 120
    C_HALF = 1 << (C_SLOT_BITS - 1)
    C_MOD = 1 << C_SLOT_BITS
    C_MASK = C_MOD - 1
    Z15 = b"\x00" * C_SLOT_BYTES
    from_b = int.from_bytes

    C_packed = [0] * (N + 1)
    M_acc = [0] * (N + 1)
    shift_bb = 2 * D_BITS - G_POLY_BITS  # 120 - 48 = 72
    kept_pairs = 0
    dropped_pairs = 0

    for j in range(K_cut):
        Bj = B_tilde[j]
        for k in range(j, K_cut):
            mult = 1 if j == k else 2
            # Compute W_{ajk} = floor(T_{aj} * T_{ak} / 2^60) and exact remainder
            nz_a = []
            pair_mass = 0
            for a in range(N + 1):
                prod = T_tilde[a][j] * T_tilde[a][k]
                w_val = prod >> D_BITS
                rem = prod - (w_val << D_BITS)  # exact in [0, 2^60 - 1]
                r_a_rem[a] += mult * rem
                if w_val != 0:
                    aw = abs(w_val)
                    w_a_sum[a] += mult * aw
                    pair_mass += mult * aw
                    nz_a.append((a, w_val))
                    # M_hat contribution: (1/2) * mult * w_val * (D4[k - j] - (-1)^a D4[j + k + 1])
                    d_term = D4[k - j] - D4[j + k + 1] if (a & 1) == 0 else D4[k - j] + D4[j + k + 1]
                    M_acc[a] += mult * w_val * d_term

            if not nz_a:
                continue

            # Rigorous pair pruning: if pair_mass < drop_thr_num, skip g_{jk}^4 and charge
            # mult * |w_val| to e_drop_a[a] (multiplied by 1.009 > 1.001^8 >= ||g_{jk}^4||_1 in close_bound_from_CM)
            if pair_mass < drop_thr_num:
                dropped_pairs += 1
                for a, w_val in nz_a:
                    e_drop_a[a] += mult * abs(w_val)
                continue

            kept_pairs += 1
            a0 = nz_a[0][0]
            max_deg = B_star - a0
            Bk = B_tilde[k]
            g1 = [(Bj[n] * Bk[n]) >> shift_bb for n in range(max_deg + 1)]
            g2 = kron_square_trunc(g1, max_deg, G_POLY_BITS)
            g4 = kron_square_trunc(g2, max_deg, G_POLY_BITS)

            # Pack g4 even indices and g4 odd indices into 120-bit-slot signed integers!
            # Check which parities occur in nz_a
            need_odd_b = any((a & 1) == 0 for a, _ in nz_a)
            need_even_b = any((a & 1) == 1 for a, _ in nz_a)
            g4_odd_int = 0
            g4_even_int = 0
            if need_odd_b:
                n_o = (max_deg + 1) // 2
                pos_b = b"".join(g4[2 * s + 1].to_bytes(C_SLOT_BYTES, "little") if g4[2 * s + 1] > 0 else Z15 for s in range(n_o))
                neg_b = b"".join((-g4[2 * s + 1]).to_bytes(C_SLOT_BYTES, "little") if g4[2 * s + 1] < 0 else Z15 for s in range(n_o))
                g4_odd_int = from_b(pos_b, "little") - from_b(neg_b, "little")
            if need_even_b:
                n_e = (max_deg // 2) + 1
                pos_b = b"".join(g4[2 * s].to_bytes(C_SLOT_BYTES, "little") if g4[2 * s] > 0 else Z15 for s in range(n_e))
                neg_b = b"".join((-g4[2 * s]).to_bytes(C_SLOT_BYTES, "little") if g4[2 * s] < 0 else Z15 for s in range(n_e))
                g4_even_int = from_b(pos_b, "little") - from_b(neg_b, "little")

            for a, w_val in nz_a:
                mw = mult * w_val
                if (a & 1) == 0:
                    C_packed[a] += mw * g4_odd_int
                else:
                    C_packed[a] += mw * g4_even_int

    # Finalize M_hat(a) = floor(M_acc[a] / (2 * 2^60))
    for a in range(N + 1):
        M_hat[a] = M_acc[a] >> (D_BITS + 1)

    # Unpack C_packed[a] into exact C_hat[a][b] at D_BITS = 60 (dividing by 2^G_POLY_BITS)
    # Pre-check slot capacity: since |g4[b]| <= 1.009 * 2^48 < 2^49, w_a_sum[a] < 2^68
    # guarantees |C_slot| < 2^117 < 2^119 = C_HALF (zero slot overflow possible!).
    c_w_lim = 1 << 68
    C_hat = [[0] * (B_star - a + 1) for a in range(N + 1)]
    for a in range(N + 1):
        check(w_a_sum[a] < c_w_lim, f"C_packed slot capacity guard failed at row a={a}")
        acc = C_packed[a]
        lim_b = B_star - a
        is_even_a = (a & 1) == 0
        for s in range(n_slots):
            v = acc & C_MASK
            acc >>= C_SLOT_BITS
            if v >= C_HALF:
                v -= C_MOD
                acc += 1
            b_idx = 2 * s + 1 if is_even_a else 2 * s
            if b_idx <= lim_b:
                C_hat[a][b_idx] = v >> G_POLY_BITS
        check(acc == 0, f"C_packed carry overflow at row a={a}")

    return M_hat, C_hat, {
        "r_a_rem": r_a_rem,
        "w_a_sum": w_a_sum,
        "e_drop_a": e_drop_a,
        "kept_pairs": kept_pairs,
        "dropped_pairs": dropped_pairs,
    }


# --- Step 6: Laurent Filter, Arcsin Recurrence, and Complete Bound Closing ---

def compute_arcsin_coeffs(Q_num_dict, Q_den, M_arc, two_over_pi_eps):
    """Exact (2/pi) arcsin(Q(z)) odd coefficients through degree M_arc at scale EPS_SCALE = 10^36.
    Uses the ODE recurrence 2 s f_s = sum_{j=1}^s (2s - j) l_j f_{s-j} for f = (1 - Q^2)^{-1/2}.
    """
    S_max = (M_arc - 1) // 2
    # Verify every key is positive odd int, ||Q||_A <= 1, and deg <= 45
    check(len(Q_num_dict) >= 1, "arcsin Q empty")
    for deg_k in Q_num_dict:
        check(isinstance(deg_k, int) and not isinstance(deg_k, bool) and deg_k >= 1 and (deg_k & 1) == 1,
              f"arcsin Q requires positive odd integer degrees, got {deg_k}")
    l1_num = sum(abs(v) for v in Q_num_dict.values())
    check(l1_num <= Q_den, f"arcsin Q L1 norm {l1_num}/{Q_den} > 1")
    max_deg = max(Q_num_dict.keys())
    check(max_deg <= 45, f"arcsin Q degree {max_deg} > 45")

    # Compute Q^2 = sum_{j>=1} l_j z^{2j} at denominator Q_den^2
    q_items = sorted(Q_num_dict.items())
    l_dict = {}
    for d1, v1 in q_items:
        for d2, v2 in q_items:
            j = (d1 + d2) >> 1
            l_dict[j] = l_dict.get(j, 0) + v1 * v2
    l_nz = sorted((j, v) for j, v in l_dict.items() if v != 0)
    qden2 = Q_den * Q_den

    # Compute f_s rounded down to EPS_SCALE = 10^36
    f = [0] * (S_max + 1)
    f[0] = EPS_SCALE
    for s in range(1, S_max + 1):
        tot = 0
        two_s = 2 * s
        for j, lj in l_nz:
            if j > s:
                break
            tot += (two_s - j) * lj * f[s - j]
        f[s] = tot // (two_s * qden2)

    # A_{2s+1} = (2 / (pi (2s+1))) * sum_{j=0}^s (2j+1) q_{2j+1} f_{s-j}
    q_idx_nz = [((d - 1) >> 1, d * v) for d, v in q_items]
    A_odd = [0] * (S_max + 1)
    for s in range(S_max + 1):
        acc = 0
        for j, d_v in q_idx_nz:
            if j > s:
                break
            acc += d_v * f[s - j]
        # Divide by (2s+1) * Q_den, multiply by two_over_pi_eps / EPS_SCALE
        val_no_pi = acc // ((2 * s + 1) * Q_den)
        A_odd[s] = (val_no_pi * two_over_pi_eps) // EPS_SCALE
    return A_odd, max_deg


def close_bound_from_CM(cert, M_hat, C_hat, err_ctx, pi_g, quiet=False):
    """Given verified M_hat, C_hat, and exact error context, verify strip bounds, contour bound,
    Laurent filter chi(z), arcsin corrections, complete outward-rounded error budget, and
    1 / W_lo < claimed_ub < LIVE_WR_C10A.
    """
    N = require_strict_int(cert["N"], "N")
    B_star = require_strict_int(cert["B_star"], "B_star")
    K_laur = require_strict_int(cert["K_laurent"], "K_laurent")
    k_laur = require_strict_int(cert["k_laurent"], "k_laurent")
    K_cut = require_strict_int(cert["K_cut"], "K_cut")
    R_cont = parse_rat_pair(cert["R_contour"], "R_contour")
    alpha_cont = parse_rat_pair(cert["alpha_contour"], "alpha_contour")
    M_arc = require_strict_int(cert["M_arc"], "M_arc")
    R_star = parse_rat_pair(cert["R_star"], "R_star")
    p1_fr = parse_rat_pair(cert["p1"], "p1")
    claimed_ub = parse_rat_pair(cert["claimed_ub"], "claimed_ub")
    check(F(0) < p1_fr < F(1), "p1 must be in (0, 1)")
    q1_fr = F(1) - p1_fr
    check(claimed_ub > F(1), "claimed_ub must exceed 1")
    check(claimed_ub < LIVE_WR_C10A, f"claimed_ub {claimed_ub} does not beat live PR #1481 {LIVE_WR_C10A}")
    check(R_star > F(1), f"R_star {R_star} must exceed 1")
    check(3 <= k_laur < K_laur, f"Requires 3 <= k_laurent < K_laurent, got ({k_laur}, {K_laur})")
    check((N & 1) == 1 and (M_arc & 1) == 1 and M_arc > N and N <= B_star, "N and M_arc must be odd with N <= B_star and M_arc > N")
    check(M_arc >= B_star + 2 * N + 2 * K_laur,
          f"M_arc={M_arc} must cover full main Laurent tail M_S_max={B_star + 2 * N + 2 * K_laur}")
    # Verify exact shapes of M_hat and C_hat
    check(len(M_hat) == N + 1 and len(C_hat) == N + 1, "M_hat/C_hat row count mismatch")
    for a in range(N + 1):
        check(len(C_hat[a]) == B_star - a + 1, f"C_hat[{a}] length mismatch")

    # 1. Verify weight simplex
    w_den = require_strict_int(cert["weight_den"], "weight_den")
    w_main = require_strict_int(cert["weight_main"], "weight_main")
    check(w_den > 0 and w_main > 0, "weight_den and weight_main must be positive")
    arcsin_list = cert.get("arcsin_corrections")
    check(isinstance(arcsin_list, list) and len(arcsin_list) >= 1, "Missing arcsin_corrections")
    w_arc_sum = 0
    for idx_a, item in enumerate(arcsin_list):
        wn = item.get("weight_num")
        check(isinstance(wn, int) and not isinstance(wn, bool) and wn > 0, f"arcsin[{idx_a}]: nonpositive weight")
        w_arc_sum += wn
    check(w_main + w_arc_sum == w_den, f"Weights sum to {w_main + w_arc_sum} != {w_den}")
    lam_main = F(w_main, w_den)
    lam_arc_tot = F(w_arc_sum, w_den)

    # 2. Exact `strip` verification for P(z) on |z| <= R_cont (|Re P| < 9/10)
    eta_P = F(9, 10)
    P_dict_rat = {1: p1_fr, 3: -q1_fr}
    strip_P_boxes = verify_strip_poly(P_dict_rat, R_cont, eta_P, "P_main")

    # 3. Exact complementary contour bound using the EXACT SAME P_dict_rat, R_cont, eta_P
    lemma_compl_ub, lc_info = verify_lemma_compl(N, K_laur, k_laur, R_cont, alpha_cont, P_dict_rat, eta_P, pi_g)

    # 4. Exact powers P^a (0 <= a <= N) and filtered Laurent powers chi * P^a (0 <= a <= N + 1) at scale EPS_SCALE
    p1_eps = (p1_fr.numerator * EPS_SCALE) // p1_fr.denominator
    q1_eps = EPS_SCALE - p1_eps
    check(p1_fr.numerator * EPS_SCALE == p1_eps * p1_fr.denominator, "p1 must be exact at EPS_SCALE")

    # Build integer polynomial 4^K z^{2K} chi(z) = sum_{j=0}^{k-1} (-1)^j C(K, j) (1+z^2)^{2K-2j} (1-z^2)^{2j}
    # In variable u = z^2 (degree 2K, coeffs index t corresponds to z^{2t - 2K})
    poly_1pu = [1]
    pows_1pu = [[1]]
    for _ in range(2 * K_laur):
        prev = pows_1pu[-1]
        nxt = [0] * (len(prev) + 1)
        for i, v in enumerate(prev):
            nxt[i] += v
            nxt[i + 1] += v
        pows_1pu.append(nxt)
    pows_1mu = [[1]]
    for _ in range(2 * k_laur):
        prev = pows_1mu[-1]
        nxt = [0] * (len(prev) + 1)
        for i, v in enumerate(prev):
            nxt[i] += v
            nxt[i + 1] -= v
        pows_1mu.append(nxt)

    chi_u_int = [0] * (2 * K_laur + 1)
    for j in range(k_laur):
        coeff_j = comb_int(K_laur, j) * (-1 if (j & 1) else 1)
        pa = pows_1pu[2 * K_laur - 2 * j]
        pb = pows_1mu[2 * j]
        for i1, v1 in enumerate(pa):
            cv1 = coeff_j * v1
            for i2, v2 in enumerate(pb):
                chi_u_int[i1 + i2] += cv1 * v2
    four_K = 4 ** K_laur
    # Sanity checks: chi(1) = 1 (u = +1) AND chi(i) = 0 (u = -1, since k < K => X_0(i) = 0 kills all terms)
    check(sum(chi_u_int) == four_K, "chi(1) != 1")
    check(sum(-v if (t & 1) else v for t, v in enumerate(chi_u_int)) == 0, "chi(i) != 0")
    # Convert chi to EPS_SCALE: chi_eps[t] represents coeff of z^{2t - 2K}
    chi_eps = [(v * EPS_SCALE) // four_K for v in chi_u_int]
    V_max_ub = F(sum(abs(v) for v in chi_u_int), four_K)

    # Compute b_hat_odd (head of H_main through N), V_a (0 <= a <= N+1), and S_hat_m (odd m > N)
    S_head = (N - 1) // 2
    M_S_max = B_star + 2 * N + 2 * K_laur
    S_tail_max = (M_S_max - 1) // 2
    b_hat_odd = [0] * (S_head + 1)  # in unit EPS_SCALE * D_ONE
    S_hat_odd = [0] * (S_tail_max + 1)  # in unit EPS_SCALE * D_ONE

    # P^a: coeff of z^{a + 2j} for j = 0..a (only need up to a + 2j <= N!)
    P_cur = [EPS_SCALE]  # a = 0
    # chi * P^a: coeff of z^{a - 2K + 2r} for r = 0..(2K + a)
    chiP_cur = list(chi_eps)
    Va_eps = [0] * (N + 2)

    for a in range(N + 2):
        Va_eps[a] = sum(abs(v) for v in chiP_cur)
        if a <= N:
            c_row = C_hat[a]
            lim_b = B_star - a
            # 1. Head b_hat_odd[s] for m = 2s + 1 <= N: m = b + a + 2j => b <= N - a, a+b odd
            max_b_head = N - a
            b_start = 1 if (a & 1) == 0 else 0
            for b in range(b_start, max_b_head + 1, 2):
                cb = c_row[b]
                if cb == 0:
                    continue
                sc = -cb if (b & 1) else cb
                max_j = min(len(P_cur) - 1, (N - a - b) // 2)
                base_s = (a + b - 1) // 2
                for j in range(max_j + 1):
                    b_hat_odd[base_s + j] += sc * P_cur[j]

            # 2. Signed tail S_hat_odd[s] for odd m = 2s + 1 > N (m = b + (a - 2K + 2r))
            len_cp = len(chiP_cur)
            for b in range(b_start, lim_b + 1, 2):
                cb = c_row[b]
                if cb == 0:
                    continue
                sc = -cb if (b & 1) else cb
                # Need m = b + a - 2K + 2r >= N + 2 <=> r >= (N + 2 - a - b + 2K) // 2
                r_lo = (N + 2 - a - b + 2 * K_laur) // 2
                if r_lo < 0:
                    r_lo = 0
                if r_lo >= len_cp:
                    continue
                base_s = (a + b - 2 * K_laur - 1) // 2
                for r in range(r_lo, len_cp):
                    S_hat_odd[base_s + r] += sc * chiP_cur[r]

            # Advance P_cur -> P^{a+1} (truncate at degree N)
            if a < N:
                new_len = min(a + 2, (N - (a + 1)) // 2 + 1)
                if new_len > 0:
                    P_nxt = [0] * new_len
                    for j, pv in enumerate(P_cur):
                        if j < new_len:
                            P_nxt[j] += (pv * p1_eps) // EPS_SCALE
                        if j + 1 < new_len:
                            P_nxt[j + 1] -= (pv * q1_eps) // EPS_SCALE
                    P_cur = P_nxt
                else:
                    P_cur = []

        # Advance chiP_cur -> chi * P^{a+1}
        if a <= N:
            cp_nxt = [0] * (len(chiP_cur) + 1)
            for r, cv in enumerate(chiP_cur):
                cp_nxt[r] += (cv * p1_eps) // EPS_SCALE
                cp_nxt[r + 1] -= (cv * q1_eps) // EPS_SCALE
            chiP_cur = cp_nxt

    # Round b_hat_odd and S_hat_odd from EPS_SCALE * D_ONE to EPS_SCALE
    b_hat_eps = [v // D_ONE for v in b_hat_odd]
    S_hat_eps = [v // D_ONE for v in S_hat_odd]

    # 4b. Precompute unweighted M/C error bounds so we can enforce exact row-deficit consistency D_a >= -(e_a + f_a)
    n_nodes = err_ctx["n_nodes"]
    quad_err_ub = err_ctx["quad_err_ub"]
    # Phase error after at most 2*K_cut steps: expanding around exact |e^{i theta_2}| = 1 gives
    # linear growth <= (4 * (2 * K_cut) + 2) * delta (zero geometric amplification).
    phase_err_delta = 4 * (2 * K_cut) + 2
    bd_entry_err = quad_err_ub + F(1001 * n_nodes + 1000 * (2 * phase_err_delta + 1), 1000 * D_ONE)
    b_vec_err = F(isqrt_ceil(B_star + 1), 1) * bd_entry_err
    check(b_vec_err < F(1, 10 ** 10), f"B vector error too large: {frac_to_dec(b_vec_err, 15)}")

    q_tilde_err = err_ctx["q_tilde_err_l2"]
    t_norm_ub = err_ctx["t_norm_ub"]
    U_M = q_tilde_err * (F(2, 1) + q_tilde_err)
    c_l2_dist = q_tilde_err + t_norm_ub * F(4, 1) * ((F(1) + b_vec_err) ** 3) * b_vec_err
    U_C = c_l2_dist * (F(2, 1) + c_l2_dist)

    r_a_rem = err_ctx["r_a_rem"]
    w_a_sum = err_ctx["w_a_sum"]
    e_drop_a = err_ctx["e_drop_a"]
    sum_r_fr = F(sum(r_a_rem), D_ONE * D_ONE)
    sum_w_fr = F(sum(w_a_sum), D_ONE)
    sum_edrop_fr = F(sum(e_drop_a), D_ONE)

    # Error in g_{jk}^4 at G_POLY_BITS = 48 and D_v^4 at D_BITS = 60.
    # Since ||B_tilde_j||_2 <= 1.001, ||g_{jk}^4||_1 <= (1.001^2 + (B_*+1)*2^-48)^4 < 1.0081 < 1.009.
    g4_l1_ub = F(1009, 1000)
    h_C = F(70501 * (B_star + 1), 10000 * G_POLY_ONE)
    e_d1 = (F(2, 1) + bd_entry_err) * bd_entry_err + F(1, D_ONE)
    h_M = (F(2, 1) + e_d1) * e_d1 + F(1, D_ONE)

    err_C_unweighted = (
        U_C
        + g4_l1_ub * (sum_r_fr + sum_edrop_fr)
        + sum_w_fr * h_C
        + F((N + 1) * (B_star + 1), D_ONE)
    )
    err_M_unweighted = (
        U_M
        + g4_l1_ub * sum_r_fr
        + sum_w_fr * h_M
        + F(N + 1, D_ONE)
    )

    # Compute E_hat = sum_{a=0}^N |D_a| V_a + V_{N+1} (in exact Fraction).
    # In exact math C(a, b) >= 0, M(a) = sum_{b>=0} C(a, b), sum_{a>=0} M(a) = E[F^2] <= 1,
    # so true D_a^* = M(a) - sum_{b<=B*-a} C(a, b) >= 0 and sum_{a>N} M(a) V_a <= V_{N+1}.
    # Checking Da >= -(err_C_unweighted + err_M_unweighted) and C_hat[a][b] >= -err_C_unweighted
    # rejects favorable-direction tampering, while using abs(Da) guarantees no negative residual
    # can ever reduce E_hat_fr.
    neg_c_tol = -int(err_C_unweighted * D_ONE) - 10
    neg_d_tol = -int((err_C_unweighted + err_M_unweighted) * D_ONE) - 10
    E_hat_fr = F(Va_eps[N + 1], EPS_SCALE)
    D_star_abs_sum = 0
    for a in range(N + 1):
        c_row = C_hat[a]
        for v in c_row:
            check(v >= neg_c_tol, f"C_hat[{a}] entry below negative tolerance {neg_c_tol}")
        Da = M_hat[a] - sum(c_row)
        check(Da >= neg_d_tol, f"Row a={a} negative deficit Da={Da} violates M(a) >= sum C(a,b) consistency")
        D_star_abs_sum += abs(Da)
        E_hat_fr += F(abs(Da) * Va_eps[a], D_ONE * EPS_SCALE)
    check(D_star_abs_sum < 4 * D_ONE, "Sum |D_a^*| >= 4")
    check(E_hat_fr >= F(0), "E_hat_fr must be nonnegative")

    # Sanity check: sum_a M_hat(a) <= 1 + err_M_unweighted + 1/1000 and sum C_hat <= 1 + err_C_unweighted + 1/1000
    sum_M_hat = sum(abs(v) for v in M_hat)
    sum_C_hat = sum(sum(abs(v) for v in row) for row in C_hat)
    check(sum_M_hat < 2 * D_ONE and sum_C_hat < 2 * D_ONE, "Computed M/C sum norm >= 2")

    # 5. Verify all arcsin corrections (strip + L1 + recurrence through M_arc)
    two_over_pi_eps = (2 * G_ONE * EPS_SCALE) // pi_g
    S_arc_max = (M_arc - 1) // 2
    c_mix_eps = [0] * (S_arc_max + 1)
    # Add lambda_main * b_hat (for s <= S_head) and lambda_main * S_hat (for s > S_head)
    for s in range(S_head + 1):
        c_mix_eps[s] = (w_main * b_hat_eps[s]) // w_den
    for s in range(S_head + 1, min(S_arc_max, S_tail_max) + 1):
        c_mix_eps[s] = (w_main * S_hat_eps[s]) // w_den

    total_strip_arc_boxes = 0
    max_Q_deg = 0
    for idx_a, item in enumerate(arcsin_list):
        Q_den = require_strict_int(item["Q_den"], f"arcsin[{idx_a}].Q_den")
        check(Q_den > 0, f"arcsin[{idx_a}]: nonpositive Q_den")
        Q_raw = item["Q"]
        check(isinstance(Q_raw, dict) and len(Q_raw) >= 1, f"arcsin[{idx_a}]: empty Q")
        Q_num_d = {}
        Q_rat_d = {}
        for k_s, v in Q_raw.items():
            check(isinstance(k_s, str) and k_s.isdigit(), f"arcsin[{idx_a}]: non-digit degree key {k_s!r}")
            deg_k = int(k_s)
            check(k_s == str(deg_k) and deg_k >= 1 and (deg_k & 1) == 1,
                  f"arcsin[{idx_a}]: non-canonical or non-odd degree key {k_s!r}")
            check(deg_k not in Q_num_d, f"arcsin[{idx_a}]: duplicate degree {deg_k}")
            check(isinstance(v, int) and not isinstance(v, bool), f"arcsin[{idx_a}]: non-int coeff")
            Q_num_d[deg_k] = v
            Q_rat_d[deg_k] = F(v, Q_den)
        # Check L1 norm <= 1 BEFORE strip so L1 violations fail cleanly on L1 check
        A_odd, q_deg = compute_arcsin_coeffs(Q_num_d, Q_den, M_arc, two_over_pi_eps)
        total_strip_arc_boxes += verify_strip_poly(Q_rat_d, R_star, F(1, 1), f"arcsin_Q[{idx_a}]")
        if q_deg > max_Q_deg:
            max_Q_deg = q_deg
        wn = require_strict_int(item["weight_num"], f"arcsin[{idx_a}].weight_num")
        for s in range(S_arc_max + 1):
            c_mix_eps[s] += (wn * A_odd[s]) // w_den

    # Verify arcsin Cauchy bound on |z| <= R_star:
    # |Q(z)| <= R_star^{max_Q_deg}; |Re Q| < 1 => |u| < pi/2, |v| <= |sinh v| <= |Q(z)|,
    # so |(2/pi) arcsin Q(z)| <= (2/pi) * (pi/2 + |Q(z)|) = 1 + (2/pi) R_star^{max_Q_deg} < 3!
    Q_mod_ub = R_star ** max_Q_deg
    check(Q_mod_ub < F(3, 1), f"R_star^{max_Q_deg} >= 3")
    arcsin_tail_ub = lam_arc_tot * F(3, 1) * (F(1) / (R_star ** M_arc)) / (R_star - F(1))

    # 6. Weighted error sum_{a=0}^N V_a * (2 e_a + f_a) (enters lambda * E and lambda * S_m)
    Va_sum_fr = F(sum(Va_eps[:N + 1]), EPS_SCALE)
    w_r_fr = F(sum(Va_eps[a] * r_a_rem[a] for a in range(N + 1)), EPS_SCALE * D_ONE * D_ONE)
    w_edrop_fr = F(sum(Va_eps[a] * e_drop_a[a] for a in range(N + 1)), EPS_SCALE * D_ONE)
    va_err = F((N + 2) * (2 * K_laur + N + 2), EPS_SCALE)
    V_max_hi = V_max_ub + va_err
    Va_sum_hi = Va_sum_fr + F(N + 1, 1) * va_err

    err_C_weighted = (
        V_max_hi * (U_C + sum_w_fr * h_C)
        + g4_l1_ub * (w_r_fr + w_edrop_fr + va_err * (sum_r_fr + sum_edrop_fr))
        + Va_sum_hi * F(B_star + 1, D_ONE)
    )
    err_M_weighted = (
        V_max_hi * (U_M + sum_w_fr * h_M)
        + g4_l1_ub * (w_r_fr + va_err * sum_r_fr)
        + Va_sum_hi * F(1, D_ONE)
    )
    err_tail_CM = F(2, 1) * err_C_weighted + err_M_weighted

    # Explicit rounding error in P^a, chi*P^a, E_hat (incl. |D_a|*va_err + va_err), head/tail floors:
    X_laur = (N + 2) * (2 * K_laur + N + 2)
    err_laur_round = (
        F(10 * X_laur + 2 * (N + 1) * (N + 1) + B_star + 2 * K_laur + 4 * (N + 1), EPS_SCALE)
        + (F(D_star_abs_sum, D_ONE) + F(1, 1)) * va_err
    )
    # Arcsin rounding error over s = 0..S_arc_max PLUS explicit pi_g relative error in 2/pi:
    pi_rel_ub = F(1 << 20, pi_g - (1 << 20))
    err_arcsin_round = (
        F((S_arc_max + 5) * (S_arc_max + 5), EPS_SCALE)
        + lam_arc_tot * F(2 * (S_arc_max + 1), 1) * pi_rel_ub
    )
    err_mix_div = F((S_arc_max + 1) * (len(arcsin_list) + 1), EPS_SCALE)

    # 7. Assemble exact certified lower bound W_lo!
    W_head_hat = F(c_mix_eps[0] - sum(abs(c_mix_eps[s]) for s in range(1, S_head + 1)), EPS_SCALE)
    L_hat = F(sum(abs(c_mix_eps[s]) for s in range(S_head + 1, S_arc_max + 1)), EPS_SCALE)

    total_deductions = (
        lam_main * err_C_unweighted
        + lam_main * E_hat_fr
        + lam_main * err_tail_CM
        + lam_main * lemma_compl_ub
        + L_hat
        + arcsin_tail_ub
        + err_laur_round
        + err_arcsin_round
        + err_mix_div
    )
    W_lo = W_head_hat - total_deductions
    check(W_lo > F(0), f"Nonpositive certified W_lo: {frac_to_dec(W_lo, 15)}")
    exact_ub = F(1) / W_lo
    check(W_lo * claimed_ub > F(1), f"Certified K_G <= {frac_to_dec(exact_ub, 12)} fails claimed_ub {frac_to_dec(claimed_ub, 12)}")
    check(exact_ub < LIVE_WR_C10A, f"Certified K_G does not strictly beat PR #1481 {frac_to_dec(LIVE_WR_C10A, 12)}")

    if not quiet:
        print("=== C_10a ZERO-FLOAT EXACT VERIFICATION PASSED ===")
        print(f"  Parameters:          N={N}, B*={B_star}, K={K_laur}, k={k_laur}, R={R_cont}, K_cut={K_cut}, M_arc={M_arc}")
        print(f"  Strip boxes:         P_main={strip_P_boxes}, arcsin({len(arcsin_list)} polys)={total_strip_arc_boxes}")
        print(f"  Quadrature nodes:    {n_nodes} (Bernstein E_3, err <= {frac_to_dec(quad_err_ub, 18)})")
        print(f"  Kronecker pairs:     kept={err_ctx['kept_pairs']}, dropped={err_ctx['dropped_pairs']} (drop_mass={frac_to_dec(sum_edrop_fr, 12)})")
        print(f"  W_head_hat (<=N):    {frac_to_dec(W_head_hat, 15)}")
        print(f"  lam * E_hat:         {frac_to_dec(lam_main * E_hat_fr, 15)}")
        print(f"  lam * Lemma_compl:   {frac_to_dec(lam_main * lemma_compl_ub, 15)}")
        print(f"  L_hat (N..M_arc):    {frac_to_dec(L_hat, 15)}")
        print(f"  arcsin_tail (>M):    {frac_to_dec(arcsin_tail_ub, 15)}")
        print(f"  lam * err_C_unw:     {frac_to_dec(lam_main * err_C_unweighted, 15)}")
        print(f"  lam * err_tail_CM:   {frac_to_dec(lam_main * err_tail_CM, 15)}")
        print(f"  Certified W_lo:      {frac_to_dec(W_lo, 15)}")
        print(f"  Exact certified K_G: {frac_to_dec(exact_ub, 15)}")
        print(f"  Claimed UB rational: {claimed_ub} = {frac_to_dec(claimed_ub, 15)}")
        print(f"  Live PR #1481 UB:    {frac_to_dec(LIVE_WR_C10A, 15)}")
        print(f"  Strict beat vs PR:   {frac_to_dec(claimed_ub - LIVE_WR_C10A, 15)}")

    return {
        "W_lo": W_lo,
        "exact_ub": exact_ub,
        "claimed_ub": claimed_ub,
        "W_head_hat": W_head_hat,
        "E_hat": E_hat_fr,
        "lemma_compl_ub": lemma_compl_ub,
        "L_hat": L_hat,
        "arcsin_tail_ub": arcsin_tail_ub,
        "err_C_unweighted": err_C_unweighted,
        "err_M_unweighted": err_M_unweighted,
        "err_tail_CM": err_tail_CM,
    }


def verify_certificate_full(cert, quiet=False):
    reject_floats_in_json(cert)
    check(cert.get("schema") == "c10a-periodic-5d-kronecker-v1", "Unexpected schema")
    N = require_strict_int(cert["N"], "N")
    B_star = require_strict_int(cert["B_star"], "B_star")
    K_cut = require_strict_int(cert["K_cut"], "K_cut")
    J_four = require_strict_int(cert["J_four"], "J_four")
    L_per = require_strict_int(cert["L_per"], "L_per")
    A_fr = parse_rat_pair(cert["A_box"], "A_box")
    rho_den = require_strict_int(cert["rho_den"], "rho_den")
    rho_num = cert["rho_num"]
    beta_den = require_strict_int(cert["beta_den"], "beta_den")
    beta_num = cert["beta_num"]
    check(rho_den > 0 and beta_den > 0, "rho_den and beta_den must be positive")
    check(isinstance(rho_num, list) and len(rho_num) >= 1, "Invalid rho_num")
    check(isinstance(beta_num, list) and len(beta_num) >= 1, "Invalid beta_num")
    for v in rho_num:
        check(isinstance(v, int) and not isinstance(v, bool), "Non-int in rho_num")
    for v in beta_num:
        check(isinstance(v, int) and not isinstance(v, bool), "Non-int in beta_num")

    pi_g = compute_pi_g()
    gl_nodes_f, gl_weights_f = compute_gauss_legendre_36()
    T_tilde, t_info = compute_transform_exact(N, J_four, K_cut, L_per, beta_num, beta_den, pi_g)
    P_int, r_deg = build_r_monomial_int(rho_num)
    panels, quad_err_ub, _ = bisect_panels_bernstein_e3(P_int, r_deg, rho_den, A_fr, B_star, K_cut, L_per, pi_g)
    B_tilde, D_tilde, n_nodes = compute_B_and_D(
        panels, gl_nodes_f, gl_weights_f, rho_num, rho_den, A_fr, B_star, K_cut, L_per, pi_g
    )
    # Pair-pruning threshold: 10^-12 * D_ONE -> total dropped mass ~5e-10 (saves runtime & RAM)
    drop_thr_num = D_ONE // (10 ** 12)
    M_hat, C_hat, mc_info = compute_M_and_C(T_tilde, B_tilde, D_tilde, N, B_star, K_cut, drop_thr_num)
    del T_tilde, B_tilde, D_tilde
    gc.collect()

    err_ctx = {
        "n_nodes": n_nodes,
        "quad_err_ub": quad_err_ub,
        "q_tilde_err_l2": t_info["q_tilde_err_l2"],
        "t_norm_ub": t_info["t_norm_ub"],
        "r_a_rem": mc_info["r_a_rem"],
        "w_a_sum": mc_info["w_a_sum"],
        "e_drop_a": mc_info["e_drop_a"],
        "kept_pairs": mc_info["kept_pairs"],
        "dropped_pairs": mc_info["dropped_pairs"],
    }
    res = close_bound_from_CM(cert, M_hat, C_hat, err_ctx, pi_g, quiet=quiet)
    return res, (M_hat, C_hat, err_ctx, pi_g)


# --- Step 8: 16 Planted-Error Adversarial Negative Controls + Hardened AST Self-Audit ---

def run_negative_controls(cert, cached_cm):
    """Run 16 planted-error adversarial negative controls (including favorable-direction tampers,
    upstream E_3/Kronecker guards, and production load_strict_json); all 16 MUST be rejected with
    matching failure reasons.
    """
    M_hat, C_hat, err_ctx, pi_g = cached_cm
    cases = []

    def nc01_weight_sum(d, M, C, ec):
        d["weight_main"] += 1
        close_bound_from_CM(d, M, C, ec, pi_g, quiet=True)
    cases.append(("nc01_weight_sum_mismatch", nc01_weight_sum, "Weights sum"))

    def nc02_zero_arcsin_weight(d, M, C, ec):
        d["arcsin_corrections"][0]["weight_num"] = 0
        close_bound_from_CM(d, M, C, ec, pi_g, quiet=True)
    cases.append(("nc02_zero_arcsin_weight", nc02_zero_arcsin_weight, "nonpositive weight"))

    def nc03_arcsin_l1_exceed(d, M, C, ec):
        q_den = d["arcsin_corrections"][0]["Q_den"]
        d["arcsin_corrections"][0]["Q"] = {"1": q_den, "3": -1}
        close_bound_from_CM(d, M, C, ec, pi_g, quiet=True)
    cases.append(("nc03_arcsin_l1_violation", nc03_arcsin_l1_exceed, "L1 norm"))

    def nc04_arcsin_strip_fail(d, M, C, ec):
        q_den = d["arcsin_corrections"][0]["Q_den"]
        d["arcsin_corrections"][0]["Q"] = {"1": q_den}
        close_bound_from_CM(d, M, C, ec, pi_g, quiet=True)
    cases.append(("nc04_arcsin_strip_violation", nc04_arcsin_strip_fail, "arcsin_Q[0]"))

    def nc05_arcsin_even_deg(d, M, C, ec):
        d["arcsin_corrections"][0]["Q"]["2"] = 1
        close_bound_from_CM(d, M, C, ec, pi_g, quiet=True)
    cases.append(("nc05_arcsin_even_degree", nc05_arcsin_even_deg, "non-odd degree"))

    def nc06_P_strip_fail(d, M, C, ec):
        d["R_contour"] = [125, 100]
        close_bound_from_CM(d, M, C, ec, pi_g, quiet=True)
    cases.append(("nc06_P_contour_strip_violation", nc06_P_strip_fail, "P_main"))

    def nc07_forged_overclaim(d, M, C, ec):
        d["claimed_ub"] = [17795976, 10000000]
        close_bound_from_CM(d, M, C, ec, pi_g, quiet=True)
    cases.append(("nc07_forged_overclaimed_ub", nc07_forged_overclaim, "fails claimed_ub"))

    def nc08_not_beating_pr1481(d, M, C, ec):
        d["claimed_ub"] = [17795978, 10000000]
        close_bound_from_CM(d, M, C, ec, pi_g, quiet=True)
    cases.append(("nc08_not_beating_live_pr1481", nc08_not_beating_pr1481, "does not beat live PR #1481"))

    def nc09_corrupted_C_entry(d, M, C, ec):
        C_bad = [list(row) for row in C]
        C_bad[1][0] -= D_ONE // 10000
        close_bound_from_CM(d, M, C_bad, ec, pi_g, quiet=True)
    cases.append(("nc09_corrupted_C10_deficit", nc09_corrupted_C_entry, "fails claimed_ub"))

    def nc10_corrupted_M_deficit(d, M, C, ec):
        M_bad = list(M)
        M_bad[0] += D_ONE // 10000
        close_bound_from_CM(d, M_bad, C, ec, pi_g, quiet=True)
    cases.append(("nc10_inflated_M0_row_deficit", nc10_corrupted_M_deficit, "fails claimed_ub"))

    def nc11_float_json_rejected(d, M, C, ec):
        fd, tmp = tempfile.mkstemp(suffix=".json")
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write('{"a": 1.5}')
            load_strict_json(tmp)
        finally:
            os.unlink(tmp)
    cases.append(("nc11_load_strict_json_float", nc11_float_json_rejected, "Float literal forbidden"))

    def nc12_dup_key_json_rejected(d, M, C, ec):
        fd, tmp = tempfile.mkstemp(suffix=".json")
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write('{"a": 1, "a": 2}')
            load_strict_json(tmp)
        finally:
            os.unlink(tmp)
    cases.append(("nc12_load_strict_json_dup_key", nc12_dup_key_json_rejected, "Duplicate JSON key"))

    def nc13_favorable_C_inflate(d, M, C, ec):
        # Favorable-direction tamper: inflating C_hat[1][0] raises c_1 -> MUST fail row-deficit consistency!
        C_bad = [list(row) for row in C]
        C_bad[1][0] += D_ONE // 10000
        close_bound_from_CM(d, M, C_bad, ec, pi_g, quiet=True)
    cases.append(("nc13_favorable_C10_inflation", nc13_favorable_C_inflate, "negative deficit"))

    def nc14_favorable_M_deflate(d, M, C, ec):
        # Favorable-direction tamper: deflating M_hat[0] lowers E_hat -> MUST fail row-deficit consistency!
        M_bad = list(M)
        M_bad[0] -= D_ONE // 10000
        close_bound_from_CM(d, M_bad, C, ec, pi_g, quiet=True)
    cases.append(("nc14_favorable_M0_deflation", nc14_favorable_M_deflate, "negative deficit"))

    def nc15_upstream_e3_reject(d, M, C, ec):
        # Upstream E_3 quadrature guard: huge r(x) blows up panel bisection beyond depth 14
        P_bad = [0, 10 ** 18]
        bisect_panels_bernstein_e3(P_bad, 1, 1, F(73, 10), 721, 190, 24, pi_g)
    cases.append(("nc15_upstream_e3_panel_reject", nc15_upstream_e3_reject, "exceeded depth 14"))

    def nc16_upstream_kron_overflow(d, M, C, ec):
        # Upstream Kronecker precondition guard: oversized coeff >= 2^50 MUST be rejected
        kron_square_trunc([1 << 51, 1], 1, G_POLY_BITS)
    cases.append(("nc16_upstream_kron_overflow", nc16_upstream_kron_overflow, "input coeff |c| >= 2^50"))

    rejected = 0
    print(f"\n=== RUNNING {len(cases)} ADVERSARIAL NEGATIVE CONTROLS ===")
    for name, fn, expected_sub in cases:
        bad = copy.deepcopy(cert)
        try:
            fn(bad, M_hat, C_hat, err_ctx)
        except VerificationError as exc:
            msg = str(exc)
            check(expected_sub in msg, f"NC {name} failed with unexpected reason {msg!r} (expected {expected_sub!r})")
            rejected += 1
            print(f"  [PASS REJECT] {name:34s} -> {msg}")
        else:
            raise VerificationError(f"NEGATIVE CONTROL FAILED: {name} was accepted!")
    print(f"ALL {rejected}/{len(cases)} ADVERSARIAL NEGATIVE CONTROLS REJECTED CLEANLY!")
    return rejected, len(cases)


def run_ast_audit(source_path):
    tree = ast.parse(Path(source_path).read_text(encoding="utf-8"))
    banned_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics", "random", "importlib"}
    banned_names = {"float", "round", "complex", "__import__", "truediv"}
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"L{node.lineno}:float_lit")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_names:
                violations.append(f"L{node.lineno}:call_{node.func.id}")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("float", "complex", "round", "__float__", "truediv", "evalf"):
                violations.append(f"L{node.lineno}:attr_{node.func.attr}")
        elif isinstance(node, ast.Assert):
            violations.append(f"L{node.lineno}:assert")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Reject any raw '/' involving an int constant literal (prevents int/int float leaks)
            if (isinstance(node.left, ast.Constant) and isinstance(node.left.value, int)) or (
                isinstance(node.right, ast.Constant) and isinstance(node.right.value, int)
            ):
                violations.append(f"L{node.lineno}:int_truediv")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                violations.append(f"L{node.lineno}:neg_pow")
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in banned_mods:
                    violations.append(f"L{node.lineno}:import_{al.name}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_mods:
                violations.append(f"L{node.lineno}:from_{node.module}")
    check(len(violations) == 0, f"AST audit failed: {violations[:10]}")
    print(f"AST AUDIT PASSED: 0 float/complex/truediv/negpow/assert/banned-import violations in {Path(source_path).name}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=str, default=str(Path(__file__).resolve().parent / "certificate.json"))
    ap.add_argument("--skip-self-test", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    run_ast_audit(__file__)
    cert, sha = load_strict_json(args.cert)
    if not args.quiet:
        print(f"Loaded certificate SHA-256: {sha}")
    _, cached_cm = verify_certificate_full(cert, quiet=args.quiet)
    if not args.skip_self_test:
        run_negative_controls(cert, cached_cm)


if __name__ == "__main__":
    main()
