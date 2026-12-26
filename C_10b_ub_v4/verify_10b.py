#!/usr/bin/env python3
"""Standalone pure-Python-stdlib ZERO-FLOAT, ZERO-ASSERT verifier for Constant 10b
(Complex Grothendieck Constant K_G^C Upper Bound).

Verifies an exact rational certificate (`cert_c10b_v3.json`) from first principles using ONLY
Python standard library exact integers, `fractions.Fraction`, and outward-rounded dyadic
2^112 fixed-point interval arithmetic (ZERO float literals, ZERO float calls, ZERO `assert`
statements so `-O` cannot disable any check, compatible with `python3 -B -O -I -S`).

Mathematical checks performed from first principles:
  1. Exact Machin-formula dyadic enclosure of pi and sqrt(pi) to 2^-112 precision.
  2. Exact weight simplex check: strictly positive integers summing to weight_den.
  3. For every `RealRho` branch P(s) = sum c_k s^k:
       - Exact rational L1 norm check sum |c_k| <= 1.
       - Exact outward-rounded series q_n(P) = sum_{m=0}^n alpha_m [s^{n-m}] P(s)^{2m+1}.
       - Exact Cauchy circle cover over theta in [0, pi] at |s| = R_rad > 1 proving
         dist(1, [0, s*P(s)^2]) >= d_seg > 0 uniformly, yielding rigorous infinite tail
         sum_{n>=R} |q_n(P)| <= (pi/4) * M_P / (sqrt(d_seg) * R_rad^{R-1} * (R_rad - 1)).
  4. For every `SmoothZeroQuad` branch (F, G) with dyadic exponents lam_k and powers p in {0..3}:
       - Exact orthogonality at infinity Re(cf[0] * conj(cg[0])) = 0 (identically killing
         the slow O(1/n^2) unitSign tail).
       - Exact unconditional disk proof |F(sqrt(t))|^2 <= 1 and |G(sqrt(t))|^2 <= 1 for ALL
         t in [0, inf): analytic monotone tail on [T_cut, inf) (requiring T_cut > (p_max+1/2)/lam_min)
         plus adaptive exact dyadic interval bisection covering [0, T_cut].
       - Exact closed-form Laguerre-Gaussian series q_n = (n+1) Re(psi_n(F) conj(psi_n(G))).
       - Exact closed-form rational infinite geometric tail sum_{n>=R} |q_n| via the exact
         Eulerian recurrence for sum_{n>=R} n^d r^n (ZERO truncation!).
  5. Outward-rounded total margin M_lo = Q_0^lo - sum_{n=1}^{R-1} |Q_n|^hi - sum_i w_i T_i^hi > 0,
     verifying 1 / M_lo < claimed_upper_bound < 1404896966811419 / 10^15 ([Du2026-10b-v2]).
  6. 10/10 planted-error adversarial negative controls + AST zero-float/zero-assert self-audit.

Usage:
    python3 -B -O -I -S verify_c10b_v3.py --cert cert_c10b_v3.json --self-test --ast-audit
"""
import argparse
import ast
import copy
import hashlib
import json
import os
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path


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


def comb_int(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den

PREC = 112
ONE = 1 << PREC
PR1482_C10B = F(140489643, 10 ** 8)
LIVE_WR_C10B = F(140489640, 10 ** 8)


class VerificationError(Exception):
    """Raised whenever any exact mathematical, structural, or policy check fails."""


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


def _reject_json_float(s):
    raise VerificationError(f"Float literal forbidden in exact JSON: {s!r}")


def _reject_json_const(s):
    raise VerificationError(f"Non-finite constant forbidden in exact JSON: {s!r}")


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError(f"Duplicate JSON key forbidden: {k!r}")
        out[k] = v
    return out


def load_strict_json(path_obj):
    raw = Path(path_obj).read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    try:
        obj = json.loads(
            raw.decode("utf-8"),
            parse_float=_reject_json_float,
            parse_constant=_reject_json_const,
            object_pairs_hook=_reject_dup_keys,
        )
    except VerificationError:
        raise
    except Exception as exc:
        raise VerificationError(f"Invalid JSON input: {exc}")
    reject_floats_in_json(obj)
    return obj, sha


def parse_exact_rat(obj, label):
    if isinstance(obj, int) and not isinstance(obj, bool):
        return F(obj, 1)
    if isinstance(obj, str):
        s = obj.strip()
        check(bool(s), f"{label}: empty rational string")
        check("." not in s and "e" not in s and "E" not in s, f"{label}: float syntax forbidden: {s}")
        if "/" in s:
            parts = s.split("/")
            check(len(parts) == 2, f"{label}: malformed fraction: {s}")
            num = int(parts[0])
            den = int(parts[1])
            check(den > 0, f"{label}: nonpositive denominator: {s}")
            return F(num, den)
        return F(int(s), 1)
    raise VerificationError(f"{label}: expected exact integer or rational string, got {type(obj).__name__}")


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
    raise VerificationError(f"Non-exact JSON value at {path}: type={type(obj).__name__}")


def frac_to_dec(x, digits=15):
    neg = x < 0
    if neg:
        x = -x
    sc = 10 ** digits
    v = (x.numerator * sc) // x.denominator
    w, fr = divmod(v, sc)
    return f"{'-' if neg else ''}{w}.{fr:0{digits}d}"


# --- Exact outward-rounded dyadic 2^PREC interval arithmetic (ZERO floats) ---

def div_floor(a, b):
    check(b > 0, "div_floor requires b > 0")
    return a // b


def div_ceil(a, b):
    check(b > 0, "div_ceil requires b > 0")
    return -((-a) // b)


def iv_from_frac(q):
    num = q.numerator << PREC
    den = q.denominator
    return (num // den, -((-num) // den))


def iv_from_int(n):
    v = n << PREC
    return (v, v)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    lo = min(p0, p1, p2, p3)
    hi = max(p0, p1, p2, p3)
    return (lo >> PREC, -((-hi) >> PREC))


def iv_sqr(a):
    if a[0] >= 0:
        return ((a[0] * a[0]) >> PREC, -((-(a[1] * a[1])) >> PREC))
    if a[1] <= 0:
        return ((a[1] * a[1]) >> PREC, -((-(a[0] * a[0])) >> PREC))
    m = max(-a[0], a[1])
    return (0, -((-(m * m)) >> PREC))


def iv_div(a, b):
    if b[0] > 0:
        p0 = div_floor(a[0] << PREC, b[0])
        p1 = div_floor(a[0] << PREC, b[1])
        p2 = div_floor(a[1] << PREC, b[0])
        p3 = div_floor(a[1] << PREC, b[1])
        q0 = div_ceil(a[0] << PREC, b[0])
        q1 = div_ceil(a[0] << PREC, b[1])
        q2 = div_ceil(a[1] << PREC, b[0])
        q3 = div_ceil(a[1] << PREC, b[1])
        return (min(p0, p1, p2, p3), max(q0, q1, q2, q3))
    if b[1] < 0:
        return iv_div(iv_neg(a), iv_neg(b))
    raise VerificationError("Interval division by interval containing zero")


def iv_sqrt(a):
    check(a[0] >= 0, "iv_sqrt requires nonnegative lower bound")
    lo = isqrt_floor(a[0] << PREC)
    hi_sq = a[1] << PREC
    hi = isqrt_floor(hi_sq)
    if hi * hi < hi_sq:
        hi += 1
    return (lo, hi)


def iv_abs_hi(a):
    return max(abs(a[0]), abs(a[1]))


def iv_pow_nat(a, k):
    if k == 0:
        return (ONE, ONE)
    if k == 1:
        return a
    res = (ONE, ONE)
    base = a
    e = k
    while e > 0:
        if e & 1:
            res = iv_mul(res, base)
        e >>= 1
        if e > 0:
            base = iv_sqr(base)
    return res


def civ_add(z1, z2):
    return (iv_add(z1[0], z2[0]), iv_add(z1[1], z2[1]))


def civ_mul(z1, z2):
    re = iv_sub(iv_mul(z1[0], z2[0]), iv_mul(z1[1], z2[1]))
    im = iv_add(iv_mul(z1[0], z2[1]), iv_mul(z1[1], z2[0]))
    return (re, im)


def civ_sqr(z):
    re = iv_sub(iv_sqr(z[0]), iv_sqr(z[1]))
    im_raw = iv_mul(z[0], z[1])
    im = (im_raw[0] << 1, im_raw[1] << 1)
    return (re, im)


def civ_abs_sq(z):
    return iv_add(iv_sqr(z[0]), iv_sqr(z[1]))


# --- Elementary transcendental enclosures (Machin pi, exp(-y), cos/sin) ---

def atan_inv_int_iv(m, pairs):
    """Exact alternating-series bracket for arctan(1/m), integer m >= 5."""
    ext = PREC + 24
    lo = 0
    hi = 0
    p = m
    m2 = m * m
    for k in range(2 * pairs):
        term_den = (2 * k + 1) * p
        if (k & 1) == 0:
            # + term: floor for lo, ceil for hi
            lo += (1 << ext) // term_den
            hi += -((-(1 << ext)) // term_den)
        else:
            lo -= -((-(1 << ext)) // term_den)
            hi -= (1 << ext) // term_den
        p *= m2
    # Next term (k = 2*pairs, even, positive) upper bounds truncation error:
    rem_den = (4 * pairs + 1) * p
    hi += -((-(1 << ext)) // rem_den)
    return (lo >> 24, -((-hi) >> 24))


def compute_pi_and_sqrt_pi():
    a5 = atan_inv_int_iv(5, 36)
    a239 = atan_inv_int_iv(239, 14)
    # pi = 16*atan(1/5) - 4*atan(1/239)
    pi_lo = (16 * a5[0]) - (4 * a239[1])
    pi_hi = (16 * a5[1]) - (4 * a239[0])
    pi_iv = (pi_lo, pi_hi)
    # Sanity cross-check against known exact rational brackets 355/113 > pi > 3141592653589793/10^15
    check(pi_lo * 1000000000000000 > 3141592653589793 * ONE, "Machin pi lower sanity failed")
    check(pi_hi * 1000000000000000 < 3141592653589794 * ONE, "Machin pi upper sanity failed")
    return pi_iv, iv_sqrt(pi_iv)


def exp_neg_point_iv(y_val):
    """Exact dyadic enclosure for exp(-y_val / 2^PREC) for integer y_val >= 0."""
    check(y_val >= 0, "exp_neg_point_iv requires y >= 0")
    if y_val == 0:
        return (ONE, ONE)
    # Halve until u <= 1/2 (so alternating series u^k/k! decreases monotonically)
    k_halve = 0
    u_lo = y_val
    u_hi = y_val
    while u_hi > (ONE >> 1):
        u_lo = u_lo >> 1
        u_hi = (u_hi + 1) >> 1
        k_halve += 1
    # Evaluate alternating series at u_lo (upper bound on exp(-u)) and u_hi (lower bound on exp(-u))
    # For single exact point u in [0, 1/2]: exp(-u) is decreasing in u.
    # sum_{j=0}^{2M-1} (-1)^j u^j / j! < exp(-u) < sum_{j=0}^{2M} (-1)^j u^j / j!
    M = 22
    ext = PREC + 24

    def eval_exp_neg_small(u_int):
        # Returns (lo, hi) at 2^PREC for exp(-u_int / 2^PREC), 0 <= u_int <= ONE//2
        s_lo = 1 << ext
        s_hi = 1 << ext
        t_lo = 1 << ext
        t_hi = 1 << ext
        for j in range(1, 2 * M + 1):
            # next term magnitude = prev * u_int / (j * ONE)
            den = j << PREC
            t_lo = (t_lo * u_int) // den
            t_hi = -((-(t_hi * u_int)) // den)
            if (j & 1) == 1:
                s_lo -= t_hi
                s_hi -= t_lo
            else:
                s_lo += t_lo
                s_hi += t_hi
        # After even j = 2*M, true value lies below s_hi and above s_lo - next_term
        next_hi = -((-(t_hi * u_int)) // ((2 * M + 1) << PREC))
        s_lo -= next_hi
        if s_lo < 0:
            s_lo = 0
        return (s_lo >> 24, -((-s_hi) >> 24))

    # Since u_lo <= true u <= u_hi and exp(-u) is decreasing:
    lo_u = eval_exp_neg_small(u_hi)[0]
    hi_u = eval_exp_neg_small(u_lo)[1]
    res = (lo_u, hi_u)
    for _ in range(k_halve):
        res = iv_sqr(res)
    return res


def exp_neg_iv(y_iv):
    """Exact enclosure for exp(-y) over y in [y_iv[0], y_iv[1]] with y_iv[0] >= 0."""
    check(y_iv[0] >= 0, "exp_neg_iv requires y >= 0")
    lo = exp_neg_point_iv(y_iv[1])[0]
    hi = exp_neg_point_iv(y_iv[0])[1]
    return (lo, hi)


def cos_sin_point_first_quad(x_int):
    """Exact dyadic enclosures (cos(x), sin(x)) for 0 <= x = x_int / 2^PREC <= pi/2 + 1/100."""
    check(x_int >= 0, "cos_sin_point_first_quad requires x >= 0")
    # Alternating Taylor series valid for x <= 2 (since x^2 / (k*(k-1)) < 1 for k >= 3)
    ext = PREC + 24
    c_lo = 1 << ext
    c_hi = 1 << ext
    s_lo = x_int << 24
    s_hi = x_int << 24
    t_c_lo = 1 << ext
    t_c_hi = 1 << ext
    t_s_lo = x_int << 24
    t_s_hi = x_int << 24
    x2 = x_int * x_int
    M = 20
    for k in range(1, 2 * M + 1):
        # cos term: multiply by x^2 / ((2k-1)*(2k) * ONE^2)
        dc = ((2 * k - 1) * (2 * k)) << (2 * PREC)
        t_c_lo = (t_c_lo * x2) // dc
        t_c_hi = -((-(t_c_hi * x2)) // dc)
        # sin term: multiply by x^2 / ((2k)*(2k+1) * ONE^2)
        ds = ((2 * k) * (2 * k + 1)) << (2 * PREC)
        t_s_lo = (t_s_lo * x2) // ds
        t_s_hi = -((-(t_s_hi * x2)) // ds)
        if (k & 1) == 1:
            c_lo -= t_c_hi
            c_hi -= t_c_lo
            s_lo -= t_s_hi
            s_hi -= t_s_lo
        else:
            c_lo += t_c_lo
            c_hi += t_c_hi
            s_lo += t_s_lo
            s_hi += t_s_hi
    # At k = 2*M (even), next term (2*M+1, odd, negative) bounds lower remainder:
    dc_next = ((4 * M + 1) * (4 * M + 2)) << (2 * PREC)
    ds_next = ((4 * M + 2) * (4 * M + 3)) << (2 * PREC)
    c_lo -= -((-(t_c_hi * x2)) // dc_next)
    s_lo -= -((-(t_s_hi * x2)) // ds_next)
    return ((c_lo >> 24, -((-c_hi) >> 24)), (s_lo >> 24, -((-s_hi) >> 24)))


def cos_sin_iv_half_circle(a_iv, b_iv, pi_iv):
    """Exact (cos, sin) enclosures on theta in [a_iv, b_iv] subset [0, pi].
    Assumes either b_iv <= pi/2 (quadrant 1) or a_iv >= pi/2 (quadrant 2).
    """
    half_pi_lo = pi_iv[0] >> 1
    half_pi_hi = (pi_iv[1] + 1) >> 1
    if b_iv[1] <= half_pi_lo:
        # Quadrant 1: cos decreasing, sin increasing
        c_a, s_a = cos_sin_point_first_quad(a_iv[0])
        c_b, s_b = cos_sin_point_first_quad(b_iv[1])
        return ((c_b[0], c_a[1]), (s_a[0], s_b[1]))
    if a_iv[0] >= half_pi_hi:
        # Quadrant 2: theta = pi - phi, phi in [pi - b, pi - a] subset [0, pi/2]
        phi_lo = max(0, pi_iv[0] - b_iv[1])
        phi_hi = pi_iv[1] - a_iv[0]
        c_lo, s_lo = cos_sin_point_first_quad(phi_lo)
        c_hi, s_hi = cos_sin_point_first_quad(phi_hi)
        # cos(theta) = -cos(phi) in [-c_lo[1], -c_hi[0]]; sin(theta) = sin(phi) in [s_lo[0], s_hi[1]]
        return ((-c_lo[1], -c_hi[0]), (s_lo[0], s_hi[1]))
    raise VerificationError("Angle interval crosses pi/2; split evenly at pi/2")


# --- Exact rational series coefficients for Haagerup alpha_n and SmoothZeroQuad psi_p ---

def haagerup_alpha_rat(R):
    """Exact rational tilde_alpha_n such that alpha_n = pi * tilde_alpha_n."""
    # alpha_0 = pi/4, alpha_{n+1} / alpha_n = ((2n+1)/(2n+2))^2 * (n+1)/(n+2)
    out = [F(1, 4)]
    cur = F(1, 4)
    for n in range(R - 1):
        cur = cur * F((2 * n + 1) * (2 * n + 1) * (n + 1), (2 * n + 2) * (2 * n + 2) * (n + 2))
        out.append(cur)
    return out


def psi_const_rat(R):
    """Exact rational tilde_psi_n such that psi_n(1) = sqrt(pi) * tilde_psi_n."""
    out = [F(1, 2)]
    cur = F(1, 2)
    for n in range(R - 1):
        cur = cur * F(2 * n + 1, 2 * (n + 2))
        out.append(cur)
    return out


def psi_basis_rat(lam, p, R):
    """Exact rational vector psi_n(u * t^p * exp(-lam * t)) for n = 0..R-1."""
    r = lam / (F(1) + lam)
    inv = F(1) / (F(1) + lam)
    out = [F(0)] * R
    if p == 0:
        inv2 = inv * inv
        rp = F(1)
        for n in range(R):
            out[n] = rp * inv2
            rp *= r
    elif p == 1:
        inv3 = inv ** 3
        inv4 = inv3 * inv
        out[0] = F(2) * inv3
        rp = F(1)
        for n in range(1, R):
            out[n] = (F(2) * lam - F(n)) * rp * inv4
            rp *= r
    elif p == 2:
        inv4 = inv ** 4
        inv5 = inv4 * inv
        inv6 = inv5 * inv
        out[0] = F(6) * inv4
        if R > 1:
            out[1] = (F(6) * lam - F(6)) * inv5
        rp = F(1)
        lam2 = lam * lam
        for n in range(2, R):
            out[n] = (F(6) * lam2 - F(6 * n) * lam + F(n * (n - 1))) * rp * inv6
            rp *= r
    elif p == 3:
        inv5 = inv ** 5
        inv6 = inv5 * inv
        inv7 = inv6 * inv
        inv8 = inv7 * inv
        out[0] = F(24) * inv5
        if R > 1:
            out[1] = (F(24) * lam - F(36)) * inv6
        if R > 2:
            out[2] = (F(24) * lam * lam - F(72) * lam + F(24)) * inv7
        rp = F(1)
        lam2 = lam * lam
        lam3 = lam2 * lam
        for n in range(3, R):
            poly = (
                F(24) * lam3
                - F(36 * n) * lam2
                + F(12 * n * (n - 1)) * lam
                - F(n * (n - 1) * (n - 2))
            )
            out[n] = poly * rp * inv8
            rp *= r
    else:
        raise VerificationError(f"Unsupported SmoothZeroQuad power p={p}")
    return out


def geom_moment_tail_rat(R, r, d_max):
    """Exact rational closed-form sums S_d(R, r) = sum_{n=R}^inf n^d * r^n for d = 0..d_max."""
    check(F(0) < r < F(1), f"Geometric ratio out of (0,1): {r}")
    one_m_r = F(1) - r
    r_R = r ** R
    S = [r_R / one_m_r]
    for d in range(1, d_max + 1):
        acc = F(R ** d) * r_R
        for j in range(d):
            acc += r * F(comb_int(d, j)) * S[j]
        S.append(acc / one_m_r)
    return S


# --- Branch verifiers ---

def build_cauchy_trig_table(n_seg, pi_iv):
    """Precompute exact midpoint (cos(th_0), sin(th_0)) enclosures and half-width delta_hi
    for [0, pi] split into n_seg equal segments. By the Mean Value Theorem (|d/dth cos(k*th)| <= k),
    for all th in [th_0 - delta, th_0 + delta]: Re/Im(e^{i*k*th}) in Re/Im(e^{i*k*th_0}) +- k*delta.
    """
    half = n_seg // 2
    # Half-width upper bound: delta_hi >= pi / (2 * n_seg)
    delta_hi = -((-pi_iv[1]) // (2 * n_seg)) + 2
    table = []
    for i in range(n_seg):
        # Midpoint theta_0 = (2*i + 1) * pi / (2 * n_seg)
        # Note: since n_seg is even, (2*i+1)/(2*n_seg) is STRICTLY != 1/2 for every i!
        m_num = 2 * i + 1
        m_den = 2 * n_seg
        th_lo = (m_num * pi_iv[0]) // m_den
        th_hi = -((-(m_num * pi_iv[1])) // m_den)
        c_iv, s_iv = cos_sin_iv_half_circle((th_lo, th_lo), (th_hi, th_hi), pi_iv)
        table.append((c_iv, s_iv))
    return table, delta_hi


def verify_real_rho_branch(br, R, alpha_iv, pi_iv, idx_b, trig_cache=None):
    """Verify a RealRho branch: exact L1<=1, outward-rounded q_0..q_{R-1}, rigorous Cauchy tail."""
    P_raw = br.get("P")
    check(isinstance(P_raw, dict) and len(P_raw) > 0, f"branch {idx_b}: missing P dict")
    P_map = {}
    l1 = F(0)
    for k_str, v_raw in P_raw.items():
        k = int(k_str)
        check(k >= 0 and str(k) == str(k_str), f"branch {idx_b}: invalid exponent key {k_str}")
        v = parse_exact_rat(v_raw, f"branch {idx_b} P[{k}]")
        if v != 0:
            P_map[k] = v
            l1 += abs(v)
    check(len(P_map) > 0, f"branch {idx_b}: zero polynomial")
    check(l1 <= F(1), f"branch {idx_b}: ||P||_1 = {l1} > 1 violates Hilbert tensor contraction")

    # 1. Compute outward-rounded q_n = sum_{m=0}^n alpha_m * [s^{n-m}] P(s)^{2m+1}
    #    up to branch-specific cutoff R_b <= R (for n >= R_b, |q_n| enters the rigorous Cauchy tail).
    R_b = int(br.get("R_branch", R))
    check(60 <= R_b <= R, f"branch {idx_b}: R_branch={R_b} out of [60, {R}]")
    P_terms = [(k, iv_from_frac(v)) for k, v in sorted(P_map.items())]
    P2 = [(0, 0)] * R_b
    for k1, v1 in P_terms:
        for k2, v2 in P_terms:
            k = k1 + k2
            if k < R_b:
                P2[k] = iv_add(P2[k], iv_mul(v1, v2))
    P2_nz = [(k, iv[0], iv[1]) for k, iv in enumerate(P2) if iv != (0, 0)]
    max_k2 = P2_nz[-1][0] if P2_nz else 0

    cur_lo = [0] * R_b
    cur_hi = [0] * R_b
    max_deg = 0
    for k, (v_lo, v_hi) in P_terms:
        if k < R_b:
            cur_lo[k] = v_lo
            cur_hi[k] = v_hi
            if k > max_deg:
                max_deg = k

    q_lo = [0] * R
    q_hi = [0] * R
    prec_shift = PREC
    for m in range(R_b):
        am_lo, am_hi = alpha_iv[m]
        lim = R_b - m
        hi_j = max_deg + 1 if max_deg + 1 < lim else lim
        for j in range(hi_j):
            c_lo = cur_lo[j]
            c_hi = cur_hi[j]
            if c_lo == 0 and c_hi == 0:
                continue
            # am >= 0 always (alpha_m > 0)!
            if c_lo >= 0:
                p_lo = (am_lo * c_lo) >> prec_shift
                p_hi = -((-(am_hi * c_hi)) >> prec_shift)
            elif c_hi <= 0:
                p_lo = (am_hi * c_lo) >> prec_shift
                p_hi = -((-(am_lo * c_hi)) >> prec_shift)
            else:
                p_lo = (am_hi * c_lo) >> prec_shift
                p_hi = -((-(am_hi * c_hi)) >> prec_shift)
            mj = m + j
            q_lo[mj] += p_lo
            q_hi[mj] += p_hi
        if m + 1 < R_b:
            nxt_lim = R_b - m - 1
            nxt_lo = [0] * nxt_lim
            nxt_hi = [0] * nxt_lim
            j_end = max_deg + 1 if max_deg + 1 < nxt_lim else nxt_lim
            new_max = 0
            for j in range(j_end):
                c_lo = cur_lo[j]
                c_hi = cur_hi[j]
                if c_lo == 0 and c_hi == 0:
                    continue
                for k2, b_lo, b_hi in P2_nz:
                    jj = j + k2
                    if jj >= nxt_lim:
                        break
                    p1 = c_lo * b_lo
                    p2 = c_lo * b_hi
                    p3 = c_hi * b_lo
                    p4 = c_hi * b_hi
                    lo_v = p1 if p1 < p2 else p2
                    if p3 < lo_v:
                        lo_v = p3
                    if p4 < lo_v:
                        lo_v = p4
                    hi_v = p1 if p1 > p2 else p2
                    if p3 > hi_v:
                        hi_v = p3
                    if p4 > hi_v:
                        hi_v = p4
                    nxt_lo[jj] += lo_v >> prec_shift
                    nxt_hi[jj] += -((-hi_v) >> prec_shift)
                    if jj > new_max:
                        new_max = jj
            cur_lo = nxt_lo
            cur_hi = nxt_hi
            max_deg = new_max
    q_iv = list(zip(q_lo, q_hi))

    # 2. Rigorous Cauchy tail bound on |s| = R_rad > 1
    R_rad_q = parse_exact_rat(br.get("cauchy_R"), f"branch {idx_b} cauchy_R")
    check(R_rad_q > F(1), f"branch {idx_b}: cauchy_R must exceed 1")
    n_seg = int(br.get("cauchy_segments", 256))
    check(n_seg >= 32 and (n_seg % 2) == 0, f"branch {idx_b}: cauchy_segments must be even >= 32")

    if trig_cache is not None and n_seg in trig_cache:
        trig_table, delta_hi = trig_cache[n_seg]
    else:
        trig_table, delta_hi = build_cauchy_trig_table(n_seg, pi_iv)
        if trig_cache is not None:
            trig_cache[n_seg] = (trig_table, delta_hi)

    R_iv = iv_from_frac(R_rad_q)
    R_pows = {k: iv_pow_nat(R_iv, k) for k in P_map}
    M_P_q = sum(abs(v) * (R_rad_q ** k) for k, v in P_map.items())
    d_seg_min = ONE
    for i, (c0_iv, s0_iv) in enumerate(trig_table):
        # e^{i*theta} on segment: point value +- delta_hi
        e1_pt = (c0_iv, s0_iv)
        e1_box = ((max(-ONE, c0_iv[0] - delta_hi), min(ONE, c0_iv[1] + delta_hi)),
                  (max(-ONE, s0_iv[0] - delta_hi), min(ONE, s0_iv[1] + delta_hi)))
        s_pt = (iv_mul(R_iv, e1_box[0]), iv_mul(R_iv, e1_box[1]))
        # Point powers e^{i*k*theta_0} (zero interval bloat!), then pad +- k*delta_hi by MVT!
        e_cache = {0: ((ONE, ONE), (0, 0)), 1: e1_pt}
        def e_pow_pt(kk):
            if kk in e_cache:
                return e_cache[kk]
            half_p = e_pow_pt(kk >> 1)
            sq = civ_sqr(half_p)
            res = sq if (kk & 1) == 0 else civ_mul(sq, e1_pt)
            e_cache[kk] = res
            return res

        P_val = ((0, 0), (0, 0))
        for k, v_iv in P_terms:
            rv = iv_mul(v_iv, R_pows[k])
            ep0 = e_pow_pt(k)
            pad = k * delta_hi
            ep_re = (max(-ONE, ep0[0][0] - pad), min(ONE, ep0[0][1] + pad))
            ep_im = (max(-ONE, ep0[1][0] - pad), min(ONE, ep0[1][1] + pad))
            P_val = civ_add(P_val, (iv_mul(rv, ep_re), iv_mul(rv, ep_im)))
        z_val = civ_mul(s_pt, civ_sqr(P_val))
        x_iv, y_iv = z_val
        lb1 = 0
        if x_iv[1] <= 0:
            lb1 = ONE
        elif x_iv[1] < ONE:
            lb1 = ONE - x_iv[1]
        lb2 = 0
        y_abs_lo = 0
        if y_iv[0] > 0:
            y_abs_lo = y_iv[0]
        elif y_iv[1] < 0:
            y_abs_lo = -y_iv[1]
        if y_abs_lo > 0:
            z_abs_hi = iv_sqrt(civ_abs_sq(z_val))[1]
            if z_abs_hi > 0:
                lb2 = (y_abs_lo << PREC) // z_abs_hi
        d_box = max(lb1, lb2)
        check(d_box > 0, f"branch {idx_b}: Cauchy circle intersects [1, inf) at segment {i}")
        if d_box < d_seg_min:
            d_seg_min = d_box

    sqrt_d_lo = iv_sqrt((d_seg_min, d_seg_min))[0]
    check(sqrt_d_lo > 0, f"branch {idx_b}: zero sqrt(d_seg)")
    pi_hi_q = F(pi_iv[1], ONE)
    sqrt_d_q = F(sqrt_d_lo, ONE)
    tail_q = (pi_hi_q / F(4)) * M_P_q / (sqrt_d_q * (R_rad_q ** (R_b - 1)) * (R_rad_q - F(1)))
    tail_hi = iv_from_frac(tail_q)[1]
    return q_iv, tail_hi, {"d_seg_lo": F(d_seg_min, ONE), "tail_q": tail_q}


def verify_smooth_zeroquad_branch(br, R, psi_const_q, sqrt_pi_iv, idx_b):
    """Verify a SmoothZeroQuad branch: orthogonality, unconditional |F|,|G|<=1 on [0,inf), exact q_n & infinite tail."""
    lams_raw = br.get("lams")
    powers_raw = br.get("powers")
    check(isinstance(lams_raw, list) and len(lams_raw) >= 1, f"branch {idx_b}: missing lams")
    check(isinstance(powers_raw, list) and len(powers_raw) >= 1, f"branch {idx_b}: missing powers")
    lams = [parse_exact_rat(x, f"branch {idx_b} lam") for x in lams_raw]
    for lv in lams:
        check(lv > F(0), f"branch {idx_b}: nonpositive lambda {lv}")
    powers = [int(p) for p in powers_raw]
    for p in powers:
        check(p in (0, 1, 2, 3), f"branch {idx_b}: unsupported power {p}")
    nb = 1 + len(lams) * len(powers)

    cf_re = [parse_exact_rat(x, f"branch {idx_b} cf_re[{i}]") for i, x in enumerate(br["cf_re"])]
    cf_im = [parse_exact_rat(x, f"branch {idx_b} cf_im[{i}]") for i, x in enumerate(br["cf_im"])]
    cg_re = [parse_exact_rat(x, f"branch {idx_b} cg_re[{i}]") for i, x in enumerate(br["cg_re"])]
    cg_im = [parse_exact_rat(x, f"branch {idx_b} cg_im[{i}]") for i, x in enumerate(br["cg_im"])]
    check(len(cf_re) == nb and len(cf_im) == nb and len(cg_re) == nb and len(cg_im) == nb, f"branch {idx_b}: basis length mismatch")

    # 1. EXACT orthogonality at infinity: Re(cf[0] * conj(cg[0])) = cf_re[0]*cg_re[0] + cf_im[0]*cg_im[0] == 0
    ortho = cf_re[0] * cg_re[0] + cf_im[0] * cg_im[0]
    check(ortho == F(0), f"branch {idx_b}: SmoothZeroQuad orthogonality violated: Re(cf0*conj(cg0))={ortho} != 0")

    # 2. Unconditional disk bound |F(sqrt(t))|^2 <= 1 and |G(sqrt(t))|^2 <= 1 for ALL t in [0, inf)
    # 2a. Infinite tail [T_cut, inf) using strict monotonicity of t^{p+1/2} exp(-lam*t) for t > (p+1/2)/lam
    T_cut_q = parse_exact_rat(br.get("t_cut", "400"), f"branch {idx_b} t_cut")
    lam_min = min(lams)
    p_max = max(powers)
    peak_t = F(2 * p_max + 1, 2) / lam_min
    check(T_cut_q > peak_t, f"branch {idx_b}: t_cut={T_cut_q} not strictly past peak {peak_t}")
    T_cut_iv = iv_from_frac(T_cut_q)
    sqrt_T_hi = iv_sqrt(T_cut_iv)[1]

    c0_f_abs_hi = iv_sqrt(iv_add(iv_sqr(iv_from_frac(cf_re[0])), iv_sqr(iv_from_frac(cf_im[0]))))[1]
    c0_g_abs_hi = iv_sqrt(iv_add(iv_sqr(iv_from_frac(cg_re[0])), iv_sqr(iv_from_frac(cg_im[0]))))[1]
    tail_f_hi = c0_f_abs_hi
    tail_g_hi = c0_g_abs_hi
    idx = 1
    for lv in lams:
        exp_hi = exp_neg_iv(iv_mul(iv_from_frac(lv), T_cut_iv))[1]
        for p in powers:
            tp_hi = iv_pow_nat(T_cut_iv, p)[1]
            # Upper bound on t^{p+1/2} exp(-lam*t) at T_cut
            b_hi = iv_mul((0, sqrt_T_hi), iv_mul((0, tp_hi), (0, exp_hi)))[1]
            af_hi = iv_sqrt(iv_add(iv_sqr(iv_from_frac(cf_re[idx])), iv_sqr(iv_from_frac(cf_im[idx]))))[1]
            ag_hi = iv_sqrt(iv_add(iv_sqr(iv_from_frac(cg_re[idx])), iv_sqr(iv_from_frac(cg_im[idx]))))[1]
            tail_f_hi += iv_mul((0, af_hi), (0, b_hi))[1]
            tail_g_hi += iv_mul((0, ag_hi), (0, b_hi))[1]
            idx += 1
    check(tail_f_hi <= ONE, f"branch {idx_b}: |F(sqrt(t))| infinite tail bound > 1 on [{T_cut_q}, inf)")
    check(tail_g_hi <= ONE, f"branch {idx_b}: |G(sqrt(t))| infinite tail bound > 1 on [{T_cut_q}, inf)")

    # 2b. Compact interval t in [0, T_cut] <=> u = sqrt(t) in [0, U_cut] via 2nd-order Taylor
    # scalar centered form on S_F(u) = |F(u)|^2 and S_G(u) = |G(u)|^2 (C^inf everywhere including u=0!).
    # Basis: b_{lam,p}(u) = u^{2p+1} exp(-lam*u^2), with exact smooth u-derivatives b' and b''.
    U_cut_q = F(isqrt_floor(T_cut_q.numerator * T_cut_q.denominator) + 1, T_cut_q.denominator)
    check(U_cut_q * U_cut_q >= T_cut_q, f"branch {idx_b}: U_cut^2 < T_cut")
    cf_re_iv = [iv_from_frac(x) for x in cf_re]
    cf_im_iv = [iv_from_frac(x) for x in cf_im]
    cg_re_iv = [iv_from_frac(x) for x in cg_re]
    cg_im_iv = [iv_from_frac(x) for x in cg_im]
    lams_iv = [iv_from_frac(lv) for lv in lams]
    two_lams_iv = [iv_from_frac(F(2) * lv) for lv in lams]
    four_lam2_iv = [iv_from_frac(F(4) * lv * lv) for lv in lams]

    def eval_jets_u(u_iv, need_d2=False):
        """Evaluate (F, F', F'') and (G, G', G'') on interval u_iv >= 0."""
        u_pows = [(ONE, ONE), u_iv]
        for _ in range(2, 2 * p_max + 4):
            u_pows.append(iv_mul(u_pows[-1], u_iv))
        t_iv = u_pows[2]
        fr, fi = cf_re_iv[0], cf_im_iv[0]
        gr, gi = cg_re_iv[0], cg_im_iv[0]
        dfr, dfi = (0, 0), (0, 0)
        dgr, dgi = (0, 0), (0, 0)
        d2fr, d2fi = (0, 0), (0, 0)
        d2gr, d2gi = (0, 0), (0, 0)
        k = 1
        for li, lv_iv in enumerate(lams_iv):
            e_iv = exp_neg_iv(iv_mul(lv_iv, t_iv))
            tl_iv = two_lams_iv[li]
            fl2_iv = four_lam2_iv[li]
            for p in powers:
                b0 = iv_mul(u_pows[2 * p + 1], e_iv)
                c1_a = iv_mul(iv_from_int(2 * p + 1), u_pows[2 * p])
                c1_b = iv_mul(tl_iv, u_pows[2 * p + 2])
                b1 = iv_mul(iv_sub(c1_a, c1_b), e_iv)
                fr = iv_add(fr, iv_mul(cf_re_iv[k], b0))
                fi = iv_add(fi, iv_mul(cf_im_iv[k], b0))
                gr = iv_add(gr, iv_mul(cg_re_iv[k], b0))
                gi = iv_add(gi, iv_mul(cg_im_iv[k], b0))
                dfr = iv_add(dfr, iv_mul(cf_re_iv[k], b1))
                dfi = iv_add(dfi, iv_mul(cf_im_iv[k], b1))
                dgr = iv_add(dgr, iv_mul(cg_re_iv[k], b1))
                dgi = iv_add(dgi, iv_mul(cg_im_iv[k], b1))
                if need_d2:
                    t_a = (0, 0) if p == 0 else iv_mul(iv_from_int(2 * p * (2 * p + 1)), u_pows[2 * p - 1])
                    t_b = iv_mul(iv_mul(iv_from_int(4 * p + 3), tl_iv), u_pows[2 * p + 1])
                    t_c = iv_mul(fl2_iv, u_pows[2 * p + 3])
                    b2 = iv_mul(iv_add(iv_sub(t_a, t_b), t_c), e_iv)
                    d2fr = iv_add(d2fr, iv_mul(cf_re_iv[k], b2))
                    d2fi = iv_add(d2fi, iv_mul(cf_im_iv[k], b2))
                    d2gr = iv_add(d2gr, iv_mul(cg_re_iv[k], b2))
                    d2gi = iv_add(d2gi, iv_mul(cg_im_iv[k], b2))
                k += 1
        return (fr, fi, dfr, dfi, d2fr, d2fi), (gr, gi, dgr, dgi, d2gr, d2gi)

    def check_u_box(ua_q, ub_q):
        mid_q = (ua_q + ub_q) / F(2)
        h_q = (ub_q - ua_q) / F(2)
        mid_iv = iv_from_frac(mid_q)
        h_iv = iv_from_frac(h_q)
        h2_half_iv = iv_from_frac((h_q * h_q) / F(2))
        u_iv = (iv_from_frac(ua_q)[0], iv_from_frac(ub_q)[1])
        # Point values & 1st derivs at midpoint (zero dependency blowup!)
        (fr0, fi0, dfr0, dfi0, _, _), (gr0, gi0, dgr0, dgi0, _, _) = eval_jets_u(mid_iv, need_d2=False)
        sf0 = iv_add(iv_sqr(fr0), iv_sqr(fi0))
        sg0 = iv_add(iv_sqr(gr0), iv_sqr(gi0))
        if sf0[0] > ONE or sg0[0] > ONE:
            return None, None  # certified violation at midpoint!
        # Full interval 2nd derivs on [ua, ub]
        (frI, fiI, dfrI, dfiI, d2frI, d2fiI), (grI, giI, dgrI, dgiI, d2grI, d2giI) = eval_jets_u(u_iv, need_d2=True)
        # Tight 1st-order enclosures of F, G on [ua, ub] for sharper S''!
        mh = (-h_iv[1], h_iv[1])
        frT = iv_add(fr0, iv_mul(dfrI, mh))
        fiT = iv_add(fi0, iv_mul(dfiI, mh))
        grT = iv_add(gr0, iv_mul(dgrI, mh))
        giT = iv_add(gi0, iv_mul(dgiI, mh))
        # S'(mid) = 2 * (fr0*dfr0 + fi0*dfi0)
        dsf0 = iv_add(iv_mul(fr0, dfr0), iv_mul(fi0, dfi0))
        dsf0_abs = iv_abs_hi((dsf0[0] << 1, dsf0[1] << 1))
        dsg0 = iv_add(iv_mul(gr0, dgr0), iv_mul(gi0, dgi0))
        dsg0_abs = iv_abs_hi((dsg0[0] << 1, dsg0[1] << 1))
        # S''(u) = 2 * (dfr^2 + dfi^2 + fr*d2fr + fi*d2fi)
        d2sf_raw = iv_add(iv_add(iv_sqr(dfrI), iv_sqr(dfiI)), iv_add(iv_mul(frT, d2frI), iv_mul(fiT, d2fiI)))
        d2sf_hi = max(0, d2sf_raw[1] << 1)
        d2sg_raw = iv_add(iv_add(iv_sqr(dgrI), iv_sqr(dgiI)), iv_add(iv_mul(grT, d2grI), iv_mul(giT, d2giI)))
        d2sg_hi = max(0, d2sg_raw[1] << 1)
        # Taylor upper bound: S(mid) + |S'(mid)|*h + max(0, S''_hi) * h^2 / 2
        f2_hi = sf0[1] + iv_mul((0, dsf0_abs), h_iv)[1] + iv_mul((0, d2sf_hi), h2_half_iv)[1]
        g2_hi = sg0[1] + iv_mul((0, dsg0_abs), h_iv)[1] + iv_mul((0, d2sg_hi), h2_half_iv)[1]
        return f2_hi, g2_hi

    cuts = [F(0), F(1, 4), F(1, 2), F(1), F(2), F(4), F(8), F(14), U_cut_q]
    cuts = sorted({c for c in cuts if c <= U_cut_q} | {U_cut_q})
    stack = [(cuts[i], cuts[i + 1], 0) for i in range(len(cuts) - 1)]
    max_depth = 22
    n_boxes = 0
    max_f2_hi = 0
    max_g2_hi = 0
    while stack:
        a_q, b_q, dep = stack.pop()
        f2_hi, g2_hi = check_u_box(a_q, b_q)
        if f2_hi is None:
            raise VerificationError(f"branch {idx_b}: disk bound VIOLATED on u in [{a_q}, {b_q}]!")
        if f2_hi <= ONE and g2_hi <= ONE:
            n_boxes += 1
            if f2_hi > max_f2_hi:
                max_f2_hi = f2_hi
            if g2_hi > max_g2_hi:
                max_g2_hi = g2_hi
        else:
            check(dep < max_depth, f"branch {idx_b}: disk bisection exceeded depth {max_depth} on u in [{a_q}, {b_q}]")
            mid = (a_q + b_q) / F(2)
            stack.append((mid, b_q, dep + 1))
            stack.append((a_q, mid, dep + 1))

    # 3. Exact series q_n = (n+1) * Re(psi_n(F) * conj(psi_n(G))) for n = 0..R-1
    # Since Re(cf[0]*conj(cg[0])) = 0 identically:
    #   Re(psi_n(F)*conj(psi_n(G))) = psi_n(1) * Re(cf[0]*conj(pt_g[n]) + pt_f[n]*conj(cg[0]))
    #                               + Re(pt_f[n] * conj(pt_g[n]))
    # where pt_f[n], pt_g[n] are 100% EXACT RATIONAL!
    pt_f_re = [F(0)] * R
    pt_f_im = [F(0)] * R
    pt_g_re = [F(0)] * R
    pt_g_im = [F(0)] * R
    k = 1
    for lv in lams:
        for p in powers:
            pv = psi_basis_rat(lv, p, R)
            cfr, cfi = cf_re[k], cf_im[k]
            cgr, cgi = cg_re[k], cg_im[k]
            for n in range(R):
                v = pv[n]
                pt_f_re[n] += cfr * v
                pt_f_im[n] += cfi * v
                pt_g_re[n] += cgr * v
                pt_g_im[n] += cgi * v
            k += 1

    q_iv = []
    for n in range(R):
        # Rational part: (n+1) * Re(pt_f * conj(pt_g))
        rat_part = F(n + 1) * (pt_f_re[n] * pt_g_re[n] + pt_f_im[n] * pt_g_im[n])
        # sqrt(pi) coefficient: (n+1) * psi_const_q[n] * Re(cf0*conj(pt_g) + pt_f*conj(cg0))
        cross_re = (
            cf_re[0] * pt_g_re[n] + cf_im[0] * pt_g_im[n]
            + pt_f_re[n] * cg_re[0] + pt_f_im[n] * cg_im[0]
        )
        sp_coeff = F(n + 1) * psi_const_q[n] * cross_re
        q_n = iv_add(iv_from_frac(rat_part), iv_mul(iv_from_frac(sp_coeff), sqrt_pi_iv))
        q_iv.append(q_n)

    # 4. Exact closed-form infinite tail bound sum_{n=R}^inf |q_n| (ZERO truncation!)
    # For each basis term (lam, p), for ALL n >= R (>= 3):
    #   |psi_p(lam, n)| <= (A0 + A1*n + A2*n^2 + A3*n^3) * r^n
    # where A_j >= 0 are exact rationals absorbing r^{-p} * (1+lam)^{-2(p+1)}!
    # Then sum_{n>=R} (n+1) * (|cf0|*psi_R*|pt_g| + |cg0|*psi_R*|pt_f| + |pt_f|*|pt_g|)
    # is bounded in exact rational arithmetic via geom_moment_tail_rat(R, r, 7)!
    cf_abs_ub = [F(iv_sqrt(iv_add(iv_sqr(iv_from_frac(cf_re[i])), iv_sqr(iv_from_frac(cf_im[i]))))[1], ONE) for i in range(nb)]
    cg_abs_ub = [F(iv_sqrt(iv_add(iv_sqr(iv_from_frac(cg_re[i])), iv_sqr(iv_from_frac(cg_im[i]))))[1], ONE) for i in range(nb)]

    # Group by lambda: for each lambda, sum |c| * poly_coeffs -> P_f_lam(n) * r_lam^n
    f_poly_by_lam = []
    g_poly_by_lam = []
    k = 1
    for lv in lams:
        r = lv / (F(1) + lv)
        inv = F(1) / (F(1) + lv)
        pf_c = [F(0), F(0), F(0), F(0)]
        pg_c = [F(0), F(0), F(0), F(0)]
        for p in powers:
            if p == 0:
                sc = inv ** 2
                pc = [sc, F(0), F(0), F(0)]
            elif p == 1:
                sc = (inv ** 4) / r
                pc = [F(2) * lv * sc, sc, F(0), F(0)]
            elif p == 2:
                sc = (inv ** 6) / (r * r)
                pc = [F(6) * lv * lv * sc, F(6) * lv * sc, sc, F(0)]
            else:
                sc = (inv ** 8) / (r ** 3)
                pc = [F(24) * (lv ** 3) * sc, F(36) * lv * lv * sc, F(12) * lv * sc, sc]
            for d in range(4):
                pf_c[d] += cf_abs_ub[k] * pc[d]
                pg_c[d] += cg_abs_ub[k] * pc[d]
            k += 1
        f_poly_by_lam.append((r, pf_c))
        g_poly_by_lam.append((r, pg_c))

    # psi_n(1) is strictly decreasing in n, so psi_n(1) <= psi_{R-1}(1) <= psi_const_q[R-1] * sqrt_pi_hi!
    psi_R_ub = psi_const_q[R - 1] * F(sqrt_pi_iv[1], ONE)
    tail_q = F(0)
    # Linear terms: (n+1) * (|cf0|*psi_R_ub*P_g(n) + |cg0|*psi_R_ub*P_f(n)) * r^n
    for (r, pf_c), (_, pg_c) in zip(f_poly_by_lam, g_poly_by_lam):
        S = geom_moment_tail_rat(R, r, 4)
        for d in range(4):
            c_lin = (cf_abs_ub[0] * pg_c[d] + cg_abs_ub[0] * pf_c[d]) * psi_R_ub
            if c_lin != 0:
                # (n+1) * n^d = n^{d+1} + n^d
                tail_q += c_lin * (S[d + 1] + S[d])
    # Quadratic cross terms: (n+1) * P_f_i(n) * P_g_j(n) * (r_i * r_j)^n
    for r_i, pf_c in f_poly_by_lam:
        for r_j, pg_c in g_poly_by_lam:
            S = geom_moment_tail_rat(R, r_i * r_j, 7)
            for d1 in range(4):
                if pf_c[d1] == 0:
                    continue
                for d2 in range(4):
                    if pg_c[d2] == 0:
                        continue
                    c_q = pf_c[d1] * pg_c[d2]
                    d = d1 + d2
                    tail_q += c_q * (S[d + 1] + S[d])

    tail_hi = iv_from_frac(tail_q)[1]
    return q_iv, tail_hi, {
        "n_disk_boxes": n_boxes,
        "max_f2_hi": F(max_f2_hi, ONE),
        "max_g2_hi": F(max_g2_hi, ONE),
        "tail_q": tail_q,
    }


def verify_dmono_branch(br, R, alpha_iv, idx_b):
    """Verify a DMono branch P(s) = -a * s^k (0 < a < 1, k >= 1):
    exact nonzero entries q_{k + (2k+1)m} = -alpha_m * a^{2m+1},
    exact infinite tail bound alpha_{m0} * a^{2*m0+1} / (1 - a^2) since alpha_m strictly decreases.
    """
    k = int(br["k"])
    check(k >= 1, f"branch {idx_b}: DMono k must be >= 1")
    a_q = parse_exact_rat(br["a"], f"branch {idx_b} DMono a")
    check(F(0) < a_q < F(1), f"branch {idx_b}: DMono a must be in (0, 1)")
    a_iv = iv_from_frac(a_q)
    a2_iv = iv_sqr(a_iv)
    q_iv = [(0, 0)] * R
    ap = a_iv
    m = 0
    step = 2 * k + 1
    while k + step * m < R:
        q_iv[k + step * m] = iv_neg(iv_mul(alpha_iv[m], ap))
        ap = iv_mul(ap, a2_iv)
        m += 1
    m0 = m
    # Strictly decreasing alpha_m => for all m >= m0, alpha_m <= alpha_{m0}
    # Compute alpha_{m0} upper bound (exact rational recurrence if m0 >= R, or alpha_iv[m0])
    if m0 < R:
        a_m0_hi = alpha_iv[m0][1]
    else:
        a_m0_hi = alpha_iv[R - 1][1]
    # Exact upper bound: a_m0_hi * a_q^{2*m0+1} / (1 - a_q^2)
    geom_q = (a_q ** (2 * m0 + 1)) / (F(1) - a_q * a_q)
    tail_q = F(a_m0_hi, ONE) * geom_q
    tail_hi = iv_from_frac(tail_q)[1]
    return q_iv, tail_hi, {"m0": m0, "tail_q": tail_q}


def verify_certificate(cert, quiet=False):
    reject_floats_in_json(cert)
    check(cert.get("schema") == "c10b-grothendieck-smooth-zeroquad-v1", "Unexpected certificate schema")
    R = int(cert["R"])
    check(R >= 100, f"Series cutoff R={R} too small")
    claimed_ub = parse_exact_rat(cert.get("claimed_ub", cert.get("claimed_upper_bound")), "claimed_upper_bound")
    check(claimed_ub > F(1), "claimed_upper_bound must exceed 1")
    check(claimed_ub < LIVE_WR_C10B, f"claimed_upper_bound {claimed_ub} does not strictly beat live WR {LIVE_WR_C10B}")

    w_den = int(cert["weight_den"])
    check(w_den > 0, "weight_den must be positive integer")
    branches = cert.get("branches")
    check(isinstance(branches, list) and len(branches) >= 1, "Missing branches list")

    w_sum = 0
    weights_q = []
    for idx_b, br in enumerate(branches):
        wn = br.get("weight_num")
        check(isinstance(wn, int) and not isinstance(wn, bool) and wn > 0, f"branch {idx_b}: nonpositive weight_num")
        w_sum += wn
        weights_q.append(F(wn, w_den))
    check(w_sum == w_den, f"Branch weights sum to {w_sum} != {w_den}")

    pi_iv, sqrt_pi_iv = compute_pi_and_sqrt_pi()
    alpha_q = haagerup_alpha_rat(R)
    alpha_iv = [iv_mul(pi_iv, iv_from_frac(a)) for a in alpha_q]
    psi_const_q = psi_const_rat(R)

    Q_tot = [(0, 0)] * R
    tail_tot_hi = 0
    total_disk_boxes = 0
    branch_reports = []
    trig_cache = {}

    for idx_b, br in enumerate(branches):
        kind = br.get("kind")
        w_iv = iv_from_frac(weights_q[idx_b])
        if kind == "RealRho":
            q_iv, t_hi, info = verify_real_rho_branch(br, R, alpha_iv, pi_iv, idx_b, trig_cache=trig_cache)
        elif kind == "DMono":
            q_iv, t_hi, info = verify_dmono_branch(br, R, alpha_iv, idx_b)
        elif kind == "SmoothZeroQuad":
            q_iv, t_hi, info = verify_smooth_zeroquad_branch(br, R, psi_const_q, sqrt_pi_iv, idx_b)
            total_disk_boxes += info["n_disk_boxes"]
        else:
            raise VerificationError(f"branch {idx_b}: unknown branch kind {kind!r}")
        for n in range(R):
            Q_tot[n] = iv_add(Q_tot[n], iv_mul(w_iv, q_iv[n]))
        tail_tot_hi += iv_mul((0, w_iv[1]), (0, t_hi))[1]
        branch_reports.append((idx_b, kind, br.get("name", ""), weights_q[idx_b], info))

    Q0_lo = Q_tot[0][0]
    rem_hi = tail_tot_hi
    for n in range(1, R):
        rem_hi += iv_abs_hi(Q_tot[n])
    margin_lo = Q0_lo - rem_hi
    check(margin_lo > 0, f"Nonpositive certified margin: {margin_lo}")

    # Verify 1 / margin_lo < claimed_upper_bound <=> ONE < claimed_upper_bound * margin_lo
    margin_lo_q = F(margin_lo, ONE)
    exact_ub_q = F(1) / margin_lo_q
    check(exact_ub_q < claimed_ub, f"Certified upper bound {frac_to_dec(exact_ub_q)} >= claimed {frac_to_dec(claimed_ub)}")
    check(exact_ub_q < LIVE_WR_C10B, f"Certified upper bound does not beat live WR {LIVE_WR_C10B}")

    if not quiet:
        print("=== C_10b ZERO-FLOAT EXACT VERIFICATION PASSED ===")
        print(f"  Branches verified:     {len(branches)} ({sum(1 for b in branches if b['kind']=='RealRho')} RealRho + {sum(1 for b in branches if b['kind']=='DMono')} DMono + {sum(1 for b in branches if b['kind']=='SmoothZeroQuad')} SmoothZeroQuad)")
        print(f"  Series cutoff R:       {R} (dyadic precision 2^{PREC})")
        print(f"  SZQ disk boxes:        {total_disk_boxes} (unconditional [0, inf) certified)")
        print(f"  Certified Q_0 lower:   {frac_to_dec(F(Q0_lo, ONE), 15)}")
        print(f"  Certified tail upper:  {frac_to_dec(F(tail_tot_hi, ONE), 18)}")
        print(f"  Certified margin lo:   {frac_to_dec(margin_lo_q, 15)}")
        print(f"  Exact certified K_G^C: {frac_to_dec(exact_ub_q, 15)}")
        print(f"  Claimed upper bound:   {claimed_ub} = {frac_to_dec(claimed_ub, 15)}")
        print(f"  W14 prior WR:          {frac_to_dec(LIVE_WR_C10B, 15)}")
        print(f"  c1theo PR #1482 UB:    {frac_to_dec(PR1482_C10B, 15)}")
        print(f"  Strict gain vs W14:    {frac_to_dec(claimed_ub - LIVE_WR_C10B, 15)}")
        print(f"  Strict gain vs #1482:  {frac_to_dec(claimed_ub - PR1482_C10B, 15)}")

    return {
        "n_branches": len(branches),
        "R": R,
        "total_disk_boxes": total_disk_boxes,
        "margin_lo": margin_lo_q,
        "exact_ub": exact_ub_q,
        "claimed_ub": claimed_ub,
        "tail_tot_hi": F(tail_tot_hi, ONE),
    }


def run_negative_controls(cert):
    """Run 10 planted-error adversarial negative controls (all 10 MUST be rejected)."""
    szq_idx = next((i for i, b in enumerate(cert["branches"]) if b["kind"] == "SmoothZeroQuad"), None)
    rr_idx = next((i for i, b in enumerate(cert["branches"]) if b["kind"] == "RealRho"), None)
    check(szq_idx is not None and rr_idx is not None, "Negative controls require both RealRho and SmoothZeroQuad branches")

    cases = []

    def c1(d):
        d["branches"][rr_idx]["weight_num"] += 1
    cases.append(("nc01_weight_sum_mismatch", c1))

    def c2(d):
        d["branches"][rr_idx]["weight_num"] = 0
    cases.append(("nc02_zero_weight", c2))

    def c3(d):
        d["branches"][rr_idx]["P"]["0"] = "2"
    cases.append(("nc03_realrho_l1_violation", c3))

    def c4(d):
        d["branches"][rr_idx]["cauchy_R"] = "2"
    cases.append(("nc04_cauchy_singularity_crossing", c4))

    def c5(d):
        d["branches"][szq_idx]["cf_im"][0] = "1/1000"
        d["branches"][szq_idx]["cg_im"][0] = "-1"
    cases.append(("nc05_szq_orthogonality_leak", c5))

    def c6(d):
        d["branches"][szq_idx]["cf_re"][0] = "11/10"
    cases.append(("nc06_szq_disk_violation", c6))

    def c7(d):
        d["branches"][szq_idx]["t_cut"] = "10"
    cases.append(("nc07_szq_tcut_before_peak", c7))

    def c8(d):
        d["claimed_ub"] = "140489640/100000000"
    cases.append(("nc08_not_beating_live_wr", c8))

    def c9(d):
        d["claimed_ub"] = "140489600/100000000"
    cases.append(("nc09_forged_overclaimed_bound", c9))

    def c10(d):
        d["branches"][rr_idx]["P"]["0"] = "0.90625"
    cases.append(("nc10_float_string_rejected", c10))

    rejected = 0
    total_nc = len(cases) + 2
    print(f"\n=== RUNNING {total_nc} ADVERSARIAL NEGATIVE CONTROLS ===")
    for name, mut in cases:
        bad = copy.deepcopy(cert)
        mut(bad)
        try:
            verify_certificate(bad, quiet=True)
        except VerificationError as exc:
            rejected += 1
            print(f"  [PASS REJECT] {name:34s} -> {exc}")
        else:
            raise VerificationError(f"NEGATIVE CONTROL FAILED: {name} was accepted!")

    for name, raw_j in (
        ("nc11_strict_json_float_rejected", '{"claimed_ub": 1.4048963}'),
        ("nc12_strict_json_dup_key", '{"a": 1, "a": 2}'),
    ):
        fd, tmp_p = tempfile.mkstemp(suffix=".json")
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(raw_j)
            try:
                load_strict_json(tmp_p)
            except VerificationError as exc:
                rejected += 1
                print(f"  [PASS REJECT] {name:34s} -> {exc}")
            else:
                raise VerificationError(f"NEGATIVE CONTROL FAILED: {name} was accepted!")
        finally:
            if os.path.exists(tmp_p):
                os.unlink(tmp_p)

    print(f"ALL {rejected}/{total_nc} ADVERSARIAL NEGATIVE CONTROLS REJECTED CLEANLY!")
    return rejected, total_nc


def run_ast_audit(source_path):
    tree = ast.parse(Path(source_path).read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Assert):
            asserts += 1
    check(float_lits == 0 and float_calls == 0 and asserts == 0,
          f"AST audit failed: float_lits={float_lits}, float_calls={float_calls}, asserts={asserts}")
    print(f"AST AUDIT PASSED: 0 float literals, 0 float calls, 0 asserts in {Path(source_path).name}")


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
    verify_certificate(cert, quiet=args.quiet)
    if not args.skip_self_test:
        run_negative_controls(cert)


if __name__ == "__main__":
    main()
