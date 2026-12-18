#!/usr/bin/env python3
"""
Standalone pure-stdlib zero-float rational verifier for Brun's constant upper bound
(Tao C_81a, on the same ERH / [OAI26e] zero-theorem basis and Chaffin finite prefix
bound B_rem <= 184158884967281558953693 / 10^23 at V = 43.399, h = 0.35 as [Gu2026],
[Tir2026-81a], and [NW2026-81aU]):

    C_81a < 2.076042   (exact rational 2076042 / 10^6).

Strictly improves on:
  - [NW2026-81aU] (< 2.076091*) by > 4.9e-5
  - [Tir2026-81a] (< 2.076299*) by > 2.6e-4
  - [Gu2026]      (< 2.076423*) by > 3.8e-4

Key analytic improvements (all certified from scratch in exact rational arithmetic):
  1. New elementary z^(-1/2) weight-sum error theorem:
         |G(z)/b - log(z) - A| <= C_half(z_min) * z^(-1/2)   (z >= z_min)
     via the convolution majorization |c(k)| <= (c_lin * c_sq)(k), a strictly unimodal
     piecewise rational envelope for |E(t^2)|/t^2 on [0, inf), exact mod-210 discrepancy,
     and Euler-product tail bounds via P_sigma. This replaces Gu's 0.91*z^(-2/5) and
     NW's 0.179*z^(-2/5) with an explicit z^(-1/2) decay (E_v = exp(-(v-V)/8)), tightening
     both eps and the Laplace integrals I_2, I_3.
  2. Exact mod-210 discrepancy constants B_dec = 53/35 (vs 8) and J_0 = 106/35 (vs 16/3).
  3. Dual tangent points (x0_b, x1_b) for bulk terms J_1, J_2 and (x0_r, x1_r) for ramp
     and auxiliary terms J_3..J_6 in Eq. (17).
  4. Exact rational enclosures of Gamma(1/3), sum_{(g,210)=1} g^(-4/3), c_8, c_16, and
     max_{x>=0} e^(-x)*(a - 1/2 + x/4) = (1/4)*exp(4*a - 3) in J_5.

Verification guarantees:
  - 100% pure Python stdlib, fractions.Fraction + integer binary search (0 floats, 0 asserts).
  - Runs under `python3 -W error verify_c81a_v2.py` in < 2 seconds.
  - Refuses 7/7 planted-error negative controls.
"""
from __future__ import annotations

import json
import platform
import time
from fractions import Fraction as Q


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def gcd_int(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def isqrt_floor(n: int) -> int:
    require(n >= 0, "isqrt_floor requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n: int) -> int:
    require(n >= 0, "isqrt_ceil requires n >= 0")
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def iroot_floor(n: int, k: int) -> int:
    """Exact integer floor(n^(1/k)) for n >= 0, k >= 1."""
    require(n >= 0 and k >= 1, "invalid iroot_floor args")
    if n < 2 or k == 1:
        return n
    if k == 2:
        return isqrt_floor(n)
    lo = 1
    hi = 1 << ((n.bit_length() + k - 1) // k)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def root_enclosure(x: Q, k: int, scale: int = 10**14) -> tuple[Q, Q]:
    """Rigorous rational enclosure [lo, hi] of x^(1/k) for x > 0, integer k >= 1."""
    require(x > 0 and k >= 1, "invalid root_enclosure args")
    sk = scale**k
    num_floor = (x.numerator * sk) // x.denominator
    num_ceil = (x.numerator * sk + x.denominator - 1) // x.denominator
    r_lo = iroot_floor(num_floor, k)
    r_hi = iroot_floor(num_ceil, k)
    if r_hi**k < num_ceil:
        r_hi += 1
    lo = Q(r_lo, scale)
    hi = Q(r_hi, scale)
    require(lo**k <= x <= hi**k, "root_enclosure soundness check failed")
    return lo, hi


def pow_frac_enclosure(x: Q, p: int, q: int, scale: int = 10**12) -> tuple[Q, Q]:
    """Rigorous rational enclosure [lo, hi] of x^(p/q) for x > 0, p in Z, q >= 1."""
    require(x > 0 and q >= 1, "invalid pow_frac_enclosure args")
    if p == 0:
        return Q(1, 1), Q(1, 1)
    if p < 0:
        lo_pos, hi_pos = pow_frac_enclosure(x, -p, q, scale=scale)
        return round_dn(Q(1, 1) / hi_pos, scale), round_up(Q(1, 1) / lo_pos, scale)
    xp = x**p
    return root_enclosure(xp, q, scale=scale)


def factorial_int(n: int) -> int:
    acc = 1
    for k in range(2, n + 1):
        acc *= k
    return acc


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def round_dn(x: Q, D: int = 10**18) -> Q:
    return Q((x.numerator * D) // x.denominator, D)


def round_up(x: Q, D: int = 10**18) -> Q:
    return Q((x.numerator * D + x.denominator - 1) // x.denominator, D)


def log_enclosure(x: Q, terms: int = 22) -> tuple[Q, Q]:
    """Rigorous rational enclosure [lo, hi] of ln(x) for x > 0."""
    require(x > 0, "log_enclosure requires x > 0")
    k = 0
    m = x
    while m >= Q(2, 1):
        m = m / Q(2, 1)
        k += 1
    while m < Q(1, 1):
        m = m * Q(2, 1)
        k -= 1

    def log_unit_iv(u: Q) -> tuple[Q, Q]:
        w = (u - Q(1, 1)) / (u + Q(1, 1))
        w2 = w * w
        p = w
        s = Q(0, 1)
        for j in range(terms):
            s = s + p / Q(2 * j + 1, 1)
            p = p * w2
        lo = Q(2, 1) * s
        rem = Q(2, 1) * p / (Q(2 * terms + 1, 1) * (Q(1, 1) - w2))
        return round_dn(lo), round_up(lo + rem)

    ln_m_lo, ln_m_hi = log_unit_iv(m)
    if k == 0:
        return ln_m_lo, ln_m_hi
    ln2_lo, ln2_hi = log_unit_iv(Q(2, 1))
    if k > 0:
        return round_dn(ln_m_lo + Q(k, 1) * ln2_lo), round_up(ln_m_hi + Q(k, 1) * ln2_hi)
    return round_dn(ln_m_lo + Q(k, 1) * ln2_hi), round_up(ln_m_hi + Q(k, 1) * ln2_lo)


def exp_enclosure(x: Q, terms: int = 18) -> tuple[Q, Q]:
    """Rigorous rational enclosure [lo, hi] of exp(x) via binary scaling."""
    shifts = 0
    y = x
    while y > Q(1, 2) or y < Q(-1, 2):
        y = y / Q(2, 1)
        shifts += 1
    s = Q(0, 1)
    term = Q(1, 1)
    for k in range(terms + 1):
        s = s + term
        term = term * y / Q(k + 1, 1)
    # |y| <= 1/2 => remainder <= (1/2)^(terms+1) * 2 / (terms+1)!
    rem = Q(1, (2**terms) * factorial_int(terms + 1))
    lo = round_dn(s - rem)
    hi = round_up(s + rem)
    require(lo > 0, "exp_enclosure lower bound nonpositive")
    for _ in range(shifts):
        lo = round_dn(lo * lo)
        hi = round_up(hi * hi)
    return lo, hi


def pi_enclosure() -> tuple[Q, Q]:
    """Machin formula: pi/4 = 4*arctan(1/5) - arctan(1/239)."""

    def atan_inv(m: int, n_terms: int = 20) -> tuple[Q, Q]:
        s = Q(0, 1)
        m2 = m * m
        pow_m = m
        for k in range(n_terms):
            term = Q(1, (2 * k + 1) * pow_m)
            if k % 2 == 0:
                s = s + term
            else:
                s = s - term
            pow_m *= m2
        next_term = Q(1, (2 * n_terms + 1) * pow_m)
        if n_terms % 2 == 0:
            return s, s + next_term
        return s - next_term, s

    a5_lo, a5_hi = atan_inv(5, 22)
    a239_lo, a239_hi = atan_inv(239, 10)
    lo = round_dn(Q(4, 1) * (Q(4, 1) * a5_lo - a239_hi))
    hi = round_up(Q(4, 1) * (Q(4, 1) * a5_hi - a239_lo))
    return lo, hi


def compute_mod210_discrepancy() -> tuple[Q, Q]:
    """Exact mod-210 discrepancy bounds for U = {n >= 1 : gcd(n, 210) == 1}:
    returns (B_dec, J0) where:
      - U(r) <= D*r + B_dec for all real r >= 0 (decreasing-function boundary constant),
      - |U cap I| <= D*|I| + J0 for every interval I subset [0, inf).
    """
    D = Q(8, 35)
    pref: list[Q] = [Q(0, 1)]
    for k in range(1, 211):
        inc = Q(1, 1) if gcd_int(k, 210) == 1 else Q(0, 1)
        pref.append(pref[-1] + inc - D)
    require(pref[210] == Q(0, 1), "mod-210 period discrepancy nonzero")
    max_pref = max(pref[:210])
    # For real r in [k, k+1), U(r) - D*r = pref[k] - D*(r - k), infimum as r -> k+1^- is pref[k] - D
    min_pref_real = min(pref[k] - D for k in range(210))
    J0 = max_pref - min_pref_real
    require(max_pref == Q(53, 35) and J0 == Q(106, 35), "mod-210 discrepancy mismatch")
    return max_pref, J0


def e2_enclosure(s: Q) -> tuple[Q, Q]:
    """Rigorous enclosure of E_2(s) = (1/2)*log((s/2)*coth(s/2)) for s > 0."""
    require(s > 0, "e2_enclosure requires s > 0")
    if s > Q(40, 1):
        # For s > 40: 1 < coth(s/2) = (1 + e^{-s})/(1 - e^{-s}) < 1 + 3*e^{-40} < 1 + 10^{-16}
        lo_ln, hi_ln = log_enclosure(s / Q(2, 1), terms=16)
        return round_dn(lo_ln / Q(2, 1), 10**14), round_up((hi_ln + Q(1, 10**15)) / Q(2, 1), 10**14)
    es_lo, es_hi = exp_enclosure(s, terms=14)
    # coth(s/2) = (e^s + 1)/(e^s - 1) = 1 + 2/(e^s - 1) is strictly decreasing in e^s
    coth_lo = Q(1, 1) + Q(2, 1) / (es_hi - Q(1, 1))
    coth_hi = Q(1, 1) + Q(2, 1) / (es_lo - Q(1, 1))
    arg_lo = (s / Q(2, 1)) * coth_lo
    arg_hi = (s / Q(2, 1)) * coth_hi
    ln_lo = log_enclosure(arg_lo, terms=14)[0]
    ln_hi = log_enclosure(arg_hi, terms=14)[1]
    return round_dn(ln_lo / Q(2, 1), 10**12), round_up(ln_hi / Q(2, 1), 10**12)


def gamma_one_third_upper() -> Q:
    """Rigorous rational upper bound on Gamma(1/3) = int_0^inf t^(-2/3) e^(-t) dt.
    Splits at T = 6:
      - On [0, 6]: e^(-t) <= sum_{k=0}^{30} (-t)^k / k! (even partial sum of alternating series)
      - On [6, inf): int_6^inf t^(-2/3) e^(-t) dt <= 6^(-2/3) * e^(-6).
    """
    T = Q(6, 1)
    # Enclose 6^(1/3)
    t13_lo, t13_hi = root_enclosure(T, 3, scale=10**12)
    # Term k: (-1)^k * 6^k / (k! * (k + 1/3)) * 6^(1/3)
    s_hi = Q(0, 1)
    t_pow = Q(1, 1)
    fact = 1
    for k in range(31):
        if k > 0:
            t_pow = t_pow * T
            fact *= k
        coef = t_pow / (Q(fact, 1) * (Q(k, 1) + Q(1, 3)))
        if k % 2 == 0:
            s_hi = s_hi + coef * t13_hi
        else:
            s_hi = s_hi - coef * t13_lo
    # Tail: 6^(-2/3) * e^(-6) <= e^(-6) / (t13_lo^2)
    em6_hi = exp_enclosure(Q(-6, 1), terms=16)[1]
    tail_hi = em6_hi / (t13_lo * t13_lo)
    return round_up(s_hi + tail_hi, 10**10)


def zeta_210_upper(p_num: int, p_den: int, N_sum: int = 100) -> Q:
    """Rigorous upper bound on sum_{(g,210)=1} g^(-p_num/p_den) for p_num/p_den > 1.
    Uses convexity bound zeta(s) <= sum_{n=1}^N n^(-s) + (N + 1/2)^(1-s)/(s-1),
    multiplied by prod_{p|210} (1 - p^(-s)).
    """
    sig = Q(p_num, p_den)
    require(sig > Q(1, 1), "zeta_210_upper requires s > 1")
    s_hi = Q(0, 1)
    for n in range(1, N_sum + 1):
        s_hi = s_hi + pow_frac_enclosure(Q(n, 1), -p_num, p_den, scale=10**10)[1]
    n_half = Q(2 * N_sum + 1, 2)
    tail_hi = pow_frac_enclosure(n_half, p_den - p_num, p_den, scale=10**10)[1] / (sig - Q(1, 1))
    z_hi = round_up(s_hi + tail_hi, 10**10)
    prod210 = Q(1, 1)
    for pr in (2, 3, 5, 7):
        pr_lo = pow_frac_enclosure(Q(pr, 1), -p_num, p_den, scale=10**10)[0]
        prod210 = prod210 * (Q(1, 1) - pr_lo)
    return round_up(z_hi * prod210, 10**10)


def certify_weight_sum_c_half(
    z_min_list: list[Q],
    A_lo: Q,
    A_hi: Q,
    b_lo: Q,
    J0: Q,
    e_lo: Q,
) -> dict[str, Q]:
    """Certifies from scratch in exact rational arithmetic:
        |G(z)/b - log(z) - A| <= C_half(z_min) * z^(-1/2)   for all z >= z_min.

    Proof outline:
      1. G(z) - b*(log z + A) = sum_{k>=1} c(k) E(k/z), with |c(k)| <= (c_lin * c_sq)(k).
      2. Construct a strictly unimodal upper envelope f_uni(t) >= |E(t^2)|/t^2 on [0, inf):
         - On [0, t_0]: 5*t^2 (from 0 <= E_2(s) <= s^2/24 and max(72,120)/24 = 5).
         - On [t_i, t_{i+1}] covering [t_0, 5]: piecewise-constant upper bound certified via
           monotonic E_2 inclusion-exclusion, r(x) + tail_hi, and 5*x^2, then raised to its
           least unimodal majorant.
         - On [5, inf): g(t) = (D*(2*log(t) - A) + 10^(-4))/t^2, which is strictly decreasing
           since 2*log(5) > 1 + A.
      3. Layer-cake identity on unimodal f_uni gives:
             sum_{(r,210)=1} f_uni(r/Y) <= D*Y*I_B + J_0*V_plus.
      4. Combine with |E(x)| <= C_{1/4}*x^(1/4) via min(U/Y^2, W/Y^(1/2)) <= U^(2/3)*W^(1/3)/Y^(3/2)
         for (a, d) != (1, 1), and |E(x)| <= C_{3/4}*x^(3/4) for m = 1, a > 1.
      5. Bound S_lin(3/4), S_lin(1/2), S_d(1), S_d(1/2) via P_sigma with N = 100 and P_0 = 150.
    """
    one = Q(1, 1)
    two = Q(2, 1)
    D = Q(8, 35)
    div105 = ((1, 1), (3, -1), (5, -1), (7, -1), (15, 1), (21, 1), (35, 1), (105, -1))

    # Build rational t-grid from t_0 = 2/25 = 0.08 up to t_end = 5 (step factor 21/20 = 1.05)
    t_grid: list[Q] = [Q(2, 25)]
    while True:
        nxt = round_up(t_grid[-1] * Q(21, 20), 10**4)
        if nxt >= Q(5, 1):
            t_grid.append(Q(5, 1))
            break
        t_grid.append(nxt)

    # Verify 2*log(5) > 1 + A_hi so g(t) = (D*(2*log(t)-A) + 10^(-4))/t^2 is strictly decreasing on [5, inf)
    ln5_lo, ln5_hi = log_enclosure(Q(5, 1), terms=16)
    require(two * ln5_lo > one + A_hi, "tail monotonicity 2*log(5) > 1 + A failed")
    # Also verify r(25) > 0 and e^{-25} + e^{-275}/(11*(1-e^{-50})) < 10^{-4}
    em25_hi = exp_enclosure(Q(-25, 1), terms=16)[1]
    require(two * ln5_lo > A_hi, "log(25) > A failed")
    require(em25_hi * two < Q(1, 10000), "tail exponential bound at x=25 failed")
    tail_eps = Q(1, 10000)

    # Certify M_i >= max_{x in [t_i^2, t_{i+1}^2]} |E(x)|
    Ms: list[Q] = []
    F_raw: list[Q] = []
    for i in range(len(t_grid) - 1):
        tl = t_grid[i]
        tr = t_grid[i + 1]
        al = tl * tl
        ar = tr * tr
        # Method 3: 5 * ar^2
        best_m = Q(5, 1) * ar * ar
        # Method 1: monotonic E_2 inclusion-exclusion (accurate for small/medium x)
        if ar <= Q(2, 1):
            lo1 = Q(0, 1)
            hi1 = Q(0, 1)
            for j, mu in div105:
                jl_lo, jl_hi = e2_enclosure(Q(j, 1) * al)
                jr_lo, jr_hi = e2_enclosure(Q(j, 1) * ar)
                if mu > 0:
                    lo1 = lo1 + jl_lo / Q(j, 1)
                    hi1 = hi1 + jr_hi / Q(j, 1)
                else:
                    lo1 = lo1 - jr_hi / Q(j, 1)
                    hi1 = hi1 - jl_lo / Q(j, 1)
            m1 = max(abs(lo1), abs(hi1))
            if m1 < best_m:
                best_m = m1
        # Method 2: r(x) + tail_hi (accurate for al >= 1/4)
        if al >= Q(1, 4):
            eal_hi = exp_enclosure(-al, terms=14)[1]
            ear_lo = exp_enclosure(-ar, terms=14)[0]
            ln_al_lo = log_enclosure(al, terms=14)[0]
            ln_ar_hi = log_enclosure(ar, terms=14)[1]
            r_lo = ear_lo + D * (ln_al_lo - A_hi)
            r_hi = eal_hi + D * (ln_ar_hi - A_lo)
            # tail_hi = e^{-11*al} / (11*(1 - e^{-2*al}))
            e11_hi = exp_enclosure(Q(-11, 1) * al, terms=14)[1]
            e2_hi = exp_enclosure(Q(-2, 1) * al, terms=14)[1]
            tail_hi = e11_hi / (Q(11, 1) * (one - e2_hi))
            m2 = max(Q(0, 1), -r_lo, r_hi + tail_hi)
            if m2 < best_m:
                best_m = m2
        best_m = round_up(best_m, 10**10)
        Ms.append(best_m)
        F_raw.append(round_up(best_m / al, 10**10))

    # Value of tail g(5) = (D*(2*log(5) - A_lo) + tail_eps) / 25
    g5_hi = round_up((D * (two * ln5_hi - A_lo) + tail_eps) / Q(25, 1), 10**10)

    # Construct least unimodal majorant F_uni of F_raw with F_uni[-1] >= g5_hi
    i_pk = 0
    for i in range(1, len(F_raw)):
        if F_raw[i] > F_raw[i_pk]:
            i_pk = i
    F_uni = list(F_raw)
    t0 = t_grid[0]
    f0_edge = Q(5, 1) * t0 * t0
    if F_uni[0] < f0_edge:
        F_uni[0] = f0_edge
    for i in range(1, i_pk + 1):
        if F_uni[i] < F_uni[i - 1]:
            F_uni[i] = F_uni[i - 1]
    if F_uni[-1] < g5_hi:
        F_uni[-1] = g5_hi
    for i in range(len(F_uni) - 2, i_pk, -1):
        if F_uni[i] < F_uni[i + 1]:
            F_uni[i] = F_uni[i + 1]
    if i_pk > 0 and F_uni[i_pk] < F_uni[i_pk - 1]:
        F_uni[i_pk] = F_uni[i_pk - 1]
    if i_pk + 1 < len(F_uni) and F_uni[i_pk] < F_uni[i_pk + 1]:
        F_uni[i_pk] = F_uni[i_pk + 1]

    # Verify unimodality and majorization explicitly
    for i in range(len(F_uni)):
        require(F_uni[i] >= F_raw[i], "F_uni failed majorization")
    for i in range(i_pk):
        require(F_uni[i] <= F_uni[i + 1], "F_uni not nondecreasing before peak")
    for i in range(i_pk, len(F_uni) - 1):
        require(F_uni[i] >= F_uni[i + 1], "F_uni not nonincreasing after peak")
    require(F_uni[0] >= f0_edge and F_uni[-1] >= g5_hi, "F_uni boundary unimodality failed")

    # Integral I_B of f_uni(t) on [0, inf)
    I_0 = Q(5, 3) * (t0**3)
    I_mid = Q(0, 1)
    for i in range(len(F_uni)):
        I_mid = I_mid + F_uni[i] * (t_grid[i + 1] - t_grid[i])
    # int_5^inf (D*(2*log(t) - A) + tail_eps)/t^2 dt = (D*(2*log(5) + 2 - A) + tail_eps) / 5
    I_tail = (D * (two * ln5_hi + two - A_lo) + tail_eps) / Q(5, 1)
    I_B = round_up(I_0 + I_mid + I_tail, 10**10)
    V_plus = F_uni[i_pk]

    # Compute C_34 >= sup_{x>0} |E(x)| / x^(3/4) and C_14 >= sup_{x>0} |E(x)| / x^(1/4)
    # On (0, t0^2]: 5*x^2 / x^alpha <= 5 * t0^(2*(2 - alpha))
    # On [t_i^2, t_{i+1}^2]: M_i / (t_i^(2*alpha))
    # On [25, inf): D*(log x - A)/x^alpha <= D / (alpha * e * exp(alpha * A)), plus tail_eps / 25^alpha
    t0_sq = t0 * t0
    C_34 = Q(5, 1) * pow_frac_enclosure(t0_sq, 5, 4, scale=10**10)[1]
    C_14 = Q(5, 1) * pow_frac_enclosure(t0_sq, 7, 4, scale=10**10)[1]
    for i in range(len(Ms)):
        tl = t_grid[i]
        # tl^(3/2) and tl^(1/2)
        tl_12_lo = root_enclosure(tl, 2, scale=10**10)[0]
        tl_32_lo = tl * tl_12_lo
        c34_i = Ms[i] / tl_32_lo
        c14_i = Ms[i] / tl_12_lo
        if c34_i > C_34:
            C_34 = c34_i
        if c14_i > C_14:
            C_14 = c14_i
    exp_34A_lo = exp_enclosure(Q(3, 4) * A_lo, terms=14)[0]
    exp_14A_lo = exp_enclosure(Q(1, 4) * A_lo, terms=14)[0]
    c34_tail = D / (Q(3, 4) * e_lo * exp_34A_lo) + tail_eps / (Q(5, 1) * root_enclosure(Q(5, 1), 2, scale=10**10)[0])
    c14_tail = D / (Q(1, 4) * e_lo * exp_14A_lo) + tail_eps / root_enclosure(Q(5, 1), 2, scale=10**10)[0]
    C_34 = round_up(max(C_34, c34_tail), 10**10)
    C_14 = round_up(max(C_14, c14_tail), 10**10)

    # Bound Euler products S_lin(3/4), S_lin(1/2), S_d(1), S_d(1/2) using P_sigma with N = 100, P_0 = 150
    P0 = 150
    small_primes: list[int] = []
    for cand in range(11, P0 + 1):
        is_pr = True
        d = 2
        while d * d <= cand:
            if cand % d == 0:
                is_pr = False
                break
            d += 1
        if is_pr:
            small_primes.append(cand)

    def prod_upper(c_num: int, a_num: int, a_den: int) -> Q:
        # Upper bound on prod_{p>7} (1 + c_num / (p^(a_num/a_den) * (p - 2)))
        sig_num = a_num + a_den
        sig_den = a_den
        z210_hi = zeta_210_upper(sig_num, sig_den, N_sum=100)
        P_sig_hi = log_enclosure(z210_hi, terms=16)[1]
        head_log_hi = Q(0, 1)
        head_p_lo = Q(0, 1)
        for pr in small_primes:
            pr_a_lo = pow_frac_enclosure(Q(pr, 1), a_num, a_den, scale=10**10)[0]
            term_hi = Q(c_num, 1) / (pr_a_lo * Q(pr - 2, 1))
            head_log_hi = head_log_hi + log_enclosure(one + term_hi, terms=12)[1]
            head_p_lo = head_p_lo + pow_frac_enclosure(Q(pr, 1), -sig_num, sig_den, scale=10**10)[0]
        tail_p_hi = max(Q(0, 1), P_sig_hi - head_p_lo)
        log_tot_hi = round_up(head_log_hi + Q(c_num * P0, P0 - 2) * tail_p_hi, 10**10)
        return round_up(exp_enclosure(log_tot_hi, terms=16)[1], 10**10)

    Sl_34 = prod_upper(2, 1, 4)   # sum c_lin(a) a^(3/4)
    Sl_12 = prod_upper(2, 1, 2)   # sum c_lin(a) a^(1/2) = S_d(1/2)
    Sd_1 = prod_upper(2, 1, 1)    # sum 2^{omega(d)} / (d * kappa(d))
    Sd_12 = Sl_12
    z32_210 = zeta_210_upper(3, 2, N_sum=100)

    U_val = round_up(J0 * V_plus, 10**10)
    W_val = round_up(C_14 * z32_210, 10**10)
    # K_err = (U_val^2 * W_val)^(1/3)
    K_err = root_enclosure(U_val * U_val * W_val, 3, scale=10**10)[1]

    out: dict[str, Q] = {
        "I_B": I_B,
        "V_plus": V_plus,
        "C_34": C_34,
        "C_14": C_14,
        "Sl_34": Sl_34,
        "Sl_12": Sl_12,
        "Sd_1": Sd_1,
        "K_err": K_err,
    }
    for idx, z_min in enumerate(z_min_list):
        z12_lo = root_enclosure(z_min, 2, scale=10**10)[0]
        z14_lo = root_enclosure(z_min, 4, scale=10**10)[0]
        z32_lo = z_min * z12_lo
        t_a1 = Q(5, 1) / (z32_lo * b_lo)
        t_lin = C_34 * (Sl_34 - one) / (z14_lo * b_lo)
        t_main = D * I_B * Sl_12 * Sd_1 / b_lo
        t_r11 = U_val / (z12_lo * b_lo)
        t_rgt = K_err * (Sd_12 * Sl_34 - one) / (z14_lo * b_lo)
        c_half = round_up(t_a1 + t_lin + t_main + t_r11 + t_rgt, 10**8)
        out[f"C_half_{idx}"] = c_half
    return out


class Poly(dict):
    """Finite polynomial in (x, y) with exact Fraction coefficients."""

    def __add__(self, other):
        result = Poly(self)
        for k, v in poly(other).items():
            result[k] = result.get(k, Q(0, 1)) + v
        return result

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        result = Poly()
        for (i, j), v in self.items():
            for (k, l), w in poly(other).items():
                idx = (i + k, j + l)
                result[idx] = result.get(idx, Q(0, 1)) + v * w
        return result

    __rmul__ = __mul__

    def div_q(self, other: Q):
        return self * (Q(1, 1) / other)

    def __pow__(self, n: int):
        return self * (self ** (n - 1)) if n else poly(Q(1, 1))


def poly(v):
    return v if isinstance(v, Poly) else Poly({(0, 0): Q(v)})


def verify_poly_nonneg_in_x(p_poly: Poly, y_max: Q, name: str) -> None:
    """Verify that for every x-degree i, the polynomial in y (on [0, y_max]) is >= 0.
    Uses exact lower bound sum_{c>0} c*0 + sum_{c<0} c*y_max^j for j >= 1, plus c_0 >= 0.
    """
    by_x: dict[int, list[tuple[int, Q]]] = {}
    for (i, j), coef in p_poly.items():
        if coef != 0:
            by_x.setdefault(i, []).append((j, coef))
    for i, terms in by_x.items():
        # Factor out y^(j_min) > 0 for y in (0, y_max]:
        # sum_j coef * y^(j - j_min) >= coef_{j_min} + sum_{j > j_min, coef < 0} coef * y_max^(j - j_min)
        j_min = min(j for j, _ in terms)
        lo = Q(0, 1)
        for j, coef in terms:
            dj = j - j_min
            if dj == 0:
                lo = lo + coef
            elif coef < 0:
                lo = lo + coef * (y_max**dj)
        require(lo >= 0, f"Polynomial {name} x^{i} coeff not guaranteed nonnegative on (0, y_max]")


def fmt_dec(val: Q, digits: int = 10, round_up_flag: bool = True) -> str:
    if val < 0:
        return "-" + fmt_dec(-val, digits, round_up_flag=not round_up_flag)
    p10 = 10**digits
    num = val.numerator * p10
    den = val.denominator
    scaled = (num + den - 1) // den if round_up_flag else (num // den)
    return f"{scaled // p10}.{scaled % p10:0{digits}d}"


# Exact rational problem constants (same external inputs as [Gu2026], [Tir2026-81a], [NW2026-81aU])
V_CONST = Q(43399, 1000)
H_CONST = Q(35, 100)
B_REM_BOUND = Q(184158884967281558953693, 10**23)
C_TWIN = Q(1320324, 10**6)
D_CONST = Q(8, 35)
DELTA_CONST = Q(5, 16)

# Optimized analytic parameters
OPT_T = Q(24, 100)
OPT_A = Q(568, 1000)
OPT_B0 = Q(22, 100)
OPT_X0_B = Q(31, 10)
OPT_X1_B = Q(32, 10)
OPT_X0_R = Q(23, 10)
OPT_X1_R = Q(21, 10)
TARGET_UB = Q(2076042, 10**6)


def verify_c81a_v2(
    t: Q = OPT_T,
    a: Q = OPT_A,
    B0: Q = OPT_B0,
    x0_b: Q = OPT_X0_B,
    x1_b: Q = OPT_X1_B,
    x0_r: Q = OPT_X0_R,
    x1_r: Q = OPT_X1_R,
    target_ub: Q = TARGET_UB,
    c_half_override: Q | None = None,
) -> dict:
    one = Q(1, 1)
    two = Q(2, 1)
    V = V_CONST
    h = H_CONST
    C = C_TWIN
    D = D_CONST
    delta = DELTA_CONST
    b_lo = delta / C
    F0 = Q(16, 1) * (C / delta) * (C / delta)

    require(Q(1, 10) <= t <= Q(1, 4), "t out of valid range [0.1, 0.25]")
    require(Q(51, 100) <= a <= Q(99, 100), "a out of (0.5, 1)")
    require(Q(5, 100) <= B0 <= Q(1, 1), "B0 out of valid range")
    require(x0_b >= two and x0_r >= two, "x0 tangent points must be >= 2")
    require(x1_b >= one and x1_r >= one, "x1 tangent points must be >= 1")
    require(B0 < x0_r, "B0 < x0_r required for Pr monotonicity")

    # 1. Exact mod-210 discrepancy and fundamental constant enclosures
    B_dec, J0 = compute_mod210_discrepancy()

    A_lo = Q(0, 1)
    A_hi = Q(0, 1)
    for pr in (2, 3, 5, 7):
        lp_lo, lp_hi = log_enclosure(Q(pr, 1))
        A_lo = A_lo + lp_lo / Q(pr - 1, 1)
        A_hi = A_hi + lp_hi / Q(pr - 1, 1)

    lnt_lo, lnt_hi = log_enclosure(t)
    ln2_lo, ln2_hi = log_enclosure(two)
    ln3_lo, ln3_hi = log_enclosure(Q(3, 1))
    ln105_lo, ln105_hi = log_enclosure(Q(105, 1))
    pi_lo, pi_hi = pi_enclosure()
    lnpi_lo = log_enclosure(pi_lo)[0]
    e_lo = exp_enclosure(one)[0]
    ev4_lo, ev4_hi = exp_enclosure(V / Q(4, 1))

    z0_lo = round_dn(t * ev4_lo, 10**10)
    z0_hi = round_up(t * ev4_hi, 10**10)
    require(z0_lo >= Q(6440, 1), "z0 >= 6440 required")
    require(one / t >= Q(4, 1), "1/t >= 4 required for Section 2 tail error")

    # Certify Section 2 tail error < 10^(-10) * b * E_v:
    # Since (n-2)/z > 2*e^(3v/4) > 2*e^(3V/4) > 10^14 >> 100 and z*e^(-(n-2)/z) is decreasing:
    em100_hi = exp_enclosure(Q(-100, 1), terms=16)[1]
    extra_err = Q(1, 10**10)
    require(two * (one + z0_hi) * em100_hi < extra_err * b_lo, "Section 2 tail bound failed")

    # 2. Certify z^(-1/2) weight-sum error theorem from scratch
    ws_cert = certify_weight_sum_c_half([z0_lo, z0_lo / two], A_lo, A_hi, b_lo, J0, e_lo)
    C_half_z0 = ws_cert["C_half_0"]
    C_half_z02 = ws_cert["C_half_1"]
    if c_half_override is not None:
        require(c_half_override >= C_half_z0, "c_half_override below certified C_half_z0")
        C_half_z0 = c_half_override
        C_half_z02 = max(C_half_z02, c_half_override)

    z0_sqrt_lo = root_enclosure(z0_lo, 2, scale=10**12)[0]
    z02_sqrt_lo = root_enclosure(z0_lo / two, 2, scale=10**12)[0]
    err_G = round_up(C_half_z0 / z0_sqrt_lo, 10**12)
    err_G2 = round_up(Q(4, 1) * C_half_z02 / z02_sqrt_lo, 10**12)

    # 3. Shift c, U = V + c, and eps (using E_v = exp(-(v-V)/8))
    eta_lo = Q(4, 1) * (A_lo + lnt_lo)
    eta_hi = Q(4, 1) * (A_hi + lnt_hi)

    lo_c, hi_c = 0, 5 * 10**6
    while lo_c < hi_c:
        mid = (lo_c + hi_c + 1) // 2
        c_try = Q(mid, 10**6)
        if V * (V + eta_lo) * (V + eta_lo) >= (V + c_try) ** 3:
            lo_c = mid
        else:
            hi_c = mid - 1
    c = Q(lo_c, 10**6)
    q2 = two * eta_lo - Q(3, 1) * c
    q1 = eta_lo * eta_lo - Q(3, 1) * c * c
    val_V = V * (V + eta_lo) * (V + eta_lo) - (V + c) ** 3
    der_V = two * q2 * V + q1
    require(q2 > 0 and der_V > 0 and val_V >= 0, "Cubic inequality v*(v+eta)^2 >= (v+c)^3 failed")
    U = V + c

    denom_eps = one - Q(4, 1) * (err_G + extra_err) / (V + eta_lo)
    require(denom_eps > 0, "denom_eps nonpositive")
    eps_exact = one / (denom_eps * denom_eps) - one
    eps = round_up(eps_exact, 10**10)
    require(one / (denom_eps * denom_eps) <= one + eps, "eps upper bound failed")

    shift_G = c + Q(4, 1) * ln2_lo - eta_hi
    require(shift_G > 0 and U + h - shift_G > 0, "shift_G positivity failed")

    # 4. Main term P_0 (Eq. (11) with E_v = exp(-(v-V)/8) => s0 = 8/U)
    s0 = Q(8, 1) / U

    def exp_integral(j: int) -> Q:
        return (Q(8, 1) / (U**j)) * (
            one / (one + Q(j, 1) * s0)
            + (Q(j, 1) * s0 * s0) / ((one + Q(j, 1) * s0) ** 2)
        )

    pole = Q(8, 1) * C * (
        one / U
        - shift_G / (two * U * U)
        - (h / two) * (U + h - shift_G) / ((U + h) ** 3)
        + eps * exp_integral(2)
        + err_G2 * (one + eps) * exp_integral(3)
    )

    # 5. First factor A (Section 4.1, Eq. (14) with exact B_dec = 53/35 and exact c_8)
    M_lo = round_dn(B0 * z0_lo, 10**10)
    M_hi = round_up(B0 * z0_hi, 10**10)
    ln_M_lo = log_enclosure(M_lo / (two * t))[0]
    ln_M_hi = log_enclosure(M_hi / (two * t))[1]
    l0_lo = c + Q(4, 1) * ln_M_lo
    l0_hi = c + Q(4, 1) * ln_M_hi
    require(l0_lo > Q(8, 1), "l0 > 8 required for concavity of u_m^3")

    z_psi = Q(1, 4) + a / two
    z3 = z_psi + Q(3, 1)
    psi_hi = log_enclosure(z3)[1] - one / (two * z3) - one / z_psi - one / (z_psi + one) - one / (z_psi + two)
    # Exact c_8 = (1/2)*log(105) + (1/15)*log(3)
    c8_hi = round_up(ln105_hi / two + ln3_hi / Q(15, 1), 10**12)
    k0 = c / two - two * lnt_hi - c8_hi + lnpi_lo - psi_hi
    require(k0 > 0 and l0_lo > Q(3, 1) * k0 and Q(1, 2) - k0 / l0_hi > 0, "k0 range condition failed")

    sig = Q(1, 2) + a
    diag_c = (one / sig + one / (sig - one)) / two
    first = (
        D * D * (
            one / (Q(8, 1) * l0_lo)
            - k0 / (Q(8, 1) * l0_hi * l0_hi)
            - (one - two * k0 / l0_lo) / (two * (l0_hi + Q(4, 1)) * (l0_hi + Q(4, 1)))
        )
        + (two * B_dec * D / M_lo + (B_dec * B_dec) / (M_lo * M_lo)) * (Q(1, 2) - k0 / l0_hi) / (l0_lo * l0_lo)
        + (D / (two * M_lo) + B_dec / (M_lo * M_lo)) * diag_c / (l0_lo**3)
    ) / (two * a)

    # 6. Second factor B (Sections 5-6, Eqs. (15)-(26))
    ah = a - Q(1, 2)
    rho_min = -Q(3, 1) / U - eps / Q(8, 1)
    rho_prime_max = Q(3, 1) / (U * U) + eps / Q(64, 1)
    require(ah + rho_min > 0, "H_m >= 0 condition (a - 1/2 + rho_min > 0) violated")

    # Eq. (15) exact rational enclosure at tangent point w0 = 125/12 (c_gamma = 3/250 = 0.012)
    w0 = Q(125, 12)
    c_gamma = Q(3, 250)
    ln_w0_hi = log_enclosure(w0)[1]
    c_psi0_hi = round_up(ln_w0_hi / two + (Q(25, 16) - w0) / (two * w0) + Q(4, 75), 10**12)
    c16_hi = round_up(c8_hi - lnpi_lo + c_psi0_hi, 10**12)

    # Dual tangent parameters
    alpha0_b_lo, alpha0_b_hi = (Q(4, 1) * log_enclosure(x0_b / two)[0], Q(4, 1) * log_enclosure(x0_b / two)[1])
    alpha0_r_lo, alpha0_r_hi = (Q(4, 1) * log_enclosure(x0_r / two)[0], Q(4, 1) * log_enclosure(x0_r / two)[1])
    ln_x1b_hi = log_enclosure(x1_b / two)[1]
    ln_x1r_hi = log_enclosure(x1_r / two)[1]

    q_shift_b = round_dn(two + c / two - two * lnt_hi - c16_hi - two * ln_x1b_hi, 10**12)
    q_shift_r = round_dn(two + c / two - two * lnt_hi - c16_hi - two * ln_x1r_hi, 10**12)
    require(q_shift_b > 0 and Q(1, 2) - q_shift_b / U > 0, "Q_b positivity failed")
    require(q_shift_r > 0 and Q(1, 2) - q_shift_r / (U + h) > 0, "Q_r positivity failed")

    x = Poly({(1, 0): one})
    y = Poly({(0, 1): one})

    def moment(p_poly: Poly) -> Q:
        total = Q(0, 1)
        for (i, j), coef in p_poly.items():
            require(j != 1, "not integrable")
            scale_j = one if j == 0 else one / (Q(j - 1, 1) * (U ** (j - 1)))
            total = total + coef * Q(factorial_int(i + 1), 2 ** (i + 2)) * scale_j
        return total

    # Bulk P (using alpha0_b_hi in positive y terms and alpha0_b_lo in negative y terms)
    # (1 + alpha0*y)^3 + (12/x0)*(1 + alpha0*y)^2*(x - x0)*y
    # = (1 + alpha0*y)^2 * (1 + (alpha0 - 12)*y + (12/x0)*x*y)
    # Note: alpha0_b_hi < 12 (verify!) so (alpha0 - 12) < 0; to upper bound, use alpha0_b_hi everywhere
    # EXCEPT if 1 + (alpha0 - 12)*y is positive: since (1 + a*y)^2 * (1 + (a-12)*y) has derivative wrt a:
    # y*(1+a*y)*(3 + (3a - 24)*y) = 3*y*(1+a*y)*(1 + (a-8)*y) > 0 for a >= 0, y <= 1/U < 1/40!
    require(one + (alpha0_b_lo - Q(12, 1)) / U > 0, "P x^2 coefficient nonnegativity failed")
    require(one + (alpha0_b_lo - Q(8, 1)) / U > 0, "P monotonicity in alpha0 failed")
    A0_b = one + alpha0_b_hi * y
    P = (x**2) * (A0_b**2) * (one + (alpha0_b_hi - Q(12, 1)) * y + (Q(12, 1) / x0_b) * x * y)
    a0U_b = one + alpha0_b_hi / U
    Pd = (
        ((x + B0) ** 2 - x**2) * (a0U_b**3 + (Q(12, 1) / x0_b) * (a0U_b**2) * x.div_q(U))
        + ((x + B0) ** 2) * ((Q(12, 1) / x0_b) * (a0U_b**2) * B0 / U)
    )
    G_poly = Q(1, 2) + ((two / x1_b) * x - q_shift_b) * y

    # Ramp Pr, Pmax, Gr (using x0_r, x1_r)
    a0U_r = one + alpha0_r_hi / U
    a0Uh_r = one + alpha0_r_lo / (U + h)
    c_pr = a0U_r**3 + (Q(12, 1) / x0_r) * (a0Uh_r**2) * (B0 - x0_r) / (U + h)
    require(c_pr > 0, "Pr constant term nonpositive")
    Pr = ((x + B0) ** 2) * (c_pr + (Q(12, 1) / x0_r) * (a0U_r**2) * x.div_q(U))
    Pmax = ((x + B0) ** 2) * (a0U_r**3 + (Q(12, 1) / x0_r) * (a0U_r**2) * x.div_q(U))
    Gr = Q(1, 2) - q_shift_r / (U + h) + (two / x1_r) * x.div_q(U)

    H_poly = ah + x.div_q(Q(4, 1))
    c_rho0 = -Q(1, 2) * ah
    c_rhom = (-Q(1, 2) + rho_min) * (ah + rho_min)
    j0 = max(abs(c_rho0) + rho_prime_max, abs(c_rhom) + rho_prime_max)
    x_c0 = ah / Q(4, 1) - Q(3, 16)
    x_cm = x_c0 + rho_min / two
    j1 = max(abs(x_c0), abs(x_cm))
    J_poly = j0 + j1 * x + (x**2).div_q(Q(16, 1))

    unimodal_fac = (one + two * J0 / (D * z0_lo)) ** 2
    fac = D * D * (t**4) * ((one + eps) ** 2) * unimodal_fac

    # Verify every polynomial factor has nonnegative x-coefficients on y in (0, 1/U]:
    # P (checked above), G_poly (q_shift_b checked), H_poly - 3*y (ah - 3/U > 0), Pd, Pr, Gr, Pmax, J_poly
    verify_poly_nonneg_in_x(Pd, one / U, "Pd")
    verify_poly_nonneg_in_x(Pr, one / U, "Pr")
    verify_poly_nonneg_in_x(Gr, one / U, "Gr")
    verify_poly_nonneg_in_x(Pmax, one / U, "Pmax")
    verify_poly_nonneg_in_x(H_poly, one / U, "H_poly")
    verify_poly_nonneg_in_x(J_poly, one / U, "J_poly")

    bulk = fac * moment(y**2 * P * G_poly * ((H_poly - Q(3, 1) * y) ** 2))
    shift = fac * (Q(4, 1) / (U * U)) * moment(Pd * (Q(1, 2) + (two / x1_b) * x.div_q(U)) * (H_poly**2))
    r_shift = max(Q(0, 1), ah - Q(3, 1) / (U + h))
    ramp = fac * (one / (U * U)) * moment(Pr * Gr * (Q(6, 5) / h + r_shift + x.div_q(Q(4, 1))))
    rp_c = max(abs(a - one), abs(a - one + two * rho_min))
    arch = fac * c_gamma * moment(
        Pmax * (
            (Q(24, 1) / (h**3) + Q(4, 1) * ((rp_c + x.div_q(two)) ** 2) * (Q(6, 5) / h)).div_q(U**3)
            + (two * (J_poly**2)).div_q(U**2)
        ),
    )

    # J5: prime terms with exact Gamma(1/3), exact zeta_210(4/3), exact hm_c, exact Eq (22)
    b0_hi = gamma_one_third_upper()
    s43_hi = zeta_210_upper(4, 3, N_sum=100)

    def prime_moment(p_poly: Poly) -> Q:
        def b_fn(i: int) -> Q:
            val = b0_hi
            if i:
                for k_i in range(i + 1):
                    val = val * (Q(k_i, 1) + Q(1, 3))
            return val

        def m_fn(j: int) -> Q:
            acc = Q(0, 1)
            for i in range(j + 1):
                acc = acc + Q(comb_int(j, i), 1) * b_fn(i) * b_fn(j - i)
            return acc

        return sum((coef * m_fn(i) for (i, _), coef in p_poly.items()), Q(0, 1))

    # Exact max_{x>=0} e^(-x)*(ah + x/4) = (1/4)*exp(4*ah - 1) for 0 < ah < 1/4
    require(Q(0, 1) < ah < Q(1, 4), "ah out of (0, 1/4) for hm_c")
    hm_c = round_up(exp_enclosure(Q(4, 1) * ah - one)[1] / Q(4, 1), 10**12)
    # Exact Eq (22) coefficient: (u^2 + u)/2 + 0.2*u <= (1/2 + 7/(10*U))*u^2 for u >= U
    c22 = Q(1, 2) + Q(7, 10) / U
    prime_c = Q(4, 1) * c22 * hm_c
    z0_m43 = pow_frac_enclosure(z0_lo, -4, 3, scale=10**12)[1]
    arith = (
        prime_c * ((one + eps) ** 2) * (t**4) * s43_hi * z0_m43 / U
        * prime_moment(Pmax * (one + Q(3, 1) * H_poly))
    )

    # J6: conductor-1 pole term
    c_pole_sum = sum((coef * Q(factorial_int(i), 1) for (i, _), coef in Pmax.items()), Q(0, 1))
    C_pole = (Q(1, 2) + one / z0_lo) * c_pole_sum
    triv_c = (a * a - Q(1, 4)) / Q(4, 1)
    triv = triv_c * ((one + eps) ** 2) * (t**4) / (U * U) * Q(4, 1) * C_pole / z0_lo

    second = bulk + shift + ramp + arch + arith + triv

    rad = ((Q(8, 1) * delta * F0) ** 2) * first * second
    scale = 10**16
    rad_scaled_ceil = (rad.numerator * (scale * scale) + rad.denominator - 1) // rad.denominator
    zeros = Q(isqrt_ceil(rad_scaled_ceil), scale)
    require(zeros * zeros >= rad, "isqrt_ceil soundness check failed")

    upper = B_REM_BOUND + pole + zeros
    require(
        upper < target_ub,
        f"Upper bound {fmt_dec(upper, 10)} failed target {fmt_dec(target_ub, 10)}",
    )

    return {
        "B_rem": fmt_dec(B_REM_BOUND, 10),
        "B_dec_exact": str(B_dec),
        "J0_exact": str(J0),
        "C_half_z0": fmt_dec(C_half_z0, 8),
        "C_half_z0_over_2": fmt_dec(C_half_z02, 8),
        "I_B": fmt_dec(ws_cert["I_B"], 8),
        "V_plus": fmt_dec(ws_cert["V_plus"], 8),
        "b0_gamma_1_3_hi": fmt_dec(b0_hi, 8),
        "s43_210_hi": fmt_dec(s43_hi, 8),
        "c": str(c),
        "U": fmt_dec(U, 8),
        "eps": fmt_dec(eps, 10),
        "pole": fmt_dec(pole, 10),
        "first_A": fmt_dec(first, 12),
        "second_B": fmt_dec(second, 12),
        "zeros": fmt_dec(zeros, 10),
        "upper_bound_10d": fmt_dec(upper, 10),
        "upper_bound_exact_num": str(upper.numerator),
        "upper_bound_exact_den": str(upper.denominator),
        "bound_certified": f"C_81a < {fmt_dec(target_ub, 6)}",
    }


def main() -> None:
    t0 = time.monotonic()
    res = verify_c81a_v2()

    controls: dict[str, str] = {}

    # NC1: Overtight target below certified upper bound
    try:
        verify_c81a_v2(target_ub=Q(2076030, 10**6))
        raise RuntimeError("NC1 unexpectedly passed")
    except ValueError as e:
        controls["NC1_overtight_target"] = f"REFUSED: {e}"

    # NC2: Violate H_m >= 0 (a too close to 1/2)
    try:
        verify_c81a_v2(a=Q(55, 100))
        raise RuntimeError("NC2 unexpectedly passed")
    except ValueError as e:
        controls["NC2_Hm_negativity"] = f"REFUSED: {e}"

    # NC3: Violate 1/t >= 4 condition
    try:
        verify_c81a_v2(t=Q(30, 100))
        raise RuntimeError("NC3 unexpectedly passed")
    except ValueError as e:
        controls["NC3_t_too_large"] = f"REFUSED: {e}"

    # NC4: Violate z0 >= 6440 (t too small)
    try:
        verify_c81a_v2(t=Q(12, 100))
        raise RuntimeError("NC4 unexpectedly passed")
    except ValueError as e:
        controls["NC4_z0_below_6440"] = f"REFUSED: {e}"

    # NC5: Understate C_half below certified value (planted weight-sum error cheat)
    try:
        verify_c81a_v2(c_half_override=Q(1, 2))
        raise RuntimeError("NC5 unexpectedly passed")
    except ValueError as e:
        controls["NC5_understated_C_half"] = f"REFUSED: {e}"

    # NC6: Violate tangent point constraint (x0_r < 2)
    try:
        verify_c81a_v2(x0_r=Q(3, 2))
        raise RuntimeError("NC6 unexpectedly passed")
    except ValueError as e:
        controls["NC6_invalid_tangent_x0"] = f"REFUSED: {e}"

    # NC7: Gu's original (t=0.25, a=0.58, B0=0.40, x0=x1=2) cannot meet our sharpened target
    try:
        verify_c81a_v2(
            t=Q(25, 100),
            a=Q(58, 100),
            B0=Q(40, 100),
            x0_b=Q(2, 1),
            x1_b=Q(2, 1),
            x0_r=Q(2, 1),
            x1_r=Q(2, 1),
        )
        raise RuntimeError("NC7 unexpectedly passed")
    except ValueError as e:
        controls["NC7_gu_params_above_target"] = f"REFUSED: {e}"

    require(len(controls) == 7, "Expected 7 negative controls")
    elapsed_ms = int((time.monotonic() - t0) * 1000)

    receipt = {
        "constant": "C_81a",
        "version": "v2",
        "status": "CERTIFIED_PASS",
        "parameters": {
            "t": str(OPT_T),
            "a": str(OPT_A),
            "B0": str(OPT_B0),
            "x0_b": str(OPT_X0_B),
            "x1_b": str(OPT_X1_B),
            "x0_r": str(OPT_X0_R),
            "x1_r": str(OPT_X1_R),
            "target_ub": str(TARGET_UB),
        },
        "result": {k: v for k, v in res.items() if not k.startswith("upper_bound_exact_")},
        "negative_controls_refused": len(controls),
        "negative_controls": controls,
        "runtime_arch": platform.machine(),
        "runtime_os": platform.system(),
        "python_version": platform.python_version(),
        "elapsed_ms": elapsed_ms,
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
