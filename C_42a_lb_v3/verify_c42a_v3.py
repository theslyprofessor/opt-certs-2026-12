#!/usr/bin/env python3
"""
Standalone pure-Python 3 stdlib zero-float verifier for Turan's pure power sum
constant C_42a (Erdos problem #519) uniform lower bound v3:

    R_n >= 5043/10000 = 0.5043  for all n >= 1,
    hence  C_42 >= 5043/10000 = 0.5043.

Strictly zero-float, zero-math, zero-true-division, zero-assert: uses only exact
Python arbitrary-precision `int` directed interval arithmetic (scale SC = 2^40).
Verifies:
  1. All global constants and algebraic identities in exact integer arithmetic:
     - q = 5043/10000, xi = q^2 - 1/4, c = 9652/10000
     - q^2 < 4*c^2*(1 - c^2)  (h >= c induction hypothesis)
     - t_max = (q - 1/2)/r < 6082/10^6  (where r = 1/sqrt(2))
     - Harmonic bound with alpha = 5/8, lambda = 41/500:
       * (41/500)*r + sqrt(xi) <= 1/8
       * 2000/533 > 1/(1 - r)
       * Exact polynomial identities for cHarm(m) and big-int check at m = 100
     - Shifted monotone variance SOS identity at c = 5/9
     - NEW v3: 3-term SOS telescoping lower bound on h = |U_k|/V_k using
       exact harmonic variance identity sum_{j=m}^{k-1} (H_{j,k-1} - 1)^2
       = (k - m) - (m - 1)*H_{m,k-1}^2 - H_{m,k-1} < k - m
     - NEW v3: Coupled (h, m2) bound at (c, lam) = (11/20, 1/4) with exact
       polynomial SOS / Positivstellensatz proof that
       sum_{j=m}^{k-1} ((j/k - 11/20) + (1/4)*(H_{j,k-1} - 1))^2 < (1/25)*(k - m)
       for all integers m >= 1, r >= 1 (k = m + r).
  2. Per-slab verification across 23 contiguous slabs covering [0, 6082/10^6]:
     - Exact big-int 5th-vs-8th power harmonic check of iHi
     - Monotone fixed-point v-bounds check (vLo, vHi)
     - Outer-arc exclusion check (forcing |Im(y)| <= 44/100, Re(y) > 0)
     - Complete preorder binary split tree coverage of [0, 1]^8 with Rules 0-3
  3. AST zero-float / zero-math / zero-div / zero-assert self-audit + 10 planted
     negative controls (all MUST be rejected).
"""

import ast
import gzip
import hashlib
import multiprocessing
import os
import sys
import time

SH = 40
SC = 1 << SH
SC_M1 = SC - 1


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def isqrt_floor(n: int) -> int:
    """Pure-integer exact floor(sqrt(n)) for n >= 0 (no math module)."""
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n: int) -> int:
    if n <= 0:
        return 0
    f = isqrt_floor(n)
    return f if f * f == n else f + 1


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def iv_const(num: int, den: int):
    return ((num << SH) // den, -((-(num << SH)) // den))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_clamp_nn(a):
    return (0 if a[0] < 0 else a[0], 0 if a[1] < 0 else a[1])


def iv_mul(a, b):
    alo, ahi = a
    blo, bhi = b
    if alo >= 0 and blo >= 0:
        return ((alo * blo) >> SH, (ahi * bhi + SC_M1) >> SH)
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    mn = p1
    if p2 < mn:
        mn = p2
    if p3 < mn:
        mn = p3
    if p4 < mn:
        mn = p4
    mx = p1
    if p2 > mx:
        mx = p2
    if p3 > mx:
        mx = p3
    if p4 > mx:
        mx = p4
    return (mn >> SH, (mx + SC_M1) >> SH)


def iv_sq(a):
    alo, ahi = a
    if alo >= 0:
        return ((alo * alo) >> SH, (ahi * ahi + SC_M1) >> SH)
    if ahi <= 0:
        return ((ahi * ahi) >> SH, (alo * alo + SC_M1) >> SH)
    p1 = alo * alo
    p2 = ahi * ahi
    mx = p1 if p1 > p2 else p2
    return (0, (mx + SC_M1) >> SH)


def iv_div_pos(a, b):
    alo, ahi = a
    blo, bhi = b
    if blo <= 0:
        raise ValueError("iv_div_pos requires strictly positive denominator")
    lo = (alo << SH) // bhi if alo >= 0 else (alo << SH) // blo
    hi = -((-(ahi << SH)) // blo) if ahi >= 0 else -((-(ahi << SH)) // bhi)
    return (lo, hi)


def iv_sqrt_nn(a):
    alo = 0 if a[0] < 0 else a[0]
    ahi = 0 if a[1] < 0 else a[1]
    return (isqrt_floor(alo << SH), isqrt_ceil(ahi << SH))


def iv_sqrt_hi(a) -> int:
    if a[1] <= 0:
        return 0
    return isqrt_ceil(a[1] << SH)


# Global constants for q = 5043/10000 = 0.5043
Q_NUM = 5043
Q_DEN = 10000
XI_NUM = 4 * Q_NUM * Q_NUM - Q_DEN * Q_DEN
XI_DEN = 4 * Q_DEN * Q_DEN
C_NUM = 9652
C_DEN = 10000
T_MAX_NUM = 6082  # in units of 10^-6 (since 0.0043*sqrt(2) = 0.00608111... < 6082/10^6)

Q_IV = iv_const(Q_NUM, Q_DEN)
Q2_IV = iv_const(Q_NUM * Q_NUM, Q_DEN * Q_DEN)
R_IV = iv_sqrt_nn(iv_const(1, 2))
XI_IV = iv_const(XI_NUM, XI_DEN)
C_IV = iv_const(C_NUM, C_DEN)
ONE_IV = (SC, SC)
TWO_IV = (2 * SC, 2 * SC)
HALF_IV = (SC >> 1, SC >> 1)
QUARTER_IV = (SC >> 2, SC >> 2)
ONE_PLUS_R_IV = iv_add(ONE_IV, R_IV)
ONE_MINUS_R_IV = iv_sub(ONE_IV, R_IV)
TWO_R_IV = iv_mul(TWO_IV, R_IV)
TWO_DIV_R_IV = iv_div_pos(TWO_IV, R_IV)
R_PLUS_INV_R_IV = iv_add(R_IV, iv_div_pos(ONE_IV, R_IV))

INV108_IV = iv_const(1, 108)
F25_324_IV = iv_const(25, 324)
INV48_IV = iv_const(1, 48)
INV16_IV = iv_const(1, 16)
INV25_IV = iv_const(1, 25)
C37_100_IV = iv_const(37, 100)
NINETEEN_100_IV = iv_const(19, 100)

# c0 = (r + 41/500) / (5/8) + max(1/(1 - r), 2000/533)
_c0_t1 = iv_div_pos(iv_add(R_IV, iv_const(41, 500)), iv_const(5, 8))
_c0_t2a = iv_div_pos(ONE_IV, ONE_MINUS_R_IV)
_c0_t2b = iv_const(2000, 533)
C0_HI = _c0_t1[1] + (_c0_t2a[1] if _c0_t2a[1] > _c0_t2b[1] else _c0_t2b[1])

M2A_C_IV = (
    iv_const(1, 4),
    iv_const(1, 2),
    iv_const(3, 4),
    iv_const(1, 1),
)
M2A_V_IV = (
    iv_const(7, 48),
    iv_const(1, 12),
    iv_const(7, 48),
    iv_const(1, 3),
)

# Precomputed 3-term SOS constants for h_lb (B0 in {24/100, 36/100, 44/100, 56/100})
HB_NUMS = (24, 36, 44, 56)
M2B_NUMS = (48, 58, 68)
_q2_div_c = iv_div_pos(Q2_IV, C_IV)


def _make_sos_pair(b_num: int):
    b0 = iv_const(b_num, 100)
    poly = iv_sub(iv_mul(TWO_IV, b0), iv_mul(QUARTER_IV, iv_sq(b0)))
    a_iv = iv_mul(QUARTER_IV, iv_sub(_q2_div_c, iv_mul(poly, C_IV)))
    b4_iv = iv_mul(QUARTER_IV, b0)
    return a_iv, iv_neg(a_iv), b4_iv


HB_PARAMS = tuple(_make_sos_pair(n) for n in HB_NUMS)
M2B_PARAMS = tuple(_make_sos_pair(n) for n in M2B_NUMS)


def _poly_add(p, q):
    res = dict(p)
    for k, v in q.items():
        nv = res.get(k, 0) + v
        if nv == 0:
            if k in res:
                del res[k]
        else:
            res[k] = nv
    return res


def _poly_sub(p, q):
    return _poly_add(p, {k: -v for k, v in q.items()})


def _poly_mul(p, q):
    res = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            key = (i1 + i2, j1 + j2)
            nv = res.get(key, 0) + v1 * v2
            if nv == 0:
                if key in res:
                    del res[key]
            else:
                res[key] = nv
    return res


def _poly_scale(p, s: int):
    if s == 0:
        return {}
    return {k: v * s for k, v in p.items()}


def _poly_shift(p, dm: int, dr: int):
    m_lin = {(1, 0): 1, (0, 0): dm}
    r_lin = {(0, 1): 1, (0, 0): dr}
    res = {}
    for (i, j), v in p.items():
        pm = {(0, 0): 1}
        for _ in range(i):
            pm = _poly_mul(pm, m_lin)
        pr = {(0, 0): 1}
        for _ in range(j):
            pr = _poly_mul(pr, r_lin)
        res = _poly_add(res, _poly_scale(_poly_mul(pm, pr), v))
    return res


def verify_global_identities() -> None:
    """Exact integer verification of all analytic constants & algebraic identities."""
    # 1. q^2 < 4 * c^2 * (1 - c^2)  (for h >= c induction)
    require(
        Q_NUM * Q_NUM * (C_DEN**4) < 4 * (C_NUM**2) * (C_DEN**2 - C_NUM**2) * (Q_DEN**2),
        "h >= c induction inequality failed",
    )

    # 2. t_max = (q - 1/2)/r < T_MAX_NUM/10^6
    require(
        2 * ((2 * Q_NUM - Q_DEN) ** 2) * (10**12) < (T_MAX_NUM**2) * ((2 * Q_DEN) ** 2),
        "t_max upper bound failed",
    )

    # 3. Harmonic exponent alpha = 5/8, lambda = 41/500:
    #    Need (41/500)*r + sqrt(xi) <= 1/8
    lhs = iv_add(iv_mul(iv_const(41, 500), R_IV), iv_sqrt_nn(XI_IV))
    require(lhs[1] <= iv_const(1, 8)[0], f"alpha=5/8 condition failed: {lhs}")

    # 4. Verify (1/(2*lam))/(1 + 5/8) = 2000/533 > 1/(1 - r)
    require(_c0_t2b[0] > _c0_t2a[1], "2000/533 > 1/(1-r) check failed")

    # 5. Verify polynomial identities for cHarm(m) = prod_{j=1}^m (1 + 5/(8*j))
    def comb(n: int, k: int) -> int:
        res = 1
        for i in range(k):
            res = res * (n - i) // (i + 1)
        return res

    p1 = [comb(5, a) for a in range(6)]
    rhs = [comb(8, a) * (8**a) * (5 ** (8 - a)) for a in range(9)]
    lhs_mono = [0] * 9
    for a in range(6):
        lhs_mono[a + 3] = (8**8) * p1[a]
    for a in range(9):
        require(rhs[a] - lhs_mono[a] >= 0, f"cHarm mono poly failed at {a}")

    p2 = [0] * 8
    for a in range(6):
        p2[a] += p1[a]
        p2[a + 2] += p1[a]
    lhs_step = [0] * 9
    for a in range(8):
        lhs_step[a + 1] = (8**8) * p2[a]
    diff = [lhs_step[a] - rhs[a] for a in range(9)]
    shift = [0] * 9
    for a in range(9):
        for b in range(a + 1):
            shift[b] += diff[a] * comb(a, b)
    for idx_c, c_val in enumerate(shift):
        require(c_val >= 0, f"cHarm step poly failed at {idx_c}")

    # Exact big-int check at m = 100: cHarm(100)^8 / (101^5 * (1 - 2/101)) <= 97/40
    num, den = 1, 1
    for j in range(1, 101):
        num *= 8 * j + 5
        den *= 8 * j
    require(40 * (num**8) <= 97 * (den**8) * (101**4) * 99, "cHarm(100) bound failed")

    # 6. Verify shifted monotone variance SOS polynomial identity at c = 5/9
    for m in range(1, 5):
        for r in range(1, 5):
            k = m + r
            lhs_sos = 3 * (k**3) + 25 * (k**2) * r - 4 * sum((9 * j - 5 * k) ** 2 for j in range(m, k))
            rhs_sos = 3 * ((m - 1) * ((m - 5 * r) ** 2) + m * m + 38 * m * r + 19 * r * (r - 1) + r)
            require(lhs_sos == rhs_sos and rhs_sos > 0, f"c=5/9 SOS failed at m={m}, r={r}")

    # 7. Verify all 3-term SOS B0 parameters lie in (0, 8) (so 2*B0 - B0^2/4 > 0)
    for b_num in HB_NUMS + M2B_NUMS:
        require(0 < b_num < 800, f"B0={b_num}/100 outside (0, 8)")

    # 8. NEW v3: Exact integer verification of the coupled (h, m2) variance bound
    #    sum_{j=m}^{k-1} ((j/k - 11/20) + (1/4)*(H_{j,k-1} - 1))^2 < (1/25)*(k - m)
    #    for ALL integers m >= 1, r >= 1 (k = m + r).
    #    8a. Case m = 1: Q1(r) = 400*(r+1)^2 * [r/25 - (t1 + r/16 + t3 - r/(16*(r+1)))]
    #        Verify degree-3 polynomial Q1(r) = 10 + 60*(r-1) + 45*(r-1)*(r-2) + ... has
    #        exact positive finite differences (10, 60, 90, 40, 0).
    q1_vals = []
    for r in range(1, 6):
        k = r + 1
        # 400*k^2 * sum_{j=1}^{k-1} (j/k - 11/20)^2 = sum (20*j - 11*k)^2
        t1_scaled = sum((20 * j - 11 * k) ** 2 for j in range(1, k))
        # 400*k^2 * (r/25 - r/16 - r*(2 - k)/(8*k) + r/(16*k))
        # = 16*k^2*r - 25*k^2*r - 50*k*r*(2 - k) + 25*k*r
        rhs_scaled = 16 * k * k * r - 25 * k * k * r - 50 * k * r * (2 - k) + 25 * k * r
        q1_vals.append(rhs_scaled - t1_scaled)
    d1 = [q1_vals[i + 1] - q1_vals[i] for i in range(4)]
    d2 = [d1[i + 1] - d1[i] for i in range(3)]
    d3 = [d2[i + 1] - d2[i] for i in range(2)]
    d4 = [d3[i + 1] - d3[i] for i in range(1)]
    require(
        q1_vals[0] > 0 and d1[0] > 0 and d2[0] > 0 and d3[0] > 0 and d4[0] == 0,
        f"Case m=1 coupled variance failed: {q1_vals}",
    )

    #    8b. Case m >= 2, r >= 1: exact integer bivariate polynomials G2a (SOS) & G2b (Positivstellensatz)
    M = {(1, 0): 1}
    R = {(0, 1): 1}
    ONE = {(0, 0): 1}
    K = _poly_add(M, R)
    K2 = _poly_mul(K, K)
    M2 = _poly_mul(M, M)
    M_1 = _poly_sub(M, ONE)

    def sum_sq_poly(N):
        return _poly_mul(_poly_sub(N, ONE), _poly_mul(N, _poly_sub(_poly_scale(N, 2), ONE)))

    # Multiply base_6k2 by 200 to stay in exact integers: base_1200k2 = 1200*k^2*(r/25 - t1 - t2 - t3)
    s2_num = _poly_sub(sum_sq_poly(K), sum_sq_poly(M))  # = 6 * sum j^2
    twoM_r_1 = _poly_sub(_poly_add(_poly_scale(M, 2), R), ONE)
    t1_1200k2 = _poly_add(
        _poly_sub(_poly_scale(s2_num, 200), _poly_scale(_poly_mul(K, _poly_mul(R, twoM_r_1)), 660)),
        _poly_scale(_poly_mul(K2, R), 363),
    )
    three_sub = _poly_sub(_poly_scale(ONE, 3), _poly_add(_poly_scale(M, 2), R))
    base_1200k2 = _poly_sub(
        _poly_sub(
            _poly_scale(_poly_mul(K2, R), -27),
            _poly_scale(_poly_mul(K, _poly_mul(R, three_sub)), 150),
        ),
        t1_1200k2,
    )
    B_80k = _poly_sub(_poly_scale(_poly_mul(M_1, _poly_add(M, _poly_scale(R, 11))), 2), _poly_scale(K, 5))

    # G2a_full = 2400*k^2*m^2*gap_2a = 2*m^2*base_1200k2 - (-150*k^2*(m-1)*r^2 + 30*k*m*r*B_80k)
    t4_2a_scaled = _poly_add(
        _poly_scale(_poly_mul(K2, _poly_mul(M_1, _poly_mul(R, R))), -150),
        _poly_scale(_poly_mul(K, _poly_mul(M, _poly_mul(R, B_80k))), 30),
    )
    G2a_full = _poly_sub(_poly_scale(_poly_mul(base_1200k2, M2), 2), t4_2a_scaled)
    require(all(j >= 1 for (_, j) in G2a_full), "G2a_full not divisible by r")
    G2a = {(i, j - 1): v for (i, j), v in G2a_full.items()}
    G2a_sh = _poly_shift(G2a, 2, 1)
    # Subtract SOS: m1*r1*(15*m1 - 11*r1)^2 + r1*(16*m1 - 10*r1)^2
    sos1 = _poly_mul(_poly_mul(M, R), _poly_mul(_poly_sub(_poly_scale(M, 15), _poly_scale(R, 11)), _poly_sub(_poly_scale(M, 15), _poly_scale(R, 11))))
    sos2 = _poly_mul(R, _poly_mul(_poly_sub(_poly_scale(M, 16), _poly_scale(R, 10)), _poly_sub(_poly_scale(M, 16), _poly_scale(R, 10))))
    rem_2a = _poly_sub(G2a_sh, _poly_add(sos1, sos2))
    require(all(v >= 0 for v in rem_2a.values()) and rem_2a.get((0, 0), 0) > 0, "G2a SOS proof failed")

    # G2b = 4800*k^2*(m-1)*gap_2b = 4*(m-1)*base_1200k2 - 3*B_80k^2
    G2b = _poly_sub(_poly_scale(_poly_mul(M_1, base_1200k2), 4), _poly_scale(_poly_mul(B_80k, B_80k), 3))
    D_poly = _poly_sub(_poly_scale(_poly_mul(K, _poly_mul(M_1, R)), 10), _poly_mul(M, B_80k))
    mult_2b = _poly_add(_poly_scale(M, 11), _poly_scale(R, 6))
    rem_2b = _poly_shift(_poly_sub(G2b, _poly_mul(D_poly, mult_2b)), 2, 1)
    require(all(v >= 0 for v in rem_2b.values()) and rem_2b.get((0, 0), 0) > 0, "G2b Positivstellensatz proof failed")


def check_iHi(tHiNum: int, iHi: int) -> bool:
    """Exact big-int check: (iHi/SC)^5 >= (97/40) * ((C0_HI/SC) * (tHiNum/10^6))^8."""
    if iHi < 0:
        return False
    if iHi >= (SC >> 1):
        return True
    lhs = 40 * (iHi**5) * (SC**3) * (10**48)
    rhs = 97 * ((C0_HI * tHiNum) ** 8)
    return lhs >= rhs


def check_v_bounds(tHiNum: int, iHi: int, vLo: int, vHi: int) -> bool:
    """Verify vLo <= v <= vHi via valid fixed-point step from vh_0 = (r + tHi).hi."""
    if vLo <= 0 or vLo > vHi:
        return False
    tHiIv = iv_const(tHiNum, 1000000)
    vh = iv_add(R_IV, tHiIv)[1]
    for _ in range(25):
        vhIv = (vh, vh)
        dv = iv_sqrt_nn(iv_mul(vhIv, iv_add(iv_mul(TWO_IV, iv_mul(XI_IV, vhIv)), iv_mul(TWO_IV, tHiIv))))
        num = iv_add(
            ONE_IV,
            iv_add(
                dv,
                iv_add(
                    iv_div_pos(tHiIv, R_IV),
                    iv_mul(R_IV, iv_mul(iv_add(R_IV, tHiIv), (iHi, iHi))),
                ),
            ),
        )
        nxt = iv_div_pos(num, R_PLUS_INV_R_IV)[1]
        if nxt < vh:
            vh = nxt
        else:
            break
    if vh > vHi:
        return False
    vhIv = (vHi, vHi)
    dv = iv_sqrt_nn(iv_mul(vhIv, iv_add(iv_mul(TWO_IV, iv_mul(XI_IV, vhIv)), iv_mul(TWO_IV, tHiIv))))
    vLo_calc = iv_div_pos(iv_sub(ONE_IV, dv), R_PLUS_INV_R_IV)[0]
    return vLo <= vLo_calc


def check_outer_arc(tLoNum: int, tHiNum: int, iHi: int, vLo: int, vHi: int) -> bool:
    """Verify Re(y) <= 9/10 implies |w0| > q, forcing |Im(y)| <= 44/100 and Re(y) > 0."""
    if vLo <= 0:
        return False
    tIv = ((tLoNum << SH) // 1000000, -((-(tHiNum << SH)) // 1000000))
    sIv = iv_add(R_IV, tIv)
    rV = iv_div_pos(sIv, (vLo, vHi))
    baseSqLo = iv_mul(NINETEEN_100_IV, iv_sq(rV))[0]
    baseLo = isqrt_floor(baseSqLo << SH) if baseSqLo > 0 else 0
    shiftHi = iv_div_pos(iv_mul((iHi, iHi), iv_add(sIv, Q_IV)), (vLo, vLo))[1]
    return baseLo - shiftHi > Q_IV[1]


def select_m2(mode: int, s, v, vM, mNorm, gamM, invK, tIv, h, q0Hi: int, remNumHi: int, wSubLo: int, tTermHi: int) -> int:
    if mode == 0:
        return mNorm[1]
    if mode == 1:
        rg = iv_mul(R_IV, gamM)
        if rg[0] <= 0:
            return mNorm[1]
        cg = iv_div_pos(TWO_IV, rg)
        varFac = iv_add(iv_mul(s, INV108_IV), iv_mul(vM, F25_324_IV))
        rn = 0 if remNumHi < 0 else remNumHi
        sq = iv_sqrt_hi(iv_mul(varFac, (rn, rn)))
        base = SC - wSubLo + tTermHi
        num = (base + ((cg[0] * sq) >> SH), base + ((cg[1] * sq + SC_M1) >> SH))
        den = (SC + cg[0], SC + cg[1])
        return iv_div_pos(num, den)[1]
    if mode == 7:
        rg = iv_mul(R_IV, gamM)
        if rg[0] <= 0:
            return mNorm[1]
        cg = iv_div_pos(TWO_IV, rg)
        varFac = iv_add(iv_mul(s, INV48_IV), iv_mul(vM, INV16_IV))
        rn = 0 if remNumHi < 0 else remNumHi
        sq = iv_sqrt_hi(iv_mul(varFac, (rn, rn)))
        base = SC - wSubLo + tTermHi
        num = (base + ((cg[0] * sq) >> SH), base + ((cg[1] * sq + SC_M1) >> SH))
        den = (SC + cg[0], SC + cg[1])
        return iv_div_pos(num, den)[1]
    if 8 <= mode <= 10:
        a_iv, neg_a_iv, b4_iv = M2B_PARAMS[mode - 8]
        rg = iv_mul(R_IV, gamM)
        if rg[0] <= 0:
            return mNorm[1]
        denom = (SC + rg[0], SC + rg[1])
        cRD = iv_div_pos(neg_a_iv, denom)
        if cRD[0] <= 0:
            return mNorm[1]
        cV = iv_add(iv_div_pos(a_iv, denom), b4_iv)
        cV_pos_hi = cV[1] if cV[1] > 0 else 0
        t_div_v = iv_div_pos(tIv, v)
        d_fac = (C37_100_IV[0] + invK[0], C37_100_IV[1] + invK[1])
        term_D_hi = iv_mul(cRD, iv_mul(d_fac, t_div_v))[1]
        one_minus_h_lo = SC - h[1]
        num_lin_hi = cV_pos_hi + term_D_hi - one_minus_h_lo
        cRD_r = iv_mul(cRD, R_IV)
        if cRD_r[0] <= 0:
            return mNorm[1]
        lin_scale = iv_div_pos(v, cRD_r)
        if num_lin_hi >= 0:
            lin_hi = (num_lin_hi * lin_scale[1] + SC_M1) >> SH
        else:
            lin_hi = ceil_div(num_lin_hi * lin_scale[0], SC)
        rn = 0 if remNumHi < 0 else remNumHi
        sq = iv_sqrt_hi(iv_mul(INV25_IV, iv_mul(vM, (rn, rn))))
        b2_hi = sq + ceil_div(lin_hi, 4)
        cg = iv_div_pos(TWO_IV, rg)
        cg_b2 = iv_mul(cg, (b2_hi, b2_hi))
        base = SC - wSubLo + tTermHi
        num = (base + cg_b2[0], base + cg_b2[1])
        den = (SC + cg[0], SC + cg[1])
        return iv_div_pos(num, den)[1]
    if mode == 2:
        varFac = iv_add(iv_mul(s, INV48_IV), iv_mul(vM, INV16_IV))
        q0p = 0 if q0Hi < 0 else q0Hi
        sq = iv_sqrt_hi(iv_mul(varFac, (q0p, q0p)))
        lin = iv_mul(HALF_IV, iv_mul(iv_sub(gamM, R_IV), vM))
        b2r_hi = lin[1] + sq
        num_hi = SC - wSubLo + tTermHi + 4 * b2r_hi
        return -((-num_hi) // 5)
    if 3 <= mode <= 6:
        k = mode - 3
        q0p = 0 if q0Hi < 0 else q0Hi
        sq = iv_sqrt_hi(iv_mul(iv_mul(s, M2A_V_IV[k]), (q0p, q0p)))
        lin = iv_mul(M2A_C_IV[k], iv_mul(iv_sub(gamM, R_IV), vM))
        b2r_hi = lin[1] + sq
        num_hi = SC - wSubLo + tTermHi + 4 * b2r_hi
        return -((-num_hi) // 5)
    raise ValueError(f"Invalid m2Mode: {mode}")


def check_leaf(ranges, idx, sh, leaf_tokens) -> bool:
    rule = int(leaf_tokens[1])
    hMode = int(leaf_tokens[2])
    if hMode < -1 or hMode >= len(HB_PARAMS):
        return False

    r0_lo, r0_w = ranges[0]
    i0, s0 = idx[0], sh[0]
    v = (r0_lo + ((r0_w * i0) >> s0), r0_lo + ((r0_w * (i0 + 1) + (1 << s0) - 1) >> s0))

    r1_lo, r1_w = ranges[1]
    i1, s1 = idx[1], sh[1]
    invK = (r1_lo + ((r1_w * i1) >> s1), r1_lo + ((r1_w * (i1 + 1) + (1 << s1) - 1) >> s1))

    r2_lo, r2_w = ranges[2]
    i2, s2 = idx[2], sh[2]
    th = (r2_lo + ((r2_w * i2) >> s2), r2_lo + ((r2_w * (i2 + 1) + (1 << s2) - 1) >> s2))

    r3_lo, r3_w = ranges[3]
    i3, s3 = idx[3], sh[3]
    z = (r3_lo + ((r3_w * i3) >> s3), r3_lo + ((r3_w * (i3 + 1) + (1 << s3) - 1) >> s3))

    r4_lo, r4_w = ranges[4]
    i4, s4 = idx[4], sh[4]
    uRe = (r4_lo + ((r4_w * i4) >> s4), r4_lo + ((r4_w * (i4 + 1) + (1 << s4) - 1) >> s4))

    r5_lo, r5_w = ranges[5]
    i5, s5 = idx[5], sh[5]
    h = (r5_lo + ((r5_w * i5) >> s5), r5_lo + ((r5_w * (i5 + 1) + (1 << s5) - 1) >> s5))

    r6_lo, r6_w = ranges[6]
    i6, s6 = idx[6], sh[6]
    yIm = (r6_lo + ((r6_w * i6) >> s6), r6_lo + ((r6_w * (i6 + 1) + (1 << s6) - 1) >> s6))

    r7_lo, r7_w = ranges[7]
    i7, s7 = idx[7], sh[7]
    tIv = (r7_lo + ((r7_w * i7) >> s7), r7_lo + ((r7_w * (i7 + 1) + (1 << s7) - 1) >> s7))

    s = (R_IV[0] + tIv[0], R_IV[1] + tIv[1])

    cEta = iv_mul(ONE_MINUS_R_IV, (s[0] + Q_IV[0], s[1] + Q_IV[1]))
    thLb2 = (tIv[0] << SH) // (2 * (cEta[1] + tIv[1]))
    thMinLo = invK[0] if invK[0] > thLb2 else thLb2
    if th[1] < thMinLo:
        return rule == 0
    if th[0] < thMinLo:
        th = (thMinLo, th[1])

    sInvK = iv_mul(s, invK)
    vM = (v[0] - sInvK[1], v[1] - sInvK[0])
    if vM[1] <= 0:
        return rule == 0
    if vM[0] <= 0:
        return False

    v_div_r = iv_div_pos(v, R_IV)
    th_t_div_r = iv_div_pos(iv_mul(th, tIv), R_IV)
    mNorm = (SC - v_div_r[1] + th_t_div_r[0], SC - v_div_r[0] + th_t_div_r[1])
    if mNorm[1] <= 0:
        return rule == 0
    if mNorm[0] <= 0:
        return False

    gamM = iv_div_pos(mNorm, vM)
    if gamM[0] <= 0:
        return False

    oneMinusTh = (SC - th[1], SC - th[0])
    thMinusInvK = iv_clamp_nn((th[0] - invK[1], th[1] - invK[0]))
    q0_t1 = iv_mul(TWO_IV, iv_mul(XI_IV, vM))
    q0_t2 = iv_mul(TWO_IV, iv_mul(oneMinusTh, tIv))
    q0_t3 = iv_mul(TWO_IV, iv_mul(Q2_IV, iv_mul(ONE_PLUS_R_IV, iv_mul(thMinusInvK, tIv))))
    Q0 = (q0_t1[0] + q0_t2[0] - q0_t3[1], q0_t1[1] + q0_t2[1] - q0_t3[0])

    rpv = iv_mul(R_PLUS_INV_R_IV, v)
    rsinv = iv_mul(R_IV, sInvK)
    diffM = (SC - rpv[1] + th_t_div_r[0] + rsinv[0], SC - rpv[0] + th_t_div_r[1] + rsinv[1])
    remSub = iv_div_pos(iv_sq(diffM), vM)
    remNum = (Q0[0] - remSub[1], Q0[1] - remSub[0])
    if remNum[1] < 0:
        return rule == 0

    # NEW v3 Tightening 1: 3-term SOS telescoping lower bound on h (single selected hMode)
    if hMode >= 0:
        a_iv, neg_a_iv, b4_iv = HB_PARAMS[hMode]
        rg = iv_mul(R_IV, gamM)
        denom = (SC + rg[0], SC + rg[1])
        rn = 0 if remNum[1] < 0 else remNum[1]
        sq_vm_rn = iv_sqrt_hi(iv_mul(vM, (rn, rn)))
        r_sq_div_v_hi = iv_div_pos(iv_mul(R_IV, (sq_vm_rn, sq_vm_rn)), v)[1]
        t_div_v = iv_div_pos(tIv, v)
        d_t_div_v_hi = iv_mul((C37_100_IV[0] + invK[0], C37_100_IV[1] + invK[1]), t_div_v)[1]
        cV = iv_add(iv_div_pos(a_iv, denom), b4_iv)
        cV_pos_hi = cV[1] if cV[1] > 0 else 0
        cRD = iv_div_pos(neg_a_iv, denom)
        abs_lo = -cRD[0] if cRD[0] < 0 else cRD[0]
        abs_hi = -cRD[1] if cRD[1] < 0 else cRD[1]
        cRD_abs_hi = abs_lo if abs_lo > abs_hi else abs_hi
        cRD_pos_hi = cRD[1] if cRD[1] > 0 else 0
        term_R_hi = (cRD_abs_hi * r_sq_div_v_hi + SC_M1) >> SH
        term_D_hi = (cRD_pos_hi * d_t_div_v_hi + SC_M1) >> SH
        hLb = SC - (cV_pos_hi + term_R_hi + term_D_hi)
        if h[1] < hLb:
            return rule == 0
        if h[0] < hLb:
            h = (hLb, h[1])

    half_s2 = iv_mul(HALF_IV, iv_sq(s))
    PVal = (Q2_IV[0] - half_s2[1], Q2_IV[1] - half_s2[0])
    if PVal[1] <= 0:
        return rule == 0
    if rule == 0:
        return False
    PValNN = (0 if PVal[0] < 0 else PVal[0], PVal[1])

    twoZP = iv_mul(TWO_IV, iv_mul(z, PValNN))
    sq2zP = iv_sqrt_nn(twoZP)
    uSq2 = iv_mul(uRe, sq2zP)
    reMu = iv_div_pos((s[0] + uSq2[0], s[1] + uSq2[1]), TWO_R_IV)
    uReSq = iv_sq(uRe)
    imMuSq = iv_add(iv_mul(HALF_IV, iv_sq((s[0] - uSq2[1], s[1] - uSq2[0]))), iv_mul((SC - uReSq[1], SC - uReSq[0]), twoZP))
    imMu = iv_sqrt_nn(imMuSq)

    yImSq = iv_sq(yIm)
    yRe = iv_sqrt_nn((SC - yImSq[1], SC - yImSq[0]))
    rV = iv_div_pos(s, v)
    tauK = iv_div_pos(invK, v)

    r_reMu = iv_mul(R_IV, reMu)
    r_imMu = iv_mul(R_IV, imMu)
    smuRe = (s[0] - r_reMu[1], s[1] - r_reMu[0])
    smuIm = (-r_imMu[1], -r_imMu[0])
    ysmuRe = iv_sub(iv_mul(yRe, smuRe), iv_mul(yIm, smuIm))
    ysmuIm = iv_add(iv_mul(yRe, smuIm), iv_mul(yIm, smuRe))
    rVyRe = iv_mul(rV, yRe)
    rVyIm = iv_mul(rV, yIm)
    tk_re = iv_mul(tauK, ysmuRe)
    tk_im = iv_mul(tauK, ysmuIm)
    w0Re = (2 * h[0] - rVyRe[1] - tk_re[1], 2 * h[1] - rVyRe[0] - tk_re[0])
    w0Im = (-rVyIm[1] - tk_im[1], -rVyIm[0] - tk_im[0])
    w0Sq = iv_add(iv_sq(w0Re), iv_sq(w0Im))

    if rule == 1:
        return w0Sq[0] > Q2_IV[1]

    m2Mode = int(leaf_tokens[3])
    th_t = iv_mul(th, tIv)
    wSubBase = iv_div_pos((v[0] - th_t[1], v[1] - th_t[0]), R_IV)[0]
    if wSubBase < 0:
        wSubBase = 0
    wSubLo = (wSubBase * invK[0]) >> SH
    svDiff = iv_clamp_nn((s[0] - v[1], s[1] - v[0]))
    v1SubLo = iv_mul(TWO_DIV_R_IV, iv_mul(svDiff, invK))[0]
    if v1SubLo > 0:
        wSubLo += v1SubLo

    minHtHi = th[1] if th[1] < (SC >> 1) else (SC >> 1)
    tTermHi = iv_div_pos(iv_mul(TWO_IV, iv_mul((minHtHi, minHtHi), (tIv[1], tIv[1]))), R_IV)[1]

    m2Hi = select_m2(m2Mode, s, v, vM, mNorm, gamM, invK, tIv, h, Q0[1], remNum[1], wSubLo, tTermHi)

    hyRe = iv_mul(h, yRe)
    hyIm = iv_mul(h, yIm)
    rhyRe = (rV[0] - hyRe[1], rV[1] - hyRe[0])
    rhyIm = (-hyIm[1], -hyIm[0])

    vhIv = iv_mul(v, h)
    vhyRe = iv_mul(vhIv, yRe)
    vhyIm = iv_mul(vhIv, yIm)
    vrhyRe = (s[0] - vhyRe[1], s[1] - vhyRe[0])
    vrhyIm = (-vhyIm[1], -vhyIm[0])
    vdSqLo = iv_add(iv_sq(vrhyRe), iv_sq(vrhyIm))[0]
    if vdSqLo < 0:
        vdSqLo = 0
    sig2Hi = iv_mul((SC - z[1], SC - z[0]), PValNN)[1]
    if sig2Hi < 0:
        sig2Hi = 0
    radArgHi = m2Hi - vdSqLo
    if radArgHi < 0:
        radArgHi = 0

    remVar = iv_div_pos(iv_clamp_nn(remNum), v)
    s_tauK = iv_mul(s, tauK)
    scaleV = (0 if (SC - s_tauK[1]) < 0 else (SC - s_tauK[1]), SC - s_tauK[0])
    bUHi = iv_mul(tauK, iv_mul(s, Q_IV))[1]
    sr_hi = iv_sqrt_hi(((sig2Hi * radArgHi) >> SH, (sig2Hi * radArgHi + SC_M1) >> SH))
    bHi = iv_div_pos(((scaleV[0] * sr_hi) >> SH, (scaleV[1] * sr_hi + SC_M1) >> SH), mNorm)[1] + bUHi
    vM_div_mNorm = iv_div_pos(vM, mNorm)
    rv_hi = iv_sqrt_hi(remVar)
    kHi = (vM_div_mNorm[1] * rv_hi + SC_M1) >> SH
    if kHi < 0:
        kHi = 0

    fac1 = iv_mul(vM_div_mNorm, R_IV)
    c1Re = iv_mul(fac1, iv_sub(iv_mul(reMu, rhyRe), iv_mul(imMu, rhyIm)))
    c1Im = iv_mul(fac1, iv_add(iv_mul(reMu, rhyIm), iv_mul(imMu, rhyRe)))
    c2Re = iv_mul(h, w0Re)
    c2Im = iv_mul(h, w0Im)
    hSq = iv_sq(h)
    r2Hi = iv_sqrt_hi(iv_clamp_nn(iv_mul((SC - hSq[1], SC - hSq[0]), (Q2_IV[0] - w0Sq[1], Q2_IV[1] - w0Sq[0]))))

    if rule == 2:
        dRe = (c1Re[0] - c2Re[1], c1Re[1] - c2Re[0])
        dIm = (c1Im[0] - c2Im[1], c1Im[1] - c2Im[0])
        dist = iv_sqrt_nn(iv_add(iv_sq(dRe), iv_sq(dIm)))
        c2Norm = iv_sqrt_nn(iv_add(iv_sq(c2Re), iv_sq(c2Im)))
        mMin = c2Norm[0] - r2Hi
        if mMin < 0:
            mMin = 0
        mMinSq = iv_sq((mMin, mMin))
        sqTerm = iv_sqrt_hi(iv_clamp_nn((Q2_IV[0] - mMinSq[1], Q2_IV[1] - mMinSq[0])))
        kTerm = (kHi * sqTerm + SC_M1) >> SH
        return (dist[0] - r2Hi - bHi - kTerm) > 0

    if rule == 3:
        exI = int(leaf_tokens[4])
        eyI = int(leaf_tokens[5])
        m0xI = int(leaf_tokens[6])
        m0yI = int(leaf_tokens[7])
        if exI == 0 and eyI == 0:
            return False
        eNorm = iv_sqrt_nn(iv_const(exI * exI + eyI * eyI, 100000000))
        eRe = iv_div_pos(iv_const(exI, 10000), eNorm)
        eIm = iv_div_pos(iv_const(eyI, 10000), eNorm)
        m0Re = iv_const(m0xI, 10000)
        m0Im = iv_const(m0yI, 10000)
        m0Sq = iv_add(iv_sq(m0Re), iv_sq(m0Im))
        s0Sq = (Q2_IV[0] - m0Sq[1], Q2_IV[1] - m0Sq[0])
        if s0Sq[0] <= 0:
            return False
        s0 = iv_sqrt_nn(s0Sq)
        if s0[0] <= 0:
            return False
        ks = iv_div_pos((kHi, kHi), s0)
        kmx = iv_mul(ks, m0Re)
        kmy = iv_mul(ks, m0Im)
        wRe = (eRe[0] - kmx[1], eRe[1] - kmx[0])
        wIm = (eIm[0] - kmy[1], eIm[1] - kmy[0])
        wNorm = iv_sqrt_nn(iv_add(iv_sq(wRe), iv_sq(wIm)))
        term1 = iv_add(iv_mul(c1Re, eRe), iv_mul(c1Im, eIm))
        term2 = iv_add(iv_mul(c2Re, wRe), iv_mul(c2Im, wIm))
        term3 = iv_mul(ks, Q2_IV)
        term4 = ((r2Hi * wNorm[0]) >> SH, (r2Hi * wNorm[1] + SC_M1) >> SH)
        return (term1[0] - term2[1] - term3[1] - term4[1] - bHi) > 0

    return False


def _verify_slab_worker(args):
    """Verify complete preorder binary split tree for a single slab."""
    s_idx, tLoNum, tHiNum, iHi, vLo, vHi, slab_lines = args
    tIv = ((tLoNum << SH) // 1000000, -((-(tHiNum << SH)) // 1000000))
    y_lim = (44 * SC) // 100
    ranges = (
        (vLo, vHi - vLo),
        (0, iHi),
        (0, SC),
        (0, SC),
        (-SC, 2 * SC),
        (C_IV[0], SC - C_IV[0]),
        (-y_lim, 2 * y_lim),
        (tIv[0], tIv[1] - tIv[0]),
    )
    stack = [([0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0])]
    rule_counts = [0, 0, 0, 0]
    leaves = 0
    pos = 0
    n_lines = len(slab_lines)
    while stack:
        if pos >= n_lines:
            raise ValueError(f"Unexpected EOF in slab {s_idx}")
        idx, sh = stack.pop()
        tok = slab_lines[pos].split()
        pos += 1
        if not tok:
            raise ValueError(f"Empty line inside slab {s_idx}")
        t0 = tok[0]
        if t0 == "S":
            d = int(tok[1])
            if not (0 <= d < 8):
                raise ValueError(f"Invalid split dim {d}")
            l_idx = idx[:]
            l_sh = sh[:]
            l_sh[d] += 1
            l_idx[d] = idx[d] << 1
            r_idx = idx[:]
            r_sh = sh[:]
            r_sh[d] += 1
            r_idx[d] = (idx[d] << 1) | 1
            stack.append((r_idx, r_sh))
            stack.append((l_idx, l_sh))
        elif t0 == "L":
            if not check_leaf(ranges, idx, sh, tok):
                raise ValueError(f"Leaf check failed at slab {s_idx}, idx={idx}, sh={sh}, tok={tok}")
            r = int(tok[1])
            rule_counts[r] += 1
            leaves += 1
        else:
            raise ValueError(f"Unknown node token: {tok}")

    while pos < n_lines:
        if slab_lines[pos].strip():
            raise ValueError(f"Unexpected trailing line in slab {s_idx}: {slab_lines[pos].strip()}")
        pos += 1
    return leaves, rule_counts


def verify_certificate_lines(lines, workers: int = 1):
    """Verify full certificate given a list of lines. Returns stats dict or raises ValueError."""
    verify_global_identities()

    if not lines:
        raise ValueError("Empty certificate")
    header = lines[0].strip().split()
    if len(header) != 4 or header[0] != "C42A_LB_CERT":
        raise ValueError(f"Bad header: {header}")
    q_num, q_den, num_slabs = int(header[1]), int(header[2]), int(header[3])
    if q_num != Q_NUM or q_den != Q_DEN:
        raise ValueError(f"Header q={q_num}/{q_den} does not match certified {Q_NUM}/{Q_DEN}")

    slab_positions = [i for i, ln in enumerate(lines) if ln.startswith("SLAB ")]
    if len(slab_positions) != num_slabs:
        raise ValueError(f"Expected {num_slabs} SLAB headers, found {len(slab_positions)}")
    if slab_positions[0] != 1:
        raise ValueError(f"Unexpected lines before slab 0 at line {slab_positions[0]}")

    expected_t_lo = 0
    slab_tasks = []
    for s_idx, pos in enumerate(slab_positions):
        s_line = lines[pos].strip().split()
        if len(s_line) != 6:
            raise ValueError(f"Malformed SLAB header at slab {s_idx}: {s_line}")
        tLoNum, tHiNum, iHi, vLo, vHi = (int(x) for x in s_line[1:])
        if tLoNum != expected_t_lo or tHiNum <= tLoNum:
            raise ValueError(f"Non-contiguous slab {s_idx}: [{tLoNum}, {tHiNum}] vs expected {expected_t_lo}")
        if not check_iHi(tHiNum, iHi):
            raise ValueError(f"Slab {s_idx}: iHi={iHi} fails exact harmonic bound")
        if not check_v_bounds(tHiNum, iHi, vLo, vHi):
            raise ValueError(f"Slab {s_idx}: v bounds [{vLo}, {vHi}] fail")
        if not check_outer_arc(tLoNum, tHiNum, iHi, vLo, vHi):
            raise ValueError(f"Slab {s_idx}: outer arc check failed")
        end_pos = slab_positions[s_idx + 1] if (s_idx + 1 < num_slabs) else len(lines)
        slab_tasks.append((s_idx, tLoNum, tHiNum, iHi, vLo, vHi, lines[pos + 1 : end_pos]))
        expected_t_lo = tHiNum
    if expected_t_lo < T_MAX_NUM:
        raise ValueError(f"Slabs end at {expected_t_lo} < T_MAX_NUM={T_MAX_NUM}")

    total_leaves = 0
    rule_counts = [0, 0, 0, 0]
    slab_leaf_counts = []
    if workers > 1 and num_slabs > 1:
        with multiprocessing.Pool(processes=workers) as pool:
            results = pool.map(_verify_slab_worker, slab_tasks)
    else:
        results = [_verify_slab_worker(t) for t in slab_tasks]

    for leaves, rc in results:
        total_leaves += leaves
        slab_leaf_counts.append(leaves)
        for i in range(4):
            rule_counts[i] += rc[i]

    return {
        "q_num": q_num,
        "q_den": q_den,
        "num_slabs": num_slabs,
        "t_covered": expected_t_lo,
        "total_leaves": total_leaves,
        "rule_counts": rule_counts,
        "slab_leaf_counts": slab_leaf_counts,
    }


def ast_zero_float_audit(script_path: str) -> None:
    """AST-audit this script to certify 0 floats, 0 banned imports, 0 `/`, 0 asserts."""
    with open(script_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=script_path)
    banned_imports = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath", "gmpy2", "flint"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    raise ValueError(f"Banned import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_imports:
                raise ValueError(f"Banned import-from: {node.module}")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise ValueError(f"Float literal found at line {node.lineno}: {node.value}")
        elif isinstance(node, ast.Name) and node.id == "float":
            raise ValueError(f"Reference to float at line {node.lineno}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise ValueError(f"True-division `/` operator found at line {node.lineno}")
        elif isinstance(node, ast.Assert):
            raise ValueError(f"Assert statement found at line {node.lineno}")


def run_negative_controls(raw_lines):
    """Run 10 planted-error negative controls; every control MUST be rejected."""
    slab_idxs = [i for i, l in enumerate(raw_lines) if l.startswith("SLAB ")]
    controls = []

    # NC1: Tamper header q (5044/10000 instead of 5043/10000)
    c1 = list(raw_lines)
    c1[0] = "C42A_LB_CERT 5044 10000 " + raw_lines[0].split()[3] + "\n"
    controls.append(("NC1_tampered_q_header", c1))

    # NC2: Gap in slab coverage (shift slab 1 tLoNum by +1)
    c2 = list(raw_lines)
    p = c2[slab_idxs[1]].split()
    p[1] = str(int(p[1]) + 1)
    c2[slab_idxs[1]] = " ".join(p) + "\n"
    controls.append(("NC2_slab_coverage_gap", c2))

    # NC3: Truncate last slab below t_max (tHiNum = 6000 < 6082)
    c3 = list(raw_lines)
    p = c3[slab_idxs[-1]].split()
    p[2] = "6000"
    c3[slab_idxs[-1]] = " ".join(p) + "\n"
    controls.append(("NC3_truncated_t_max", c3))

    # NC4: Forge too-small iHi on last slab (violates exact harmonic bound)
    c4 = list(raw_lines)
    p = c4[slab_idxs[-1]].split()
    p[3] = str(int(p[3]) // 2)
    c4[slab_idxs[-1]] = " ".join(p) + "\n"
    controls.append(("NC4_forged_small_iHi", c4))

    # NC5: Forge too-narrow vHi on last slab (violates v_step_bounds)
    c5 = list(raw_lines)
    p = c5[slab_idxs[-1]].split()
    p[5] = str(int(p[5]) - (SC // 100))
    c5[slab_idxs[-1]] = " ".join(p) + "\n"
    controls.append(("NC5_forged_vHi", c5))

    # NC6: Drop a leaf from slab 0 split tree (incomplete [0,1]^8 cover)
    c6 = list(raw_lines)
    first_leaf = next(i for i, l in enumerate(c6) if l.startswith("L "))
    del c6[first_leaf]
    controls.append(("NC6_missing_leaf_incomplete_tree", c6))

    # NC7: Flip sign of separating-hyperplane witness e on a Rule-3 leaf in slab 0
    c7 = list(raw_lines)
    first_r3 = next(i for i, l in enumerate(c7) if l.startswith("L 3 "))
    p = c7[first_r3].split()
    p[4] = str(-int(p[4]))
    p[5] = str(-int(p[5]))
    c7[first_r3] = " ".join(p) + "\n"
    controls.append(("NC7_flipped_rule3_hyperplane", c7))

    # NC8: Place Rule-3 witness m0 outside q-disk (|m0| > q)
    c8 = list(raw_lines)
    p = c8[first_r3].split()
    p[6] = "6000"
    p[7] = "6000"
    c8[first_r3] = " ".join(p) + "\n"
    controls.append(("NC8_rule3_m0_outside_q_disk", c8))

    # NC9: Invalid hMode index out of range on a leaf in slab 0
    c9 = list(raw_lines)
    p = c9[first_leaf].split()
    p[2] = "99"
    c9[first_leaf] = " ".join(p) + "\n"
    controls.append(("NC9_invalid_hMode_index", c9))

    # NC10: Change a Rule-3 leaf to bogus Rule 1 (w0Sq > q^2 false)
    c10 = list(raw_lines)
    p = c10[first_r3].split()
    c10[first_r3] = f"L 1 {p[2]}\n"
    controls.append(("NC10_bogus_rule1_downgrade", c10))

    passed = 0
    for name, mod_lines in controls:
        # For fast negative controls, check header/slab checks or slab 0 tree directly
        if name in ("NC6_missing_leaf_incomplete_tree", "NC7_flipped_rule3_hyperplane",
                    "NC8_rule3_m0_outside_q_disk", "NC9_invalid_hMode_index",
                    "NC10_bogus_rule1_downgrade"):
            # Verify slab 0 only (fast)
            s_line = mod_lines[slab_idxs[0]].strip().split()
            tLoNum, tHiNum, iHi, vLo, vHi = (int(x) for x in s_line[1:])
            end0 = slab_idxs[1] if len(slab_idxs) > 1 else len(mod_lines)
            if name == "NC6_missing_leaf_incomplete_tree":
                end0 -= 1
            try:
                _verify_slab_worker((0, tLoNum, tHiNum, iHi, vLo, vHi, mod_lines[slab_idxs[0] + 1 : end0]))
                raise RuntimeError(f"Negative control {name} was NOT rejected!")
            except ValueError:
                passed += 1
        else:
            try:
                verify_certificate_lines(mod_lines, workers=1)
                raise RuntimeError(f"Negative control {name} was NOT rejected!")
            except ValueError:
                passed += 1
    return passed, len(controls)


def main() -> int:
    t0_ns = time.monotonic_ns()
    script_path = os.path.abspath(__file__)
    ast_zero_float_audit(script_path)

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(script_path), "cert_5043_10000.txt.gz")
    if cert_path.endswith(".gz"):
        with open(cert_path, "rb") as fb:
            raw_gz = fb.read()
        gz_sha = hashlib.sha256(raw_gz).hexdigest()
        raw_bytes = gzip.decompress(raw_gz)
    else:
        with open(cert_path, "rb") as fb:
            raw_bytes = fb.read()
        gz_sha = "N/A (uncompressed)"
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    lines = raw_bytes.decode("ascii").splitlines(keepends=True)

    workers = os.cpu_count() or 1
    stats = verify_certificate_lines(lines, workers=workers)
    t1_ns = time.monotonic_ns()
    nc_passed, nc_total = run_negative_controls(lines)
    t2_ns = time.monotonic_ns()

    ver_ms = (t1_ns - t0_ns) // 1000000
    nc_ms = (t2_ns - t1_ns) // 1000000
    tot_ms = (t2_ns - t0_ns) // 1000000

    print("C_42a LOWER BOUND v3 VERIFICATION PASSED")
    print(f"  Bound certified   : R_n >= {Q_NUM}/{Q_DEN} (C_42 >= {Q_NUM}/{Q_DEN}) for all n >= 1")
    print(f"  Slabs verified    : {stats['num_slabs']} contiguous slabs covering t in [0, {stats['t_covered']}/10^6]")
    print(f"  Total leaves      : {stats['total_leaves']} (R0={stats['rule_counts'][0]}, R1={stats['rule_counts'][1]}, R2={stats['rule_counts'][2]}, R3={stats['rule_counts'][3]})")
    print(f"  AST audit         : PASS (0 floats, 0 banned imports, 0 true-divisions, 0 asserts)")
    print(f"  Negative controls : {nc_passed}/{nc_total} rejected")
    print(f"  Cert gzip SHA-256 : {gz_sha}")
    print(f"  Cert raw SHA-256  : {raw_sha}")
    print(f"  Runtime           : {ver_ms} ms verify + {nc_ms} ms neg-controls = {tot_ms} ms total ({workers} workers)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
