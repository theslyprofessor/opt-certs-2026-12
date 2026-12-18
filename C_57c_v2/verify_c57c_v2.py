#!/usr/bin/env python3
"""
Standalone pure-stdlib zero-float exact verifier for C_57c < 16406696/25000000 = 0.65626784.

Certifies a new 6-arc harmonic-symmetry-inspired Goodman-core domain D with:
  R = 65043198 / 10000000 = 32521599 / 5000000,
  6 degree-24 exact rational Bernstein arcs z_j(tau) = X_j(tau) + i * y_j * tau.

Every mathematical ingredient is independently verified from scratch with zero floats,
zero Arb/python-flint, and zero external dependencies (pure Python stdlib int + Fraction):
  1. Exact pairwise disjointness of all 15 arc pairs via exact Bernstein de Casteljau subdivision.
  2. Rigorous enclosure of the capacity integral J via 128-bit outward-rounded integer-interval
     Taylor models over a certified exact dyadic partition of [0, 1].
  3. Rigorous upper bounds on all 6 variation integrals eps_0..eps_5 via 128-bit outward-rounded
     complex integer-interval Taylor models on the desingularized integrand tau * sqrt(-V_j(sigma)),
     certifying Re(-V_j) > 0 strictly on every subinterval ball.
  4. Rigorous inradius bound rho(D) <= 1000000001 / 1000000000 = 1 + 10^-9 via an exact disjoint
     dyadic quadtree partition of [0, 8]^2 and exact rational Rouche certification of all arc
     boundary witnesses on F(w) = Phi_R(w^3).
  5. Exact rational Taylor upper bound on exp(-J_lo + 2 * sum(eps_j)) and strict cube inequality
     rho_0^3 * (Delta_R / (4 * R^6)) * exp_ub < (16406696 / 25000000)^3,
     yielding C_57c <= rho(D) / r(D, 0) < 16406696 / 25000000 = 0.65626784
     by Wikstrom [W2026] Lemmas 7.1-7.2 [8.1-8.2].
  6. 8/8 negative controls covering all verification stages.
"""

import copy
import hashlib
import json
import os
import sys
import time
from fractions import Fraction


BITS = 128
SCALE = 1 << BITS
ZERO_R = (0, 0)
ONE_R = (SCALE, SCALE)
TWO_R = (2 * SCALE, 2 * SCALE)
FOUR_C = (4 * SCALE, 4 * SCALE, 0, 0)


def rat(pair):
    return Fraction(int(pair[0]), int(pair[1]))


def isqrt_floor(n):
    if n < 0:
        raise ValueError("Negative integer square root")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        nx = (x + n // x) >> 1
        if nx >= x:
            break
        x = nx
    while (x + 1) * (x + 1) <= n:
        x += 1
    while x * x > n:
        x -= 1
    return x


def rat_sqrt_bounds(q, scale_den):
    """Exact rational bounds lo <= sqrt(q) <= hi with denominator scale_den."""
    if q < 0:
        raise ValueError("Negative rational sqrt")
    num = q.numerator * scale_den * scale_den
    den = q.denominator
    y = isqrt_floor(num // den)
    lo = Fraction(y, scale_den)
    hi = lo if (y * y * den == num) else Fraction(y + 1, scale_den)
    if not (lo * lo <= q <= hi * hi):
        raise ValueError("Internal rational sqrt bound assertion failed")
    return lo, hi


def format_decimal(q, digits):
    """Format exact Fraction q to `digits` decimal places (truncated, zero floats)."""
    neg = q < 0
    qa = -q if neg else q
    scale = 10 ** digits
    scaled = (qa.numerator * scale) // qa.denominator
    int_part = scaled // scale
    frac_part = scaled % scale
    sign = "-" if neg else ""
    return f"{sign}{int_part}.{str(frac_part).zfill(digits)}"


# ---------------------------------------------------------------------------
# 128-bit outward-rounded pure-integer interval arithmetic (zero floats)
# ---------------------------------------------------------------------------

def r_from_frac(q):
    num = q.numerator << BITS
    den = q.denominator
    lo = num // den
    hi = lo if (lo * den == num) else (lo + 1)
    return (lo, hi)


def r_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def r_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def r_mul(a, b):
    alo, ahi = a
    blo, bhi = b
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    mn = p1 if p1 < p2 else p2
    if p3 < mn:
        mn = p3
    if p4 < mn:
        mn = p4
    mx = p1 if p1 > p2 else p2
    if p3 > mx:
        mx = p3
    if p4 > mx:
        mx = p4
    return (mn >> BITS, -((-mx) >> BITS))


def r_sqr(a):
    alo, ahi = a
    if alo >= 0:
        return ((alo * alo) >> BITS, -((-(ahi * ahi)) >> BITS))
    if ahi <= 0:
        return ((ahi * ahi) >> BITS, -((-(alo * alo)) >> BITS))
    m = -alo if -alo > ahi else ahi
    return (0, -((-(m * m)) >> BITS))


def r_div(a, b):
    blo, bhi = b
    if blo <= 0 <= bhi:
        raise ValueError("Real interval division by zero")
    alo, ahi = a
    vlo = None
    vhi = None
    for av in (alo, ahi):
        av_s = av << BITS
        for bv in (blo, bhi):
            if bv > 0:
                ql = av_s // bv
                qh = -((-av_s) // bv)
            else:
                ql = (-av_s) // (-bv)
                qh = -(av_s // (-bv))
            if vlo is None or ql < vlo:
                vlo = ql
            if vhi is None or qh > vhi:
                vhi = qh
    return (vlo, vhi)


def r_sqrt(a):
    alo, ahi = a
    if alo < 0:
        raise ValueError("Real interval sqrt of negative value")
    lo = isqrt_floor(alo << BITS)
    hi = isqrt_floor(ahi << BITS)
    if hi * hi < (ahi << BITS):
        hi += 1
    return (lo, hi)


def r_abs_hi(a):
    alo, ahi = a
    return -alo if -alo > ahi else ahi


def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def c_sub(a, b):
    return (a[0] - b[1], a[1] - b[0], a[2] - b[3], a[3] - b[2])


def c_mul(a, b):
    ar = (a[0], a[1])
    ai = (a[2], a[3])
    br = (b[0], b[1])
    bi = (b[2], b[3])
    rr = r_sub(r_mul(ar, br), r_mul(ai, bi))
    ii = r_add(r_mul(ar, bi), r_mul(ai, br))
    return (rr[0], rr[1], ii[0], ii[1])


def c_div(a, b):
    ar = (a[0], a[1])
    ai = (a[2], a[3])
    br = (b[0], b[1])
    bi = (b[2], b[3])
    den = r_add(r_sqr(br), r_sqr(bi))
    if den[0] <= 0:
        raise ValueError("Complex interval division by zero")
    num_r = r_add(r_mul(ar, br), r_mul(ai, bi))
    num_i = r_sub(r_mul(ai, br), r_mul(ar, bi))
    rr = r_div(num_r, den)
    ii = r_div(num_i, den)
    return (rr[0], rr[1], ii[0], ii[1])


def c_sqrt(z):
    """Principal complex square root requiring Re(z) > 0 strictly on the interval box."""
    u = (z[0], z[1])
    v = (z[2], z[3])
    if u[0] <= 0:
        raise ValueError("Complex sqrt requires Re(z) > 0 strictly")
    r = r_sqrt(r_add(r_sqr(u), r_sqr(v)))
    half_ru = ((r[0] + u[0]) >> 1, -((-(r[1] + u[1])) >> 1))
    a = r_sqrt(half_ru)
    if a[0] <= 0:
        raise ValueError("Complex sqrt real part <= 0")
    two_a = (a[0] << 1, a[1] << 1)
    b = r_div(v, two_a)
    return (a[0], a[1], b[0], b[1])


# Truncated power series (length K + 1) over real and complex intervals

def rs_add(A, B, K):
    return [r_add(A[i], B[i]) for i in range(K + 1)]


def rs_scale(A, c, K):
    return [r_mul(A[i], c) for i in range(K + 1)]


def rs_mul(A, B, K):
    out = [ZERO_R] * (K + 1)
    for i in range(K + 1):
        ai = A[i]
        if ai == ZERO_R:
            continue
        for j in range(K + 1 - i):
            bj = B[j]
            if bj == ZERO_R:
                continue
            out[i + j] = r_add(out[i + j], r_mul(ai, bj))
    return out


def rs_div(A, B, K):
    b0 = B[0]
    C = [None] * (K + 1)
    for k in range(K + 1):
        s = A[k]
        for j in range(1, k + 1):
            s = r_sub(s, r_mul(B[j], C[k - j]))
        C[k] = r_div(s, b0)
    return C


def rs_sqrt(A, K):
    S = [None] * (K + 1)
    s0 = r_sqrt(A[0])
    two_s0 = (s0[0] << 1, s0[1] << 1)
    S[0] = s0
    for k in range(1, K + 1):
        s = A[k]
        for j in range(1, k):
            s = r_sub(s, r_mul(S[j], S[k - j]))
        S[k] = r_div(s, two_s0)
    return S


def rs_horner(coeffs_iv, D_ser, K):
    """Evaluate sum_{r} coeffs_iv[r] * D_ser^r truncated to degree K."""
    # Optimization: when D_ser[0] == (0, 0), D_ser^r has zero coeffs below degree r,
    # so only coeffs_iv[0..K] contribute!
    if D_ser[0] == ZERO_R:
        top = K if K < len(coeffs_iv) - 1 else (len(coeffs_iv) - 1)
    else:
        top = len(coeffs_iv) - 1
    res = [ZERO_R] * (K + 1)
    res[0] = coeffs_iv[top]
    for idx in range(top - 1, -1, -1):
        res = rs_mul(res, D_ser, K)
        res[0] = r_add(res[0], coeffs_iv[idx])
    return res


def cs_mul(A, B, K):
    zero_c = (0, 0, 0, 0)
    out = [zero_c] * (K + 1)
    for i in range(K + 1):
        ai = A[i]
        if ai == zero_c:
            continue
        for j in range(K + 1 - i):
            bj = B[j]
            if bj == zero_c:
                continue
            out[i + j] = c_add(out[i + j], c_mul(ai, bj))
    return out


def cs_div(A, B, K):
    b0 = B[0]
    C = [None] * (K + 1)
    for k in range(K + 1):
        s = A[k]
        for j in range(1, k + 1):
            s = c_sub(s, c_mul(B[j], C[k - j]))
        C[k] = c_div(s, b0)
    return C


def cs_sqrt(A, K):
    S = [None] * (K + 1)
    s0 = c_sqrt(A[0])
    two_s0 = (s0[0] << 1, s0[1] << 1, s0[2] << 1, s0[3] << 1)
    S[0] = s0
    for k in range(1, K + 1):
        s = A[k]
        for j in range(1, k):
            s = c_sub(s, c_mul(S[j], S[k - j]))
        S[k] = c_div(s, two_s0)
    return S


def r_series_to_c(R_ser, I_ser, K):
    return [(R_ser[k][0], R_ser[k][1], I_ser[k][0], I_ser[k][1]) for k in range(K + 1)]


# ---------------------------------------------------------------------------
# Exact rational polynomial & Bernstein utilities
# ---------------------------------------------------------------------------

def poly_add(a, b):
    n = len(a) if len(a) > len(b) else len(b)
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_sub(a, b):
    n = len(a) if len(a) > len(b) else len(b)
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def bern_to_poly(B):
    n = len(B) - 1
    comb = [1] * (n + 1)
    for k in range(1, n + 1):
        comb[k] = comb[k - 1] * (n - k + 1) // k
    p = [Fraction(0)] * (n + 1)
    t_poly = [Fraction(0), Fraction(1)]
    om_poly = [Fraction(1), Fraction(-1)]
    tp = [[Fraction(1)]]
    omp = [[Fraction(1)]]
    for _ in range(n):
        tp.append(poly_mul(tp[-1], t_poly))
        omp.append(poly_mul(omp[-1], om_poly))
    for k, bk in enumerate(B):
        term = poly_mul(tp[k], omp[n - k])
        fac = bk * comb[k]
        for i, c in enumerate(term):
            p[i] += c * fac
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_to_bern(p, deg):
    B = [Fraction(0)] * (deg + 1)
    C = [[0] * (deg + 1) for _ in range(deg + 1)]
    for i in range(deg + 1):
        C[i][0] = 1
        for j in range(1, i + 1):
            C[i][j] = C[i - 1][j - 1] + C[i - 1][j]
    for j, pj in enumerate(p):
        if pj == 0:
            continue
        for k in range(j, deg + 1):
            B[k] += pj * Fraction(C[k][j], C[deg][j])
    return B


def bern_subdivide(B):
    n = len(B) - 1
    left = [None] * (n + 1)
    right = [None] * (n + 1)
    cur = list(B)
    left[0] = cur[0]
    right[n] = cur[n]
    for r in range(1, n + 1):
        cur = [(cur[i] + cur[i + 1]) * Fraction(1, 2) for i in range(n - r + 1)]
        left[r] = cur[0]
        right[n - r] = cur[-1]
    return left, right


def check_bern_nonzero(B, max_depth=32):
    """Exact Bernstein de Casteljau sign check: proves p(s) != 0 for all s in [0, 1]."""
    stack = [(B, 0)]
    while stack:
        cur, depth = stack.pop()
        if all(c > 0 for c in cur) or all(c < 0 for c in cur):
            continue
        if depth >= max_depth:
            raise ValueError("Bernstein disjointness check failed (arcs intersect or nearly touch)")
        l, r = bern_subdivide(cur)
        stack.append((l, depth + 1))
        stack.append((r, depth + 1))


def precompute_bern_deriv_tables(B_frac):
    """tables[r] = 128-bit intervals for Bernstein coeffs of B^{(r)}(tau) / r!, r = 0..n."""
    n = len(B_frac) - 1
    tables = []
    cur = list(B_frac)
    comb = 1
    for r in range(n + 1):
        tables.append([r_from_frac(c * comb) for c in cur])
        if r < n:
            cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
            comb = comb * (n - r) // (r + 1)
    return tables


def eval_bern_point_iv(B_iv, t0_iv):
    b = list(B_iv)
    n = len(b) - 1
    for r in range(1, n + 1):
        for i in range(n - r + 1):
            b[i] = r_add(b[i], r_mul(t0_iv, r_sub(b[i + 1], b[i])))
    return b[0]


def taylor_coeffs_at_point(tables, t0_iv):
    return [eval_bern_point_iv(tab, t0_iv) for tab in tables]


def eval_bern_frac(coeffs, tau):
    b = list(coeffs)
    n = len(b) - 1
    om = Fraction(1, 1) - tau
    for r in range(1, n + 1):
        for i in range(n - r + 1):
            b[i] = om * b[i] + tau * b[i + 1]
    return b[0]


# ---------------------------------------------------------------------------
# Exact complex Fraction helpers (for Rouche arc witness certification)
# ---------------------------------------------------------------------------

def fc_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def fc_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def fc_div(a, b):
    den = b[0] * b[0] + b[1] * b[1]
    if den == 0:
        raise ValueError("Division by zero in complex rational arithmetic")
    return ((a[0] * b[0] + a[1] * b[1]) / den, (a[1] * b[0] - a[0] * b[1]) / den)


def fc_norm2(a):
    return a[0] * a[0] + a[1] * a[1]


# ---------------------------------------------------------------------------
# Stage 1: Exact domain checks & pairwise arc disjointness
# ---------------------------------------------------------------------------

def parse_candidate(cand):
    R = Fraction(cand["R"])
    if not (R > 3):
        raise ValueError(f"Expected R > 3, got {R}")
    arcs = []
    for a in cand["arcs"]:
        y = Fraction(a["y"])
        B = [Fraction(c) for c in a["X"]]
        if len(B) < 2:
            raise ValueError("Arc polynomial degree must be >= 1")
        arcs.append((y, B))
    if len(arcs) < 1:
        raise ValueError("Domain must have at least 1 arc")
    return R, arcs


def verify_disjointness(cand):
    R, arcs = parse_candidate(cand)
    n_arcs = len(arcs)
    bs = [B[0] for _y, B in arcs]
    ys = [y for y, _B in arcs]
    for j in range(n_arcs):
        if not (Fraction(0) < bs[j] < Fraction(1)):
            raise ValueError(f"Arc {j} base {bs[j]} not in (0, 1)")
        if not (ys[j] > 0):
            raise ValueError(f"Arc {j} height {ys[j]} not positive")
    if len(set(bs)) != n_arcs:
        raise ValueError("Arc bases are not pairwise distinct")

    polys = [bern_to_poly(B) for _y, B in arcs]
    pairs_checked = 0
    for i in range(n_arcs):
        for k in range(i + 1, n_arcs):
            ym = ys[i] if ys[i] < ys[k] else ys[k]
            si = ym / ys[i]
            sk = ym / ys[k]
            Qi = [c * (si ** e) for e, c in enumerate(polys[i])]
            Qk = [c * (sk ** e) for e, c in enumerate(polys[k])]
            diff = poly_sub(Qi, Qk)
            if diff[0] == 0:
                raise ValueError(f"Arcs {i} and {k} share a base")
            Bdiff = poly_to_bern(diff, len(diff) - 1)
            check_bern_nonzero(Bdiff)
            pairs_checked += 1
    return pairs_checked


# ---------------------------------------------------------------------------
# Stage 2: Capacity J enclosure & variation integrals eps_j upper bounds
# ---------------------------------------------------------------------------

def dyadic_panels_from_depths(depths):
    """Verify exact left-to-right dyadic partition of [0, 1] and return list of (lo, hi)."""
    if not depths:
        raise ValueError("Empty panel depth list")
    pos = Fraction(0, 1)
    panels = []
    for d in depths:
        di = int(d)
        if di < 0 or di > 20:
            raise ValueError(f"Invalid panel depth {di}")
        width = Fraction(1, 1 << di)
        nxt = pos + width
        panels.append((pos, nxt))
        pos = nxt
    if pos != Fraction(1, 1):
        raise ValueError(f"Panel partition does not equal [0, 1]: sum = {pos}")
    return panels


def build_S_and_D(m_iv, dx0_iv, K):
    s0_iv = r_sub(ONE_R, r_sqr(m_iv))
    two_m = (m_iv[0] << 1, m_iv[1] << 1)
    neg_dx0 = (-dx0_iv[1], -dx0_iv[0])
    d0 = r_mul(neg_dx0, r_add(two_m, dx0_iv))
    m_dx0 = r_add(m_iv, dx0_iv)
    d1 = (-(m_dx0[1] << 1), -(m_dx0[0] << 1))
    D = [ZERO_R] * (K + 1)
    D[0] = d0
    if K >= 1:
        D[1] = d1
    if K >= 2:
        D[2] = (-SCALE, -SCALE)
    S = list(D)
    S[0] = r_add(s0_iv, d0)
    return s0_iv, S, D


def verify_J(cand, J_depths, K_J):
    _R, arcs = parse_candidate(cand)
    n_arcs = len(arcs)
    bs = [B[0] for _y, B in arcs]
    xs = [B[-1] for _y, B in arcs]
    ys = [y for y, _B in arcs]

    p_s = [Fraction(1)]
    a_s = [Fraction(1)]
    for b, x, y in zip(bs, xs, ys):
        p_s = poly_mul(p_s, [Fraction(1), -b])
        a_s = poly_mul(a_s, [Fraction(1), -2 * x, x * x + y * y])
    num_s = poly_sub(poly_mul(p_s, p_s), a_s)
    if num_s[0] != 0:
        raise ValueError("N(s) = (p^2 - a)/s failed exact divisibility by s")
    N_s = num_s[1:]
    N_tables = precompute_bern_deriv_tables(poly_to_bern(N_s, len(N_s) - 1))

    b_ivs = [r_from_frac(b) for b in bs]
    x_ivs = [r_from_frac(x) for x in xs]
    y2_ivs = [r_from_frac(y * y) for y in ys]

    panels = dyadic_panels_from_depths(J_depths)
    J_tot = ZERO_R
    for lo, hi in panels:
        m = (lo + hi) * Fraction(1, 2)
        h = (hi - lo) * Fraction(1, 2)
        m_iv = r_from_frac(m)
        h_iv = r_from_frac(h)
        s0_iv = r_sub(ONE_R, r_sqr(m_iv))
        N_tc = taylor_coeffs_at_point(N_tables, s0_iv)

        def eval_FJ(dx0):
            _s0, S, D = build_S_and_D(m_iv, dx0, K_J)
            pp = [ZERO_R] * (K_J + 1)
            pp[0] = ONE_R
            aa = [ZERO_R] * (K_J + 1)
            aa[0] = ONE_R
            for k in range(n_arcs):
                fac_p = rs_scale(S, (-b_ivs[k][1], -b_ivs[k][0]), K_J)
                fac_p[0] = r_add(fac_p[0], ONE_R)
                pp = rs_mul(pp, fac_p, K_J)
                t1 = rs_scale(S, (-x_ivs[k][1], -x_ivs[k][0]), K_J)
                t1[0] = r_add(t1[0], ONE_R)
                fac_a = rs_add(rs_mul(t1, t1, K_J), rs_scale(rs_mul(S, S, K_J), y2_ivs[k], K_J), K_J)
                aa = rs_mul(aa, fac_a, K_J)
            sa = rs_sqrt(aa, K_J)
            den = rs_mul(sa, rs_add(pp, sa, K_J), K_J)
            num = rs_scale(rs_horner(N_tc, D, K_J), TWO_R, K_J)
            return rs_div(num, den, K_J)

        g = eval_FJ(ZERO_R)
        gb = eval_FJ((-h_iv[1], h_iv[1]))
        part = ZERO_R
        for k in range(0, K_J, 2):
            w = r_from_frac(Fraction(2, k + 1) * (h ** (k + 1)))
            part = r_add(part, r_mul(g[k], w))
        rem_w = r_from_frac(Fraction(2, K_J + 1) * (h ** (K_J + 1)))
        rem = r_mul((0, r_abs_hi(gb[K_J])), rem_w)[1]
        J_tot = r_add(J_tot, (part[0] - rem, part[1] + rem))

    return Fraction(J_tot[0], SCALE), Fraction(J_tot[1], SCALE), len(panels)


def verify_eps_arc(cand, j, depths, K_E):
    _R, arcs = parse_candidate(cand)
    n_arcs = len(arcs)
    bs = [B[0] for _y, B in arcs]
    xs = [B[-1] for _y, B in arcs]
    ys = [y for y, _B in arcs]

    yj, B = arcs[j]
    n = len(B) - 1
    L_frac = [-Fraction(n, n - k) * (B[k] - B[n]) for k in range(n)]
    M_frac = [Fraction(n, k + 1) * (B[k + 1] - B[0]) for k in range(n)]
    dX_frac = [n * (B[k + 1] - B[k]) for k in range(n)]

    B_tab = precompute_bern_deriv_tables(B)
    L_tab = precompute_bern_deriv_tables(L_frac)
    M_tab = precompute_bern_deriv_tables(M_frac)
    dX_tab = precompute_bern_deriv_tables(dX_frac)

    yj_iv = r_from_frac(yj)
    xj_iv = r_from_frac(xs[j])
    const_yj_s = [ZERO_R] * (K_E + 1)
    const_yj_s[0] = yj_iv
    other_info = [
        (r_from_frac(bs[k]), r_from_frac(xs[k]), r_from_frac(ys[k]))
        for k in range(n_arcs) if k != j
    ]

    panels = dyadic_panels_from_depths(depths)
    eps_ub = 0
    for lo, hi in panels:
        m = (lo + hi) * Fraction(1, 2)
        h = (hi - lo) * Fraction(1, 2)
        m_iv = r_from_frac(m)
        h_iv = r_from_frac(h)
        s0_iv = r_sub(ONE_R, r_sqr(m_iv))
        B_tc = taylor_coeffs_at_point(B_tab, s0_iv)
        L_tc = taylor_coeffs_at_point(L_tab, s0_iv)
        M_tc = taylor_coeffs_at_point(M_tab, s0_iv)
        dX_tc = taylor_coeffs_at_point(dX_tab, s0_iv)

        def eval_psi(dx0):
            _s0, TAU, D = build_S_and_D(m_iv, dx0, K_E)
            Xr = rs_horner(B_tc, D, K_E)
            Lr = rs_horner(L_tc, D, K_E)
            Mr = rs_horner(M_tc, D, K_E)
            dXr = rs_horner(dX_tc, D, K_E)
            Z = r_series_to_c(Xr, rs_scale(TAU, yj_iv, K_E), K_E)
            L = r_series_to_c(Lr, const_yj_s, K_E)
            M = r_series_to_c(Mr, const_yj_s, K_E)
            DZ = r_series_to_c(dXr, const_yj_s, K_E)

            Zm1 = list(Z)
            Zm1[0] = c_sub(Zm1[0], (SCALE, SCALE, 0, 0))
            Z_caj = list(Z)
            Z_caj[0] = c_sub(Z_caj[0], (xj_iv[0], xj_iv[1], -yj_iv[1], -yj_iv[0]))

            mV = cs_div(M, L, K_E)
            mV = cs_mul(mV, cs_div(M, Z_caj, K_E), K_E)
            mV = cs_mul(mV, cs_mul(DZ, DZ, K_E), K_E)
            mV = cs_div(mV, cs_mul(Z, Zm1, K_E), K_E)
            mV = [c_mul(FOUR_C, v) for v in mV]

            for bk, xk, yk in other_info:
                Zb = list(Z)
                Zb[0] = c_sub(Zb[0], (bk[0], bk[1], 0, 0))
                Za1 = list(Z)
                Za1[0] = c_sub(Za1[0], (xk[0], xk[1], yk[0], yk[1]))
                Za2 = list(Z)
                Za2[0] = c_sub(Za2[0], (xk[0], xk[1], -yk[1], -yk[0]))
                mV = cs_mul(mV, cs_div(Zb, Za1, K_E), K_E)
                mV = cs_mul(mV, cs_div(Zb, Za2, K_E), K_E)

            sq = cs_sqrt(mV, K_E)
            TAU_c = [(TAU[k][0], TAU[k][1], 0, 0) for k in range(K_E + 1)]
            return cs_mul(TAU_c, sq, K_E)

        g = eval_psi(ZERO_R)
        gb = eval_psi((-h_iv[1], h_iv[1]))
        for k in range(K_E):
            im_hi = r_abs_hi((g[k][2], g[k][3]))
            w = r_from_frac(Fraction(2, k + 1) * (h ** (k + 1)))
            eps_ub += r_mul((0, im_hi), w)[1]
        imK_hi = r_abs_hi((gb[K_E][2], gb[K_E][3]))
        wK = r_from_frac(Fraction(2, K_E + 1) * (h ** (K_E + 1)))
        eps_ub += r_mul((0, imK_hi), wK)[1]

    return Fraction(eps_ub, SCALE), len(panels)


def verify_capacity(cand, cap_cfg):
    K_J = int(cap_cfg["K_J"])
    K_E = int(cap_cfg["K_E"])
    if K_J < 2 or K_E < 2:
        raise ValueError("Taylor model order must be >= 2")
    J_lo, J_hi, n_J = verify_J(cand, cap_cfg["J_depths"], K_J)
    eps_depths = cap_cfg["eps_depths"]
    if len(eps_depths) != len(cand["arcs"]):
        raise ValueError("Mismatch between eps_depths count and arc count")
    eps_ubs = []
    eps_panels = []
    for j in range(len(cand["arcs"])):
        ej, np_j = verify_eps_arc(cand, j, eps_depths[j], K_E)
        eps_ubs.append(ej)
        eps_panels.append(np_j)
    return J_lo, J_hi, n_J, eps_ubs, eps_panels


# ---------------------------------------------------------------------------
# Stage 3: Exact dyadic quadtree inradius cover & Rouche boundary witnesses
# ---------------------------------------------------------------------------

def verify_quadtree_partition(leaves):
    area_sum = Fraction(0)
    trie = {}
    for leaf in leaves:
        ix = int(leaf[1])
        iy = int(leaf[2])
        depth = int(leaf[3])
        if depth < 0 or ix < 0 or iy < 0 or ix >= (1 << depth) or iy >= (1 << depth):
            raise ValueError(f"Out-of-range dyadic box: ({ix}, {iy}, {depth})")
        node = trie
        for d in range(depth - 1, -1, -1):
            bx = (ix >> d) & 1
            by = (iy >> d) & 1
            child_key = (bx << 1) | by
            if node is True:
                raise ValueError(f"Overlapping dyadic boxes at ({ix}, {iy}, {depth})")
            if d == 0:
                if child_key in node:
                    raise ValueError(f"Duplicate/overlapping box at ({ix}, {iy}, {depth})")
                node[child_key] = True
            else:
                if child_key not in node:
                    node[child_key] = {}
                node = node[child_key]
        if depth == 0:
            if trie:
                raise ValueError("Overlap at root")
            trie = True
        area_sum += Fraction(1, 1 << (2 * depth))
    if area_sum != Fraction(1, 1):
        raise ValueError(f"Quadtree leaves do not cover [0, root_side]^2: area = {area_sum}")


def verify_inradius_cover(cert, cand):
    R, arcs = parse_candidate(cand)
    n_arcs = len(arcs)
    R6 = R ** 6
    Delta = Fraction(9, 8) * R6 + 9

    rho = rat(cert["rho_ub"])
    eps = rat(cert["rouche_eps"])
    root_side = Fraction(int(cert["root_side"]), 1)
    tau_den = int(cert["tau_den"])
    w_den = int(cert["w_den"])
    slit_den = int(cert["slit_den"])

    if not (rho > 0 and eps > 0 and eps < rho):
        raise ValueError("Invalid positive cover parameters")
    if root_side < R:
        raise ValueError("root_side < R does not cover sector")

    s3_lo, _s3_hi = rat_sqrt_bounds(Fraction(3, 1), 10 ** 24)
    if not (s3_lo * s3_lo < 3):
        raise ValueError("sqrt(3) lower bound check failed")

    # 1. Exact rational Rouche certification of all arc boundary witnesses on F(w) = Phi_R(w^3)
    arc_pts = []
    for idx, aw in enumerate(cert["arc_witnesses"]):
        j = int(aw[0])
        sgn_y = int(aw[1])
        tau_num = int(aw[2])
        wx_num = int(aw[3])
        wy_num = int(aw[4])
        if j < 0 or j >= n_arcs or sgn_y not in (-1, 1):
            raise ValueError(f"Arc witness {idx}: invalid arc index or sign")
        if tau_num < 0 or tau_num > tau_den:
            raise ValueError(f"Arc witness {idx}: tau out of [0, 1]")
        tau = Fraction(tau_num, tau_den)
        w0 = (Fraction(wx_num, w_den), Fraction(wy_num, w_den))
        w0_lo, w0_hi = rat_sqrt_bounds(fc_norm2(w0), 10 ** 18)
        r_min = w0_lo - eps
        r_max = w0_hi + eps
        if not (r_min > 0 and r_max < R):
            raise ValueError(f"Arc witness {idx}: disc not inside 0 < |w| < R")

        yv, coeffs = arcs[j]
        z_arc = (eval_bern_frac(coeffs, tau), sgn_y * yv * tau)

        w2 = fc_mul(w0, w0)
        w3 = fc_mul(w2, w0)
        inv_w3 = fc_div((R6, Fraction(0)), w3)
        Fw0 = ((R6 + 1 - w3[0] - inv_w3[0]) / Delta, (-w3[1] - inv_w3[1]) / Delta)
        res = fc_sub(Fw0, z_arc)
        _res_lo, res_hi = rat_sqrt_bounds(fc_norm2(res), 10 ** 22)

        w6 = fc_mul(w3, w3)
        r6_w6 = fc_div((R6, Fraction(0)), w6)
        fp = fc_mul(w2, (r6_w6[0] - 1, r6_w6[1]))
        fp = (fp[0] * 3 / Delta, fp[1] * 3 / Delta)
        fp_lo, _fp_hi = rat_sqrt_bounds(fc_norm2(fp), 10 ** 18)

        M = (Fraction(3, 1) / Delta) * (2 * r_max + 4 * R6 / (r_min ** 5))
        lhs = res_hi + Fraction(1, 2) * M * eps * eps
        rhs = fp_lo * eps
        if not (lhs < rhs):
            raise ValueError(f"Arc witness {idx}: Rouche failed ({lhs} >= {rhs})")
        arc_pts.append(w0)

    # 2. Exact quadtree tiling of [0, root_side]^2
    leaves = cert["leaves"]
    verify_quadtree_partition(leaves)

    # 3. Verify every leaf covers its box with inradius <= rho
    rho2 = rho * rho
    rho_arc2 = (rho - eps) * (rho - eps)
    Rmrho = R - rho
    Rmrho2 = Rmrho * Rmrho
    counts = {"S": 0, "C": 0, "L0": 0, "L6": 0, "A": 0}
    max_depth = 0

    for lidx, leaf in enumerate(leaves):
        kind = leaf[0]
        ix = int(leaf[1])
        iy = int(leaf[2])
        depth = int(leaf[3])
        if depth > max_depth:
            max_depth = depth
        side = root_side / (1 << depth)
        x0 = ix * side
        x1 = (ix + 1) * side
        y0 = iy * side
        y1 = (iy + 1) * side
        corners = ((x0, y0), (x1, y0), (x0, y1), (x1, y1))

        if kind == "S":
            if not (y0 >= 0 and x1 >= 0 and y0 * y0 >= 3 * x1 * x1):
                raise ValueError(f"Leaf {lidx}: sector exclusion failed")
            counts["S"] += 1
        elif kind == "C":
            if not (x0 >= 0 and y0 >= 0 and x0 * x0 + y0 * y0 >= Rmrho2):
                raise ValueError(f"Leaf {lidx}: outer circle check failed")
            counts["C"] += 1
        elif kind == "L0":
            s = Fraction(int(leaf[4]), slit_den)
            if not (Fraction(1, 1) <= s <= R):
                raise ValueError(f"Leaf {lidx}: slit0 witness out of [1, R]")
            for vx, vy in corners:
                if (vx - s) * (vx - s) + vy * vy > rho2:
                    raise ValueError(f"Leaf {lidx}: slit0 corner distance > rho")
            counts["L0"] += 1
        elif kind == "L6":
            t = Fraction(int(leaf[4]), slit_den)
            if not (Fraction(2, 1) <= t <= R):
                raise ValueError(f"Leaf {lidx}: slit60 witness out of [2, R]")
            for vx, vy in corners:
                if vy < 0:
                    raise ValueError(f"Leaf {lidx}: negative vy in slit60")
                d2_ub = vx * vx + vy * vy + t * t - t * vx - t * vy * s3_lo
                if d2_ub > rho2:
                    raise ValueError(f"Leaf {lidx}: slit60 corner distance > rho")
            counts["L6"] += 1
        elif kind == "A":
            widx = int(leaf[4])
            if widx < 0 or widx >= len(arc_pts):
                raise ValueError(f"Leaf {lidx}: invalid arc witness index")
            px, py = arc_pts[widx]
            for vx, vy in corners:
                if (vx - px) * (vx - px) + (vy - py) * (vy - py) > rho_arc2:
                    raise ValueError(f"Leaf {lidx}: arc corner distance > rho - eps")
            counts["A"] += 1
        else:
            raise ValueError(f"Leaf {lidx}: unknown kind {kind}")

    return {
        "leaves": len(leaves),
        "max_depth": max_depth,
        "arc_witnesses": len(arc_pts),
        "counts": counts,
        "rho": rho,
    }


# ---------------------------------------------------------------------------
# Stage 4: Exact rational combination inequality
# ---------------------------------------------------------------------------

def exp_upper_bound(x):
    """Rigorous exact rational upper bound on exp(x) for |x| < 1/2."""
    ax = -x if x < 0 else x
    if not (ax < Fraction(1, 2)):
        raise ValueError("exp_upper_bound requires |x| < 1/2")
    N = 16
    s = Fraction(0)
    term = Fraction(1)
    for k in range(N):
        s += term
        term = term * x / (k + 1)
    # Remainder <= |x|^N / N! * sum_{m>=0} (|x|/(N+1))^m <= |term| * 2 since |x|/(N+1) < 1/34
    rem = (-term if term < 0 else term) * 2
    return s + rem


def verify_final_bound(cand, rho, J_lo, eps_ubs, target):
    R, _arcs = parse_candidate(cand)
    R6 = R ** 6
    Delta = Fraction(9, 8) * R6 + 9
    two_sum_eps = 2 * sum(eps_ubs, Fraction(0))
    x_exp = -J_lo + two_sum_eps
    exp_ub = exp_upper_bound(x_exp)
    # (rho / r(D, 0))^3 <= rho^3 * (Delta / (4 * R^6)) * exp(-J + 2 * sum(eps))
    ratio_cube_ub = (rho ** 3) * (Delta / (4 * R6)) * exp_ub
    target_cube = target ** 3
    if not (ratio_cube_ub < target_cube):
        raise ValueError(f"Final inequality failed: ratio^3 UB {ratio_cube_ub} >= target^3 {target_cube}")
    # Also compute exact decimal upper bound on rho / r(D, 0) via integer cube root (zero floats)
    scale_d = 10 ** 15
    # Find smallest integer y such that (y / scale_d)^3 >= ratio_cube_ub
    num = ratio_cube_ub.numerator * (scale_d ** 3)
    den = ratio_cube_ub.denominator
    target_int = (num + den - 1) // den
    # Integer cube root ceil via binary search
    lo_c = 0
    hi_c = scale_d
    while lo_c < hi_c:
        mid = (lo_c + hi_c) >> 1
        if mid * mid * mid < target_int:
            lo_c = mid + 1
        else:
            hi_c = mid
    ratio_dec_ub = Fraction(lo_c, scale_d)
    if not (ratio_cube_ub <= ratio_dec_ub ** 3 and ratio_dec_ub < target):
        raise ValueError("Decimal cube-root enclosure sanity check failed")
    return ratio_cube_ub, ratio_dec_ub, two_sum_eps


# ---------------------------------------------------------------------------
# Stage 5: 8/8 Negative Controls across all verification stages
# ---------------------------------------------------------------------------

def run_negative_controls(cert, cand, base_res):
    rho = base_res["rho"]
    J_lo = base_res["J_lo"]
    eps_ubs = base_res["eps_ubs"]
    target = rat(cert["claimed_ratio_ub"])
    cap_cfg = cert["capacity_panels"]
    K_E = int(cap_cfg["K_E"])

    controls = []

    # NC1: Drop one quadtree leaf (breaks exact partition)
    def nc1():
        c = copy.deepcopy(cert)
        c["leaves"].pop()
        verify_inradius_cover(c, cand)
    controls.append(("NC1_missing_quadtree_leaf", nc1))

    # NC2: Perturb arc witness coordinate so Rouche fails
    def nc2():
        c = copy.deepcopy(cert)
        c["arc_witnesses"][0][3] += 10 ** 12
        verify_inradius_cover(c, cand)
    controls.append(("NC2_rouche_witness_fail", nc2))

    # NC3: Push slit0 witness below 1 (outside Goodman slit [1, R])
    def nc3():
        c = copy.deepcopy(cert)
        for leaf in c["leaves"]:
            if leaf[0] == "L0":
                leaf[4] = c["slit_den"] - 1
                break
        verify_inradius_cover(c, cand)
    controls.append(("NC3_slit0_out_of_range", nc3))

    # NC4: Tighten rho_ub below true inradius 1.0 (box cover must fail)
    def nc4():
        c = copy.deepcopy(cert)
        c["rho_ub"] = [99999999, 100000000]
        verify_inradius_cover(c, cand)
    controls.append(("NC4_rho_below_true_inradius", nc4))

    # NC5: Swap two arc tips so arcs cross (disjointness check must fail)
    def nc5():
        bad_cand = copy.deepcopy(cand)
        bad_cand["arcs"][0]["X"][-1], bad_cand["arcs"][1]["X"][-1] = (
            bad_cand["arcs"][1]["X"][-1],
            bad_cand["arcs"][0]["X"][-1],
        )
        verify_disjointness(bad_cand)
    controls.append(("NC5_crossing_arcs_rejected", nc5))

    # NC6: Drop one panel from J dyadic partition (breaks exact [0, 1] partition)
    def nc6():
        bad_depths = list(cap_cfg["J_depths"])
        bad_depths.pop()
        verify_J(cand, bad_depths, int(cap_cfg["K_J"]))
    controls.append(("NC6_missing_capacity_panel", nc6))

    # NC7: Perturb interior Bernstein coeff of Arc 5 -> eps_5 blows up -> final bound fails
    def nc7():
        bad_cand = copy.deepcopy(cand)
        old = Fraction(bad_cand["arcs"][5]["X"][12])
        pert = old + Fraction(1, 1000)
        bad_cand["arcs"][5]["X"][12] = f"{pert.numerator}/{pert.denominator}"
        bad_eps5, _np = verify_eps_arc(bad_cand, 5, cap_cfg["eps_depths"][5], K_E)
        bad_eps_list = list(eps_ubs)
        bad_eps_list[5] = bad_eps5
        verify_final_bound(bad_cand, rho, J_lo, bad_eps_list, target)
    controls.append(("NC7_perturbed_arc_eps_blowup", nc7))

    # NC8: Claim tighter target than certified (65626783 / 10^8)
    def nc8():
        verify_final_bound(cand, rho, J_lo, eps_ubs, Fraction(65626783, 100000000))
    controls.append(("NC8_target_too_tight", nc8))

    rejected = 0
    for name, fn in controls:
        try:
            fn()
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f"Negative control {name} was NOT rejected!")
    return rejected, len(controls)


def main():
    t_start = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c57c_v2_cert.json")
    with open(cert_path, "rb") as f:
        cert_raw = f.read()
    cert_sha = hashlib.sha256(cert_raw).hexdigest()
    cert = json.loads(cert_raw.decode("ascii"))

    cand_path = os.path.join(here, cert["candidate_file"])
    with open(cand_path, "rb") as f:
        cand_raw = f.read()
    cand_sha = hashlib.sha256(cand_raw).hexdigest()
    cand = json.loads(cand_raw.decode("ascii"))

    target = rat(cert["claimed_ratio_ub"])

    pairs_ok = verify_disjointness(cand)
    J_lo, J_hi, n_J, eps_ubs, eps_panels = verify_capacity(cand, cert["capacity_panels"])
    cov_res = verify_inradius_cover(cert, cand)
    ratio_cube_ub, ratio_dec_ub, two_sum_eps = verify_final_bound(
        cand, cov_res["rho"], J_lo, eps_ubs, target
    )

    base_res = {
        "rho": cov_res["rho"],
        "J_lo": J_lo,
        "eps_ubs": eps_ubs,
    }
    nc_rej, nc_tot = run_negative_controls(cert, cand, base_res)

    elapsed_ms = (time.monotonic_ns() - t_start) // 1000000
    sec_whole = elapsed_ms // 1000
    sec_frac = elapsed_ms % 1000

    print("C_57c FULL UPPER BOUND VERIFIED (pure-stdlib AST-zero-float Python 3)")
    print(f"  cert SHA-256   : {cert_sha}")
    print(f"  domain SHA-256 : {cand_sha}")
    print(f"  disjointness   : {pairs_ok}/15 arc pairs certified strictly disjoint")
    print(f"  J enclosure    : [{format_decimal(J_lo, 14)}, {format_decimal(J_hi, 14)}] ({n_J} dyadic panels)")
    print(f"  variation UB   : 2*sum(eps_j) <= {format_decimal(two_sum_eps, 13)} ({sum(eps_panels)} panels: {eps_panels})")
    print(f"  inradius cover : {cov_res['leaves']} leaves (max_depth={cov_res['max_depth']}, {cov_res['counts']})")
    print(f"  arc witnesses  : {cov_res['arc_witnesses']} (100% Rouche-certified)")
    print(f"  certified UB   : rho(D) <= {cov_res['rho']}, rho(D)/r(D,0) <= {format_decimal(ratio_dec_ub, 15)}")
    print(f"  strict bound   : C_57c < {target} = {format_decimal(target, 8)}")
    print(f"  neg controls   : {nc_rej}/{nc_tot} REJECTED")
    print(f"  runtime        : {sec_whole}.{str(sec_frac).zfill(3)}s")


if __name__ == "__main__":
    main()
