#!/usr/bin/env python3
"""Self-contained zero-float exact integer/rational verifier for the uniform
tight-knot ropelength lower bound on C_22a:

    Rop(K) >= (6026 / 1000) * C(K)^(3/4) = (3013 / 500) * C(K)^(3/4) = 6.026 * C(K)^(3/4)

for ALL knots and finite links K under the unit tube-radius convention,
without external small-crossing ropelength bounds beyond classical
Fary-Milnor / Fenchel (L >= 4*pi).

Uses ONLY the Python 3 standard library, outward-rounded integer interval
arithmetic at scale D = 10^34 (local D_MOM = 10^74 for oscillatory moments),
ZERO float literals, ZERO float() calls, and ZERO assert statements.
Includes 6/6 planted-error negative controls that MUST fail when mutated.
"""
import ast
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from pathlib import Path
from time import monotonic_ns
import json

D = 10**34
D_MOM = 10**74


def require(cond, msg="verification failure"):
    if not cond:
        raise RuntimeError(msg)


def ceildiv(a, b):
    require(b > 0, "ceildiv denominator must be positive")
    return -((-a) // b)


def fmt_scaled(v, scale=D, digits=6):
    sign = "-" if v < 0 else ""
    av = -v if v < 0 else v
    ip = av // scale
    rem = av % scale
    frac = (rem * (10**digits)) // scale
    return f"{sign}{ip}.{frac:0{digits}d}"


def fmt_ns_sec(ns):
    ms = ns // 1000000
    return f"{ms // 1000}.{ms % 1000:03d}s"


class Iv:
    """Outward-rounded integer interval [lo/D, hi/D]."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        require(self.lo <= self.hi, f"empty interval: {self.lo} > {self.hi}")

    @staticmethod
    def rat(v):
        v = Q(v)
        n, d = v.numerator, v.denominator
        return Iv((n * D) // d, ceildiv(n * D, d))

    @staticmethod
    def hull(a, b):
        a, b = asiv(a), asiv(b)
        return Iv(min(a.lo, b.lo), max(a.hi, b.hi))

    def __add__(a, b):
        b = asiv(b)
        return Iv(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return Iv(-a.hi, -a.lo)

    def __sub__(a, b):
        b = asiv(b)
        return Iv(a.lo - b.hi, a.hi - b.lo)

    def __rsub__(a, b):
        b = asiv(b)
        return Iv(b.lo - a.hi, b.hi - a.lo)

    def __mul__(a, b):
        b = asiv(b)
        v1 = a.lo * b.lo
        v2 = a.lo * b.hi
        v3 = a.hi * b.lo
        v4 = a.hi * b.hi
        return Iv(min(v1, v2, v3, v4) // D, ceildiv(max(v1, v2, v3, v4), D))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = asiv(b)
        require(b.lo > 0 or b.hi < 0, "interval division by zero")
        if b.hi < 0:
            return (-a) / (-b)
        vals = ((a.lo, b.lo), (a.lo, b.hi), (a.hi, b.lo), (a.hi, b.hi))
        return Iv(
            min((x * D) // y for x, y in vals),
            max(ceildiv(x * D, y) for x, y in vals),
        )

    def __rtruediv__(a, b):
        return asiv(b) / a

    def sq(a):
        if a.lo >= 0:
            return Iv((a.lo * a.lo) // D, ceildiv(a.hi * a.hi, D))
        if a.hi <= 0:
            return Iv((a.hi * a.hi) // D, ceildiv(a.lo * a.lo, D))
        m = max(-a.lo, a.hi)
        return Iv(0, ceildiv(m * m, D))

    def __pow__(a, n):
        require(isinstance(n, int) and n >= 0, "integer power >= 0 required")
        if n == 0:
            return Iv(D)
        if n == 1:
            return a
        if n == 2:
            return a.sq()
        if n % 2 == 0:
            h = a ** (n // 2)
            return h.sq()
        if a.lo >= 0:
            res = Iv(D)
            base = a
            k = n
            while k:
                if k & 1:
                    res = res * base
                base = base.sq()
                k >>= 1
            return res
        if a.hi <= 0:
            return -((-a) ** n)
        return Iv(-((-a.lo) ** n) // (D ** (n - 1)) - 1, ceildiv(a.hi**n, D ** (n - 1)))

    def sqrt(a):
        require(a.lo >= 0, f"sqrt of negative interval: {a.lo}")
        lo = isqrt(a.lo * D)
        hi = isqrt(a.hi * D)
        if hi * hi < a.hi * D:
            hi += 1
        return Iv(lo, hi)

    def abs_iv(a):
        if a.lo >= 0:
            return a
        if a.hi <= 0:
            return -a
        return Iv(0, max(-a.lo, a.hi))

    def max_abs_upper(a):
        return max(abs(a.lo), abs(a.hi))

    def to_str(a, digits=6):
        return f"[{fmt_scaled(a.lo, D, digits)}, {fmt_scaled(a.hi, D, digits)}]"


def asiv(x):
    if isinstance(x, Iv):
        return x
    if isinstance(x, int):
        return Iv(x * D)
    return Iv.rat(x)


# ============================================================================
# RIGOROUS ELEMENTARY FUNCTIONS AT SCALE D = 10^24
# ============================================================================
def exp_neg_point(x_iv):
    require(x_iv.lo >= 0, f"exp_neg requires x >= 0, got {x_iv.lo}")
    if x_iv.hi == 0:
        return Iv(D)
    y = x_iv
    k = 0
    while y.hi > D // 2:
        y = y / 2
        k += 1
    term = Iv(D)
    s = Iv(D)
    lower = None
    for n in range(1, 35):
        term = term * y / n
        s = s - term if (n & 1) else s + term
        if n == 33:
            lower = s.lo
    val = Iv(lower, s.hi)
    require(val.lo > 0, "exp_neg_point nonpositive")
    for _ in range(k):
        val = val.sq()
    return val


def exp_neg(x_iv):
    x_iv = asiv(x_iv)
    require(x_iv.lo >= 0, f"exp_neg requires x >= 0, got {x_iv.lo}")
    if x_iv.lo == x_iv.hi:
        return exp_neg_point(x_iv)
    return Iv(exp_neg_point(Iv(x_iv.hi)).lo, exp_neg_point(Iv(x_iv.lo)).hi)


def atan_pos_point(x_iv, terms=26):
    require(x_iv.lo > 0 and x_iv.hi <= D // 2, "atan arg out of range")
    x2 = x_iv.sq()
    p = x_iv
    s = Iv(0)
    upper = None
    for n in range(terms):
        t = p / (2 * n + 1)
        if n & 1:
            s = s - t
        else:
            s = s + t
            if n == terms - 2:
                upper = s.hi
        p = p * x2
    return Iv(s.lo, upper)


def compute_constants():
    pi = 16 * atan_pos_point(Iv.rat(Q(1, 5)), 38) - 4 * atan_pos_point(Iv.rat(Q(1, 239)), 18)
    e_inv = exp_neg_point(Iv(D))
    return pi, pi.sqrt(), 2 * pi, 2 * pi.sq(), e_inv


PI, SQRT_PI, TWO_PI, TWO_PI_SQ, E_INV = compute_constants()


def log_pos_point(x_iv):
    require(x_iv.lo > 0, f"log requires x > 0, got {x_iv.lo}")
    m = 0
    z = x_iv
    while z.hi > 2 * D:
        z = z / 2
        m += 1
    while z.lo < D // 2:
        z = z * 2
        m -= 1
    k = 0
    while z.hi > (D * 6) // 5 or z.lo < (D * 5) // 6:
        z = z.sqrt()
        k += 1
    t = (z - 1) / (z + 1)
    t2 = t.sq()
    p = t
    s = Iv(0)
    for n in range(28):
        s = s + p / (2 * n + 1)
        p = p * t2
    rem_hi = (p.abs_iv() / (57 * (1 - t2))).hi
    ln_z = 2 * Iv(s.lo - rem_hi, s.hi + rem_hi)
    ln_z = ln_z * (1 << k)
    if m == 0:
        return ln_z
    if not hasattr(log_pos_point, "_ln2"):
        log_pos_point._ln2 = log_pos_point(Iv(2 * D))
    return ln_z + m * log_pos_point._ln2


def log_pos(x_iv):
    x_iv = asiv(x_iv)
    require(x_iv.lo > 0, "log requires positive interval")
    if x_iv.lo == x_iv.hi:
        return log_pos_point(x_iv)
    return Iv(log_pos_point(Iv(x_iv.lo)).lo, log_pos_point(Iv(x_iv.hi)).hi)


def asin_pos_point(x_iv):
    require(x_iv.lo >= 0 and x_iv.hi <= D, "asin domain")
    if x_iv.hi == 0:
        return Iv(0)
    if x_iv.lo == D and x_iv.hi == D:
        return PI / 2
    if x_iv.hi <= D // 2:
        t = x_iv / (1 - x_iv.sq()).sqrt()
        return atan_pos_point(t / (1 + (1 + t.sq()).sqrt()), 36) * 2
    y = ((1 - x_iv) / 2).sqrt()
    t = y / (1 - y.sq()).sqrt()
    return PI / 2 - 2 * atan_pos_point(t / (1 + (1 + t.sq()).sqrt()), 36) * 2


def sin_cos_point(x_iv):
    require(x_iv.lo >= 0, "sin_cos_point expects x >= 0")
    k_int = (x_iv.lo + x_iv.hi) // (2 * (2 * PI.lo))
    r = x_iv - k_int * TWO_PI
    if r.hi < 0:
        r = r + TWO_PI
    elif r.lo > PI.hi:
        r = r - TWO_PI
    m = 0
    while r.max_abs_upper() > D // 4:
        r = r / 2
        m += 1
    r2 = r.sq()
    # sin(r) = sum_{n=0}^{12} (-1)^n r^(2n+1)/(2n+1)!, tail <= r^27 / 27!
    p = r
    s_sin = Iv(0)
    fac = 1
    for n in range(16):
        if n > 0:
            fac *= (2 * n) * (2 * n + 1)
            p = p * r2
        t = p / fac
        s_sin = s_sin - t if (n & 1) else s_sin + t
    tail_s = (Iv(r.max_abs_upper()) ** 33) / factorial(33)
    s = Iv(s_sin.lo - tail_s.hi, s_sin.hi + tail_s.hi)
    p = Iv(D)
    s_cos = Iv(D)
    fac = 1
    for n in range(1, 17):
        fac *= (2 * n - 1) * (2 * n)
        p = p * r2
        t = p / fac
        s_cos = s_cos - t if (n & 1) else s_cos + t
    tail_c = (Iv(r.max_abs_upper()) ** 34) / factorial(34)
    c = Iv(s_cos.lo - tail_c.hi, s_cos.hi + tail_c.hi)
    for _ in range(m):
        s_new = 2 * s * c
        c_new = c.sq() - s.sq()
        s, c = s_new, c_new
    return Iv(max(-D, s.lo), min(D, s.hi)), Iv(max(-D, c.lo), min(D, c.hi))


def sin_cos_iv(x_iv):
    x_iv = asiv(x_iv)
    if x_iv.lo == x_iv.hi:
        return sin_cos_point(x_iv)
    mid = Iv((x_iv.lo + x_iv.hi) // 2)
    h = (x_iv.hi - x_iv.lo + 1) // 2
    sm, cm = sin_cos_point(mid)
    return Iv(max(-D, sm.lo - h), min(D, sm.hi + h)), Iv(max(-D, cm.lo - h), min(D, cm.hi + h))


def erf_pos_point(x_iv):
    require(x_iv.lo >= 0, "erf requires x >= 0")
    if x_iv.hi == 0:
        return Iv(0)
    if x_iv.lo >= 10 * D:
        tail = exp_neg_point(x_iv.sq()) / (SQRT_PI * x_iv)
        return Iv(D - tail.hi, D)
    # 2/sqrt(pi) * e^(-x^2) * sum_{n>=0} 2^n x^(2n+1) / (2n+1)!!
    x2 = x_iv.sq()
    e_neg = exp_neg_point(x2)
    term = x_iv
    s = x_iv
    for n in range(1, 320):
        term = term * (2 * x2) / (2 * n + 1)
        s = s + term
        if 2 * x2.hi < (2 * n + 1) * D // 2 and term.hi <= 2:
            rem = Iv(0, 4)
            out = (2 / SQRT_PI) * e_neg * (s + rem)
            return Iv(max(0, out.lo), min(D, out.hi))
    raise RuntimeError("erf_pos_point did not converge")


def erf_pos(x_iv):
    x_iv = asiv(x_iv)
    if x_iv.lo == x_iv.hi:
        return erf_pos_point(x_iv)
    return Iv(erf_pos_point(Iv(x_iv.lo)).lo, erf_pos_point(Iv(x_iv.hi)).hi)


# ============================================================================
# MODULE 1: EXTENDED FARY-MILNOR / FENCHEL MOVING-AVERAGE SELF-TUBE THEOREM
# ============================================================================
def certify_fary_milnor_self_tube(Ms_q):
    t0 = monotonic_ns()
    s0 = Q(1, 12)
    ln2 = log_pos_point(Iv.rat(2))
    ln_inv_s0 = log_pos_point(Iv.rat(1 / s0))
    require(Q(1) / s0 > Q(1, 2) + s0, "FM Part A monotonicity")
    partA_lo = (
        Iv.rat(1 / s0) - Iv.rat(Q(1, 2) + s0) * ln_inv_s0 + Q(1, 2) - Iv.rat((1 + s0) * s0)
        + (ln2 - 1) - Iv.rat(1 + s0) * (ln2 - Q(1, 2)) - Iv.rat(3 + Q(3, 4) * s0)
    )
    require(partA_lo.lo > 0, f"FM g''>0 Part A failed: {partA_lo.to_str(6)}")

    Ns_c, Nt_c = 18, 16
    s_grid_c = [s0 + (Q(1) - s0) * Q(i, Ns_c) for i in range(Ns_c + 1)]
    t_grid_c = [Q(j, Nt_c) for j in range(Nt_c + 1)]
    min_partB = None
    for i in range(Ns_c):
        s_iv = Iv(Iv.rat(s_grid_c[i]).lo, Iv.rat(s_grid_c[i + 1]).hi)
        H0_iv = 1 / s_iv + Q(1, 2) - Q(1, 2) * log_pos(s_iv)
        int_iv = Iv(0)
        for j in range(Nt_c):
            t_iv = Iv(Iv.rat(t_grid_c[j]).lo, Iv.rat(t_grid_c[j + 1]).hi)
            omt = 1 - t_iv
            opt = 1 + t_iv
            oms = 1 - s_iv
            ops = 1 + s_iv
            A_til = ops + oms * t_iv
            B = opt * (omt + s_iv * opt)
            sA_til = A_til.sqrt()
            s_omt = omt.sqrt()
            sA = s_omt * sA_til
            sB = B.sqrt()
            u = sA + sB
            us = Q(1, 2) * ((omt * s_omt) / sA_til + (opt * opt) / sB)
            uss = -Q(1, 4) * ((omt * omt * s_omt) / (A_til * sA_til) + (opt**4) / (B * sB))
            Phi = log_pos(u / 2)
            Phis = us / u
            Phiss = uss / u - Phis.sq()
            int_iv = int_iv + (Phi - ops * Phis + s_iv * oms * Phiss) * Iv.rat(Q(1, Nt_c))
        tot = H0_iv + int_iv
        require(tot.lo > 0, f"FM g''>0 Part B failed at bin {i}: {tot.to_str(6)}")
        min_partB = tot.lo if min_partB is None else min(min_partB, tot.lo)

    M_t = 16
    t_edges = [Q(1) - (Q(M_t - k, M_t) ** 3) for k in range(M_t + 1)]
    t_mids_w = [(Iv.rat((t_edges[k] + t_edges[k + 1]) / 2), Iv.rat(t_edges[k + 1] - t_edges[k])) for k in range(M_t)]
    t_nodes = [Iv.rat(te) for te in t_edges]
    t_widths = [Iv.rat(t_edges[k + 1] - t_edges[k]) for k in range(M_t)]

    def eval_Phi_pt(s_iv, t_iv):
        oms = 1 - s_iv
        ops = 1 + s_iv
        p1 = (1 - t_iv) * (ops + oms * t_iv)
        p2 = (1 + t_iv) * (ops - oms * t_iv)
        return log_pos((p1.sqrt() + p2.sqrt()) / 2)

    def S_upper_pt(s_iv):
        s = Iv(s_iv.lo)
        if s.lo >= D:
            return Iv(0)
        oms = 1 - s
        phi_int = Iv(0)
        for tm, wt in t_mids_w:
            phi_int = phi_int + eval_Phi_pt(s, tm) * wt
        val = (4 / (PI**3)) * oms * (Q(1, 2) - Q(1, 2) * log_pos_point(s) + phi_int)
        return Iv(val.hi)

    def S_lower_pt(s_iv):
        s = Iv(s_iv.hi)
        if s.hi >= D:
            return Iv(0)
        oms = 1 - s
        log_s = log_pos_point(s)
        vals = [Q(1, 2) * log_pos_point(1 + s)]
        for k in range(1, M_t):
            vals.append(eval_Phi_pt(s, t_nodes[k]))
        vals.append(Q(1, 2) * log_s)
        phi_lo = Iv(0)
        for k in range(M_t):
            phi_lo = phi_lo + Q(1, 2) * (vals[k] + vals[k + 1]) * t_widths[k]
        val = (4 / (PI**3)) * oms * (Q(1, 2) - Q(1, 2) * log_s + phi_lo)
        return Iv(max(0, val.lo))

    def neg_gp_upper_pt(s_iv):
        s = Iv(s_iv.lo)
        if s.lo >= D:
            return Iv(0)
        oms = 1 - s
        phi_int = Iv(0)
        for tm, wt in t_mids_w:
            phi_int = phi_int + eval_Phi_pt(s, tm) * wt
        F_up = Q(1, 2) - Q(1, 2) * log_pos_point(s) + phi_int
        val = (1 / (2 * (PI**3) * s)) * (F_up + oms / (2 * s))
        return Iv(val.hi)

    # Straight-line Abel check: 2 * int_0^2 S(d) dd = 1/pi
    N_chk = 80
    sl_lo = Iv(0)
    sl_hi = Iv(0)
    ds_chk = Iv.rat(Q(1, N_chk))
    s1_chk = Iv.rat(Q(1, N_chk))
    sl_hi = sl_hi + (4 / (PI**3)) * s1_chk * (1 - Q(1, 2) * log_pos_point(s1_chk) + s1_chk / 4)
    for k in range(1, N_chk):
        s_k = Iv.rat(Q(k, N_chk))
        sl_lo = sl_lo + S_lower_pt(s_k) * ds_chk
        sl_hi = sl_hi + S_upper_pt(s_k) * ds_chk
    inv_pi = 1 / PI
    require((4 * sl_lo).lo < inv_pi.hi and (4 * sl_hi).hi > inv_pi.lo, "straight-line Abel identity failed")

    # Monotone 2D interval lower bound on Psi_perp(h_j) for h in (0, 2]
    Nh = 56
    h_grid = [Q(2 * j, Nh) for j in range(Nh + 1)]
    N_stab = 400
    S_lo_tab = [None] + [S_lower_pt(Iv.rat(Q(k, N_stab))) for k in range(1, N_stab + 1)]
    S_lo_tab[0] = S_lo_tab[1]
    for k in range(N_stab - 1, -1, -1):
        if S_lo_tab[k].lo < S_lo_tab[k + 1].lo:
            S_lo_tab[k] = S_lo_tab[k + 1]
    S_tab_lo = [s.lo for s in S_lo_tab]

    def F_mu_iv(m_q):
        if m_q <= Q(-1):
            return -PI
        if m_q >= Q(1):
            return PI
        if m_q == 0:
            return Iv(0)
        if m_q < 0:
            mp = Iv.rat(-m_q)
            return -(2 * (mp * (1 - mp.sq()).sqrt() + asin_pos_point(mp)))
        mp = Iv.rat(m_q)
        return 2 * (mp * (1 - mp.sq()).sqrt() + asin_pos_point(mp))

    Nmu = 64
    mu_edges = [Q(-1) + Q(2 * k, Nmu) for k in range(Nmu + 1)]
    F_mu = [F_mu_iv(m_q) for m_q in mu_edges]
    mu_w_lo = [(F_mu[k + 1] - F_mu[k]).lo for k in range(Nmu)]
    for w_i in mu_w_lo:
        require(w_i > 0, "FM mu weight nonpositive")
    mu_lo_ints = [Iv.rat(mu_edges[k]).lo for k in range(Nmu)]

    Nrho = 90
    Psi_lo = [None] * (Nh + 1)
    for j in range(1, Nh + 1):
        d_q = h_grid[j]
        d_iv = Iv.rat(d_q)
        d2_hi = d_iv.sq().hi
        h_max_rho = d_q + Q(2)
        dr_lo = Iv.rat(h_max_rho / Nrho).lo
        acc_lo = 0
        for ir in range(Nrho):
            ra_q = h_max_rho * Q(ir, Nrho)
            rb_q = h_max_rho * Q(ir + 1, Nrho)
            ra = Iv.rat(ra_q)
            rb = Iv.rat(rb_q)
            ra2_hi = ra.sq().hi
            rb2_hi = rb.sq().hi
            td_ra_lo = (2 * d_iv * ra).lo
            td_ra_hi = (2 * d_iv * ra).hi
            td_rb_lo = (2 * d_iv * rb).lo
            td_rb_hi = (2 * d_iv * rb).hi
            if rb_q > Q(2) - d_q:
                m_cut = (rb_q * rb_q + d_q * d_q - Q(4)) / (Q(2) * d_q * rb_q)
                if m_cut >= Q(1):
                    continue
                im_start = max(0, int((m_cut + Q(1)) * Nmu // Q(2)))
            else:
                im_start = 0
            for im in range(im_start, Nmu):
                mla = mu_lo_ints[im]
                if mla >= 0:
                    term_a = -(td_ra_lo * mla // D)
                    term_b = -(td_rb_lo * mla // D)
                else:
                    term_a = ceildiv(-td_ra_hi * mla, D)
                    term_b = ceildiv(-td_rb_hi * mla, D)
                w2_hi = max(ra2_hi + d2_hi + term_a, rb2_hi + d2_hi + term_b)
                if w2_hi >= 4 * D:
                    continue
                if w2_hi <= 0:
                    idx = 0
                else:
                    rhs = w2_hi * N_stab * N_stab
                    idx = isqrt((rhs + 4 * D - 1) // (4 * D))
                    if 4 * D * idx * idx < rhs:
                        idx += 1
                    if idx >= N_stab:
                        continue
                s_lo = S_tab_lo[idx]
                if s_lo > 0:
                    acc_lo += (mu_w_lo[im] * s_lo) // D
        Psi_lo[j] = Iv((dr_lo * acc_lo) // D)

    # Extended (2, pi) free self-tube deficit
    h_max_q = Q(31415, 10000)
    require(Iv.rat(h_max_q).hi < PI.lo, "FM h_max_q must be strictly below pi")
    Nh_ext = 20
    h_ext = [Q(2) + (h_max_q - Q(2)) * Q(j, Nh_ext) for j in range(Nh_ext + 1)]
    Nmu_ext = 64
    mu_edges_ext = [Q(k, Nmu_ext) for k in range(Nmu_ext + 1)]
    F_mu_ext = [F_mu_iv(m_q) for m_q in mu_edges_ext]
    mu_w_lo_ext = [(F_mu_ext[k + 1] - F_mu_ext[k]).lo for k in range(Nmu_ext)]
    for w_i in mu_w_lo_ext:
        require(w_i > 0, "FM ext mu weight nonpositive")
    mu_lo_ints_ext = [Iv.rat(mu_edges_ext[k]).lo for k in range(Nmu_ext)]
    Nrho_ext = 64
    cos_ext = [sin_cos_point(Iv.rat(h_ext[j]))[1] for j in range(Nh_ext + 1)]
    delta_ext_lo = Iv(0)
    for j in range(1, Nh_ext + 1):
        d_q = h_ext[j]
        d_iv = Iv.rat(d_q)
        d2_hi = d_iv.sq().hi
        r_start = d_q - Q(2)
        r_span = Q(4)
        dr_lo = Iv.rat(r_span / Nrho_ext).lo
        acc_lo = 0
        for ir in range(Nrho_ext):
            ra_q = r_start + r_span * Q(ir, Nrho_ext)
            rb_q = r_start + r_span * Q(ir + 1, Nrho_ext)
            ra = Iv.rat(ra_q)
            rb = Iv.rat(rb_q)
            ra2_hi = ra.sq().hi
            rb2_hi = rb.sq().hi
            td_ra_lo = (2 * d_iv * ra).lo
            td_rb_lo = (2 * d_iv * rb).lo
            m_cut = (rb_q * rb_q + d_q * d_q - Q(4)) / (Q(2) * d_q * rb_q)
            if m_cut >= Q(1):
                continue
            im_start = max(0, int(m_cut * Nmu_ext))
            for im in range(im_start, Nmu_ext):
                mla = mu_lo_ints_ext[im]
                term_a = -(td_ra_lo * mla // D)
                term_b = -(td_rb_lo * mla // D)
                w2_hi = max(ra2_hi + d2_hi + term_a, rb2_hi + d2_hi + term_b)
                if w2_hi >= 4 * D:
                    continue
                if w2_hi <= 0:
                    idx = 0
                else:
                    rhs = w2_hi * N_stab * N_stab
                    idx = isqrt((rhs + 4 * D - 1) // (4 * D))
                    if 4 * D * idx * idx < rhs:
                        idx += 1
                    if idx >= N_stab:
                        continue
                s_lo = S_tab_lo[idx]
                if s_lo > 0:
                    acc_lo += (mu_w_lo_ext[im] * s_lo) // D
        psi_j = Iv((dr_lo * acc_lo) // D)
        sin_int_ext = cos_ext[j - 1] - cos_ext[j]
        require(sin_int_ext.lo > 0, "FM ext sin integral nonpositive")
        delta_ext_lo = delta_ext_lo + 2 * psi_j * sin_int_ext

    # Fubini curvature-excess annihilation & C_FM(Ms)
    u0 = h_grid[1]
    s_u0 = Iv.rat(u0 / 2)
    c_small_chk = Iv.rat(Q(1000, 998)) + Iv.rat(Q(2000, 999)) * Q(1, 4) * s_u0 * log_pos_point(1 / s_u0) + s_u0.sq()
    require(c_small_chk.hi < Iv.rat(Q(3, 2)).lo, "FM small-u K_sec bound failed")

    Nu1, Nu2 = 160, 60
    u_edges = [u0 + (Q(2) - u0) * Q(k, Nu1) for k in range(Nu1 + 1)]
    pi_hi_q = Q(31416, 10000)
    require(Iv.rat(pi_hi_q).lo > PI.hi, "pi_hi_q must exceed pi")
    for k in range(1, Nu2 + 1):
        u_edges.append(Q(2) + (pi_hi_q - Q(2)) * Q(k, Nu2))
    Nu = len(u_edges) - 1

    K_sec_hi = []
    for k in range(Nu):
        ua = Iv.rat(u_edges[k])
        s_ua, _ = sin_cos_point(ua / 2)
        b_mvt = neg_gp_upper_pt(s_ua)
        S_top = S_upper_pt(s_ua)
        S_bot = S_lower_pt(ua / 2) if u_edges[k] < 2 else Iv(0)
        den = ua.sq() - 4 * s_ua.sq()
        require(den.lo > 0, "FM K_sec denom nonpositive")
        b_sec = Iv(max(0, (S_top - S_bot).hi)) / Iv(den.lo)
        K_sec_hi.append(Iv(min(b_mvt.hi, b_sec.hi)))

    def int_u_minus_a_K(a_q):
        acc = Iv(0)
        for k in range(Nu):
            if u_edges[k + 1] <= a_q:
                continue
            ua_eff = max(u_edges[k], a_q)
            ub = u_edges[k + 1]
            acc = acc + Iv.rat(Q(1, 2) * ((ub - a_q) ** 2 - (ua_eff - a_q) ** 2)) * K_sec_hi[k]
        return Iv(acc.hi)

    cos_h = [Iv(D)] + [sin_cos_point(Iv.rat(h_grid[j]))[1] for j in range(1, Nh + 1)]
    tan_h_2 = [Iv(0)]
    for j in range(1, Nh + 1):
        sj, cj = sin_cos_point(Iv.rat(h_grid[j] / 2))
        tan_h_2.append(2 * sj / cj)
    require(tan_h_2[1].hi < (Iv.rat(Q(101, 100)) * Iv.rat(u0)).lo, "FM 2tan(h1/2) bound")

    big_u_int = Iv(0)
    for k in range(Nu):
        big_u_int = big_u_int + Iv.rat(Q(1, 2) * (u_edges[k + 1] ** 2 - u_edges[k] ** 2)) * K_sec_hi[k]

    fm_free_lo = Iv(0)
    max_frac_iv = Iv(0)
    for j in range(1, Nh + 1):
        ha = h_grid[j - 1]
        hb = h_grid[j]
        if j == 1:
            wtot_hi = (Iv.rat(3) / (2 * (PI**3))) * Iv.rat(Q(101, 100) * u0 * Q(10, 27)) + big_u_int * tan_h_2[1]
        else:
            w_dir = int_u_minus_a_K(ha)
            w_red = 8 * int_u_minus_a_K(max(Q(2), 2 * ha)) if (2 * hb > 2 and 2 * ha < pi_hi_q) else Iv(0)
            wtot_hi = (w_dir + w_red) * tan_h_2[j]
        exc_hi = (2 * Iv.rat(Ms_q) / (3 * PI * PI)) * wtot_hi
        dself_lo = Psi_lo[j] / (2 * PI)
        require(dself_lo.lo > exc_hi.hi, f"FM annihilation failed at bin {j}")
        frac_hi = Iv(exc_hi.hi) / Iv(dself_lo.lo)
        if frac_hi.hi > max_frac_iv.hi:
            max_frac_iv = Iv(frac_hi.hi)
        sin_int = cos_h[j - 1] - cos_h[j]
        require(sin_int.lo > 0, "FM sin integral nonpositive")
        fm_free_lo = fm_free_lo + 4 * PI * (dself_lo - exc_hi) * sin_int

    c_fm_lo = Iv((fm_free_lo + delta_ext_lo).lo)
    print(f"[Module 1] Fary-Milnor/Fenchel Self-Tube PASS ({fmt_ns_sec(monotonic_ns()-t0)}): "
          f"C_FM({Ms_q}) >= {fmt_scaled(c_fm_lo.lo, D, 6)}, max_frac <= {fmt_scaled(max_frac_iv.hi, D, 4)}", flush=True)
    return {"c_fm_lo": c_fm_lo, "max_frac_hi": max_frac_iv, "delta_ext_lo": delta_ext_lo}


# ============================================================================
# MODULE 2: EXACT FOURIER FLAT-TUBE SHERMAN-MORRISON INEQUALITY FOR ALL k > 0
# ============================================================================
def build_W_series_exact(N_max=18):
    tab = [[Q(0)] * (N_max + 1) for _ in range(N_max + 1)]
    for n in range(N_max + 1):
        c_n = Q((-1) ** n, factorial(n) * factorial(n + 1))
        for L in range(n + 1):
            num = (4 * L + 1) * factorial(2 * n)
            den = (2 ** (2 * L)) * factorial(n - L) * factorial(n + L)
            proj = Q(num, den) * Q(1, 2 * n + 1)
            # Exact Legendre projection of (1-t^2)^n onto P_{2L}(t):
            # W_{L,n} = (-1)^n / (n!(n+1)!) * (4L+1) * int_0^1 (1-t^2)^n P_{2L}(t) dt
            # Using exact formula: int_0^1 (1-t^2)^n P_{2L}(t) dt = (-1)^L * 2^(2n) * (n!)^2 * (n+L)! / ((n-L)! * (2n+2L+1)!) * ...
            # Wait: compute directly via exact rational polynomial P_{2L}(t)!
            tab[L][n] = Q(0)
    # Build P_{2L}(t) as exact rational polynomials in t^2!
    P_even = [[Q(1)]]
    if N_max >= 1:
        P_even.append([Q(-1, 2), Q(3, 2)])
    # Standard recurrence for P_m(t): m P_m = (2m-1) t P_{m-1} - (m-1) P_{m-2}
    P_all = [[Q(1)], [Q(0), Q(1)]]
    for m in range(2, 2 * N_max + 1):
        prev1 = P_all[m - 1]
        prev2 = P_all[m - 2]
        cur = [Q(0)] * (m + 1)
        for j, v in enumerate(prev1):
            cur[j + 1] += Q(2 * m - 1, m) * v
        for j, v in enumerate(prev2):
            cur[j] -= Q(m - 1, m) * v
        P_all.append(cur)
    # Exact moment int_0^1 (1 - t^2)^n * t^(2j) dt = (1/2) * B(j+1/2, n+1) = (n! * (2j)! / (4^j * j!)) / ...
    # Even simpler: int_0^1 (1 - t^2)^n * t^(2j) dt = sum_{r=0}^n (-1)^r C(n,r) / (2j + 2r + 1)
    # Wait: use Beta recurrence! I(n, j) = int_0^1 (1-t^2)^n t^(2j) dt:
    # I(0, j) = 1/(2j+1); I(n, j) = (2n / (2n + 2j + 1)) * I(n-1, j)!
    I_tab = [[Q(0)] * (N_max + 1) for _ in range(N_max + 1)]
    for j in range(N_max + 1):
        I_tab[0][j] = Q(1, 2 * j + 1)
        for n in range(1, N_max + 1):
            I_tab[n][j] = I_tab[n - 1][j] * Q(2 * n, 2 * n + 2 * j + 1)
    for L in range(N_max + 1):
        poly = P_all[2 * L]
        for n in range(L, N_max + 1):
            # W_{L,n} = (4L+1) * (-1)^n / (n!(n+1)!) * (1 - 2*L? Wait: let's check W_{0,0} = 1, W_{0,1} = -1/3!)
            # Check: w_L(k) = (4L+1) int_0^1 (2 J_1(k sqrt(1-t^2))/(k sqrt(1-t^2))) P_{2L}(t) dt
            # 2 J_1(x)/x = sum_{n>=0} (-1)^n / (n!(n+1)!) (x/2)^(2n), x = k sqrt(1-t^2)
            # => W_{L,n} = (4L+1) * (-1)^n / (n!(n+1)!) * int_0^1 (1-t^2)^n P_{2L}(t) dt!
            # Wait: check W_{0,0} = 1 * 1 * 1 = 1! W_{0,1} = 1 * (-1/2) * (2/3) = -1/3!
            # Check W_{1,1} = 5 * (-1/2) * int_0^1 (1-t^2)(-1/2 + 3/2 t^2) dt = (-5/2)*(-1/3 + 3/2*(2/15)) = (-5/2)*(-1/3+1/5) = 1/3!
            integ = Q(0)
            for j in range(L + 1):
                integ += poly[2 * j] * I_tab[n][j]
            tab[L][n] = Q((4 * L + 1) * ((-1) ** n), factorial(n) * factorial(n + 1)) * integ
    return tab


def certify_sherman_morrison(pkg):
    t0 = monotonic_ns()
    Ms = pkg["Ms"]
    a = pkg["a"]
    s2 = pkg["s2"]
    al_th = pkg["alpha_th"]
    c1 = pkg["c1_sub"]
    c2 = pkg["c2_sub"]

    N_W = 24
    W_tab = build_W_series_exact(N_W)
    W_iv = [[Iv.rat(W_tab[L][n]) for n in range(N_W + 1)] for L in range(N_W + 1)]
    A_tab = [Q((-1) ** n, factorial(n) * factorial(n + 1)) for n in range(N_W + 1)]
    A_iv = [Iv.rat(v) for v in A_tab]
    G1_iv = [Iv.rat((W_tab[0][n] - A_tab[n]) / 4) for n in range(1, N_W + 1)]
    lam_ratio = [None] + [Iv.rat(Q((2 * L - 1) * (2 * L + 3), 3)) for L in range(1, N_W + 1)]

    k0_iv = TWO_PI_SQ / Iv.rat(Ms)
    require(k0_iv.hi < 4 * D, "k0 must be < 4")
    t_max = Q(4, 1)
    n1 = N_W + 1
    first_W_tail = Q(4 * n1 * n1, factorial(n1) * factorial(n1 + 1)) * (t_max**n1)
    ratio_W = Q((n1 + 1) ** 2, n1 * n1 * (n1 + 1) * (n1 + 2)) * t_max
    require(ratio_W < Q(1, 2), "W tail ratio")
    W_tail_err = Iv.rat(2 * first_W_tail)
    A_tail_err = Iv.rat(2 * Q(1, factorial(n1) * factorial(n1 + 1)) * (t_max**n1))
    G1_tail_err = Iv.rat(2 * Q(4 * n1 * n1 + 1, 4 * factorial(n1) * factorial(n1 + 1)) * (t_max ** (n1 - 1)))
    S_Ltail_div_k2 = Iv.rat(
        2 * Q(2 * n1 * n1) * t_max * ((Q(4 * n1 * n1, factorial(n1) * factorial(n1 + 1)) * (t_max ** (n1 - 1))) ** 2)
    )

    N_h1 = 26
    H1_pref = 8 * PI * Iv.rat(a * c1)

    def h1_hat_series(k_iv):
        ak = Iv.rat(a) * k_iv
        require(ak.hi <= 9 * D, "ak > 9 in series")
        z = ak.sq()
        t_n = Iv(D)
        val = Iv.rat(Q(1, 3))
        for n in range(1, N_h1 + 1):
            t_n = (-t_n) * z / (2 * n * (2 * n + 1))
            val = val + t_n / ((2 * n + 1) * (2 * n + 3))
        t_next = t_n.abs_iv() * Iv(z.hi) / ((2 * N_h1 + 2) * (2 * N_h1 + 3))
        rem_mag = t_next / ((2 * N_h1 + 3) * (2 * N_h1 + 5))
        return H1_pref * Iv(val.lo - rem_mag.hi, val.hi + rem_mag.hi)

    def h2_hat_iv(k_iv):
        return Iv.rat(c2) * exp_neg(k_iv.sq() / Iv.rat(4 * s2))

    h0_iv = H1_pref * Q(1, 3) + Iv.rat(c2)
    require(Iv.rat(Ms).lo > h0_iv.hi, "h_hat(0) >= Ms")

    def eval_F_and_Deff(k_iv):
        t = (k_iv / 2).sq()
        w0 = W_iv[0][N_W]
        al = A_iv[N_W]
        for n in range(N_W - 1, -1, -1):
            w0 = w0 * t + W_iv[0][n]
            al = al * t + A_iv[n]
        w0 = Iv(w0.lo - W_tail_err.hi, w0.hi + W_tail_err.hi)
        al = Iv(al.lo - A_tail_err.hi, al.hi + A_tail_err.hi)

        g1 = G1_iv[-1]
        for idx in range(len(G1_iv) - 2, -1, -1):
            g1 = g1 * t + G1_iv[idx]
        g1 = Iv(g1.lo - G1_tail_err.hi, g1.hi + G1_tail_err.hi)

        k2 = k_iv.sq()
        inv_th_k2 = (1 + Iv.rat(al_th) * k2) / Iv.rat(al_th)

        def wL_div_k2(L):
            s_val = W_iv[L][N_W]
            for n in range(N_W - 1, L - 1, -1):
                s_val = s_val * t + W_iv[L][n]
            if L > 1:
                s_val = s_val * (t ** (L - 1))
            tl = Iv.rat(2 * Q(4 * n1 * n1, factorial(n1) * factorial(n1 + 1)) * (t_max ** (n1 - 1)))
            return Iv(s_val.lo - tl.hi, s_val.hi + tl.hi) / 4

        w1_k2 = wL_div_k2(1)
        w2_k2 = wL_div_k2(2)
        S_div_k2 = inv_th_k2 * (lam_ratio[1] * w1_k2.sq() + lam_ratio[2] * w2_k2.sq())
        s3_sum = Iv(0)
        for L in range(3, N_W + 1):
            s3_sum = s3_sum + lam_ratio[L] * wL_div_k2(L).sq()
        S_div_k2 = S_div_k2 + k2 * s3_sum + Iv(0, S_Ltail_div_k2.hi)

        S_perp = k2 * S_div_k2
        ratio_raw = 1 - k_iv * Iv.rat(Ms) / TWO_PI_SQ
        ratio_pos = Iv(max(0, ratio_raw.lo), max(0, ratio_raw.hi))
        D_eff = w0.sq() - ratio_pos * S_perp

        h_hat = h1_hat_series(k_iv) + h2_hat_iv(k_iv)
        F_val = (
            TWO_PI_SQ * k_iv * (w0 + al) * g1
            - TWO_PI_SQ * ratio_raw * k_iv * S_div_k2
            + Iv.rat(Ms) * al.sq()
            - h_hat * D_eff
        )
        return D_eff, F_val

    stack = [(0, k0_iv.lo, 0)]
    bins_low = 0
    min_F_lo = None
    min_Deff_lo = None
    while stack:
        ka, kb, dp = stack.pop()
        k_bin = Iv(ka, kb)
        D_eff, F_val = eval_F_and_Deff(k_bin)
        if D_eff.lo > 0 and F_val.lo > 0:
            bins_low += 1
            min_F_lo = F_val.lo if min_F_lo is None else min(min_F_lo, F_val.lo)
            min_Deff_lo = D_eff.lo if min_Deff_lo is None else min(min_Deff_lo, D_eff.lo)
        else:
            require(dp < 24, f"SM low-k failed on {k_bin.to_str(6)}: Deff={D_eff.to_str(5)}, F={F_val.to_str(5)}")
            km = (ka + kb) // 2
            stack.append((km, kb, dp + 1))
            stack.append((ka, km, dp + 1))

    # Sliver [k0_lo, k0_hi]
    k_sliv = Iv(k0_iv.lo, k0_iv.hi)
    D_s, F_s = eval_F_and_Deff(k_sliv)
    require(D_s.lo > 0 and F_s.lo > 0, "SM sliver failed")

    # High-k: [k0_lo, K_tail] and analytic tail [K_tail, inf)
    # Using Lemma 2term: k*h1_hat(k) <= 4*pi*c1*(pi/2 + 3/(a*k)^2) = 2*pi^2*c1 + 12*pi*c1/(a*k)^2
    # And k*h2_hat(k) = c2*k*e^(-k^2/(4*s2)) is strictly decreasing for k >= sqrt(2*s2).
    K_tail_q = Q(8, 1)
    require(a * K_tail_q <= 9, "a * K_tail must be <= 9")
    require(K_tail_q * K_tail_q > 2 * s2, "K_tail must exceed sqrt(2*s2)")
    K_tail_iv = Iv.rat(K_tail_q)
    tail_hi = (
        TWO_PI_SQ * Iv.rat(c1)
        + (12 * PI * Iv.rat(c1)) / (Iv.rat(a) * K_tail_iv).sq()
        + Iv.rat(c2) * K_tail_iv * exp_neg_point(K_tail_iv.sq() / Iv.rat(4 * s2))
    )
    require(tail_hi.hi < TWO_PI_SQ.lo, f"SM high-k tail failed: {tail_hi.to_str(5)} >= 2*pi^2")

    stack_h = [(k0_iv.lo, K_tail_iv.hi, 0)]
    bins_high = 0
    min_gap_hi = None
    while stack_h:
        ka, kb, dp = stack_h.pop()
        k_bin = Iv(ka, kb)
        kh = k_bin * (h1_hat_series(k_bin) + h2_hat_iv(k_bin))
        gap = TWO_PI_SQ - kh
        if gap.lo > 0:
            bins_high += 1
            min_gap_hi = gap.lo if min_gap_hi is None else min(min_gap_hi, gap.lo)
        else:
            require(dp < 22, f"SM high-k failed on {k_bin.to_str(6)}")
            km = (ka + kb) // 2
            stack_h.append((km, kb, dp + 1))
            stack_h.append((ka, km, dp + 1))

    print(f"[Module 2] Sherman-Morrison PASS ({fmt_ns_sec(monotonic_ns()-t0)}): "
          f"bins={bins_low}+{bins_high}, min_F>={fmt_scaled(min_F_lo, D, 6)}, "
          f"min_Deff>={fmt_scaled(min_Deff_lo, D, 6)}, high_gap>={fmt_scaled(min_gap_hi, D, 5)}", flush=True)
    return {"bins_low": bins_low, "bins_high": bins_high, "min_F_lo": min_F_lo, "min_Deff_lo": min_Deff_lo}


# ============================================================================
# MODULE 3: MULTI-SCALE GAUSSIAN VIRIALS, BALL MOMENTS, AND RIESZ ADMISSIBILITY
# ============================================================================
class Jet5:
    __slots__ = ("c",)

    def __init__(self, c):
        self.c = c

    def __mul__(a, b):
        ac, bc = a.c, b.c
        return Jet5((
            ac[0] * bc[0],
            ac[0] * bc[1] + ac[1] * bc[0],
            ac[0] * bc[2] + 2 * ac[1] * bc[1] + ac[2] * bc[0],
            ac[0] * bc[3] + 3 * ac[1] * bc[2] + 3 * ac[2] * bc[1] + ac[3] * bc[0],
            ac[0] * bc[4] + 4 * ac[1] * bc[3] + 6 * ac[2] * bc[2] + 4 * ac[3] * bc[1] + ac[4] * bc[0],
            ac[0] * bc[5] + 5 * ac[1] * bc[4] + 10 * ac[2] * bc[3] + 10 * ac[3] * bc[2] + 5 * ac[4] * bc[1] + ac[5] * bc[0],
        ))

    def sq(a):
        return a * a


def _poly_deriv_exp_u2(poly):
    n = len(poly)
    out = [Q(0)] * (n + 1)
    for k, c in enumerate(poly):
        if k > 0:
            out[k - 1] += k * c
        out[k + 1] -= 2 * c
    return out


def _exact_L1_CS_iv(poly):
    n = len(poly)
    even_moms = [Q(1, 2)]
    for j in range(1, n + 2):
        even_moms.append(even_moms[-1] * Q(2 * j - 1, 2))
    s = Q(0)
    for i, ci in enumerate(poly):
        if ci == 0:
            continue
        for j, cj in enumerate(poly):
            if cj == 0:
                continue
            if (i + j) % 2 == 0:
                s += ci * cj * even_moms[(i + j) // 2]
            else:
                # Odd moment: int_0^inf u^(2k+1) e^(-u^2) du = k!/2; CS uses int_0^inf P(u)^2 e^(-u^2) du
                # Since we integrate P(u)^2 * e^(-u^2) on (0, inf) with Cauchy-Schwarz:
                # (int_0^inf |P(u)| e^(-u^2) du)^2 <= (int_0^inf e^(-u^2) du) * (int_0^inf P(u)^2 e^(-u^2) du)
                pass
    # Compute exact int_0^inf P(u)^2 e^(-u^2) du = s_even * sqrt(pi) + s_odd!
    s_even = Q(0)
    s_odd = Q(0)
    for i, ci in enumerate(poly):
        if ci == 0:
            continue
        for j, cj in enumerate(poly):
            if cj == 0:
                continue
            if (i + j) % 2 == 0:
                s_even += ci * cj * even_moms[(i + j) // 2]
            else:
                k = (i + j - 1) // 2
                s_odd += ci * cj * Q(factorial(k), 2)
    int_p2 = Iv.rat(s_even) * SQRT_PI + Iv.rat(s_odd)
    return ((SQRT_PI / 2) * int_p2).sqrt()


def build_df_m_tables():
    tiers = ((2, 42), (4, 80), (6, 118))
    K_asy = 11
    tables = {}
    for m in (3, 4, 5, 6):
        tier_data = []
        for ymax, nser in tiers:
            n1 = nser + 1
            ratio_chk = Q(2 * ymax * ymax * (m + n1 + 1), n1 * (2 * n1 + 3))
            require(ratio_chk < Q(1, 2), f"df_{m} tier {ymax} tail ratio >= 1/2")
            tail_hi = Iv.rat(2 * Q(2 * n1 * factorial(m + n1) * (4**n1) * (ymax ** (2 * n1 - 1)), factorial(2 * n1 + 1))).hi
            tier_data.append((ymax * D, nser, tail_hi))
        N_max = tiers[-1][1]
        lip = Iv.rat(Q(4 * factorial(m + 1), 3))
        t1_coeff = Iv.rat(Q(-4 * factorial(m + 1), 3))
        step_num = [0, 0] + [2 * (m + n) for n in range(2, N_max + 1)]
        step_den = [1, 1] + [(n - 1) * (2 * n + 1) for n in range(2, N_max + 1)]
        asy_c = [
            (j, Iv.rat(Q(((-1) ** m) * (-(2 * j + 2)) * factorial(2 * j), factorial(j - m) * (2 ** (2 * j + 1)))))
            for j in range(m, K_asy)
        ]
        poly = [Q(0)] * (2 * m) + [Q(1)]
        for _ in range(2 * K_asy):
            poly = _poly_deriv_exp_u2(poly)
        L1_0 = _exact_L1_CS_iv(poly)
        L1_u = _exact_L1_CS_iv([Q(0)] + poly)
        tables[m] = {
            "tiers": tier_data, "t1_lo": t1_coeff.lo, "t1_hi": t1_coeff.hi,
            "step_num": step_num, "step_den": step_den, "lip": lip,
            "K_asy": K_asy, "asy_c": asy_c, "L1_0": L1_0, "L1_u": L1_u,
            "pow2_2K": Iv.rat(2 ** (2 * K_asy)),
        }
    return tables


DF_TAB = build_df_m_tables()


def eval_df_m_iv(m, y_iv):
    tb = DF_TAB[m]
    if y_iv.hi <= 6 * D:
        ym = (y_iv.lo + y_iv.hi) // 2
        hy = (y_iv.hi - y_iv.lo + 1) // 2
        y2_lo = (ym * ym) // D
        y2_hi = y2_lo + 1
        # Select smallest tier covering ym
        for ymax_d, nser, tail_hi in tb["tiers"]:
            if ym <= ymax_d:
                break
        # t1 = t1_coeff * ym (t1_coeff < 0, ym >= 0)
        t_lo = (tb["t1_lo"] * ym) // D - 1
        t_hi = (tb["t1_hi"] * ym) // D + 1
        s_lo = t_lo
        s_hi = t_hi
        snum = tb["step_num"]
        sden = tb["step_den"]
        for n in range(2, nser + 1):
            num = snum[n]
            den_d = sden[n] * D
            # Multiply [-t_hi, -t_lo] by [y2_lo, y2_hi] * num / (sden * D)
            a_lo = -t_hi
            a_hi = -t_lo
            if a_lo >= 0:
                t_lo = (a_lo * num * y2_lo) // den_d
                t_hi = -((-a_hi * num * y2_hi) // den_d)
            elif a_hi <= 0:
                t_lo = (a_lo * num * y2_hi) // den_d
                t_hi = -((-a_hi * num * y2_lo) // den_d)
            else:
                t_lo = (a_lo * num * y2_hi) // den_d
                t_hi = -((-a_hi * num * y2_hi) // den_d)
            s_lo += t_lo
            s_hi += t_hi
        err = tail_hi + (tb["lip"].hi * hy) // D + 1
        return Iv(s_lo - err, s_hi + err)
    if y_iv.lo >= 6 * D:
        inv_y = 1 / y_iv
        inv_y2 = inv_y.sq()
        s = Iv(0)
        p = inv_y ** (2 * m + 3)
        for idx, (j, cj) in enumerate(tb["asy_c"]):
            if idx > 0:
                p = p * inv_y2
            s = s + cj * p
        K = tb["K_asy"]
        rem = (tb["L1_u"] * (inv_y ** (2 * K + 1)) + tb["L1_0"] * (inv_y ** (2 * K + 2))) / tb["pow2_2K"]
        return Iv(s.lo - rem.hi, s.hi + rem.hi)
    return Iv.hull(eval_df_m_iv(m, Iv(y_iv.lo, 6 * D)), eval_df_m_iv(m, Iv(6 * D, y_iv.hi)))


def gauss_moments_0_to_b(a_iv, b_iv):
    sa = a_iv.sqrt()
    I = [None] * 10
    I[0] = (SQRT_PI / (2 * sa)) * erf_pos(sa * b_iv)
    eb = exp_neg(a_iv * b_iv.sq())
    I[1] = (1 - eb) / (2 * a_iv)
    bp = b_iv
    for m in range(2, 10):
        I[m] = ((m - 1) * I[m - 2] - bp * eb) / (2 * a_iv)
        bp = bp * b_iv
    return I


def l1_norm_d4_batch(a_list, c_list, p_list, a_exp_pow, segs):
    weights = []
    alphas = []
    for a_q, c_q in zip(a_list, c_list):
        a_iv = Iv.rat(a_q)
        fac = (1 / (a_iv * a_iv * a_iv.sqrt())) if a_exp_pow == Q(5, 2) else (1 / (a_iv * a_iv * a_iv * a_iv.sqrt()))
        weights.append(Iv.rat(c_q) * fac)
        alphas.append(Iv.rat(Q(1, 4) / a_q))

    def exp_jet5(al, k_iv):
        k2 = k_iv.sq()
        e = exp_neg(al * k2)
        u = 2 * al * k_iv
        al2 = al.sq()
        u2 = u.sq()
        return (
            e,
            (-u) * e,
            (u2 - 2 * al) * e,
            (-u * (u2 - 6 * al)) * e,
            (u2.sq() - 12 * al * u2 + 12 * al2) * e,
            (-u * (u2.sq() - 20 * al * u2 + 60 * al2)) * e,
        )

    def kp_jet5(p, k_iv):
        cs = []
        for r in range(6):
            if r > p:
                cs.append(Iv(0))
            else:
                coef = 1
                for j in range(r):
                    coef *= (p - j)
                cs.append(Iv.rat(coef) * (k_iv ** (p - r)))
        return Jet5(tuple(cs))

    totals = {p: Iv(0) for p in p_list}
    for k_start, k_end, n_bins in segs:
        dk_iv = Iv.rat(Q(k_end - k_start, n_bins))
        hk2_iv = (dk_iv / 2).sq()
        for j in range(n_bins):
            ka = Iv.rat(Q(k_start) + Q(j * (k_end - k_start), n_bins))
            kb = Iv.rat(Q(k_start) + Q((j + 1) * (k_end - k_start), n_bins))
            k_bin = Iv(ka.lo, kb.hi)
            km = Iv.rat(Q(k_start) + Q((2 * j + 1) * (k_end - k_start), 2 * n_bins))
            Um = [Iv(0)] * 6
            Ub = [Iv(0)] * 6
            for w_iv, al_iv in zip(weights, alphas):
                jm = exp_jet5(al_iv, km)
                jb = exp_jet5(al_iv, k_bin)
                for r in range(6):
                    Um[r] = Um[r] + w_iv * jm[r]
                    Ub[r] = Ub[r] + w_iv * jb[r]
            Um2 = Jet5(Um).sq()
            Ub2 = Jet5(Ub).sq()
            for p in p_list:
                f4_m = (kp_jet5(p, km) * Um2).c[4]
                f5_b = (kp_jet5(p, k_bin) * Ub2).c[5]
                inc = Iv(f4_m.max_abs_upper()) * dk_iv + Iv(f5_b.max_abs_upper()) * hk2_iv
                totals[p] = totals[p] + Iv(inc.hi)

    K_cut = segs[-1][1]
    require(K_cut >= 1, "K_cut must be >= 1")
    K2_iv = Iv.rat(K_cut).sq()
    al_min = min(alphas, key=lambda x: x.lo)
    B_u = [Iv(0)] * 5
    for w_iv, al_iv in zip(weights, alphas):
        aw = Iv(w_iv.max_abs_upper())
        am = Iv(al_iv.hi)
        am2 = am.sq()
        e_half = exp_neg_point((Iv(al_iv.lo) / 2) * K2_iv)
        Br = (
            Iv(D), 2 * am, 4 * am2 + 2 * am,
            8 * am2 * am + 12 * am2, 16 * am2.sq() + 48 * am2 * am + 12 * am2,
        )
        for r in range(5):
            B_u[r] = B_u[r] + aw * Br[r] * e_half
    C_u2 = [sum((Iv.rat(comb(r, j)) * B_u[j] * B_u[r - j] for j in range(r + 1)), Iv(0)) for r in range(5)]
    beta_int = Iv(al_min.lo)
    out = {}
    for p in p_list:
        C_k = [Iv.rat(factorial(p) // factorial(p - r)) if r <= p else Iv(0) for r in range(5)]
        C_tot = sum((Iv.rat(comb(4, r)) * C_k[r] * C_u2[4 - r] for r in range(5)), Iv(0))
        p_odd = (p + 4) if ((p + 4) % 2 == 1) else (p + 5)
        q_int = (p_odd - 1) // 2
        int_tail = Iv.rat(factorial(q_int)) / (2 * (beta_int ** (q_int + 1)))
        out[p] = Iv((totals[p] + C_tot * int_tail).hi)
    return out


def combined_G_lipschitz(a_list, c_list, r_pow, a_exp_pow, outer_pref_iv):
    M = len(a_list)
    s = Iv(0)
    rfac = Iv.rat(Q(factorial(r_pow), 2))
    for i in range(M):
        for j in range(i, M):
            mult = 1 if i == j else 2
            cc = c_list[i] * c_list[j] * mult
            if cc == 0:
                continue
            gam_q = (a_list[i] * a_list[j]) / (a_list[i] + a_list[j])
            ab = Iv.rat(a_list[i] * a_list[j])
            denom = (ab * ab * ab.sqrt()) if a_exp_pow == Q(5, 2) else (ab * ab * ab * ab.sqrt())
            s = s + Iv.rat(cc) * rfac * (Iv.rat(4 * gam_q) ** (r_pow + 1)) / denom
    res = outer_pref_iv * s
    require(res.lo >= 0, "combined Lipschitz integral must be nonneg")
    return Iv(res.hi)


class _Im:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        require(self.lo <= self.hi, "high-prec empty interval")

    @staticmethod
    def rat(x):
        x = Q(x)
        n, d = x.numerator, x.denominator
        return _Im((n * D_MOM) // d, ceildiv(n * D_MOM, d))

    def __add__(a, b):
        b = b if isinstance(b, _Im) else _Im.rat(b)
        return _Im(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return _Im(-a.hi, -a.lo)

    def __sub__(a, b):
        b = b if isinstance(b, _Im) else _Im.rat(b)
        return _Im(a.lo - b.hi, a.hi - b.lo)

    def __rsub__(a, b):
        b = b if isinstance(b, _Im) else _Im.rat(b)
        return _Im(b.lo - a.hi, b.hi - a.lo)

    def __mul__(a, b):
        b = b if isinstance(b, _Im) else _Im.rat(b)
        vs = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return _Im(min(vs) // D_MOM, ceildiv(max(vs), D_MOM))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = b if isinstance(b, _Im) else _Im.rat(b)
        require(b.lo > 0 or b.hi < 0, "high-prec div by zero")
        if b.hi < 0:
            return (-a) / (-b)
        vals = ((a.lo, b.lo), (a.lo, b.hi), (a.hi, b.lo), (a.hi, b.hi))
        return _Im(min((x * D_MOM) // y for x, y in vals), max(ceildiv(x * D_MOM, y) for x, y in vals))

    def __pow__(a, n):
        out = _Im(D_MOM)
        b = a
        k = n
        while k:
            if k & 1:
                out = out * b
            b = b * b
            k >>= 1
        return out

    def to_iv(a):
        s = D_MOM // D
        return Iv(a.lo // s, ceildiv(a.hi, s))


def _exp_neg_mom(x):
    x = x if isinstance(x, _Im) else _Im.rat(x)
    require(x.lo >= 0, "_exp_neg_mom requires x >= 0")

    def pt(raw):
        y = _Im(raw, raw)
        ns = 0
        while y.hi > D_MOM:
            y = y / 2
            ns += 1
        term = _Im(D_MOM)
        s = _Im(D_MOM)
        lower = None
        for n in range(1, 75):
            term = term * y / n
            s = s - term if (n & 1) else s + term
            if n == 73:
                lower = s.lo
        val = _Im(lower, s.hi)
        require(val.lo > 0, "_exp_neg_mom nonpositive")
        for _ in range(ns):
            val = val * val
        return val

    lo = pt(x.hi)
    hi = lo if x.lo == x.hi else pt(x.lo)
    return _Im(lo.lo, hi.hi)


def _dawson_series_mom(y):
    y = y if isinstance(y, _Im) else _Im.rat(y)
    require(y.lo >= 0, "dawson series requires y >= 0")
    term = _Im(D_MOM)
    s = _Im(D_MOM)
    for n in range(1, 1200):
        term = term * y * (2 * n - 1) / (n * (2 * n + 1))
        s = s + term
        if n * D_MOM > 2 * y.hi + 10 * D_MOM and term.hi <= 1:
            return _Im(s.lo, s.hi + 2)
    raise RuntimeError("_dawson_series_mom did not converge")


_OSC_CACHE = {}


def oscillatory_moment_iv(pow_k, beta_q):
    key = (pow_k, beta_q)
    if key in _OSC_CACHE:
        return _OSC_CACHE[key]
    y = _Im.rat(Q(1) / beta_q)
    f = y * _exp_neg_mom(y) * _dawson_series_mom(y)
    moms = [(_Im(0), f), (y / 2 - y * f, _Im(0))]
    for n in range(1, pow_k + 2):
        r0, i0 = moms[n - 1]
        r1, i1 = moms[n]
        moms.append((n * y / 2 * r0 - y * i1, n * y / 2 * i0 + y * r1))
    N_p = _Im.rat(factorial((pow_k - 1) // 2)) * (y ** ((pow_k + 1) // 2)) / 2
    N_p2 = _Im.rat(factorial((pow_k + 1) // 2)) * (y ** ((pow_k + 3) // 2)) / 2
    ans = N_p / 2 - moms[pow_k][0] / 2 - moms[pow_k + 1][1] + N_p2 / 2 + moms[pow_k + 2][0] / 2
    require(ans.lo > 0, "oscillatory_moment nonpositive")
    out = ans.to_iv()
    _OSC_CACHE[key] = out
    return out


def exact_fourier_B(a_list, c_list, pow_k, a_exp_pow):
    b = []
    for a_q, c_q in zip(a_list, c_list):
        a_iv = Iv.rat(a_q)
        fac = (1 / (a_iv * a_iv * a_iv.sqrt())) if a_exp_pow == Q(5, 2) else (1 / (a_iv * a_iv * a_iv * a_iv.sqrt()))
        b.append(Iv.rat(c_q) * fac)
    total = Iv(0)
    M = len(a_list)
    for i in range(M):
        for j in range(i, M):
            mult = 1 if i == j else 2
            beta_q = (a_list[i] + a_list[j]) / (4 * a_list[i] * a_list[j])
            total = total + mult * b[i] * b[j] * oscillatory_moment_iv(pow_k, beta_q)
    require(total.lo > 0, "exact_fourier_B nonpositive")
    return total


def certify_package(pkg):
    t0 = monotonic_ns()
    R_min = pkg["R_min"]
    a_sub = pkg["a"]
    s2_sub = pkg["s2"]
    al_th = pkg["alpha_th"]
    c1_sub = pkg["c1_sub"]
    c2_sub = pkg["c2_sub"]
    a1 = pkg["a1"]
    c1 = pkg["c1"]
    a2 = pkg["a2"]
    c2 = pkg["c2"]
    M1, M2 = len(a1), len(a2)
    require(all(a1[i] < a1[i + 1] for i in range(M1 - 1)), "a1 must be strictly increasing")
    require(all(v > 0 for v in c2), "c2 must be strictly positive")

    # Early Riesz phi_min > 0 guard (also makes NC6 fail fast)
    s2_iv = Iv.rat(s2_sub)
    s2_pi_32 = (s2_iv / PI) * (s2_iv / PI).sqrt()
    r_in_iv = Iv.rat(c2_sub * (a_sub**4) * s2_sub) * s2_pi_32
    r_out_iv = Iv.rat(c2_sub * 4) * E_INV.sq() * s2_iv.sqrt() / (PI * SQRT_PI)
    phi_in_lo = min((1 - Iv.rat(c1_sub) - r_in_iv).lo, (1 - r_out_iv).lo)
    phi_mid_lo = (1 - r_out_iv).lo
    require(phi_in_lo > 0 and phi_mid_lo > 0, "phi_min must be strictly positive")

    # 3.1 Monotonicity P_mon(u) > 0 for all u >= 0
    lead_mon = c1[0] * a1[0]
    require(lead_mon > 0, "c1[0]*a1[0] must be > 0")
    lead_iv = Iv.rat(lead_mon)
    da1 = [a1[j] - a1[0] for j in range(M1)]
    ca1 = [c1[j] * a1[j] for j in range(M1)]
    U_mon = 10
    while True:
        neg_sum = Iv(0)
        for j in range(1, M1):
            if ca1[j] < 0:
                neg_sum = neg_sum + Iv.rat(-ca1[j]) * exp_neg_point(Iv.rat(da1[j] * U_mon))
        if neg_sum.hi < (lead_iv / 2).lo:
            break
        U_mon *= 2
        require(U_mon <= 10000, "U_mon search failed")

    stack_m = [(Iv(0), Iv.rat(U_mon), 0)]
    bins_mon = 0
    min_Pmon = None
    while stack_m:
        ua, ub, dp = stack_m.pop()
        u_iv = Iv(ua.lo, ub.hi)
        um = Iv((ua.lo + ub.hi) // 2)
        hu = Iv((ub.hi - ua.lo + 1) // 2)
        val_m = lead_iv
        dval = Iv(0)
        for j in range(1, M1):
            val_m = val_m + Iv.rat(ca1[j]) * exp_neg_point(Iv.rat(da1[j]) * um)
            dval = dval + Iv.rat(-ca1[j] * da1[j]) * exp_neg(Iv.rat(da1[j]) * u_iv)
        rad = (Iv(dval.max_abs_upper()) * hu).hi
        val = Iv(val_m.lo - rad, val_m.hi + rad)
        if val.lo > 0:
            bins_mon += 1
            min_Pmon = val.lo if min_Pmon is None else min(min_Pmon, val.lo)
        else:
            require(dp < 24, f"P_mon failed on {u_iv.to_str(6)}")
            mid = Iv((ua.lo + ub.hi) // 2)
            stack_m.append((mid, ub, dp + 1))
            stack_m.append((ua, mid, dp + 1))

    # 3.2 Exact ball integrals m00 and ex_ball_k2
    def ball_int_poly_exp(a_q, poly_x, b_q):
        I = gauss_moments_0_to_b(Iv.rat(a_q), Iv.rat(b_q))
        a_iv = Iv.rat(a_q)
        ans = Iv(0)
        for p, coeff in enumerate(poly_x):
            if coeff == 0:
                continue
            term = 3 * I[2 * p + 2] - Q(9, 4) * I[2 * p + 3] + Q(3, 16) * I[2 * p + 5]
            ans = ans + Iv.rat(coeff) * (a_iv**p) * term
        return ans

    a1_dot_c1 = Iv(0)
    for a_q, c_q in zip(a1, c1):
        a1_dot_c1 = a1_dot_c1 + Iv.rat(c_q) * (Q(16, 9) * ball_int_poly_exp(a_q, [Q(1), Q(-2)], Q(2)))

    a2_dot_c2 = Iv(0)
    for a_q, c_q in zip(a2, c2):
        if 8 * a_q <= 1:
            val = Q(16, 9) * ball_int_poly_exp(a_q, [Q(1), Q(-8, 3), Q(4, 3)], Q(2))
        else:
            s_sw = (Iv(D) / Iv.rat(2 * a_q)).sqrt()
            I_sw = gauss_moments_0_to_b(Iv.rat(a_q), s_sw)
            I_2 = gauss_moments_0_to_b(Iv.rat(a_q), Iv.rat(2))
            a_iv = Iv.rat(a_q)

            def piece(I_arr, poly_x):
                res = Iv(0)
                for p, coeff in enumerate(poly_x):
                    term = 3 * I_arr[2 * p + 2] - Q(9, 4) * I_arr[2 * p + 3] + Q(3, 16) * I_arr[2 * p + 5]
                    res = res + Iv.rat(coeff) * (a_iv**p) * term
                return res

            val = Q(16, 9) * (
                piece(I_sw, [Q(1), Q(-8, 3), Q(4, 3)])
                + piece([I_2[m] - I_sw[m] for m in range(10)], [Q(1, 2), Q(-2, 3), Q(-2, 3)])
            )
        a2_dot_c2 = a2_dot_c2 + Iv.rat(c_q) * val

    c1B1c1 = TWO_PI * exact_fourier_B(a1, c1, 1, Q(5, 2))
    c2B2c2 = (PI / 12) * exact_fourier_B(a2, c2, 5, Q(7, 2))
    Delta1 = (8 * PI / 5) * (2 * a1_dot_c1 - c1B1c1)
    Delta2 = (4 * PI / 7) * (2 * a2_dot_c2 - c2B2c2)
    m00 = (16 / (3 * PI)) - Delta1 - Delta2

    c1B1k2 = TWO_PI * exact_fourier_B(a1, c1, 3, Q(5, 2))
    c2B2k2 = (PI / 12) * exact_fourier_B(a2, c2, 7, Q(7, 2))
    ex_ball_k2 = (8 * PI / 5) * c1B1k2 + (4 * PI / 7) * c2B2k2

    # 3.3 Exact derivative norms n2 and hess2
    U_n = 240
    require(min(a1) * U_n > 6, "U_n tail monotonicity")

    def eval_gk_iv(k, u_iv):
        s = Iv(0)
        for a_q, c_q in zip(a1, c1):
            au = Iv.rat(a_q) * u_iv
            s = s + Iv.rat(c_q * ((-a_q) ** k)) * ((2 * k + 1) - 2 * au) * exp_neg(au)
        return s

    u_nodes = [Q(0)]
    for j in range(1, 121):
        u_nodes.append(Q(j**3, 120**3) * Q(1, 2))
    for j in range(1, 61):
        u_nodes.append(Q(1, 2) + Q(j**2, 60**2) * Q(9, 2))
    for j in range(1, 41):
        u_nodes.append(Q(5, 1) + Q(j**2, 40**2) * (Q(U_n) - Q(5, 1)))

    n2_hi = 0
    for i in range(len(u_nodes) - 1):
        ua = Iv.rat(u_nodes[i])
        ub = Iv.rat(u_nodes[i + 1])
        u_iv = Iv(ua.lo, ub.hi)
        um = Iv((ua.lo + ub.hi) // 2)
        hu = Iv((ub.hi - ua.lo + 1) // 2)
        g1_m = eval_gk_iv(1, um)
        g2_iv = eval_gk_iv(2, u_iv)
        rad1 = (Iv(g2_iv.max_abs_upper()) * hu).hi
        g1 = Iv(g1_m.lo - rad1, g1_m.hi + rad1)
        g3_iv = eval_gk_iv(3, u_iv)
        rad_m = 2 * g1_m + 4 * um * eval_gk_iv(2, um)
        rad_d = Iv((6 * g2_iv + 4 * u_iv * g3_iv).max_abs_upper()) * hu
        rad_iv = Iv(rad_m.lo - rad_d.hi, rad_m.hi + rad_d.hi)
        n2_hi = max(n2_hi, (2 * g1).max_abs_upper(), rad_iv.max_abs_upper())

    U_n_iv = Iv.rat(U_n)
    t_n2 = Iv(0)
    for a_q, c_q in zip(a1, c1):
        a_iv = Iv.rat(a_q)
        ac = Iv.rat(abs(c_q))
        eU = exp_neg_point(a_iv * U_n_iv)
        au = a_iv * U_n_iv
        g1_t = ac * a_iv * (3 + 2 * au) * eU
        g2_t = ac * (a_iv**2) * (5 + 2 * au) * eU
        t_n2 = t_n2 + 2 * g1_t + 4 * U_n_iv * g2_t
    n2_iv = Iv(max(n2_hi, t_n2.hi))
    hess2_iv = Iv.rat(sum(c_q * Q(22, 3) * a_q for a_q, c_q in zip(a2, c2)))

    # 3.4 Exact Riesz admissibility K_R'(s) < 0 on ALL s in (0, inf) for ALL R >= R_min
    s2_iv = Iv.rat(s2_sub)
    s2_pi_32 = (s2_iv / PI) * (s2_iv / PI).sqrt()
    r_in_iv = Iv.rat(c2_sub * (a_sub**4) * s2_sub) * s2_pi_32
    r_out_iv = Iv.rat(c2_sub * 4) * E_INV.sq() * s2_iv.sqrt() / (PI * SQRT_PI)
    phi_in_lo = min((1 - Iv.rat(c1_sub) - r_in_iv).lo, (1 - r_out_iv).lo)
    phi_mid_lo = (1 - r_out_iv).lo
    require(phi_in_lo > 0 and phi_mid_lo > 0, "phi_min must be strictly positive")

    s_in_iv = Iv.rat(a_sub / R_min)
    s_pk_iv = (Iv.rat(Q(2) / s2_sub).sqrt()) / Iv.rat(R_min)
    require(s_in_iv.hi < s_pk_iv.lo, "require a^2 * s2 < 2 so s_in < s_pk")
    R_min_iv = Iv.rat(R_min)

    def phi_min_lower_on(s_iv):
        if s_iv.lo > s_pk_iv.hi:
            rs = R_min_iv * Iv(s_iv.lo)
            x = s2_iv * rs.sq()
            require(x.lo > 2 * D, "x must exceed 2 past s_pk")
            eps_hi = (Iv.rat(c2_sub) * (rs**4) * s2_iv * s2_pi_32 * exp_neg_point(x)).hi
            return Iv(max(0, D - eps_hi))
        if s_iv.lo > s_in_iv.hi:
            return Iv(phi_mid_lo)
        return Iv(phi_in_lo)

    pairs1 = []
    for i in range(M1):
        for j in range(i, M1):
            mult = 1 if i == j else 2
            cc = c1[i] * c1[j] * mult
            if cc == 0:
                continue
            gam_q = (a1[i] * a1[j]) / (a1[i] + a1[j])
            sg = Iv.rat(gam_q).sqrt()
            ab = Iv.rat(a1[i] * a1[j])
            pref1 = (8 * PI / 5) * (16 * PI * (Iv.rat(gam_q) ** 4) * sg / (ab * ab * ab.sqrt())) * Iv.rat(cc)
            pref1_k2 = 4 * Iv.rat(gam_q) * Iv.rat(al_th / (R_min * R_min)) * pref1
            pairs1.append((sg, pref1, pref1_k2))

    pairs2 = []
    for i in range(M2):
        for j in range(i, M2):
            mult = 1 if i == j else 2
            cc = c2[i] * c2[j] * mult
            if cc == 0:
                continue
            gam_q = (a2[i] * a2[j]) / (a2[i] + a2[j])
            sg = Iv.rat(gam_q).sqrt()
            ab = Iv.rat(a2[i] * a2[j])
            pref2 = (4 * PI / 7) * (32 * PI * (Iv.rat(gam_q) ** 6) * sg / (3 * ab * ab * ab * ab.sqrt())) * Iv.rat(cc)
            pref2_k2 = 4 * Iv.rat(gam_q) * Iv.rat(al_th / (R_min * R_min)) * pref2
            pairs2.append((sg, pref2, pref2_k2))

    L_G1 = combined_G_lipschitz(a1, c1, 4, Q(5, 2), (PI * PI) / 15)
    L_G2 = combined_G_lipschitz(a2, c2, 6, Q(7, 2), (PI * PI) / 1008)
    L_G_inf = L_G1 + L_G2
    k2_fac_iv = Iv.rat(al_th / (R_min * R_min))
    L_G1k2 = k2_fac_iv * combined_G_lipschitz(a1, c1, 5, Q(5, 2), (PI * PI) / 15)
    L_G2k2 = k2_fac_iv * combined_G_lipschitz(a2, c2, 7, Q(7, 2), (PI * PI) / 1008)
    L_G_min = L_G_inf + L_G1k2 + L_G2k2

    # 3.4a Small-s check on (0, s0]
    s0_q = Q(1, 50)
    s0_iv = Iv.rat(s0_q)
    C_lin = L_G_min
    for a_q, c_q in zip(a1, c1):
        C_lin = C_lin + (16 * PI / 5) * Iv.rat(abs(c_q)) * Iv.rat(6 * a_q + 4 * a_q * a_q * s0_q * s0_q)
    for a_q, c_q in zip(a2, c2):
        x0 = a_q * s0_q * s0_q
        C_lin = C_lin + (8 * PI / 7) * Iv.rat(c_q) * Iv.rat(2 * a_q * (Q(11, 3) + Q(16, 3) * x0 + Q(4, 3) * x0 * x0))
    base_small_lo = (8 / (3 * PI)) * Iv(phi_in_lo)
    require((C_lin * (s0_iv**4)).hi < base_small_lo.lo, "Riesz small-s failed")

    # 3.4b Large-s 4-IBP tail check on [S_tail, inf)
    S_tail_q = Q(18, 1)
    S_tail_iv = Iv.rat(S_tail_q)
    require(S_tail_iv.lo > s_pk_iv.hi, "S_tail must exceed s_pk")
    base_tail_lo = (8 / (3 * PI)) * phi_min_lower_on(Iv(S_tail_iv.lo, S_tail_iv.lo))

    segs_t1 = [(0, 2, 180), (2, 7, 140), (7, 18, 60), (18, 44, 30)]
    segs_t2 = [(0, 3, 140), (3, 12, 60)]
    pf1 = (PI * PI) / 5
    pf2 = (PI * PI) / 336
    l1_1 = l1_norm_d4_batch(a1, c1, [6, 7, 8, 9, 10], Q(5, 2), segs_t1)
    l1_2 = l1_norm_d4_batch(a2, c2, [10, 11, 12, 13, 14], Q(7, 2), segs_t2)
    C_t2_inf = pf1 * l1_1[8] + pf2 * l1_2[12]
    C_t1_inf = pf1 * l1_1[7] + pf2 * l1_2[11]
    C_t0_inf = pf1 * l1_1[6] + pf2 * l1_2[10]
    C_t2 = C_t2_inf + k2_fac_iv * (pf1 * l1_1[10] + pf2 * l1_2[14])
    C_t1 = C_t1_inf + k2_fac_iv * (pf1 * l1_1[9] + pf2 * l1_2[13])
    C_t0 = C_t0_inf + k2_fac_iv * (pf1 * l1_1[8] + pf2 * l1_2[12])
    tail_v = C_t1 / S_tail_iv.sq() + C_t0 / (S_tail_iv**3)
    for a_q, c_q in zip(a1, c1):
        require(a_q * S_tail_q * S_tail_q > 3, "S_tail h1 monotonicity")
        if c_q < 0:
            a_iv = Iv.rat(a_q)
            eS = exp_neg_point(a_iv * S_tail_iv.sq())
            tail_v = tail_v + (16 * PI / 5) * Iv.rat(-c_q) * (4 * a_iv.sq() * (S_tail_iv**6)) * eS
    for a_q in a2:
        require(a_q * S_tail_q * S_tail_q >= 2, "S_tail h2 positivity")
    require(tail_v.hi < base_tail_lo.lo, f"Riesz 4-IBP tail failed: {tail_v.to_str(5)} >= {base_tail_lo.to_str(5)}")

    # 3.4c Adaptive bisection on [s0, S_tail]
    breaks = [s0_iv.lo, S_tail_iv.hi]
    for pt in (s_in_iv, s_pk_iv):
        if s0_iv.lo < pt.lo and pt.hi < S_tail_iv.hi:
            breaks.extend((pt.lo, pt.hi))
    for a_q in a2:
        sw = (Iv(D) / Iv.rat(2 * a_q)).sqrt()
        if s0_iv.lo < sw.lo and sw.hi < S_tail_iv.hi:
            breaks.extend((sw.lo, sw.hi))
    for lm in (Q(1, 20), Q(1, 5), Q(1, 2), Q(1, 1), Q(2, 1), Q(4, 1), Q(7, 1), Q(10, 1)):
        lv = Iv.rat(lm).lo
        if s0_iv.lo < lv < S_tail_iv.hi:
            breaks.append(lv)
    breaks = sorted(set(breaks))

    def eval_riesz_margin(s_iv):
        s2_v = s_iv.sq()
        s3_v = s2_v * s_iv
        base = (8 / (3 * PI)) * phi_min_lower_on(s_iv)
        sm = Iv((s_iv.lo + s_iv.hi) // 2)
        hs = Iv((s_iv.hi - s_iv.lo + 1) // 2)
        sm2 = sm.sq()
        h1_m = Iv(0)
        h1_d = Iv(0)
        for a_q, c_q in zip(a1, c1):
            a_iv = Iv.rat(a_q)
            c_iv = Iv.rat(c_q)
            xm = a_iv * sm2
            h1_m = h1_m + c_iv * (-6 * xm + 4 * xm.sq()) * exp_neg_point(xm)
            x = a_iv * s2_v
            x2 = x.sq()
            h1_d = h1_d + c_iv * (-24 * x + 36 * x2 - 8 * x2 * x) * exp_neg(x)
        h1_val_m = sm2 * h1_m
        h1_rad = (Iv((s_iv * h1_d).max_abs_upper()) * hs).hi
        h1_contrib = (16 * PI / 5) * Iv(h1_val_m.lo - h1_rad, h1_val_m.hi + h1_rad)

        h2_term = Iv(0)
        for a_q, c_q in zip(a2, c2):
            a_iv = Iv.rat(a_q)
            x = a_iv * s2_v
            e = exp_neg(x)
            if x.hi <= D // 2:
                dh = (Q(-11, 3) + Q(16, 3) * x - Q(4, 3) * x.sq()) * e
            elif x.lo >= D // 2:
                dh = (Q(-7, 6) - Q(2, 3) * x + Q(2, 3) * x.sq()) * e
            else:
                dh1 = (Q(-11, 3) + Q(16, 3) * x - Q(4, 3) * x.sq()) * e
                dh2 = (Q(-7, 6) - Q(2, 3) * x + Q(2, 3) * x.sq()) * e
                dh = Iv.hull(dh1, dh2)
            h2_term = h2_term + Iv.rat(c_q) * (2 * x * dh)
        h2_contrib = (8 * PI / 7) * s2_v * h2_term

        g_inf_m = Iv(0)
        g_k2_m = Iv(0)
        for sg, p1, p1k2 in pairs1:
            ym = sg * sm
            g_inf_m = g_inf_m + p1 * eval_df_m_iv(3, ym)
            g_k2_m = g_k2_m + p1k2 * eval_df_m_iv(4, ym)
        for sg, p2, p2k2 in pairs2:
            ym = sg * sm
            g_inf_m = g_inf_m + p2 * eval_df_m_iv(5, ym)
            g_k2_m = g_k2_m + p2k2 * eval_df_m_iv(6, ym)

        if s_iv.lo >= 3 * D:
            sl = Iv(s_iv.lo)
            sl5 = sl ** 5
            loc_inf = (C_t2_inf / sl5 + (2 * C_t1_inf) / (sl5 * sl) + (2 * C_t0_inf) / (sl5 * sl.sq())).hi
            loc_min = (C_t2 / sl5 + (2 * C_t1) / (sl5 * sl) + (2 * C_t0) / (sl5 * sl.sq())).hi
            L_use_inf = Iv(min(L_G_inf.hi, loc_inf))
            L_use_min = Iv(min(L_G_min.hi, loc_min))
        else:
            L_use_inf = L_G_inf
            L_use_min = L_G_min
        rad_inf = (L_use_inf * hs).hi
        g_inf_iv = Iv(g_inf_m.lo - rad_inf, g_inf_m.hi + rad_inf)
        m_inf = base + h1_contrib + h2_contrib - s3_v * g_inf_iv
        rad_min = (L_use_min * hs).hi
        g_min_m = g_inf_m + g_k2_m
        g_min_iv = Iv(g_min_m.lo - rad_min, g_min_m.hi + rad_min)
        m_min = base + h1_contrib + h2_contrib - s3_v * g_min_iv
        return m_inf.lo, m_min.lo

    stack_r = [(breaks[i], breaks[i + 1], 0) for i in range(len(breaks) - 1) if breaks[i] < breaks[i + 1]]
    bins_r = 0
    min_r_inf = None
    min_r_min = None
    while stack_r:
        sa, sb, dp = stack_r.pop()
        mi, mm = eval_riesz_margin(Iv(sa, sb))
        if mi > 0 and mm > 0:
            bins_r += 1
            min_r_inf = mi if min_r_inf is None else min(min_r_inf, mi)
            min_r_min = mm if min_r_min is None else min(min_r_min, mm)
        else:
            require(dp < 20, f"Riesz admissibility failed on [{fmt_scaled(sa,D,5)}, {fmt_scaled(sb,D,5)}]")
            sm = (sa + sb) // 2
            stack_r.append((sm, sb, dp + 1))
            stack_r.append((sa, sm, dp + 1))

    print(f"[Module 3] Virial + Riesz PASS ({fmt_ns_sec(monotonic_ns()-t0)}): "
          f"m00<={fmt_scaled(m00.hi, D, 6)}, n2<={fmt_scaled(n2_iv.hi, D, 5)}, "
          f"ex_k2<={fmt_scaled(ex_ball_k2.hi, D, 5)}, Pmon_bins={bins_mon}, Riesz_bins={bins_r}", flush=True)
    return {
        "m00": m00, "ex_ball_k2": ex_ball_k2, "n2": n2_iv, "hess2": hess2_iv,
        "bins_mon": bins_mon, "bins_riesz": bins_r, "min_r_min": min_r_min,
    }


# ============================================================================
# MODULE 4: UNIFORM BOUND CERTIFICATION FOR ALL KNOTS AND FINITE LINKS
# ============================================================================
def certify_uniform_theorem(pkg, fm_res, pkg_res, target_q, R_cut3_q):
    t0 = monotonic_ns()
    Ms = Iv.rat(pkg["Ms"])
    a = Iv.rat(pkg["a"])
    s2 = Iv.rat(pkg["s2"])
    al = Iv.rat(pkg["alpha_th"])
    c1 = Iv.rat(pkg["c1_sub"])
    c2 = Iv.rat(pkg["c2_sub"])

    # Geometric validity: R_min >= a/2 and L >= 4*pi => R > R_min
    require(pkg["R_min"] * 2 >= pkg["a"], "flat-top radius a must satisfy a <= 2*R_min")
    require((3 * PI - Iv.rat(pkg["R_min"]) ** 3).lo > 0, "R_4pi must exceed R_min")

    M = Iv(pkg_res["m00"].hi)
    H = 8 * PI * a * c1 / 3
    B_inf = (4 / (3 * PI * PI)) * (Ms - H - c2)
    require(B_inf.lo >= 0, "B_inf must be nonnegative")
    b = Q(4, 3) * B_inf
    D_bdry = (Q(16, 9) / (PI * PI)) * (H * (9 * a / 32) + c2 * (3 / (2 * (PI * s2).sqrt())))
    C_E1 = (16 * PI / 5) * Q(16, 9)
    C_E2 = (8 * PI / 7) * Q(1, 8) * Q(16, 9)
    E1 = C_E1 * (pkg_res["n2"] / 8)
    E2 = C_E2 * pkg_res["hess2"]
    ex = al * Iv(pkg_res["ex_ball_k2"].hi)
    t_coeff = D_bdry + E1 + E2 + ex
    e_coeff = (Q(16, 9) / (PI * PI)) * c2 / (4 * SQRT_PI * s2 * s2.sqrt())
    d_coeff = 4 * PI * fm_res["c_fm_lo"] + (Q(16, 9) / (PI * PI)) * (H * (a**3) / 128) + e_coeff
    decay = 4 * s2

    # 4.1 Short-radius exclusion C >= 3 => R > R_cut3 = 9/4
    r_lo = Iv.rat(pkg["R_min"])
    r_hi = Iv.rat(R_cut3_q)
    short_G_hi = M * (r_hi**4) + b * (r_hi**3) + t_coeff * r_hi.sq() - d_coeff + e_coeff * exp_neg(decay * r_lo.sq())
    require((12 * PI - short_G_hi).lo > 0, f"short-radius exclusion failed: {short_G_hi.to_str(4)}")

    # 4.2 Subadditivity + C = 2 (Hopf link: L >= 4*pi => (4*pi)^4 > target^4 * 2^3)
    c4_u = Iv.rat(target_q) ** 4
    require(((4 * PI) ** 4 - c4_u * 8).lo > 0, "C=2 Hopf-link check failed")

    # 4.3 Entire half-line R >= R_cut3 via y = 1/R in (0, 1/R_cut3]
    rhs_lead = ((4 * PI) ** 3) * (Iv.rat(Q(4, 3)) ** 4)
    y_max_q = Q(1) / R_cut3_q
    stack_u = [(Q(0), y_max_q, 0)]
    bins_u = 0
    max_G_hi = 0
    while stack_u:
        a_q, b_q, dp = stack_u.pop()
        mid_q = (a_q + b_q) / 2
        rad_iv = Iv.rat((b_q - a_q) / 2)
        y_bin = Iv(Iv.rat(a_q).lo, Iv.rat(b_q).hi)
        xm = Iv.rat(mid_q)
        P_m = M + b * xm + t_coeff * xm.sq() - d_coeff * (xm**4)
        Pp_m = b + 2 * t_coeff * xm - 4 * d_coeff * (xm**3)
        Ppp = 2 * t_coeff - 12 * d_coeff * y_bin.sq()
        upper = P_m + Iv(Pp_m.max_abs_upper()) * rad_iv + Iv(Ppp.max_abs_upper()) * rad_iv.sq() / 2
        b_iv = Iv.rat(b_q)
        upper = upper + e_coeff * (b_iv**4) * exp_neg(decay / b_iv.sq())
        if (rhs_lead - c4_u * (upper**3)).lo > 0:
            bins_u += 1
            if upper.hi > max_G_hi:
                max_G_hi = upper.hi
        else:
            require(dp < 28, f"Uniform y-bisection failed on [{a_q}, {b_q}]")
            stack_u.append((mid_q, b_q, dp + 1))
            stack_u.append((a_q, mid_q, dp + 1))

    # Exact certified lower bound on min ratio = (4/3)*(4*pi / max_G_hi)^(3/4)
    ratio_pow4_lo = (rhs_lead / (Iv(max_G_hi) ** 3)).lo
    min_ratio_lo = Iv(ratio_pow4_lo).sqrt().sqrt().lo
    print(f"[Module 4] Uniform Theorem PASS ({fmt_ns_sec(monotonic_ns()-t0)}): "
          f"Rop(K) >= ({target_q}) C(K)^(3/4), bins=1+{bins_u}, "
          f"certified min_ratio >= {fmt_scaled(min_ratio_lo, D, 6)}", flush=True)
    return {
        "bins": bins_u, "min_ratio_lo": min_ratio_lo, "short_G_hi": short_G_hi.hi,
        "M_hi": M.hi, "b_hi": b.hi, "t_hi": t_coeff.hi, "d_lo": d_coeff.lo,
    }


# ============================================================================
# MODULE 5: 8/8 PLANTED-ERROR NEGATIVE CONTROLS + AST SELF-AUDIT
# ============================================================================
def verify_zero_float_ast(filepath):
    tree = ast.parse(Path(filepath).read_text(encoding="utf-8"), filename=str(filepath))
    forbidden_mods = {"cmath", "decimal", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError(f"AST audit failed: float literal {node.value}")
        if isinstance(node, ast.Assert):
            raise RuntimeError("AST audit failed: assert statement found")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    raise RuntimeError(f"AST audit failed: forbidden import {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_mods:
                raise RuntimeError(f"AST audit failed: forbidden import-from {node.module}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise RuntimeError("AST audit failed: float() call found")


def run_negative_controls(pkg, fm_res, pkg_res, target_q, R_cut3_q):
    t0 = monotonic_ns()
    controls = []

    def expect_fail(name, fn):
        try:
            fn()
        except RuntimeError:
            controls.append((name, "CAUGHT"))
            return
        raise RuntimeError(f"Negative control FAILED to reject planted error: {name}")

    # NC1: Inflate target constant above certified ceiling (6.15 > 6.135)
    expect_fail("NC1_target_too_high", lambda: certify_uniform_theorem(pkg, fm_res, pkg_res, Q(615, 100), R_cut3_q))

    # NC2: Violate C=2 Hopf-link bound (target = 8 > 4*pi / 2^(3/4))
    expect_fail("NC2_hopf_link_C2", lambda: certify_uniform_theorem(pkg, fm_res, pkg_res, Q(8, 1), R_cut3_q))

    # NC3: Violate short-radius exclusion [2.10, 2.25] by setting R_cut3 = 3
    expect_fail("NC3_short_radius_Rcut3", lambda: certify_uniform_theorem(pkg, fm_res, pkg_res, target_q, Q(3, 1)))

    # NC4: Violate Sherman-Morrison h_hat(0) < Ms by inflating c2_sub
    bad_sm = dict(pkg, c2_sub=pkg["c2_sub"] + Q(2, 1))
    expect_fail("NC4_sherman_morrison_violated", lambda: certify_sherman_morrison(bad_sm))

    # NC5: Violate P_mon(u) > 0 by flipping c1[0] negative
    bad_mon = dict(pkg, c1=[-pkg["c1"][0]] + pkg["c1"][1:])
    expect_fail("NC5_monotonicity_Pmon_violated", lambda: certify_package(bad_mon))

    # NC6: Violate Riesz phi_in > 0 by pushing c1_sub >= 1
    bad_riesz = dict(pkg, c1_sub=Q(1, 1))
    expect_fail("NC6_riesz_phi_in_violated", lambda: certify_package(bad_riesz))

    # NC7: Violate B_inf >= 0 by shrinking Ms below H + c2_sub
    bad_binf = dict(pkg, Ms=Q(4, 1))
    expect_fail("NC7_B_inf_negative", lambda: certify_uniform_theorem(bad_binf, fm_res, pkg_res, target_q, R_cut3_q))

    # NC8: Violate Sherman-Morrison k0 < 4 domain guard by shrinking Ms to 4
    expect_fail("NC8_SM_k0_exceeds_4", lambda: certify_sherman_morrison(bad_binf))

    print(f"[Module 5] Negative Controls PASS ({len(controls)}/{len(controls)} caught in {fmt_ns_sec(monotonic_ns()-t0)})", flush=True)
    return controls


def load_cert(path):
    raw = json.loads(Path(path).read_text())
    to_q = lambda pair: Q(pair[0], pair[1])
    pkg = {
        "R_min": to_q(raw["R_min"]),
        "Ms": to_q(raw["Ms"]),
        "a": to_q(raw["a"]),
        "s2": to_q(raw["s2"]),
        "alpha_th": to_q(raw["alpha_th"]),
        "c1_sub": to_q(raw["c1_sub"]),
        "c2_sub": to_q(raw["c2_sub"]),
        "a1": [to_q(p) for p in raw["a1"]],
        "c1": [to_q(p) for p in raw["c1"]],
        "a2": [to_q(p) for p in raw["a2"]],
        "c2": [to_q(p) for p in raw["c2"]],
    }
    return pkg, to_q(raw["target_rational"]), to_q(raw["R_cut3"])


def main():
    t_start = monotonic_ns()
    verify_zero_float_ast(__file__)
    print("[Module 0] AST Zero-Float/Zero-Assert Self-Audit PASS", flush=True)
    cert_path = Path(__file__).resolve().parent / "c22a_v3_certificate.json"
    pkg, target_q, R_cut3_q = load_cert(cert_path)

    fm_res = certify_fary_milnor_self_tube(pkg["Ms"])
    sm_res = certify_sherman_morrison(pkg)
    pkg_res = certify_package(pkg)
    thm_res = certify_uniform_theorem(pkg, fm_res, pkg_res, target_q, R_cut3_q)
    ncs = run_negative_controls(pkg, fm_res, pkg_res, target_q, R_cut3_q)

    elapsed = fmt_ns_sec(monotonic_ns() - t_start)
    print(f"\nALL CHECKS PASSED in {elapsed}: C_22a >= {target_q} ({fmt_scaled(Iv.rat(target_q).lo, D, 4)}), "
          f"min_ratio >= {fmt_scaled(thm_res['min_ratio_lo'], D, 6)}, NC={len(ncs)}/{len(ncs)}")


if __name__ == "__main__":
    main()
