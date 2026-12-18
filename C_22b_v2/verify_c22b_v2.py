#!/usr/bin/env python3
"""
Exact zero-float integer interval arithmetic verifier for C_22b (tight alternating knot constant).

Certifies an explicit 6-harmonic half-pitch screw-interleaved (phi = pi) four-strand
superhelix family of unit-thickness C^{1,1} simple closed curves ambient isotopic to
the alternating torus knots T(2, 72n + 1) for every integer n >= 1, proving:
    C_22b <= target_ub_num / target_ub_den  (< 6.982).

Properties:
- Pure Python stdlib only (json, math.isqrt, os, sys, time).
- Zero float literals, zero float() calls, zero assert statements.
- Runs cleanly under `python3 -W error verify_c22b_v2.py`.
- Includes 7 planted-error negative controls that must all fail.
"""

import json
import os
import sys
import time
from math import isqrt

SHIFT = 60
S = 1 << SHIFT
S2 = S * S


def fail(msg):
    raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Exact fixed-point integer interval arithmetic at scale S = 2^60
# Interval (lo, hi) represents [lo / S, hi / S] with lo <= hi.
# ---------------------------------------------------------------------------

def iv_int(n):
    v = n << SHIFT
    return (v, v)


def iv_rat(p, q):
    if q <= 0:
        fail("iv_rat: denominator must be positive")
    num = p << SHIFT
    lo = num // q
    hi = -((-num) // q)
    return (lo, hi)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = min(p1, p2, p3, p4) >> SHIFT
    hi = -((-max(p1, p2, p3, p4)) >> SHIFT)
    return (lo, hi)


def iv_mul_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_sqr(a):
    lo, hi = a
    if lo <= 0 <= hi:
        m = -lo if -lo > hi else hi
        return (0, -((-(m * m)) >> SHIFT))
    a_abs = -lo if lo < 0 else lo
    b_abs = -hi if hi < 0 else hi
    if a_abs > b_abs:
        a_abs, b_abs = b_abs, a_abs
    return ((a_abs * a_abs) >> SHIFT, -((-(b_abs * b_abs)) >> SHIFT))


def iv_inv(a):
    lo, hi = a
    if lo > 0 or hi < 0:
        return (S2 // hi, -((-S2) // lo))
    fail("iv_inv: interval contains zero")


def iv_div(a, b):
    return iv_mul(a, iv_inv(b))


def iv_sqrt(a):
    lo, hi = a
    if lo < 0:
        fail("iv_sqrt: negative lower bound")
    r_lo = isqrt(lo << SHIFT)
    hi_s = hi << SHIFT
    r_hi = isqrt(hi_s)
    if r_hi * r_hi < hi_s:
        r_hi += 1
    return (r_lo, r_hi)


def iv_abs_ub(a):
    return max(abs(a[0]), abs(a[1]))


def iv_mid(a):
    m = (a[0] + a[1]) >> 1
    return (m, m)


def iv_dot3(u, v):
    return iv_add(iv_add(iv_mul(u[0], v[0]), iv_mul(u[1], v[1])), iv_mul(u[2], v[2]))


def iv_sub3(u, v):
    return (iv_sub(u[0], v[0]), iv_sub(u[1], v[1]), iv_sub(u[2], v[2]))


def iv_add3(u, v):
    return (iv_add(u[0], v[0]), iv_add(u[1], v[1]), iv_add(u[2], v[2]))


def iv_scale3(u, s):
    return (iv_mul(u[0], s), iv_mul(u[1], s), iv_mul(u[2], s))


def iv_norm2_3(u):
    return iv_add(iv_add(iv_sqr(u[0]), iv_sqr(u[1])), iv_sqr(u[2]))


def iv_cross3(u, v):
    return (
        iv_sub(iv_mul(u[1], v[2]), iv_mul(u[2], v[1])),
        iv_sub(iv_mul(u[2], v[0]), iv_mul(u[0], v[2])),
        iv_sub(iv_mul(u[0], v[1]), iv_mul(u[1], v[0])),
    )


def fp_mul_ub(a_int, b_int):
    return -((-(a_int * b_int)) >> SHIFT)


# ---------------------------------------------------------------------------
# Rigorous Machin pi enclosure and exact cos/sin enclosures
# ---------------------------------------------------------------------------

def compute_pi_iv():
    guard = 24
    sh = SHIFT + guard
    one = 1 << sh

    def atan_inv(m, terms):
        m2 = m * m
        power = one // m
        lo_acc = 0
        hi_acc = 0
        for k in range(terms):
            denom = 2 * k + 1
            t_lo = power // denom
            t_hi = t_lo + 1
            if k % 2 == 0:
                lo_acc += t_lo
                hi_acc += t_hi
            else:
                lo_acc -= t_hi
                hi_acc -= t_lo
            power //= m2
            if power == 0:
                break
        tail = (power // (2 * terms + 1)) + 2
        return (lo_acc - tail, hi_acc + tail)

    a5 = atan_inv(5, 40)
    a239 = atan_inv(239, 20)
    pi_lo_ext = 16 * a5[0] - 4 * a239[1]
    pi_hi_ext = 16 * a5[1] - 4 * a239[0]
    return (pi_lo_ext >> guard, -((-pi_hi_ext) >> guard))


PI_IV = compute_pi_iv()
TWO_PI_IV = (PI_IV[0] << 1, PI_IV[1] << 1)
HALF_PI_IV = (PI_IV[0] >> 1, (PI_IV[1] + 1) >> 1)


def _trig_small_iv(x_iv):
    x2 = iv_sqr(x_iv)
    c_val = iv_int(1)
    for k in range(12, 0, -1):
        denom = (2 * k - 1) * (2 * k)
        c_val = iv_sub(iv_int(1), iv_div(iv_mul(x2, c_val), iv_int(denom)))
    c_iv = (max(-S, c_val[0] - 2), min(S, c_val[1] + 2))

    s_poly = iv_int(1)
    for k in range(12, 0, -1):
        denom = (2 * k) * (2 * k + 1)
        s_poly = iv_sub(iv_int(1), iv_div(iv_mul(x2, s_poly), iv_int(denom)))
    s_val = iv_mul(x_iv, s_poly)
    s_iv = (max(-S, s_val[0] - 2), min(S, s_val[1] + 2))
    return c_iv, s_iv


def _trig_point(x_int):
    hp_mid = (HALF_PI_IV[0] + HALF_PI_IV[1]) >> 1
    if x_int >= 0:
        q = (x_int + (hp_mid >> 1)) // hp_mid
    else:
        q = -(((-x_int) + (hp_mid >> 1)) // hp_mid)
    r_iv = iv_sub((x_int, x_int), iv_mul_int(HALF_PI_IV, q))
    c, s = _trig_small_iv(r_iv)
    quad = q & 3
    if quad == 0:
        return c, s
    if quad == 1:
        return iv_neg(s), c
    if quad == 2:
        return iv_neg(c), iv_neg(s)
    return s, iv_neg(c)


def iv_cos_sin(x_iv):
    lo, hi = x_iv
    if hi - lo >= TWO_PI_IV[0]:
        return ((-S, S), (-S, S))
    if lo == hi:
        return _trig_point(lo)

    c_lo_pt, s_lo_pt = _trig_point(lo)
    c_hi_pt, s_hi_pt = _trig_point(hi)
    c_lo = min(c_lo_pt[0], c_hi_pt[0])
    c_hi = max(c_lo_pt[1], c_hi_pt[1])
    s_lo = min(s_lo_pt[0], s_hi_pt[0])
    s_hi = max(s_lo_pt[1], s_hi_pt[1])

    hp_lo, hp_hi = HALF_PI_IV
    k_lo = (lo // hp_hi) - 1 if lo >= 0 else (lo // hp_lo) - 1
    k_hi = (hi // hp_lo) + 1 if hi >= 0 else (hi // hp_hi) + 1
    for k in range(k_lo, k_hi + 1):
        crit = iv_mul_int(HALF_PI_IV, k)
        if crit[1] >= lo and crit[0] <= hi:
            q = k & 3
            if q == 0:
                c_hi = S
            elif q == 1:
                s_hi = S
            elif q == 2:
                c_lo = -S
            else:
                s_lo = -S
    return ((c_lo, c_hi), (s_lo, s_hi))


def iv_acos(x_iv):
    lo_x, hi_x = x_iv
    if lo_x <= -S or hi_x >= S:
        fail("iv_acos: argument out of (-1, 1)")

    def acos_pt_lb(v_int):
        a, b = 0, PI_IV[1]
        for _ in range(56):
            m = (a + b) >> 1
            cm, _ = _trig_point(m)
            if cm[0] >= v_int:
                a = m
            else:
                b = m
        return a

    def acos_pt_ub(v_int):
        a, b = 0, PI_IV[1]
        for _ in range(56):
            m = (a + b) >> 1
            cm, _ = _trig_point(m)
            if cm[1] <= v_int:
                b = m
            else:
                a = m
        return b

    return (acos_pt_lb(hi_x), acos_pt_ub(lo_x))


# ---------------------------------------------------------------------------
# Superhelix Model
# ---------------------------------------------------------------------------

class SuperhelixModel:
    def __init__(self, cert):
        self.N = int(cert["N"])
        self.phi_over_pi = int(cert["phi_over_pi"])
        D = int(cert["D"])
        self.R = iv_rat(int(cert["R_num"]), D)
        self.b = iv_rat(int(cert["b_num"]), D)
        self.lam = iv_rat(int(cert["lam_num"]), D)
        self.aOut = [iv_rat(int(x), D) for x in cert["aOut_nums"]]
        self.bOut = [iv_rat(int(x), D) for x in cert["bOut_nums"]]
        self.tOut = [iv_rat(int(x), D) for x in cert["tOut_nums"]]
        self.aIn = [iv_rat(int(x), D) for x in cert["aIn_nums"]]
        self.bIn = [iv_rat(int(x), D) for x in cert["bIn_nums"]]
        self.tIn = [iv_rat(int(x), D) for x in cert["tIn_nums"]]
        self.K = len(self.bOut)

        self.invN = iv_rat(1, self.N)
        self.invN2 = iv_rat(1, self.N * self.N)
        self.h = iv_mul_int(self.b, self.N - 1)
        self.s_rad = iv_sqrt(iv_add(iv_sqr(self.R), iv_sqr(self.h)))
        self.hs = iv_div(self.h, self.s_rad)
        self.Rs = iv_div(self.R, self.s_rad)
        self.h_invN = iv_mul(self.h, self.invN)

        self.step_ang = iv_mul(TWO_PI_IV, self.invN)
        self.step_z = iv_mul(self.lam, iv_mul(TWO_PI_IV, self.h_invN))

        phi_iv = iv_mul_int(PI_IV, self.phi_over_pi)
        self.ang2 = iv_add(PI_IV, iv_mul(phi_iv, self.invN))
        self.z2_off = iv_mul(self.lam, iv_mul(phi_iv, self.h_invN))
        self.ca2, self.sa2 = iv_cos_sin(self.ang2)

    def _eval_fourier(self, aC, bC, tC, u_iv, need_d1=False, need_d2=False):
        fA = aC[0]
        dfA = iv_int(0)
        d2fA = iv_int(0)
        fB = iv_int(0)
        dfB = iv_int(0)
        d2fB = iv_int(0)
        fT = iv_int(0)
        dfT = iv_int(0)
        d2fT = iv_int(0)

        for k in range(1, self.K + 1):
            ck, sk = iv_cos_sin(iv_mul_int(u_iv, k))
            ak = aC[k]
            bk = bC[k - 1]
            tk = tC[k - 1]
            fA = iv_add(fA, iv_mul(ak, ck))
            fB = iv_add(fB, iv_mul(bk, sk))
            fT = iv_add(fT, iv_mul(tk, sk))
            if need_d1:
                dfA = iv_sub(dfA, iv_mul_int(iv_mul(ak, sk), k))
                dfB = iv_add(dfB, iv_mul_int(iv_mul(bk, ck), k))
                dfT = iv_add(dfT, iv_mul_int(iv_mul(tk, ck), k))
            if need_d2:
                k2 = k * k
                d2fA = iv_sub(d2fA, iv_mul_int(iv_mul(ak, ck), k2))
                d2fB = iv_sub(d2fB, iv_mul_int(iv_mul(bk, sk), k2))
                d2fT = iv_sub(d2fT, iv_mul_int(iv_mul(tk, sk), k2))
        return fA, dfA, d2fA, fB, dfB, d2fB, fT, dfT, d2fT

    def eval_dh1_full(self, is_outer, u_iv, need_d2=True):
        aC = self.aOut if is_outer else self.aIn
        bC = self.bOut if is_outer else self.bIn
        tC = self.tOut if is_outer else self.tIn
        fA, dfA, d2fA, fB, dfB, d2fB, fT, dfT, d2fT = self._eval_fourier(aC, bC, tC, u_iv, True, need_d2)

        rad = iv_sub(self.R, fA)
        drad = iv_neg(dfA)
        tan = iv_sub(iv_mul(self.hs, fB), iv_mul(self.Rs, fT))
        dtan = iv_sub(iv_mul(self.hs, dfB), iv_mul(self.Rs, dfT))

        t_iv = iv_mul(u_iv, self.invN)
        ct, st = iv_cos_sin(t_iv)

        px = iv_mul(self.lam, iv_add(iv_mul(rad, ct), iv_mul(tan, st)))
        py = iv_mul(self.lam, iv_add(iv_neg(iv_mul(rad, st)), iv_mul(tan, ct)))
        pz = iv_mul(self.lam, iv_add(iv_add(iv_mul(self.h, t_iv), iv_mul(self.Rs, fB)), iv_mul(self.hs, fT)))

        dR = iv_add(drad, iv_mul(self.invN, tan))
        dT = iv_sub(dtan, iv_mul(self.invN, rad))
        vx = iv_mul(self.lam, iv_add(iv_mul(dR, ct), iv_mul(dT, st)))
        vy = iv_mul(self.lam, iv_add(iv_neg(iv_mul(dR, st)), iv_mul(dT, ct)))
        vz = iv_mul(self.lam, iv_add(iv_add(self.h_invN, iv_mul(self.Rs, dfB)), iv_mul(self.hs, dfT)))

        if not need_d2:
            return (px, py, pz), (vx, vy, vz), None

        d2rad = iv_neg(d2fA)
        d2tan = iv_sub(iv_mul(self.hs, d2fB), iv_mul(self.Rs, d2fT))
        ddR = iv_sub(iv_add(d2rad, iv_mul_int(iv_mul(self.invN, dtan), 2)), iv_mul(self.invN2, rad))
        ddT = iv_sub(iv_sub(d2tan, iv_mul_int(iv_mul(self.invN, drad), 2)), iv_mul(self.invN2, tan))
        ax = iv_mul(self.lam, iv_add(iv_mul(ddR, ct), iv_mul(ddT, st)))
        ay = iv_mul(self.lam, iv_add(iv_neg(iv_mul(ddR, st)), iv_mul(ddT, ct)))
        az = iv_mul(self.lam, iv_add(iv_mul(self.Rs, d2fB), iv_mul(self.hs, d2fT)))

        return (px, py, pz), (vx, vy, vz), (ax, ay, az)

    def apply_screw_cs(self, pt, ca, sa, dz_iv):
        x = iv_add(iv_mul(pt[0], ca), iv_mul(pt[1], sa))
        y = iv_add(iv_neg(iv_mul(pt[0], sa)), iv_mul(pt[1], ca))
        z = iv_add(pt[2], dz_iv)
        return (x, y, z)

    def apply_rot_cs(self, vec, ca, sa):
        x = iv_add(iv_mul(vec[0], ca), iv_mul(vec[1], sa))
        y = iv_add(iv_neg(iv_mul(vec[0], sa)), iv_mul(vec[1], ca))
        return (x, y, vec[2])

    def eval_strand(self, is_outer, is_dh2, u_iv):
        p, v, _ = self.eval_dh1_full(is_outer, u_iv, need_d2=False)
        if is_dh2:
            p = self.apply_screw_cs(p, self.ca2, self.sa2, self.z2_off)
            v = self.apply_rot_cs(v, self.ca2, self.sa2)
        return p, v


# ---------------------------------------------------------------------------
# Shared Taylor-2 distance lower bound
# ---------------------------------------------------------------------------

def taylor2_d2_lb(p1, v1, p2, v2, h1, h2, S1, A1, S2, A2, coarse_d2_thresh):
    """
    Rigorous lower bound on f(u, v) = ||p1(u) - p2(v)||^2 over [u_m - h1, u_m + h1] x [v_m - h2, v_m + h2].
    Returns (lb_d2, f0_hi).
    """
    four_s = 4 << SHIFT
    r = iv_sub3(p1, p2)
    f0 = iv_norm2_3(r)
    if f0[0] >= coarse_d2_thresh:
        return four_s, f0[1]

    r_norm = iv_sqrt(f0)
    r_lb = r_norm[0] - fp_mul_ub(S1, h1) - fp_mul_ub(S2, h2)
    if r_lb >= (2 << SHIFT):
        return (r_lb * r_lb) >> SHIFT, f0[1]

    fu_ub = 2 * iv_abs_ub(iv_dot3(r, v1))
    fv_ub = 2 * iv_abs_ub(iv_dot3(r, v2))
    R_max = r_norm[1] + fp_mul_ub(S1, h1) + fp_mul_ub(S2, h2)
    M_uu_half = fp_mul_ub(S1, S1) + fp_mul_ub(R_max, A1)
    M_vv_half = fp_mul_ub(S2, S2) + fp_mul_ub(R_max, A2)
    M_uv = 2 * fp_mul_ub(S1, S2)

    err = (
        fp_mul_ub(fu_ub, h1)
        + fp_mul_ub(fv_ub, h2)
        + fp_mul_ub(M_uu_half, fp_mul_ub(h1, h1))
        + fp_mul_ub(M_uv, fp_mul_ub(h1, h2))
        + fp_mul_ub(M_vv_half, fp_mul_ub(h2, h2))
    )
    return f0[0] - err, f0[1]


# ---------------------------------------------------------------------------
# Certification Checks
# ---------------------------------------------------------------------------

def check_curvature_length_and_bounds(model, m=512):
    """
    Single pass over m subintervals of [0, 2*pi] for both outer and inner strands:
      1) Certifies curvature kappa(u) <= 1 everywhere on [0, 2*pi].
      2) Computes global upper bounds on |vel| and |acc|.
      3) Certifies tight per-crossing body length using the exact integral bound
         int_{u_m - h/2}^{u_m + h/2} |v(u)| du <= h * |v(u_m)| + (h^2 / 4) * sup_{U} |v . a| / |v|.
    """
    du_iv = iv_div(TWO_PI_IV, iv_int(m))
    h_ub = du_iv[1]
    h2_over_4_ub = (fp_mul_ub(h_ub, h_ub) + 3) >> 2

    max_k2_ub = 0
    len_out_hi = 0
    len_in_hi = 0
    spd_ub = {True: 0, False: 0}
    acc_ub = {True: 0, False: 0}

    for is_outer in (True, False):
        acc_len_hi = 0
        for i in range(m):
            u_lo = (TWO_PI_IV[0] * i) // m
            u_hi = -((-(TWO_PI_IV[1] * (i + 1))) // m)
            u_iv = (u_lo, u_hi)
            _, vel, acc = model.eval_dh1_full(is_outer, u_iv, need_d2=True)
            v2 = iv_norm2_3(vel)
            if v2[0] <= 0:
                fail("Speed lower bound non-positive")
            v6 = iv_mul(iv_mul(v2, v2), v2)
            cx2 = iv_norm2_3(iv_cross3(vel, acc))
            if cx2[1] > v6[0]:
                for s in range(4):
                    sl = u_lo + ((u_hi - u_lo) * s) // 4
                    sh = u_lo + -((-((u_hi - u_lo) * (s + 1))) // 4)
                    _, sv, sa = model.eval_dh1_full(is_outer, (sl, sh), need_d2=True)
                    sv2 = iv_norm2_3(sv)
                    if sv2[0] <= 0:
                        fail("Sub-interval speed non-positive")
                    sv6 = iv_mul(iv_mul(sv2, sv2), sv2)
                    scx2 = iv_norm2_3(iv_cross3(sv, sa))
                    if scx2[1] > sv6[0]:
                        fail(f"Curvature bound kappa <= 1 failed (is_outer={is_outer}, i={i})")
                    k2_iv = iv_div(scx2, sv6)
                    if k2_iv[1] > max_k2_ub:
                        max_k2_ub = k2_iv[1]
            else:
                k2_iv = iv_div(cx2, v6)
                if k2_iv[1] > max_k2_ub:
                    max_k2_ub = k2_iv[1]

            v_norm = iv_sqrt(v2)
            a_hi = iv_sqrt(iv_norm2_3(acc))[1]
            if v_norm[1] > spd_ub[is_outer]:
                spd_ub[is_outer] = v_norm[1]
            if a_hi > acc_ub[is_outer]:
                acc_ub[is_outer] = a_hi

            # Tight speed-derivative bound: d/du |v(u)| = (v . a) / |v|
            va_abs_ub = iv_abs_ub(iv_dot3(vel, acc))
            dspd_ub = iv_div((0, va_abs_ub), (v_norm[0], v_norm[1]))[1]

            u_m = iv_mid(u_iv)
            _, v_mid, _ = model.eval_dh1_full(is_outer, u_m, need_d2=False)
            spd_mid_hi = iv_sqrt(iv_norm2_3(v_mid))[1]
            acc_len_hi += fp_mul_ub(spd_mid_hi, h_ub) + fp_mul_ub(dspd_ub, h2_over_4_ub)

        if is_outer:
            len_out_hi = acc_len_hi
        else:
            len_in_hi = acc_len_hi

    per_cross_ub = (len_out_hi + len_in_hi + 1) >> 1
    return {
        "max_k2_ub": max_k2_ub,
        "len_out_hi": len_out_hi,
        "len_in_hi": len_in_hi,
        "per_cross_ub": per_cross_ub,
        "spd_ub": spd_ub,
        "acc_ub": acc_ub,
    }


def check_analytic_far_z(model):
    sum_b = 0
    for x in model.bOut:
        sum_b += iv_abs_ub(x)
    sum_t = 0
    for x in model.tOut:
        sum_t += iv_abs_ub(x)
    max_osc = iv_mul(
        model.lam,
        iv_add(iv_mul(model.Rs, (0, sum_b)), iv_mul(model.hs, (0, sum_t))),
    )[1]
    same_dh_min_z = 2 * model.step_z[0] - 2 * max_osc
    cross_dh_min_z_pos = 2 * model.step_z[0] + model.z2_off[0] - 2 * max_osc
    cross_dh_min_z_neg = 3 * model.step_z[0] - model.z2_off[1] - 2 * max_osc
    two_s = 2 << SHIFT
    if same_dh_min_z <= two_s or cross_dh_min_z_pos <= two_s or cross_dh_min_z_neg <= two_s:
        fail("Analytic far-z separation failed")
    return same_dh_min_z, cross_dh_min_z_pos, cross_dh_min_z_neg


def check_body_separation(model, spd_ub, acc_ub):
    """
    Rigorous Taylor-2 adaptive 2D certification that ||p_1(u) - p_2(v)||^2 >= 4
    over all distinct body strand pairs and same-strand pairs at arc-length >= pi.
    Uses exact screw symmetry to avoid redundant symmetric checks:
      - oo11, ii11: k in {0, 1, 2} (k < 0 is identical by swapping u <-> v)
      - oi11: k in {-2, -1, 0, 1, 2}
      - oo12, oi12, ii12: k in {-3, -2, -1, 0, 1, 2} (io12 is identical to oi12 by DH1 <-> DH2 screw isometry)
    """
    four_s = 4 << SHIFT
    M0 = 96
    u_bounds = []
    pO_mid = []
    vO_mid = []
    pI_mid = []
    vI_mid = []

    for i in range(M0):
        u_lo = (TWO_PI_IV[0] * i) // M0
        u_hi = -((-(TWO_PI_IV[1] * (i + 1))) // M0)
        u_m = iv_mid((u_lo, u_hi))
        hw = max(u_hi - u_m[0], u_m[1] - u_lo)
        u_bounds.append((u_lo, u_hi, hw))
        po, vo, _ = model.eval_dh1_full(True, u_m, need_d2=False)
        pi, vi, _ = model.eval_dh1_full(False, u_m, need_d2=False)
        pO_mid.append(po)
        vO_mid.append(vo)
        pI_mid.append(pi)
        vI_mid.append(vi)

    screw_cs = {}
    for is_dh2 in (False, True):
        for k in range(-3, 3):
            ang = iv_mul_int(model.step_ang, k)
            dz = iv_mul_int(model.step_z, k)
            if is_dh2:
                ang = iv_add(ang, model.ang2)
                dz = iv_add(dz, model.z2_off)
            ca, sa = iv_cos_sin(ang)
            screw_cs[(is_dh2, k)] = (ca, sa, dz)

    min_d2_lb = 100 << SHIFT
    subdiv_count = 0

    def refine_box(is_o1, is_o2, is_dh2, k, u_lo, u_hi, v_lo, v_hi, depth, p1v1_cache=None):
        nonlocal min_d2_lb, subdiv_count
        same_strand = (not is_dh2) and (is_o1 == is_o2)
        S1 = spd_ub[is_o1]
        A1 = acc_ub[is_o1]
        S2 = spd_ub[is_o2]
        A2 = acc_ub[is_o2]

        if same_strand:
            v_shift = iv_add((v_lo, v_hi), iv_mul_int(TWO_PI_IV, k))
            max_du = iv_abs_ub(iv_sub(v_shift, (u_lo, u_hi)))
            if fp_mul_ub(max_du, S1) < PI_IV[0]:
                return True

        u_m = iv_mid((u_lo, u_hi))
        v_m = iv_mid((v_lo, v_hi))
        h1 = max(u_hi - u_m[0], u_m[1] - u_lo)
        h2 = max(v_hi - v_m[0], v_m[1] - v_lo)

        if p1v1_cache is not None:
            p1, v1 = p1v1_cache
        else:
            p1, v1, _ = model.eval_dh1_full(is_o1, u_m, need_d2=False)
        p2b, v2b, _ = model.eval_dh1_full(is_o2, v_m, need_d2=False)
        ca, sa, dz = screw_cs[(is_dh2, k)]
        p2 = model.apply_screw_cs(p2b, ca, sa, dz)
        v2 = model.apply_rot_cs(v2b, ca, sa)

        r_req = (2 << SHIFT) + fp_mul_ub(S1, h1) + fp_mul_ub(S2, h2)
        coarse_d2 = fp_mul_ub(r_req, r_req)
        lb, f0_hi = taylor2_d2_lb(p1, v1, p2, v2, h1, h2, S1, A1, S2, A2, coarse_d2)
        if lb >= four_s:
            if lb < min_d2_lb:
                min_d2_lb = lb
            return True
        if f0_hi < four_s and not same_strand:
            return False
        if depth >= 6:
            return False
        subdiv_count += 1
        um = (u_lo + u_hi) >> 1
        vm = (v_lo + v_hi) >> 1
        for ul, uh in ((u_lo, um), (um, u_hi)):
            u_hm = iv_mid((ul, uh))
            p1h, v1h, _ = model.eval_dh1_full(is_o1, u_hm, need_d2=False)
            for vl, vh in ((v_lo, vm), (vm, v_hi)):
                if not refine_box(is_o1, is_o2, is_dh2, k, ul, uh, vl, vh, depth + 1, (p1h, v1h)):
                    return False
        return True

    tasks = [
        ("oo12", True, True, True, range(-3, 3)),
        ("oi11", True, False, False, range(-2, 3)),
        ("oo11", True, True, False, range(0, 3)),
        ("ii11", False, False, False, range(0, 3)),
        ("oi12", True, False, True, range(-3, 3)),
        ("ii12", False, False, True, range(-3, 3)),
    ]

    h_max = max(x[2] for x in u_bounds)
    for label, o1, o2, dh2, krange in tasks:
        P1 = pO_mid if o1 else pI_mid
        V1 = vO_mid if o1 else vI_mid
        P2_base = pO_mid if o2 else pI_mid
        V2_base = vO_mid if o2 else vI_mid
        S1 = spd_ub[o1]
        A1 = acc_ub[o1]
        S2 = spd_ub[o2]
        A2 = acc_ub[o2]
        same_strand = (not dh2) and (o1 == o2)
        r_req_0 = (2 << SHIFT) + fp_mul_ub(S1, h_max) + fp_mul_ub(S2, h_max)
        coarse_d2_0 = fp_mul_ub(r_req_0, r_req_0)

        for k in krange:
            ca, sa, dz = screw_cs[(dh2, k)]
            P2_rot = [model.apply_screw_cs(P2_base[j], ca, sa, dz) for j in range(M0)]
            V2_rot = [model.apply_rot_cs(V2_base[j], ca, sa) for j in range(M0)]
            k_2pi = iv_mul_int(TWO_PI_IV, k)

            for i in range(M0):
                u_lo, u_hi, h1 = u_bounds[i]
                p1 = P1[i]
                v1 = V1[i]
                j_start = i if (same_strand and k == 0) else 0
                for j in range(j_start, M0):
                    v_lo, v_hi, h2 = u_bounds[j]
                    if same_strand:
                        v_shift = iv_add((v_lo, v_hi), k_2pi)
                        max_du = iv_abs_ub(iv_sub(v_shift, (u_lo, u_hi)))
                        if fp_mul_ub(max_du, S1) < PI_IV[0]:
                            continue
                    lb, f0_hi = taylor2_d2_lb(p1, v1, P2_rot[j], V2_rot[j], h1, h2, S1, A1, S2, A2, coarse_d2_0)
                    if lb >= four_s:
                        if lb < min_d2_lb:
                            min_d2_lb = lb
                        continue
                    if f0_hi < four_s and not same_strand:
                        fail(f"Body pairwise distance < 2 on {label} (k={k}, i={i}, j={j})")
                    if not refine_box(o1, o2, dh2, k, u_lo, u_hi, v_lo, v_hi, 1):
                        fail(f"Body pairwise distance < 2 failed on {label} (k={k}, i={i}, j={j})")

    return min_d2_lb, subdiv_count


def check_unwound_isotopy_conditions(model, m=128):
    lam_h = iv_mul(model.lam, model.h)
    min_x_out = 100 << SHIFT
    min_x_in = 100 << SHIFT
    min_vz_in = 100 << SHIFT
    min_rel_r2 = 100 << SHIFT

    for i in range(m):
        u_lo = (TWO_PI_IV[0] * i) // m
        u_hi = -((-(TWO_PI_IV[1] * (i + 1))) // m)
        u_iv = (u_lo, u_hi)
        pO, _, _ = model.eval_dh1_full(True, u_iv, need_d2=False)
        pI, vI, _ = model.eval_dh1_full(False, u_iv, need_d2=False)

        if vI[2][0] <= 0:
            fail(f"Inner strand not vertically monotone at i={i}")
        if vI[2][0] < min_vz_in:
            min_vz_in = vI[2][0]

        angO = iv_div(pO[2], lam_h)
        cO, sO = iv_cos_sin(angO)
        xO = iv_sub(iv_mul(pO[0], cO), iv_mul(pO[1], sO))
        yO = iv_add(iv_mul(pO[0], sO), iv_mul(pO[1], cO))

        angI = iv_div(pI[2], lam_h)
        cI, sI = iv_cos_sin(angI)
        xI = iv_sub(iv_mul(pI[0], cI), iv_mul(pI[1], sI))
        yI = iv_add(iv_mul(pI[0], sI), iv_mul(pI[1], cI))

        if xO[0] < min_x_out:
            min_x_out = xO[0]
        if xI[0] < min_x_in:
            min_x_in = xI[0]

        dx = iv_sub(xO, xI)
        dy = iv_sub(yO, yI)
        r2 = iv_add(iv_sqr(dx), iv_sqr(dy))
        if r2[0] < min_rel_r2:
            min_rel_r2 = r2[0]

    if min_x_out < iv_rat(4, 5)[0]:
        fail("Unwound half-space separation Psi_x(DH1_out) >= 4/5 failed")
    if min_x_in < (2 << SHIFT):
        fail("Unwound half-space separation Psi_x(DH1_in) >= 2 failed")
    if min_rel_r2 < (1 << SHIFT):
        fail("Unwound local winding radial clearance failed")
    return min_x_out, min_x_in, min_vz_in, min_rel_r2


# ---------------------------------------------------------------------------
# Explicit C^{1,1} Cap Closure Certification (with Taylor-2)
# ---------------------------------------------------------------------------

def build_and_check_caps(model, cert, spd_ub, acc_ub):
    rf = iv_rat(int(cert["cap_rf_num"]), int(cert["cap_rf_den"]))
    rturn = iv_rat(int(cert["cap_rturn_num"]), int(cert["cap_rturn_den"]))
    if rf[0] <= S or rturn[0] <= S:
        fail("Cap arc radius must exceed 1 (curvature < 1)")

    ztop_margin = iv_rat(int(cert["cap_ztop_margin_num"]), int(cert["cap_ztop_margin_den"]))
    ztop_offset = iv_rat(int(cert["cap_ztop_offset_num"]), int(cert["cap_ztop_offset_den"]))
    zbot_margin = iv_rat(int(cert["cap_zbot_margin_num"]), int(cert["cap_zbot_margin_den"]))

    u0 = PI_IV
    P = []
    T = []
    for idx in range(4):
        p, v = model.eval_strand(idx % 2 == 0, idx >= 2, u0)
        vn = iv_sqrt(iv_norm2_3(v))
        t_unit = iv_scale3(v, iv_inv(vn))
        if t_unit[2][0] <= 0:
            fail(f"Endpoint tangent z-component not positive at u=pi (idx={idx})")
        P.append(p)
        T.append(t_unit)

    ez_pos = (iv_int(0), iv_int(0), iv_int(1))
    ez_neg = (iv_int(0), iv_int(0), iv_int(-1))

    Vbot = []
    Vtop = []
    bot_fillets = []
    top_fillets = []

    for idx in range(4):
        t0 = iv_scale3(T[idx], iv_int(-1))
        c_b = iv_dot3(t0, ez_neg)
        th_b = iv_acos(c_b)
        n_raw = iv_sub3(ez_neg, iv_scale3(t0, c_b))
        n_b = iv_scale3(n_raw, iv_inv(iv_sqrt(iv_norm2_3(n_raw))))
        ct_b, st_b = iv_cos_sin(th_b)
        v_b = iv_add3(
            P[idx],
            iv_add3(
                iv_scale3(n_b, iv_mul(rf, iv_sub(iv_int(1), ct_b))),
                iv_scale3(t0, iv_mul(rf, st_b)),
            ),
        )
        Vbot.append(v_b)
        bot_fillets.append((P[idx], t0, n_b, rf, th_b))

        t1 = T[idx]
        c_t = iv_dot3(t1, ez_pos)
        th_t = iv_acos(c_t)
        n_raw = iv_sub3(ez_pos, iv_scale3(t1, c_t))
        n_t = iv_scale3(n_raw, iv_inv(iv_sqrt(iv_norm2_3(n_raw))))
        ct_t, st_t = iv_cos_sin(th_t)
        v_t = iv_add3(
            P[idx],
            iv_add3(
                iv_scale3(n_t, iv_mul(rf, iv_sub(iv_int(1), ct_t))),
                iv_scale3(t1, iv_mul(rf, st_t)),
            ),
        )
        Vtop.append(v_t)
        top_fillets.append((P[idx], t1, n_t, rf, th_t))

    Ztop_in = iv_add(Vtop[2][2], ztop_margin)
    Ztop_out = iv_add(Ztop_in, ztop_offset)
    Zbot_turn = iv_sub(Vbot[0][2], zbot_margin)

    ax_x = iv_sub(Vbot[0][0], Vbot[2][0])
    ax_y = iv_sub(Vbot[0][1], Vbot[2][1])
    ax_n = iv_sqrt(iv_add(iv_sqr(ax_x), iv_sqr(ax_y)))
    ux = iv_div(ax_x, ax_n)
    uy = iv_div(ax_y, ax_n)
    perp_pos = (iv_neg(uy), ux, iv_int(0))
    perp_neg = (uy, iv_neg(ux), iv_int(0))

    # Each piece provides eval_pv(s_iv) -> (pos, vel), len, spd_ub, acc_ub
    def make_fillet_piece(P0, t0, n0, r, th, name, tag):
        L = iv_mul(r, th)
        A = iv_mul(L, th)  # |p''(s)| = r * th^2 = L * th
        def ev(s_iv):
            a = iv_mul(th, s_iv)
            ca, sa = iv_cos_sin(a)
            pos = iv_add3(
                P0,
                iv_add3(
                    iv_scale3(n0, iv_mul(r, iv_sub(iv_int(1), ca))),
                    iv_scale3(t0, iv_mul(r, sa)),
                ),
            )
            vel = iv_add3(iv_scale3(n0, iv_mul(L, sa)), iv_scale3(t0, iv_mul(L, ca)))
            return pos, vel
        return {"name": name, "tag": tag, "eval_pv": ev, "len": L, "spd_ub": L[1], "acc_ub": A[1]}

    def make_line_piece(A, B, name, tag):
        d = iv_sub3(B, A)
        L = iv_sqrt(iv_norm2_3(d))
        def ev(s_iv):
            return iv_add3(A, iv_scale3(d, s_iv)), d
        return {"name": name, "tag": tag, "eval_pv": ev, "len": L, "spd_ub": L[1], "acc_ub": 0}

    def make_semi_piece(A, B, sign_z, name, tag):
        mid = iv_scale3(iv_add3(A, B), iv_rat(1, 2))
        radv = iv_scale3(iv_sub3(A, B), iv_rat(1, 2))
        rad = iv_sqrt(iv_norm2_3(radv))
        if rad[0] <= S:
            fail(f"Semicircle {name} has radius <= 1")
        ez_s = (iv_int(0), iv_int(0), iv_mul_int(rad, sign_z))
        L = iv_mul(PI_IV, rad)
        Acc = iv_mul(L, PI_IV)
        def ev(s_iv):
            a = iv_mul(PI_IV, s_iv)
            ca, sa = iv_cos_sin(a)
            pos = iv_add3(mid, iv_add3(iv_scale3(radv, ca), iv_scale3(ez_s, sa)))
            vel = iv_add3(iv_scale3(radv, iv_neg(iv_mul(PI_IV, sa))), iv_scale3(ez_s, iv_mul(PI_IV, ca)))
            return pos, vel
        return {"name": name, "tag": tag, "eval_pv": ev, "len": L, "spd_ub": L[1], "acc_ub": Acc[1]}

    def make_sbend_pieces(A, z_turn, d_out, r, prefix, tag):
        A0 = (A[0], A[1], z_turn)
        p_riser = make_line_piece(A, A0, prefix + "_riser", tag)
        Lq = iv_mul(HALF_PI_IV, r)
        Aq = iv_mul(Lq, HALF_PI_IV)
        def ev_q1(s_iv):
            a = iv_mul(HALF_PI_IV, s_iv)
            ca, sa = iv_cos_sin(a)
            pos = iv_add3(
                A0,
                iv_add3(
                    iv_scale3(d_out, iv_mul(r, iv_sub(iv_int(1), ca))),
                    (iv_int(0), iv_int(0), iv_neg(iv_mul(r, sa))),
                ),
            )
            vel = iv_add3(
                iv_scale3(d_out, iv_mul(Lq, sa)),
                (iv_int(0), iv_int(0), iv_neg(iv_mul(Lq, ca))),
            )
            return pos, vel
        p_q1 = {"name": prefix + "_q1", "tag": tag, "eval_pv": ev_q1, "len": Lq, "spd_ub": Lq[1], "acc_ub": Aq[1]}
        A1 = iv_add3(A0, iv_add3(iv_scale3(d_out, r), (iv_int(0), iv_int(0), iv_neg(r))))
        def ev_q2(s_iv):
            a = iv_mul(HALF_PI_IV, s_iv)
            ca, sa = iv_cos_sin(a)
            pos = iv_add3(
                A1,
                iv_add3(
                    iv_scale3(d_out, iv_mul(r, sa)),
                    (iv_int(0), iv_int(0), iv_neg(iv_mul(r, iv_sub(iv_int(1), ca)))),
                ),
            )
            vel = iv_add3(
                iv_scale3(d_out, iv_mul(Lq, ca)),
                (iv_int(0), iv_int(0), iv_neg(iv_mul(Lq, sa))),
            )
            return pos, vel
        p_q2 = {"name": prefix + "_q2", "tag": tag, "eval_pv": ev_q2, "len": Lq, "spd_ub": Lq[1], "acc_ub": Aq[1]}
        A2 = iv_add3(A0, iv_add3(iv_scale3(d_out, iv_mul_int(r, 2)), (iv_int(0), iv_int(0), iv_neg(iv_mul_int(r, 2)))))
        return [p_riser, p_q1, p_q2], A2

    top_pieces = []
    top_pieces.append(make_fillet_piece(*top_fillets[0], "top_fil0", 0))
    t0_top = (Vtop[0][0], Vtop[0][1], Ztop_out)
    t2_top = (Vtop[2][0], Vtop[2][1], Ztop_out)
    top_pieces.append(make_line_piece(Vtop[0], t0_top, "top_ris0", 0))
    top_pieces.append(make_semi_piece(t0_top, t2_top, 1, "top_arch_out", 0))
    top_pieces.append(make_line_piece(Vtop[2], t2_top, "top_ris2", 0))
    top_pieces.append(make_fillet_piece(*top_fillets[2], "top_fil2", 0))

    top_pieces.append(make_fillet_piece(*top_fillets[1], "top_fil1", 1))
    t1_top = (Vtop[1][0], Vtop[1][1], Ztop_in)
    t3_top = (Vtop[3][0], Vtop[3][1], Ztop_in)
    top_pieces.append(make_line_piece(Vtop[1], t1_top, "top_ris1", 1))
    top_pieces.append(make_semi_piece(t1_top, t3_top, 1, "top_arch_in", 1))
    top_pieces.append(make_line_piece(Vtop[3], t3_top, "top_ris3", 1))
    top_pieces.append(make_fillet_piece(*top_fillets[3], "top_fil3", 1))

    bot_pieces = []
    bot_pieces.append(make_fillet_piece(*bot_fillets[2], "bot_fil2", 0))
    sb2, B2_end = make_sbend_pieces(Vbot[2], Zbot_turn, perp_pos, rturn, "bot_s2", 0)
    sb1, B1_end = make_sbend_pieces(Vbot[1], Zbot_turn, perp_pos, rturn, "bot_s1", 0)
    bot_pieces.extend(sb2)
    bot_pieces.append(make_semi_piece(B2_end, B1_end, -1, "bot_arch_21", 0))
    bot_pieces.extend(sb1)
    bot_pieces.append(make_fillet_piece(*bot_fillets[1], "bot_fil1", 0))

    bot_pieces.append(make_fillet_piece(*bot_fillets[3], "bot_fil3", 1))
    sb3, B3_end = make_sbend_pieces(Vbot[3], Zbot_turn, perp_neg, rturn, "bot_s3", 1)
    sb0, B0_end = make_sbend_pieces(Vbot[0], Zbot_turn, perp_neg, rturn, "bot_s0", 1)
    bot_pieces.extend(sb3)
    bot_pieces.append(make_semi_piece(B3_end, B0_end, -1, "bot_arch_30", 1))
    bot_pieces.extend(sb0)
    bot_pieces.append(make_fillet_piece(*bot_fillets[0], "bot_fil0", 1))

    total_cap_len_hi = 0
    for pc in top_pieces + bot_pieces:
        total_cap_len_hi += pc["len"][1]

    four_s = 4 << SHIFT

    def check_piece_pair(pa, pb, depth_max=6):
        S1, A1 = pa["spd_ub"], pa["acc_ub"]
        S2, A2 = pb["spd_ub"], pb["acc_ub"]

        def rec(s1, s2, d):
            m1 = iv_mid(s1)
            m2 = iv_mid(s2)
            h1 = max(s1[1] - m1[0], m1[1] - s1[0])
            h2 = max(s2[1] - m2[0], m2[1] - s2[0])
            p1, v1 = pa["eval_pv"](m1)
            p2, v2 = pb["eval_pv"](m2)
            r_req = (2 << SHIFT) + fp_mul_ub(S1, h1) + fp_mul_ub(S2, h2)
            lb, f0_hi = taylor2_d2_lb(p1, v1, p2, v2, h1, h2, S1, A1, S2, A2, fp_mul_ub(r_req, r_req))
            if lb >= four_s:
                return True
            if f0_hi < four_s or d >= depth_max:
                return False
            mid1 = (s1[0] + s1[1]) >> 1
            mid2 = (s2[0] + s2[1]) >> 1
            for a1 in ((s1[0], mid1), (mid1, s1[1])):
                for a2 in ((s2[0], mid2), (mid2, s2[1])):
                    if not rec(a1, a2, d + 1):
                        return False
            return True

        return rec((0, S), (0, S), 0)

    for cap_name, plist in (("top", top_pieces), ("bot", bot_pieces)):
        g0 = [pc for pc in plist if pc["tag"] == 0]
        g1 = [pc for pc in plist if pc["tag"] == 1]
        for pa in g0:
            for pb in g1:
                if not check_piece_pair(pa, pb):
                    fail(f"Cap-cap separation < 2 failed in {cap_name}: {pa['name']} vs {pb['name']}")

    def check_cap_vs_body(plist, u_start, u_end):
        fillet_owner = {
            "top_fil0": 0, "top_fil1": 1, "top_fil2": 2, "top_fil3": 3,
            "bot_fil0": 0, "bot_fil1": 1, "bot_fil2": 2, "bot_fil3": 3,
        }
        riser_owner = {
            "top_ris0": 0, "top_ris1": 1, "top_ris2": 2, "top_ris3": 3,
            "bot_s0_riser": 0, "bot_s1_riser": 1, "bot_s2_riser": 2, "bot_s3_riser": 3,
        }
        NB = 24
        b_chunks = []
        for c in range(NB):
            ua = u_start + ((u_end - u_start) * c) // NB
            ub = u_start + -((-((u_end - u_start) * (c + 1))) // NB)
            um = iv_mid((ua, ub))
            pvs = [model.eval_strand(bidx % 2 == 0, bidx >= 2, um) for bidx in range(4)]
            b_chunks.append((ua, ub, pvs))

        for pc in plist:
            S1, A1 = pc["spd_ub"], pc["acc_ub"]
            for bidx in range(4):
                is_o = (bidx % 2 == 0)
                is_2 = (bidx >= 2)
                S2, A2 = spd_ub[is_o], acc_ub[is_o]
                is_fil = (pc["name"] in fillet_owner and fillet_owner[pc["name"]] == bidx)
                is_ris = (pc["name"] in riser_owner and riser_owner[pc["name"]] == bidx)

                def rec_cb(s_iv, u_iv, d, pv_body_cache=None):
                    if is_fil:
                        du_max = iv_abs_ub(iv_sub(u_iv, PI_IV))
                        arc_ub = fp_mul_ub(s_iv[1], pc["len"][1]) + fp_mul_ub(du_max, S2)
                        if arc_ub < PI_IV[0]:
                            return True
                    if is_ris:
                        du_max = iv_abs_ub(iv_sub(u_iv, PI_IV))
                        arc_ub = S + fp_mul_ub(s_iv[1], pc["len"][1]) + fp_mul_ub(du_max, S2)
                        if arc_ub < PI_IV[0]:
                            return True
                    ms = iv_mid(s_iv)
                    mu = iv_mid(u_iv)
                    hs = max(s_iv[1] - ms[0], ms[1] - s_iv[0])
                    hu = max(u_iv[1] - mu[0], mu[1] - u_iv[0])
                    p1, v1 = pc["eval_pv"](ms)
                    p2, v2 = pv_body_cache if pv_body_cache is not None else model.eval_strand(is_o, is_2, mu)
                    r_req = (2 << SHIFT) + fp_mul_ub(S1, hs) + fp_mul_ub(S2, hu)
                    lb, f0_hi = taylor2_d2_lb(p1, v1, p2, v2, hs, hu, S1, A1, S2, A2, fp_mul_ub(r_req, r_req))
                    if lb >= four_s:
                        return True
                    if f0_hi < four_s and not (is_fil or is_ris):
                        return False
                    if d >= 6:
                        return False
                    sm = (s_iv[0] + s_iv[1]) >> 1
                    um = (u_iv[0] + u_iv[1]) >> 1
                    for sh in ((s_iv[0], sm), (sm, s_iv[1])):
                        for uh in ((u_iv[0], um), (um, u_iv[1])):
                            if not rec_cb(sh, uh, d + 1, None):
                                return False
                    return True

                for ua, ub, pvs in b_chunks:
                    if not rec_cb((0, S), (ua, ub), 0, pvs[bidx]):
                        fail(f"Cap-body separation < 2 failed: {pc['name']} vs strand {bidx}")

    check_cap_vs_body(bot_pieces, PI_IV[0], PI_IV[1] + (TWO_PI_IV[1] << 1))
    check_cap_vs_body(top_pieces, PI_IV[0] - (TWO_PI_IV[1] << 1), PI_IV[1])
    return total_cap_len_hi


def run_full_verification(cert, quiet=False):
    model = SuperhelixModel(cert)
    res_cl = check_curvature_length_and_bounds(model)

    target_ub = iv_rat(int(cert["target_ub_num"]), int(cert["target_ub_den"]))
    if res_cl["per_cross_ub"] > target_ub[0]:
        fail("Certified per-crossing length exceeds target_ub")

    check_analytic_far_z(model)
    min_x_out, min_x_in, min_vz_in, _ = check_unwound_isotopy_conditions(model)
    cap_len_hi = build_and_check_caps(model, cert, res_cl["spd_ub"], res_cl["acc_ub"])

    target_cap = iv_rat(int(cert["target_cap_len_ub_num"]), int(cert["target_cap_len_ub_den"]))
    if cap_len_hi > target_cap[0]:
        fail("Certified cap length exceeds target_cap_len_ub")

    min_d2_lb, subdivs = check_body_separation(model, res_cl["spd_ub"], res_cl["acc_ub"])

    if not quiet:
        def fmt_fp(v_int, digits=7):
            sign = "-" if v_int < 0 else ""
            a = -v_int if v_int < 0 else v_int
            scale10 = 10 ** digits
            scaled = (a * scale10) // S
            return f"{sign}{scaled // scale10}.{scaled % scale10:0{digits}d}"

        print(f"  [PASS] Curvature max(kappa^2) <= {fmt_fp(res_cl['max_k2_ub'])} (< 1.0)")
        print(f"  [PASS] Body separation min(dist^2) >= {fmt_fp(min_d2_lb)} (>= 4.0, subdivs={subdivs})")
        print(f"  [PASS] Unwound half-space Psi_x(DH1_out) >= {fmt_fp(min_x_out)}, Psi_x(DH1_in) >= {fmt_fp(min_x_in)}")
        print(f"  [PASS] Inner vertical monotonicity min(v_z) >= {fmt_fp(min_vz_in)} (> 0)")
        print(f"  [PASS] Explicit C^{{1,1}} caps certified (cap_len <= {fmt_fp(cap_len_hi, 4)} <= {cert['target_cap_len_ub_num']})")
        print(f"  [PASS] Per-crossing length <= {fmt_fp(res_cl['per_cross_ub'])} <= {cert['target_ub_num']}/{cert['target_ub_den']}")
    return res_cl["per_cross_ub"], cap_len_hi


def run_negative_controls(base_cert):
    """7 planted-error negative controls; EVERY control MUST fail verification."""
    controls = []

    c1 = dict(base_cert)
    c1["lam_num"] = (int(base_cert["lam_num"]) * 7) // 10
    controls.append(("NC1_CURVATURE_VIOLATION", c1))

    c2 = dict(base_cert)
    c2["R_num"] = int(base_cert["R_num"]) - 50000000
    controls.append(("NC2_OO12_INTER_DH_COLLISION", c2))

    c3 = dict(base_cert)
    aO = list(base_cert["aOut_nums"])
    aO[1] = int(aO[1]) - 50000000
    c3["aOut_nums"] = aO
    controls.append(("NC3_OI11_INTRA_DH_COLLISION", c3))

    c4 = dict(base_cert)
    c4["b_num"] = int(base_cert["b_num"]) - 20000000
    controls.append(("NC4_OO11_SELF_TURN_COLLISION", c4))

    c5 = dict(base_cert)
    c5["target_ub_num"] = 6900
    c5["target_ub_den"] = 1000
    controls.append(("NC5_IMPOSSIBLE_LENGTH_CLAIM", c5))

    c6 = dict(base_cert)
    c6["R_num"] = int(base_cert["R_num"]) - 1100000000
    controls.append(("NC6_HALFSPACE_SEPARATION_BREACH", c6))

    c7 = dict(base_cert)
    c7["cap_rturn_num"] = 1
    c7["cap_rturn_den"] = 2
    controls.append(("NC7_CAP_CURVATURE_OR_COLLISION", c7))

    passed = 0
    for name, bad_cert in controls:
        failed_as_expected = False
        reason = ""
        try:
            run_full_verification(bad_cert, quiet=True)
        except RuntimeError as exc:
            failed_as_expected = True
            reason = str(exc)
        if not failed_as_expected:
            fail(f"Negative control {name} UNEXPECTEDLY PASSED!")
        passed += 1
        print(f"  [NC PASS] {name} -> rejected ({reason})")
    return passed, len(controls)


def main():
    t0 = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "cert_c22b_v2.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    print("Verifying C_22b_v2 exact-integer certificate...")
    run_full_verification(cert, quiet=False)

    print("Running planted-error negative controls...")
    nc_ok, nc_tot = run_negative_controls(cert)

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"ALL CHECKS PASSED ({nc_ok}/{nc_tot} negative controls rejected) in {elapsed_ms} ms.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
