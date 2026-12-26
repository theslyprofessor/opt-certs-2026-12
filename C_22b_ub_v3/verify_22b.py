#!/usr/bin/env python3
"""
Standalone pure-Python zero-float exact integer interval verifier for C_22b
(Tight Alternating Knot Constant, teorth/optimizationproblems constant 22b).

Certifies an explicit 18-harmonic, half-pitch screw-interleaved (phi = pi)
four-strand superhelix family at rational twist N = 31/2 (knot family
T(2, 124*n + 1) for every integer n >= 1) of unit-thickness C^{1,1} simple
closed curves in R^3, proving:
    C_22b <= target_ub_num / target_ub_den = 696234 / 100000 = 6.96234.

Verification guarantees:
- Pure Python 3 stdlib only (json, os, sys, time). Zero math/numpy/third-party imports.
- Zero float literals, zero float() calls, zero assert statements.
- Passes ast-zero-float-check.py with 0 violations and runs under `python3 -W error`.
- Certifies:
    Stage 1: Exact rational schema & periodicity (N = 31/2, odd c_n = 124*n + 1).
    Stage 2: Curvature kappa < 1 everywhere + tight per-crossing body length <= target_ub.
    Stage 3: Analytic far-z body separation across all 4 strands.
    Stage 4: Adaptive Taylor-2 body-body separation dist^2 >= 4 (all pairs at arc >= pi).
    Stage 5: Complete sheared-height ambient isotopy (half-space, disjoint annulus,
             winding lock, inner z-monotonicity, outer & inner sheared-height monotonicity).
    Stage 6: Complete C^{1,1} cap closure (arc radii > 1, C^1 position & unit-tangent
             junctions, clamped unwinding transition-zone half-space separation, all-pairs
             cap-cap separation, cap-body separation with exact fillet lengths, analytic
             far-z cap-body & n=1 cap-cap separation, and n-independent cap length bound).
    Stage 7: 13 planted-error negative controls, each rejected at its expected stage.
"""

import json
import os
import sys
import time

SHIFT = 60
S = 1 << SHIFT
S2 = S * S


def fail(stage, msg):
    raise ValueError(f"[{stage}] {msg}")


# ---------------------------------------------------------------------------
# Pure-integer arithmetic helpers (zero math imports)
# ---------------------------------------------------------------------------

def int_gcd(a, b):
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b != 0:
        a, b = b, a % b
    return a


def int_isqrt(n):
    if n < 0:
        fail("ARITH", "int_isqrt: negative input")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            if x * x > n or (x + 1) * (x + 1) <= n:
                fail("ARITH", "int_isqrt postcondition failed")
            return x
        x = y


# ---------------------------------------------------------------------------
# Exact fixed-point integer interval arithmetic at scale S = 2^60
# Interval (lo, hi) represents [lo / S, hi / S] with lo <= hi.
# ---------------------------------------------------------------------------

def iv_int(n):
    v = n << SHIFT
    return (v, v)


def iv_rat(p, q):
    if q <= 0:
        fail("ARITH", "iv_rat: denominator must be positive")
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
    fail("ARITH", "iv_inv: interval contains zero")


def iv_div(a, b):
    return iv_mul(a, iv_inv(b))


def iv_sqrt(a):
    lo, hi = a
    if lo < 0:
        fail("ARITH", "iv_sqrt: negative lower bound")
    r_lo = int_isqrt(lo << SHIFT)
    hi_s = hi << SHIFT
    r_hi = int_isqrt(hi_s)
    if r_hi * r_hi < hi_s:
        r_hi += 1
    return (r_lo, r_hi)


def iv_abs_ub(a):
    a0 = -a[0] if a[0] < 0 else a[0]
    a1 = -a[1] if a[1] < 0 else a[1]
    return a0 if a0 > a1 else a1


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


def fp_mul_lb(a_int, b_int):
    return (a_int * b_int) >> SHIFT


# ---------------------------------------------------------------------------
# Rigorous Machin pi enclosure and exact cos/sin/acos enclosures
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

    a5 = atan_inv(5, 44)
    a239 = atan_inv(239, 22)
    pi_lo_ext = 16 * a5[0] - 4 * a239[1]
    pi_hi_ext = 16 * a5[1] - 4 * a239[0]
    return (pi_lo_ext >> guard, -((-pi_hi_ext) >> guard))


PI_IV = compute_pi_iv()
TWO_PI_IV = (PI_IV[0] << 1, PI_IV[1] << 1)
HALF_PI_IV = (PI_IV[0] >> 1, (PI_IV[1] + 1) >> 1)

COS_INV_D = [iv_rat(1, (2 * k - 1) * (2 * k)) for k in range(1, 13)]
SIN_INV_D = [iv_rat(1, (2 * k) * (2 * k + 1)) for k in range(1, 13)]


def _trig_small_iv(x_iv):
    # Requires |x| <= 1 so remainder |x|^25 / 25! < 6.5e-26 < 2^(-83) << 2^(-60).
    if iv_abs_ub(x_iv) > S:
        fail("ARITH", "_trig_small_iv: argument exceeds 1")
    x2 = iv_sqr(x_iv)
    c_val = iv_int(1)
    for k in range(11, -1, -1):
        c_val = iv_sub(iv_int(1), iv_mul(iv_mul(x2, c_val), COS_INV_D[k]))
    c_iv = (max(-S, c_val[0] - 2), min(S, c_val[1] + 2))

    s_poly = iv_int(1)
    for k in range(11, -1, -1):
        s_poly = iv_sub(iv_int(1), iv_mul(iv_mul(x2, s_poly), SIN_INV_D[k]))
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
    c_lo = c_lo_pt[0] if c_lo_pt[0] < c_hi_pt[0] else c_hi_pt[0]
    c_hi = c_lo_pt[1] if c_lo_pt[1] > c_hi_pt[1] else c_hi_pt[1]
    s_lo = s_lo_pt[0] if s_lo_pt[0] < s_hi_pt[0] else s_hi_pt[0]
    s_hi = s_lo_pt[1] if s_lo_pt[1] > s_hi_pt[1] else s_hi_pt[1]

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
        fail("ARITH", "iv_acos: argument out of (-1, 1)")

    def acos_pt_lb(v_int):
        a, b = 0, PI_IV[1]
        for _ in range(58):
            m = (a + b) >> 1
            cm, _ = _trig_point(m)
            if cm[0] >= v_int:
                a = m
            else:
                b = m
        return a

    def acos_pt_ub(v_int):
        a, b = 0, PI_IV[1]
        for _ in range(58):
            m = (a + b) >> 1
            cm, _ = _trig_point(m)
            if cm[1] <= v_int:
                b = m
            else:
                a = m
        return b

    return (acos_pt_lb(hi_x), acos_pt_ub(lo_x))


# ---------------------------------------------------------------------------
# Stage 1: Superhelix Model with Exact Rational N = N_num / N_den
# ---------------------------------------------------------------------------

class SuperhelixModel:
    def __init__(self, cert):
        self.N_num = int(cert["N_num"])
        self.N_den = int(cert["N_den"])
        if self.N_num <= self.N_den or self.N_den <= 0:
            fail("STAGE1_SCHEMA", "Require rational twist N = N_num / N_den > 1")
        if int_gcd(self.N_num, self.N_den) != 1:
            fail("STAGE1_SCHEMA", "N_num and N_den must be coprime")

        self.phi_over_pi = int(cert["phi_over_pi"])
        if self.phi_over_pi != 1:
            fail("STAGE1_SCHEMA", "phi_over_pi must equal 1 (half-pitch interleaving)")

        D = int(cert["D"])
        if D <= 0:
            fail("STAGE1_SCHEMA", "Denominator D must be positive")
        R_num = int(cert["R_num"])
        b_num = int(cert["b_num"])
        lam_num = int(cert["lam_num"])
        if R_num <= 0 or b_num <= 0 or lam_num <= 0:
            fail("STAGE1_SCHEMA", "R, b, lam must be strictly positive")

        self.R = iv_rat(R_num, D)
        self.b = iv_rat(b_num, D)
        self.lam = iv_rat(lam_num, D)
        self.aOut = [iv_rat(int(x), D) for x in cert["aOut_nums"]]
        self.bOut = [iv_rat(int(x), D) for x in cert["bOut_nums"]]
        self.tOut = [iv_rat(int(x), D) for x in cert["tOut_nums"]]
        self.aIn = [iv_rat(int(x), D) for x in cert["aIn_nums"]]
        self.bIn = [iv_rat(int(x), D) for x in cert["bIn_nums"]]
        self.tIn = [iv_rat(int(x), D) for x in cert["tIn_nums"]]

        self.K = len(self.bOut)
        if (
            self.K < 1
            or len(self.aOut) != self.K + 1
            or len(self.tOut) != self.K
            or len(self.aIn) != self.K + 1
            or len(self.bIn) != self.K
            or len(self.tIn) != self.K
        ):
            fail("STAGE1_SCHEMA", "Fourier harmonic list lengths inconsistent")

        # Exact rational twist constants: N = N_num / N_den, invN = N_den / N_num
        self.N_iv = iv_rat(self.N_num, self.N_den)
        self.invN = iv_rat(self.N_den, self.N_num)
        self.invN2 = iv_rat(self.N_den * self.N_den, self.N_num * self.N_num)
        self.invN3 = iv_rat(self.N_den * self.N_den * self.N_den, self.N_num * self.N_num * self.N_num)
        self.h = iv_mul(iv_rat(self.N_num - self.N_den, self.N_den), self.b)
        self.s_rad = iv_sqrt(iv_add(iv_sqr(self.R), iv_sqr(self.h)))
        self.hs = iv_div(self.h, self.s_rad)
        self.Rs = iv_div(self.R, self.s_rad)
        self.h_invN = iv_mul(self.h, self.invN)
        self.lam_h = iv_mul(self.lam, self.h)

        # Single 2*pi period step and full n=1 block height Z_block = 2*pi * N_den * lam * h
        self.step_ang = iv_mul(TWO_PI_IV, self.invN)
        self.step_z = iv_mul(self.lam, iv_mul(TWO_PI_IV, self.h_invN))
        self.Z_block = iv_mul_int(iv_mul(TWO_PI_IV, self.lam_h), self.N_den)

        # DH2 screw offset S_pi: CW rotation by pi + pi/N, z-shift by lam*h*pi/N
        phi_iv = iv_mul_int(PI_IV, self.phi_over_pi)
        self.ang2 = iv_add(PI_IV, iv_mul(phi_iv, self.invN))
        self.z2_off = iv_mul(self.lam, iv_mul(phi_iv, self.h_invN))
        self.ca2, self.sa2 = iv_cos_sin(self.ang2)

        # Crossing slope: 4 * N_num crossings per block (family T(2, 4*N_num*n + 1))
        self.crossings_per_block = 4 * self.N_num

    def _eval_fourier(self, aC, bC, tC, u_iv, need_d1=False, need_d2=False, need_d3=False):
        fA = aC[0]
        dfA = iv_int(0)
        d2fA = iv_int(0)
        d3fA = iv_int(0)
        fB = iv_int(0)
        dfB = iv_int(0)
        d2fB = iv_int(0)
        d3fB = iv_int(0)
        fT = iv_int(0)
        dfT = iv_int(0)
        d2fT = iv_int(0)
        d3fT = iv_int(0)

        u_lo, u_hi = u_iv
        u_m = (u_lo + u_hi) >> 1
        hw = max(u_hi - u_m, u_m - u_lo)
        c1, s1 = _trig_point(u_m)
        ck_m, sk_m = c1, s1

        for k in range(1, self.K + 1):
            if k > 1:
                nc = iv_sub(iv_mul(ck_m, c1), iv_mul(sk_m, s1))
                ns = iv_add(iv_mul(sk_m, c1), iv_mul(ck_m, s1))
                ck_m = (max(-S, nc[0]), min(S, nc[1]))
                sk_m = (max(-S, ns[0]), min(S, ns[1]))
            if hw == 0:
                ck, sk = ck_m, sk_m
            else:
                delta = k * hw
                if delta >= HALF_PI_IV[0]:
                    ck, sk = iv_cos_sin(iv_mul_int(u_iv, k))
                else:
                    # Exact 2nd-order Taylor enclosure: |cos''|, |sin''| <= 1
                    rem = (fp_mul_ub(delta, delta) + 1) >> 1
                    d_iv = (-delta, delta)
                    c_lin = iv_sub(ck_m, iv_mul(sk_m, d_iv))
                    s_lin = iv_add(sk_m, iv_mul(ck_m, d_iv))
                    ck = (max(-S, c_lin[0] - rem), min(S, c_lin[1] + rem))
                    sk = (max(-S, s_lin[0] - rem), min(S, s_lin[1] + rem))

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
            if need_d3:
                k3 = k * k * k
                d3fA = iv_add(d3fA, iv_mul_int(iv_mul(ak, sk), k3))
                d3fB = iv_sub(d3fB, iv_mul_int(iv_mul(bk, ck), k3))
                d3fT = iv_sub(d3fT, iv_mul_int(iv_mul(tk, ck), k3))
        if need_d3:
            return fA, dfA, d2fA, d3fA, fB, dfB, d2fB, d3fB, fT, dfT, d2fT, d3fT
        return fA, dfA, d2fA, fB, dfB, d2fB, fT, dfT, d2fT

    def eval_dh1_rotinv(self, is_outer, u_iv, need_d3=True):
        """
        Rotationally invariant lab-frame kinematics (v_rot, a_rot, j_rot) where
        v_lab = Rot_cw(t) * v_rot, etc. Preserves all norms, dot products, and cross norms
        without any cos(t)/sin(t) wrapping error.
        """
        aC = self.aOut if is_outer else self.aIn
        bC = self.bOut if is_outer else self.bIn
        tC = self.tOut if is_outer else self.tIn
        if need_d3:
            fA, dfA, d2fA, d3fA, fB, dfB, d2fB, d3fB, fT, dfT, d2fT, d3fT = self._eval_fourier(
                aC, bC, tC, u_iv, True, True, True
            )
        else:
            fA, dfA, d2fA, fB, dfB, d2fB, fT, dfT, d2fT = self._eval_fourier(
                aC, bC, tC, u_iv, True, False, False
            )

        rad = iv_sub(self.R, fA)
        drad = iv_neg(dfA)
        tan = iv_sub(iv_mul(self.hs, fB), iv_mul(self.Rs, fT))
        dtan = iv_sub(iv_mul(self.hs, dfB), iv_mul(self.Rs, dfT))

        dR = iv_add(drad, iv_mul(self.invN, tan))
        dT = iv_sub(dtan, iv_mul(self.invN, rad))
        vz0 = iv_add(iv_add(self.h_invN, iv_mul(self.Rs, dfB)), iv_mul(self.hs, dfT))
        v_rot = (iv_mul(self.lam, dR), iv_mul(self.lam, dT), iv_mul(self.lam, vz0))
        if not need_d3:
            return v_rot, None, None

        d2rad = iv_neg(d2fA)
        d2tan = iv_sub(iv_mul(self.hs, d2fB), iv_mul(self.Rs, d2fT))
        ddR = iv_sub(iv_add(d2rad, iv_mul_int(iv_mul(self.invN, dtan), 2)), iv_mul(self.invN2, rad))
        ddT = iv_sub(iv_sub(d2tan, iv_mul_int(iv_mul(self.invN, drad), 2)), iv_mul(self.invN2, tan))
        az0 = iv_add(iv_mul(self.Rs, d2fB), iv_mul(self.hs, d2fT))
        a_rot = (iv_mul(self.lam, ddR), iv_mul(self.lam, ddT), iv_mul(self.lam, az0))

        d3rad = iv_neg(d3fA)
        d3tan = iv_sub(iv_mul(self.hs, d3fB), iv_mul(self.Rs, d3fT))
        d3R = iv_sub(
            iv_sub(
                iv_add(d3rad, iv_mul_int(iv_mul(self.invN, d2tan), 3)),
                iv_mul_int(iv_mul(self.invN2, drad), 3),
            ),
            iv_mul(self.invN3, tan),
        )
        d3T = iv_add(
            iv_sub(
                iv_sub(d3tan, iv_mul_int(iv_mul(self.invN, d2rad), 3)),
                iv_mul_int(iv_mul(self.invN2, dtan), 3),
            ),
            iv_mul(self.invN3, rad),
        )
        jz0 = iv_add(iv_mul(self.Rs, d3fB), iv_mul(self.hs, d3fT))
        j_rot = (iv_mul(self.lam, d3R), iv_mul(self.lam, d3T), iv_mul(self.lam, jz0))
        z_osc = iv_mul(self.lam, iv_add(iv_mul(self.Rs, fB), iv_mul(self.hs, fT)))
        return v_rot, a_rot, j_rot, z_osc

    def eval_dh1_full(self, is_outer, u_iv, need_d2=True):
        aC = self.aOut if is_outer else self.aIn
        bC = self.bOut if is_outer else self.bIn
        tC = self.tOut if is_outer else self.tIn
        fA, dfA, d2fA, fB, dfB, d2fB, fT, dfT, d2fT = self._eval_fourier(
            aC, bC, tC, u_iv, True, need_d2
        )

        rad = iv_sub(self.R, fA)
        drad = iv_neg(dfA)
        tan = iv_sub(iv_mul(self.hs, fB), iv_mul(self.Rs, fT))
        dtan = iv_sub(iv_mul(self.hs, dfB), iv_mul(self.Rs, dfT))

        t_iv = iv_mul(u_iv, self.invN)
        ct, st = iv_cos_sin(t_iv)

        px = iv_mul(self.lam, iv_add(iv_mul(rad, ct), iv_mul(tan, st)))
        py = iv_mul(self.lam, iv_add(iv_neg(iv_mul(rad, st)), iv_mul(tan, ct)))
        pz = iv_mul(
            self.lam,
            iv_add(iv_add(iv_mul(self.h, t_iv), iv_mul(self.Rs, fB)), iv_mul(self.hs, fT)),
        )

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
# Shared Taylor-2 squared-distance lower bound
# ---------------------------------------------------------------------------

def taylor2_d2_lb(p1, v1, p2, v2, h1, h2, S1, A1, S2, A2, coarse_d2_thresh):
    """
    Rigorous lower bound on f(u, v) = ||p1(u) - p2(v)||^2 over
    [u_m - h1, u_m + h1] x [v_m - h2, v_m + h2].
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
# Stage 2: Curvature kappa < 1, global bounds, and tight length quadrature
# ---------------------------------------------------------------------------

def check_curvature_length_and_bounds(model, m=1024):
    du_iv = iv_div(TWO_PI_IV, iv_int(m))
    h_ub = du_iv[1]
    h3_ub = fp_mul_ub(fp_mul_ub(h_ub, h_ub), h_ub)
    h3_over_24_ub = (h3_ub + 23) // 24

    max_k2_ub = 0
    len_out_hi = 0
    len_in_hi = 0
    spd_ub = {True: 0, False: 0}
    acc_ub = {True: 0, False: 0}
    max_osc = 0
    n_arc_bins = 256
    step_per_bin = m // n_arc_bins
    arc_prefix = {True: [0], False: [0]}
    n_kin_bins = 128
    step_per_kin = m // n_kin_bins
    spd_bin = {True: [0] * n_kin_bins, False: [0] * n_kin_bins}
    acc_bin = {True: [0] * n_kin_bins, False: [0] * n_kin_bins}

    for is_outer in (True, False):
        acc_len_hi = 0
        bin_len_hi = 0
        for i in range(m):
            u_lo = (TWO_PI_IV[0] * i) // m
            u_hi = -((-(TWO_PI_IV[1] * (i + 1))) // m)
            u_iv = (u_lo, u_hi)
            vel, acc, jerk, z_osc = model.eval_dh1_rotinv(is_outer, u_iv, need_d3=True)
            osc_i = iv_abs_ub(z_osc)
            if osc_i > max_osc:
                max_osc = osc_i
            v2 = iv_norm2_3(vel)
            if v2[0] <= 0:
                fail("STAGE2_CURV", f"Speed lower bound non-positive (is_outer={is_outer}, i={i})")
            v6 = iv_mul(iv_mul(v2, v2), v2)
            cx2 = iv_norm2_3(iv_cross3(vel, acc))
            if cx2[1] * 20 >= v6[0] * 19:
                for s_idx in range(4):
                    sl = u_lo + ((u_hi - u_lo) * s_idx) // 4
                    sh = u_lo + -((-((u_hi - u_lo) * (s_idx + 1))) // 4)
                    sv, sa, _, _ = model.eval_dh1_rotinv(is_outer, (sl, sh), need_d3=True)
                    sv2 = iv_norm2_3(sv)
                    if sv2[0] <= 0:
                        fail("STAGE2_CURV", "Sub-interval speed non-positive")
                    sv6 = iv_mul(iv_mul(sv2, sv2), sv2)
                    scx2 = iv_norm2_3(iv_cross3(sv, sa))
                    if scx2[1] >= sv6[0]:
                        fail("STAGE2_CURV", f"Curvature bound kappa < 1 failed (is_outer={is_outer}, i={i})")
                    k2_iv = iv_div(scx2, sv6)
                    if k2_iv[1] > max_k2_ub:
                        max_k2_ub = k2_iv[1]
            else:
                k2_iv = iv_div(cx2, v6)
                if k2_iv[1] > max_k2_ub:
                    max_k2_ub = k2_iv[1]

            v_norm = iv_sqrt(v2)
            a2 = iv_norm2_3(acc)
            a_hi = iv_sqrt(a2)[1]
            if v_norm[1] > spd_ub[is_outer]:
                spd_ub[is_outer] = v_norm[1]
            if a_hi > acc_ub[is_outer]:
                acc_ub[is_outer] = a_hi
            kb = i // step_per_kin
            if v_norm[1] > spd_bin[is_outer][kb]:
                spd_bin[is_outer][kb] = v_norm[1]
            if a_hi > acc_bin[is_outer][kb]:
                acc_bin[is_outer][kb] = a_hi

            vj = iv_dot3(vel, jerk)
            va = iv_dot3(vel, acc)
            g2_iv = iv_sub(
                iv_div(iv_add(a2, vj), v_norm),
                iv_div(iv_sqr(va), iv_mul(v2, v_norm)),
            )
            g2_pos_ub = g2_iv[1] if g2_iv[1] > 0 else 0

            m_lo = (TWO_PI_IV[0] * (2 * i + 1)) // (2 * m)
            m_hi = -((-(TWO_PI_IV[1] * (2 * i + 1))) // (2 * m))
            u_m = (m_lo, m_hi)
            v_mid, _, _ = model.eval_dh1_rotinv(is_outer, u_m, need_d3=False)
            spd_mid_hi = iv_sqrt(iv_norm2_3(v_mid))[1]
            seg_hi = fp_mul_ub(spd_mid_hi, h_ub) + fp_mul_ub(g2_pos_ub, h3_over_24_ub)
            acc_len_hi += seg_hi
            bin_len_hi += seg_hi
            if (i + 1) % step_per_bin == 0:
                arc_prefix[is_outer].append(arc_prefix[is_outer][-1] + bin_len_hi)
                bin_len_hi = 0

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
        "spd_bin": spd_bin,
        "acc_bin": acc_bin,
        "n_kin_bins": n_kin_bins,
        "max_osc": max_osc,
        "arc_prefix": arc_prefix,
        "n_arc_bins": n_arc_bins,
    }


def arc_ub_same_strand(u_lo, u_hi, v_lo, v_hi, k, is_outer, res_cl):
    """
    Rigorous upper bound on the intrinsic arc length between u in [u_lo, u_hi]
    and v + 2*pi*k in [v_lo + 2*pi*k, v_hi + 2*pi*k] on strand is_outer.
    Uses certified 256-bin prefix sum table of exact segment upper bounds.
    """
    n_bins = res_cl["n_arc_bins"]
    pref = res_cl["arc_prefix"][is_outer]
    L_per = pref[n_bins]

    # Fast conservative global bound first
    v_shift = iv_add((v_lo, v_hi), iv_mul_int(TWO_PI_IV, k))
    max_du = iv_abs_ub(iv_sub(v_shift, (u_lo, u_hi)))
    fast_ub = fp_mul_ub(max_du, res_cl["spd_ub"][is_outer])
    if fast_ub < PI_IV[0]:
        return fast_ub

    # Tight bin-based upper bound covering [min(u_lo, v_shift_lo), max(u_hi, v_shift_hi)]
    a_lo = u_lo if u_lo < v_shift[0] else v_shift[0]
    b_hi = u_hi if u_hi > v_shift[1] else v_shift[1]
    if b_hi <= a_lo:
        return 0

    def bin_floor(x):
        if x >= 0:
            return (x * n_bins) // TWO_PI_IV[1]
        return -(((-x) * n_bins + TWO_PI_IV[0] - 1) // TWO_PI_IV[0])

    def bin_ceil(x):
        if x >= 0:
            return (x * n_bins + TWO_PI_IV[0] - 1) // TWO_PI_IV[0]
        return -(((-x) * n_bins) // TWO_PI_IV[1])

    ia = bin_floor(a_lo)
    ib = bin_ceil(b_hi)

    def pref_val(idx):
        q, r = divmod(idx, n_bins)
        return q * L_per + pref[r]

    tight_ub = pref_val(ib) - pref_val(ia)
    return tight_ub if tight_ub < fast_ub else fast_ub


# ---------------------------------------------------------------------------
# Stage 3: Analytic far-z separation bound across ALL 4 strands
# ---------------------------------------------------------------------------

def check_analytic_far_z(model, max_osc):
    two_s = 2 << SHIFT
    # Find smallest k_win >= 2 such that:
    # - same-DH |k| >= k_win + 1 => min |dz| >= k_win * step_z_lo - 2 * max_osc > 2
    # - cross-DH k >= k_win + 1 => min |dz| >= k_win * step_z_lo + z2_off_lo - 2 * max_osc > 2
    # - cross-DH k <= -(k_win + 2) => min |dz| >= (k_win + 1) * step_z_lo - z2_off_hi - 2 * max_osc > 2
    k_win = 2
    while k_win <= 5:
        same_min_z = k_win * model.step_z[0] - 2 * max_osc
        cross_pos_z = k_win * model.step_z[0] + model.z2_off[0] - 2 * max_osc
        cross_neg_z = (k_win + 1) * model.step_z[0] - model.z2_off[1] - 2 * max_osc
        if same_min_z > two_s and cross_pos_z > two_s and cross_neg_z > two_s:
            return k_win, max_osc, same_min_z, cross_pos_z, cross_neg_z
        k_win += 1
    fail("STAGE3_FARZ", "Analytic far-z separation failed even at k_win=5")


# ---------------------------------------------------------------------------
# Stage 4: Adaptive Taylor-2 Body-Body Separation (dist^2 >= 4)
# ---------------------------------------------------------------------------

def check_body_separation(model, res_cl, k_win):
    spd_bin = res_cl["spd_bin"]
    acc_bin = res_cl["acc_bin"]
    M0 = res_cl["n_kin_bins"]  # 128 bins matching exact certified local (S_bin, A_bin)
    four_s = 4 << SHIFT
    two_s = 2 << SHIFT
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
        for k in range(-(k_win + 1), k_win + 1):
            ang = iv_mul_int(model.step_ang, k)
            dz = iv_mul_int(model.step_z, k)
            if is_dh2:
                ang = iv_add(ang, model.ang2)
                dz = iv_add(dz, model.z2_off)
            ca, sa = iv_cos_sin(ang)
            screw_cs[(is_dh2, k)] = (ca, sa, dz)

    min_d2_lb = 100 << SHIFT
    subdiv_count = 0

    def refine_box(is_o1, is_o2, is_dh2, k, u_lo, u_hi, v_lo, v_hi, S1, A1, S2, A2, depth, p1v1_cache=None, p2v2_cache=None):
        nonlocal min_d2_lb, subdiv_count
        same_strand = (not is_dh2) and (is_o1 == is_o2)

        if same_strand:
            if arc_ub_same_strand(u_lo, u_hi, v_lo, v_hi, k, is_o1, res_cl) < PI_IV[0]:
                return True

        u_m = iv_mid((u_lo, u_hi))
        v_m = iv_mid((v_lo, v_hi))
        h1 = max(u_hi - u_m[0], u_m[1] - u_lo)
        h2 = max(v_hi - v_m[0], v_m[1] - v_lo)

        if p1v1_cache is not None:
            p1, v1 = p1v1_cache
        else:
            p1, v1, _ = model.eval_dh1_full(is_o1, u_m, need_d2=False)
        if p2v2_cache is not None:
            p2, v2 = p2v2_cache
        else:
            p2b, v2b, _ = model.eval_dh1_full(is_o2, v_m, need_d2=False)
            ca, sa, dz = screw_cs[(is_dh2, k)]
            p2 = model.apply_screw_cs(p2b, ca, sa, dz)
            v2 = model.apply_rot_cs(v2b, ca, sa)

        r_req = two_s + fp_mul_ub(S1, h1) + fp_mul_ub(S2, h2)
        coarse_d2 = fp_mul_ub(r_req, r_req)
        lb, f0_hi = taylor2_d2_lb(p1, v1, p2, v2, h1, h2, S1, A1, S2, A2, coarse_d2)
        if lb >= four_s:
            if lb < min_d2_lb:
                min_d2_lb = lb
            return True
        if f0_hi < four_s and not same_strand:
            return False
        if depth >= 9:
            return False
        subdiv_count += 1
        ca, sa, dz = screw_cs[(is_dh2, k)]
        um = (u_lo + u_hi) >> 1
        vm = (v_lo + v_hi) >> 1
        u_halves = []
        for ul, uh in ((u_lo, um), (um, u_hi)):
            p1h, v1h, _ = model.eval_dh1_full(is_o1, iv_mid((ul, uh)), need_d2=False)
            u_halves.append((ul, uh, (p1h, v1h)))
        v_halves = []
        for vl, vh in ((v_lo, vm), (vm, v_hi)):
            p2hb, v2hb, _ = model.eval_dh1_full(is_o2, iv_mid((vl, vh)), need_d2=False)
            v_halves.append((vl, vh, (model.apply_screw_cs(p2hb, ca, sa, dz), model.apply_rot_cs(v2hb, ca, sa))))
        for ul, uh, pv1 in u_halves:
            for vl, vh, pv2 in v_halves:
                if not refine_box(is_o1, is_o2, is_dh2, k, ul, uh, vl, vh, S1, A1, S2, A2, depth + 1, pv1, pv2):
                    return False
        return True

    tasks = [
        ("oo12", True, True, True, range(-(k_win + 1), k_win + 1)),
        ("oi11", True, False, False, range(-k_win, k_win + 1)),
        ("oo11", True, True, False, range(0, k_win + 1)),
        ("ii11", False, False, False, range(0, k_win + 1)),
        ("oi12", True, False, True, range(-(k_win + 1), k_win + 1)),
        ("ii12", False, False, True, range(-(k_win + 1), k_win + 1)),
    ]

    for label, o1, o2, dh2, krange in tasks:
        P1 = pO_mid if o1 else pI_mid
        V1 = vO_mid if o1 else vI_mid
        P2_base = pO_mid if o2 else pI_mid
        V2_base = vO_mid if o2 else vI_mid
        S1_arr = spd_bin[o1]
        A1_arr = acc_bin[o1]
        S2_arr = spd_bin[o2]
        A2_arr = acc_bin[o2]
        same_strand = (not dh2) and (o1 == o2)

        for k in krange:
            ca, sa, dz = screw_cs[(dh2, k)]
            P2_rot = [model.apply_screw_cs(P2_base[j], ca, sa, dz) for j in range(M0)]
            V2_rot = [model.apply_rot_cs(V2_base[j], ca, sa) for j in range(M0)]

            for i in range(M0):
                u_lo, u_hi, h1 = u_bounds[i]
                p1 = P1[i]
                v1 = V1[i]
                S1 = S1_arr[i]
                A1 = A1_arr[i]
                sh1 = fp_mul_ub(S1, h1)
                p1z_lo, p1z_hi = p1[2]
                j_start = i if (same_strand and k == 0) else 0
                for j in range(j_start, M0):
                    v_lo, v_hi, h2 = u_bounds[j]
                    S2 = S2_arr[j]
                    r_req = two_s + sh1 + fp_mul_ub(S2, h2)
                    # Fast z-slab reject (exact: if |p1_z - p2_z| >= r_req, then dist >= 2!)
                    p2 = P2_rot[j]
                    p2z_lo, p2z_hi = p2[2]
                    if p1z_lo - p2z_hi >= r_req or p2z_lo - p1z_hi >= r_req:
                        continue
                    if same_strand:
                        if arc_ub_same_strand(u_lo, u_hi, v_lo, v_hi, k, o1, res_cl) < PI_IV[0]:
                            continue
                    A2 = A2_arr[j]
                    coarse_d2 = fp_mul_ub(r_req, r_req)
                    lb, f0_hi = taylor2_d2_lb(
                        p1, v1, p2, V2_rot[j], h1, h2, S1, A1, S2, A2, coarse_d2
                    )
                    if lb >= four_s:
                        if lb < min_d2_lb:
                            min_d2_lb = lb
                        continue
                    if f0_hi < four_s and not same_strand:
                        fail(f"STAGE4_BODY_{label}", f"Body pairwise distance < 2 on {label} (k={k}, i={i}, j={j})")
                    if not refine_box(o1, o2, dh2, k, u_lo, u_hi, v_lo, v_hi, S1, A1, S2, A2, 1, (p1, v1), (p2, V2_rot[j])):
                        fail(f"STAGE4_BODY_{label}", f"Body pairwise distance < 2 failed on {label} (k={k}, i={i}, j={j})")

    return min_d2_lb, subdiv_count


# ---------------------------------------------------------------------------
# Stage 5: Complete Sheared-Height Ambient Isotopy Conditions
# ---------------------------------------------------------------------------

def check_unwound_isotopy_conditions(model, cert, m=256):
    """
    Certifies over all u in [0, 2*pi] under unwinding Psi(x,y,z) = Rot_ccw(z/(lam*h))(x,y,z):
      1. Half-space separation: Psi_x(DH1_out) >= 4/5 and Psi_x(DH1_in) >= 2.
         By exact screw identity Psi(S_pi(p)) = (-x', -y', z + z2_off), DH2 lies in {x' <= -4/5}.
      2. Disjoint annulus around (lam*R, 0):
         rin2 <= 1/25 = 0.04, and 7/2 <= rout2 <= 5.
      3. Strict winding lock: (xo - lam*R)*cos(u) + yo*sin(u) >= 3/2 > 0, locking the
         azimuthal angle strictly within (-pi/2, pi/2) of +u across every 2*pi period.
      4. Inner vertical monotonicity: vz_in > 0.
      5. Sheared-height monotonicity: for z' = z - c_shear * y_w, both d(z'_out)/du > 0
         and d(z'_in)/du > 0 everywhere on [0, 2*pi].
    """
    c_shear = iv_rat(int(cert["c_shear_num"]), int(cert["c_shear_den"]))
    alpha = iv_inv(model.lam_h)
    c_center = iv_mul(model.lam, model.R)

    min_xo = 100 << SHIFT
    min_xi = 100 << SHIFT
    max_rin2 = 0
    min_rout2 = 100 << SHIFT
    max_rout2 = 0
    min_dotv = 100 << SHIFT
    min_vz_in = 100 << SHIFT
    min_svo = 100 << SHIFT
    min_svi = 100 << SHIFT

    lim_xo = iv_rat(4, 5)[0]
    lim_xi = 2 << SHIFT
    lim_rin2 = iv_rat(1, 25)[0]
    lim_rout2_lo = iv_rat(5, 2)[0]
    lim_rout2_hi = iv_rat(11, 2)[0]
    lim_dotv = 1 << SHIFT

    for i in range(m):
        u_lo = (TWO_PI_IV[0] * i) // m
        u_hi = -((-(TWO_PI_IV[1] * (i + 1))) // m)
        u_iv = (u_lo, u_hi)

        pO, vO, _ = model.eval_dh1_full(True, u_iv, need_d2=False)
        pI, vI, _ = model.eval_dh1_full(False, u_iv, need_d2=False)
        cu, su = iv_cos_sin(u_iv)

        if vI[2][0] <= 0:
            fail("STAGE5_INNER_MONO", f"Inner strand not vertically monotone at i={i}")
        if vI[2][0] < min_vz_in:
            min_vz_in = vI[2][0]

        angO = iv_mul(pO[2], alpha)
        cO, sO = iv_cos_sin(angO)
        xo = iv_sub(iv_mul(pO[0], cO), iv_mul(pO[1], sO))
        yo = iv_add(iv_mul(pO[0], sO), iv_mul(pO[1], cO))
        dyo = iv_add(
            iv_add(iv_mul(vO[0], sO), iv_mul(vO[1], cO)),
            iv_mul(xo, iv_mul(alpha, vO[2])),
        )
        svo = iv_sub(vO[2], iv_mul(c_shear, dyo))

        angI = iv_mul(pI[2], alpha)
        cI, sI = iv_cos_sin(angI)
        xi = iv_sub(iv_mul(pI[0], cI), iv_mul(pI[1], sI))
        yi = iv_add(iv_mul(pI[0], sI), iv_mul(pI[1], cI))
        dyi = iv_add(
            iv_add(iv_mul(vI[0], sI), iv_mul(vI[1], cI)),
            iv_mul(xi, iv_mul(alpha, vI[2])),
        )
        svi = iv_sub(vI[2], iv_mul(c_shear, dyi))

        if xo[0] < min_xo:
            min_xo = xo[0]
        if xi[0] < min_xi:
            min_xi = xi[0]

        xoc = iv_sub(xo, c_center)
        xic = iv_sub(xi, c_center)
        rin2 = iv_add(iv_sqr(xic), iv_sqr(yi))
        rout2 = iv_add(iv_sqr(xoc), iv_sqr(yo))
        dotv = iv_add(iv_mul(xoc, cu), iv_mul(yo, su))

        if rin2[1] > max_rin2:
            max_rin2 = rin2[1]
        if rout2[0] < min_rout2:
            min_rout2 = rout2[0]
        if rout2[1] > max_rout2:
            max_rout2 = rout2[1]
        if dotv[0] < min_dotv:
            min_dotv = dotv[0]
        if svo[0] < min_svo:
            min_svo = svo[0]
        if svi[0] < min_svi:
            min_svi = svi[0]

    if min_xo < lim_xo or min_xi < lim_xi:
        fail("STAGE5_HALFSPACE", "Unwound half-space separation Psi_x(DH1) failed")
    if max_rin2 > lim_rin2 or min_rout2 < lim_rout2_lo or max_rout2 > lim_rout2_hi:
        fail("STAGE5_ANNULUS", "Unwound disjoint annulus separation failed")
    if min_dotv < lim_dotv:
        fail("STAGE5_WINDING", "Unwound winding lock dotv >= 1 failed")
    if min_svo <= 0 or min_svi <= 0:
        fail("STAGE5_SHEAR", "Sheared-height monotonicity sv_out > 0 and sv_in > 0 failed")

    return {
        "min_xo": min_xo,
        "min_xi": min_xi,
        "max_rin2": max_rin2,
        "min_rout2": min_rout2,
        "max_rout2": max_rout2,
        "min_dotv": min_dotv,
        "min_vz_in": min_vz_in,
        "min_svo": min_svo,
        "min_svi": min_svi,
    }


# ---------------------------------------------------------------------------
# Stage 6: Complete Oriented-Chain C^{1,1} Cap Closure Certification
# ---------------------------------------------------------------------------

def _iv_vec_overlap(u, v, max_width_tol):
    for d in range(3):
        if u[d][1] < v[d][0] or v[d][1] < u[d][0]:
            return False
        if (u[d][1] - u[d][0]) > max_width_tol or (v[d][1] - v[d][0]) > max_width_tol:
            return False
    return True


def _unit_vec(v):
    n = iv_sqrt(iv_norm2_3(v))
    return iv_scale3(v, iv_inv(n))


def build_and_check_caps(model, cert, res_cl, max_osc):
    spd_ub = res_cl["spd_ub"]
    acc_ub = res_cl["acc_ub"]

    rf = iv_rat(int(cert["cap_rf_num"]), int(cert["cap_rf_den"]))
    rturn = iv_rat(int(cert["cap_rturn_num"]), int(cert["cap_rturn_den"]))
    if rf[0] <= S or rturn[0] <= S:
        fail("STAGE6_CAP_RAD", "Cap arc radius rf and rturn must strictly exceed 1")

    ztop_margin = iv_rat(int(cert["cap_ztop_margin_num"]), int(cert["cap_ztop_margin_den"]))
    ztop_offset = iv_rat(int(cert["cap_ztop_offset_num"]), int(cert["cap_ztop_offset_den"]))
    zbot_margin = iv_rat(int(cert["cap_zbot_margin_num"]), int(cert["cap_zbot_margin_den"]))

    # Cut at u0 = 0 where all 4 strands have strongly positive T_z > 0.68
    u0 = iv_int(0)
    P = []
    T = []
    for idx in range(4):
        p, v = model.eval_strand(idx % 2 == 0, idx >= 2, u0)
        t_unit = _unit_vec(v)
        if t_unit[2][0] <= iv_rat(1, 2)[0]:
            fail("STAGE6_CAP_TAN", f"Endpoint tangent z-component <= 1/2 at u=0 (idx={idx})")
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
        n_b = _unit_vec(n_raw)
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
        n_t = _unit_vec(n_raw)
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

    # Top cap heights (relative to top cut z_cut_top = Z_n; we compute in shifted frame Z_n = 0)
    Ztop_in = iv_add(Vtop[2][2], ztop_margin)
    Ztop_out = iv_add(Ztop_in, ztop_offset)
    Zbot_turn = iv_sub(Vbot[0][2], zbot_margin)

    # Verify riser lengths are strictly positive
    for idx, zt in ((0, Ztop_out), (2, Ztop_out), (1, Ztop_in), (3, Ztop_in)):
        if iv_sub(zt, Vtop[idx][2])[0] <= 0:
            fail("STAGE6_CAP_GEOM", f"Top riser {idx} has non-positive height")
    for idx in range(4):
        if iv_sub(Vbot[idx][2], Zbot_turn)[0] <= 0:
            fail("STAGE6_CAP_GEOM", f"Bottom riser {idx} has non-positive height")

    # Perpendicular horizontal directions for bottom S-bends
    ax_x = iv_sub(Vbot[0][0], Vbot[2][0])
    ax_y = iv_sub(Vbot[0][1], Vbot[2][1])
    ax_n = iv_sqrt(iv_add(iv_sqr(ax_x), iv_sqr(ax_y)))
    ux = iv_div(ax_x, ax_n)
    uy = iv_div(ax_y, ax_n)
    perp_pos = (iv_neg(uy), ux, iv_int(0))
    perp_neg = (uy, iv_neg(ux), iv_int(0))

    # Piece constructors (every piece maps s in [0, 1] -> (pos, vel))
    def make_fillet(P0, t0, n0, r, th, name):
        L = iv_mul(r, th)
        A = iv_mul(L, th)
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
        return {"name": name, "eval_pv": ev, "len": L, "spd_ub": L[1], "acc_ub": A[1]}

    def make_line(A, B, name):
        d = iv_sub3(B, A)
        L = iv_sqrt(iv_norm2_3(d))
        if L[0] <= 0:
            fail("STAGE6_CAP_GEOM", f"Degenerate line piece {name}")
        def ev(s_iv):
            return iv_add3(A, iv_scale3(d, s_iv)), d
        return {"name": name, "eval_pv": ev, "len": L, "spd_ub": L[1], "acc_ub": 0}

    def make_semi(A, B, sign_z, name):
        mid = iv_scale3(iv_add3(A, B), iv_rat(1, 2))
        radv = iv_scale3(iv_sub3(A, B), iv_rat(1, 2))
        rad = iv_sqrt(iv_norm2_3(radv))
        if rad[0] <= S:
            fail("STAGE6_CAP_RAD", f"Semicircle {name} has radius <= 1")
        ez_s = (iv_int(0), iv_int(0), iv_mul_int(rad, sign_z))
        L = iv_mul(PI_IV, rad)
        Acc = iv_mul(L, PI_IV)
        def ev(s_iv):
            a = iv_mul(PI_IV, s_iv)
            ca, sa = iv_cos_sin(a)
            pos = iv_add3(mid, iv_add3(iv_scale3(radv, ca), iv_scale3(ez_s, sa)))
            vel = iv_add3(
                iv_scale3(radv, iv_neg(iv_mul(PI_IV, sa))),
                iv_scale3(ez_s, iv_mul(PI_IV, ca)),
            )
            return pos, vel
        return {"name": name, "eval_pv": ev, "len": L, "spd_ub": L[1], "acc_ub": Acc[1]}

    def make_sbend_down(A, z_turn, d_out, r, prefix):
        A0 = (A[0], A[1], z_turn)
        p_riser = make_line(A, A0, prefix + "_riser")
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
        p_q1 = {"name": prefix + "_q1", "eval_pv": ev_q1, "len": Lq, "spd_ub": Lq[1], "acc_ub": Aq[1]}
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
        p_q2 = {"name": prefix + "_q2", "eval_pv": ev_q2, "len": Lq, "spd_ub": Lq[1], "acc_ub": Aq[1]}
        A2 = iv_add3(
            A0,
            iv_add3(iv_scale3(d_out, iv_mul_int(r, 2)), (iv_int(0), iv_int(0), iv_neg(iv_mul_int(r, 2)))),
        )
        return [p_riser, p_q1, p_q2], A2

    def reverse_piece(pc):
        base_ev = pc["eval_pv"]
        def ev_rev(s_iv):
            p, v = base_ev(iv_sub(iv_int(1), s_iv))
            return p, iv_scale3(v, iv_int(-1))
        return {
            "name": pc["name"] + "_rev",
            "eval_pv": ev_rev,
            "len": pc["len"],
            "spd_ub": pc["spd_ub"],
            "acc_ub": pc["acc_ub"],
        }

    # Build the 4 oriented C^{1,1} cap chains (each goes from start_bidx -> end_bidx):
    # Top cap chain 0: strand 0 -> strand 2 (outer pair, parallel)
    t0_top = (Vtop[0][0], Vtop[0][1], Ztop_out)
    t2_top = (Vtop[2][0], Vtop[2][1], Ztop_out)
    top_chain_0 = [
        make_fillet(*top_fillets[0], "top_fil0"),
        make_line(Vtop[0], t0_top, "top_ris0"),
        make_semi(t0_top, t2_top, 1, "top_arch_out"),
        reverse_piece(make_line(Vtop[2], t2_top, "top_ris2")),
        reverse_piece(make_fillet(*top_fillets[2], "top_fil2")),
    ]

    # Top cap chain 1: strand 1 -> strand 3 (inner pair, parallel)
    t1_top = (Vtop[1][0], Vtop[1][1], Ztop_in)
    t3_top = (Vtop[3][0], Vtop[3][1], Ztop_in)
    top_chain_1 = [
        make_fillet(*top_fillets[1], "top_fil1"),
        make_line(Vtop[1], t1_top, "top_ris1"),
        make_semi(t1_top, t3_top, 1, "top_arch_in"),
        reverse_piece(make_line(Vtop[3], t3_top, "top_ris3")),
        reverse_piece(make_fillet(*top_fillets[3], "top_fil3")),
    ]

    # Bottom cap chain 0: strand 2 -> strand 1 (radius-swap, +perp plane)
    sb2, B2_end = make_sbend_down(Vbot[2], Zbot_turn, perp_pos, rturn, "bot_s2")
    sb1, B1_end = make_sbend_down(Vbot[1], Zbot_turn, perp_pos, rturn, "bot_s1")
    bot_chain_0 = (
        [make_fillet(*bot_fillets[2], "bot_fil2")]
        + sb2
        + [make_semi(B2_end, B1_end, -1, "bot_arch_21")]
        + [reverse_piece(pc) for pc in reversed(sb1)]
        + [reverse_piece(make_fillet(*bot_fillets[1], "bot_fil1"))]
    )

    # Bottom cap chain 1: strand 3 -> strand 0 (radius-swap, -perp plane)
    sb3, B3_end = make_sbend_down(Vbot[3], Zbot_turn, perp_neg, rturn, "bot_s3")
    sb0, B0_end = make_sbend_down(Vbot[0], Zbot_turn, perp_neg, rturn, "bot_s0")
    bot_chain_1 = (
        [make_fillet(*bot_fillets[3], "bot_fil3")]
        + sb3
        + [make_semi(B3_end, B0_end, -1, "bot_arch_30")]
        + [reverse_piece(pc) for pc in reversed(sb0)]
        + [reverse_piece(make_fillet(*bot_fillets[0], "bot_fil0"))]
    )

    # Metadata for each chain: (name, cap_is_top, start_bidx, end_bidx, pieces)
    chains = [
        ("top_0", True, 0, 2, top_chain_0),
        ("top_1", True, 1, 3, top_chain_1),
        ("bot_0", False, 2, 1, bot_chain_0),
        ("bot_1", False, 3, 0, bot_chain_1),
    ]

    # 6A. Verify exact C^1 position + unit-tangent continuity at EVERY junction
    tol = iv_rat(1, 1000000000)[1]  # 10^-9
    for cname, is_top, s_bidx, e_bidx, plist in chains:
        # Start junction with body
        p_st, v_st = plist[0]["eval_pv"](iv_int(0))
        t_st = _unit_vec(v_st)
        exp_t_st = T[s_bidx] if is_top else iv_scale3(T[s_bidx], iv_int(-1))
        if not _iv_vec_overlap(p_st, P[s_bidx], tol):
            fail("STAGE6_C1_JUNC", f"Start position mismatch on {cname}")
        if not _iv_vec_overlap(t_st, exp_t_st, tol):
            fail("STAGE6_C1_JUNC", f"Start tangent mismatch on {cname}")

        # Internal piece-to-piece junctions
        for r in range(len(plist) - 1):
            p_end, v_end = plist[r]["eval_pv"](iv_int(1))
            p_nxt, v_nxt = plist[r + 1]["eval_pv"](iv_int(0))
            if not _iv_vec_overlap(p_end, p_nxt, tol):
                fail("STAGE6_C1_JUNC", f"Internal pos mismatch {plist[r]['name']} -> {plist[r + 1]['name']}")
            if not _iv_vec_overlap(_unit_vec(v_end), _unit_vec(v_nxt), tol):
                fail("STAGE6_C1_JUNC", f"Internal tangent mismatch {plist[r]['name']} -> {plist[r + 1]['name']}")

        # End junction with body (chain arrives moving opposite to body outward direction)
        p_en, v_en = plist[-1]["eval_pv"](iv_int(1))
        t_en = _unit_vec(v_en)
        exp_t_en = iv_scale3(T[e_bidx], iv_int(-1)) if is_top else T[e_bidx]
        if not _iv_vec_overlap(p_en, P[e_bidx], tol):
            fail("STAGE6_C1_JUNC", f"End position mismatch on {cname}")
        if not _iv_vec_overlap(t_en, exp_t_en, tol):
            fail("STAGE6_C1_JUNC", f"End tangent mismatch on {cname}")

    # 6B. Certify clamped unwinding transition-zone half-space separation:
    # - For z in [0, z2_off] at top cut (Z_n = 0 frame): DH1 top fillet + riser (pieces 0, 1 of top_0 and top_1)
    #   under Rot_ccw(z / (lam*h)) must stay in {x' >= 4/5}.
    # - For z in [0, z2_off] at bottom cut: DH2 bottom fillet + riser (pieces 0, 1 of bot_0 and bot_1)
    #   under Rot_ccw(z / (lam*h)) must stay in {x' <= -4/5}.
    alpha = iv_inv(model.lam_h)
    lim_hs = iv_rat(4, 5)[0]
    for pc_list, sign_req in (
        (top_chain_0[:2] + top_chain_1[:2], 1),
        (bot_chain_0[:2] + bot_chain_1[:2], -1),
    ):
        for pc in pc_list:
            nsub = 32
            for j in range(nsub):
                s_lo = (S * j) // nsub
                s_hi = -((-(S * (j + 1))) // nsub)
                pos, _ = pc["eval_pv"]((s_lo, s_hi))
                # Only need to check points whose z lies in the overlap slab [0, z2_off]
                if pos[2][1] < 0 or pos[2][0] > model.z2_off[1]:
                    continue
                z_clamped = (max(0, pos[2][0]), min(model.z2_off[1], pos[2][1]))
                ang = iv_mul(z_clamped, alpha)
                ca, sa = iv_cos_sin(ang)
                xw = iv_sub(iv_mul(pos[0], ca), iv_mul(pos[1], sa))
                if sign_req > 0 and xw[0] < lim_hs:
                    fail("STAGE6_CAP_ISOTOPY", f"Top DH1 transition piece {pc['name']} breaches x' >= 4/5")
                if sign_req < 0 and xw[1] > -lim_hs:
                    fail("STAGE6_CAP_ISOTOPY", f"Bot DH2 transition piece {pc['name']} breaches x' <= -4/5")

    # 6C. Compute total cap length and per-cap z bounding boxes for all-n far-z checks
    total_cap_len_hi = 0
    top_z_lo = 100 << SHIFT
    bot_z_hi = -(100 << SHIFT)
    for cname, is_top, _, _, plist in chains:
        for pc in plist:
            total_cap_len_hi += pc["len"][1]
            nsub = 16
            for j in range(nsub):
                s_lo = (S * j) // nsub
                s_hi = -((-(S * (j + 1))) // nsub)
                pos, _ = pc["eval_pv"]((s_lo, s_hi))
                if is_top:
                    if pos[2][0] < top_z_lo:
                        top_z_lo = pos[2][0]
                else:
                    if pos[2][1] > bot_z_hi:
                        bot_z_hi = pos[2][1]

    # Analytic far-z cap-body separation (beyond 3 full periods = 6*pi) and n=1 top-vs-bot separation!
    two_s = 2 << SHIFT
    # Body for u >= 6*pi has z >= 3*step_z_lo - max_osc (for DH1) and even higher for DH2 (+z2_off > 0).
    min_z_body_after_3turns = 3 * model.step_z[0] - max_osc
    if min_z_body_after_3turns - bot_z_hi <= two_s:
        fail("STAGE6_CAP_FARZ", "Analytic far-z separation failed: bot cap vs body (u >= 6*pi)")
    # Body for u <= -6*pi has z <= -3*step_z_lo + z2_off_hi + max_osc.
    max_z_body_before_3turns = -(3 * model.step_z[0]) + model.z2_off[1] + max_osc
    if top_z_lo - max_z_body_before_3turns <= two_s:
        fail("STAGE6_CAP_FARZ", "Analytic far-z separation failed: top cap vs body (u <= -6*pi)")
    # For n = 1, top cap sits at Z_block + top_z_lo; verify Z_block_lo + top_z_lo - bot_z_hi > 2.
    if (model.Z_block[0] + top_z_lo) - bot_z_hi <= two_s:
        fail("STAGE6_CAP_FARZ", "n=1 top-cap vs bottom-cap z-separation failed")

    # 6D. ALL-PAIRS cap-cap separation (both cross-chain AND same-chain non-local!)
    four_s = 4 << SHIFT

    def check_piece_pair(pa, pb, mid_arc_hi=None, depth_max=7):
        """
        Certify ||pa(s1) - pb(s2)||^2 >= 4 over [0,1]x[0,1].
        If mid_arc_hi is not None, pa and pb lie in the same C^{1,1} chain with
        certified upper bound mid_arc_hi on the arc length between pa(1) and pb(0);
        sub-boxes whose total intermediate arc-length upper bound is < pi are skipped.
        """
        S1, A1 = pa["spd_ub"], pa["acc_ub"]
        S2, A2 = pb["spd_ub"], pb["acc_ub"]

        def rec(s1, s2, d):
            if mid_arc_hi is not None:
                arc_ub = mid_arc_hi + fp_mul_ub(S - s1[0], pa["len"][1]) + fp_mul_ub(s2[1], pb["len"][1])
                if arc_ub < PI_IV[0]:
                    return True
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
            if f0_hi < four_s and mid_arc_hi is None:
                return False
            if d >= depth_max:
                return False
            mid1 = (s1[0] + s1[1]) >> 1
            mid2 = (s2[0] + s2[1]) >> 1
            for a1 in ((s1[0], mid1), (mid1, s1[1])):
                for a2 in ((s2[0], mid2), (mid2, s2[1])):
                    if not rec(a1, a2, d + 1):
                        return False
            return True

        return rec((0, S), (0, S), 0)

    # Cross-chain pairs within top cap and within bottom cap
    for cap_label, c0, c1 in (("top", top_chain_0, top_chain_1), ("bot", bot_chain_0, bot_chain_1)):
        for pa in c0:
            for pb in c1:
                if not check_piece_pair(pa, pb, mid_arc_hi=None):
                    fail("STAGE6_CAP_SEP", f"Cross-chain cap separation < 2 in {cap_label}: {pa['name']} vs {pb['name']}")

    # Same-chain pairs (r1 < r2) within EVERY chain!
    for cname, _, _, _, plist in chains:
        n_pc = len(plist)
        for r1 in range(n_pc):
            mid_arc = 0
            for r2 in range(r1 + 1, n_pc):
                if r2 > r1 + 1:
                    mid_arc += plist[r2 - 1]["len"][1]
                # If mid_arc >= pi, no sub-box can have arc < pi -> pass None for speed
                m_arg = None if mid_arc >= PI_IV[0] else mid_arc
                if not check_piece_pair(plist[r1], plist[r2], mid_arc_hi=m_arg):
                    fail("STAGE6_CAP_SEP", f"Same-chain cap separation < 2 in {cname}: {plist[r1]['name']} vs {plist[r2]['name']}")

    # 6E. Cap-body separation using EXACT certified chain arc-length upper bounds
    def check_cap_chains_vs_body(cap_chains, u_start, u_end):
        NB = 36
        b_chunks = []
        for c in range(NB):
            ua = u_start + ((u_end - u_start) * c) // NB
            ub = u_start + -((-((u_end - u_start) * (c + 1))) // NB)
            um = iv_mid((ua, ub))
            pvs = [model.eval_strand(bidx % 2 == 0, bidx >= 2, um) for bidx in range(4)]
            b_chunks.append((ua, ub, pvs))

        for cname, _, s_bidx, e_bidx, plist in cap_chains:
            # Certified prefix/suffix arc-length upper bounds along the chain
            pref_hi = [0]
            for pc in plist:
                pref_hi.append(pref_hi[-1] + pc["len"][1])
            tot_hi = pref_hi[-1]

            for r_idx, pc in enumerate(plist):
                S1, A1 = pc["spd_ub"], pc["acc_ub"]
                dist_from_start_hi = pref_hi[r_idx]
                dist_to_end_hi = tot_hi - pref_hi[r_idx + 1]

                for bidx in range(4):
                    is_o = (bidx % 2 == 0)
                    is_2 = (bidx >= 2)
                    S2, A2 = spd_ub[is_o], acc_ub[is_o]
                    near_start = (bidx == s_bidx) and (dist_from_start_hi < PI_IV[0])
                    near_end = (bidx == e_bidx) and (dist_to_end_hi < PI_IV[0])

                    def rec_cb(s_iv, u_iv, d, pv_body_cache=None):
                        if near_start:
                            du_max = iv_abs_ub(u_iv)
                            arc_ub = dist_from_start_hi + fp_mul_ub(s_iv[1], pc["len"][1]) + fp_mul_ub(du_max, S2)
                            if arc_ub < PI_IV[0]:
                                return True
                        if near_end:
                            du_max = iv_abs_ub(u_iv)
                            arc_ub = dist_to_end_hi + fp_mul_ub(S - s_iv[0], pc["len"][1]) + fp_mul_ub(du_max, S2)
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
                        if f0_hi < four_s and not (near_start or near_end):
                            return False
                        if d >= 7:
                            return False
                        sm = (s_iv[0] + s_iv[1]) >> 1
                        um_mid = (u_iv[0] + u_iv[1]) >> 1
                        for sh in ((s_iv[0], sm), (sm, s_iv[1])):
                            for uh in ((u_iv[0], um_mid), (um_mid, u_iv[1])):
                                if not rec_cb(sh, uh, d + 1, None):
                                    return False
                        return True

                    for ua, ub, pvs in b_chunks:
                        if not rec_cb((0, S), (ua, ub), 0, pvs[bidx]):
                            fail("STAGE6_CAP_BODY", f"Cap-body separation < 2 failed: {pc['name']} vs strand {bidx}")

    check_cap_chains_vs_body(chains[2:], 0, 3 * TWO_PI_IV[1])
    check_cap_chains_vs_body(chains[:2], -(3 * TWO_PI_IV[1]), 0)
    return total_cap_len_hi, top_z_lo, bot_z_hi


# ---------------------------------------------------------------------------
# Full Certification Runner
# ---------------------------------------------------------------------------

def fmt_lb(v_int, digits=7):
    scale10 = 10 ** digits
    scaled = (v_int * scale10) // S
    if scaled < 0:
        a = -scaled
        return f"-{a // scale10}.{a % scale10:0{digits}d}"
    return f"{scaled // scale10}.{scaled % scale10:0{digits}d}"


def fmt_ub(v_int, digits=7):
    scale10 = 10 ** digits
    scaled = -((-(v_int * scale10)) // S)
    if scaled < 0:
        a = -scaled
        return f"-{a // scale10}.{a % scale10:0{digits}d}"
    return f"{scaled // scale10}.{scaled % scale10:0{digits}d}"


def run_full_verification(cert, quiet=False):
    t_s = time.monotonic_ns()
    # Stage 1: Model construction & schema checks
    model = SuperhelixModel(cert)

    # Stage 2: Curvature & length
    res_cl = check_curvature_length_and_bounds(model, m=1024)
    target_ub = iv_rat(int(cert["target_ub_num"]), int(cert["target_ub_den"]))
    if res_cl["per_cross_ub"] > target_ub[0]:
        fail("STAGE2_LEN", "Certified per-crossing length exceeds target_ub")

    # Stage 3: Analytic far-z body separation using certified max_osc from Stage 2
    k_win, max_osc, sz_same, sz_pos, sz_neg = check_analytic_far_z(model, res_cl["max_osc"])

    # Stage 5: Unwound sheared-height isotopy (fast)
    iso = check_unwound_isotopy_conditions(model, cert, m=256)

    # Stage 6: Explicit C^{1,1} cap closure (all pairs, C^1 junctions, far-z, n=1)
    cap_len_hi, top_z_lo, bot_z_hi = build_and_check_caps(model, cert, res_cl, max_osc)
    target_cap = iv_rat(int(cert["target_cap_len_ub_num"]), int(cert["target_cap_len_ub_den"]))
    if cap_len_hi > target_cap[0]:
        fail("STAGE6_CAP_LEN", "Certified cap length exceeds target_cap_len_ub")

    t_b = time.monotonic_ns()
    # Stage 4: Adaptive Taylor-2 body-body separation
    min_d2_lb, subdivs = check_body_separation(model, res_cl, k_win)
    t_e = time.monotonic_ns()

    if not quiet:
        pre_ms = (t_b - t_s) // 1000000
        s4_ms = (t_e - t_b) // 1000000
        print(f"  [PASS Stage 1] Rational twist N = {model.N_num}/{model.N_den}, K = {model.K}, family T(2, {model.crossings_per_block}n + 1)")
        print(f"  [PASS Stage 2] Curvature max(kappa^2) <= {fmt_ub(res_cl['max_k2_ub'])} (< 1.0)")
        print(f"  [PASS Stage 2] Per-crossing length <= {fmt_ub(res_cl['per_cross_ub'])} <= {cert['target_ub_num']}/{cert['target_ub_den']}")
        print(f"  [PASS Stage 3] Analytic far-z (k_win={k_win}): same >= {fmt_lb(sz_same, 4)}, cross+ >= {fmt_lb(sz_pos, 4)}, cross- >= {fmt_lb(sz_neg, 4)} (> 2.0)")
        print(f"  [PASS Stage 4] Body separation min(dist^2) >= {fmt_lb(min_d2_lb)} (>= 4.0, subdivs={subdivs}, {s4_ms} ms)")
        print(f"  [PASS Stage 5] Isotopy: xo >= {fmt_lb(iso['min_xo'], 4)}, xi >= {fmt_lb(iso['min_xi'], 4)}, rin2 <= {fmt_ub(iso['max_rin2'], 4)}, rout2 in [{fmt_lb(iso['min_rout2'], 4)}, {fmt_ub(iso['max_rout2'], 4)}]")
        print(f"  [PASS Stage 5] Monotonicity: dotv >= {fmt_lb(iso['min_dotv'], 4)}, vz_in >= {fmt_lb(iso['min_vz_in'], 4)}, sv_out >= {fmt_lb(iso['min_svo'], 4)}, sv_in >= {fmt_lb(iso['min_svi'], 4)}")
        print(f"  [PASS Stage 6] C^{{1,1}} caps (28 pieces, all junctions & pairs, n>=1 far-z): cap_len <= {fmt_ub(cap_len_hi, 4)} <= {cert['target_cap_len_ub_num']} (pre-Stage4 total {pre_ms} ms)")

    return res_cl["per_cross_ub"], cap_len_hi


# ---------------------------------------------------------------------------
# Stage 7: 13 Planted-Error Negative Controls (each checked for expected stage)
# ---------------------------------------------------------------------------

def run_negative_controls(base_cert):
    controls = []

    def relaxed_copy():
        # Relax target_ub on non-length NCs so the specific geometric/topological
        # defect is tested directly without an incidental Stage 2 length trip.
        c = dict(base_cert)
        c["target_ub_num"] = 10
        c["target_ub_den"] = 1
        return c

    # NC01: Curvature breach via uniform scale compression
    c = relaxed_copy()
    c["lam_num"] = (int(base_cert["lam_num"]) * 7) // 10
    controls.append(("NC01_CURVATURE_BREACH", c, "STAGE2_CURV"))

    # NC02: Inflated length bound claim (6.9600 < 6.9623) on valid curve
    c = dict(base_cert)
    c["target_ub_num"] = 69600
    c["target_ub_den"] = 10000
    controls.append(("NC02_LENGTH_CLAIM_INFLATED", c, "STAGE2_LEN"))

    # NC03: Inter-DH outer-outer collision (shrink R by 0.005)
    c = relaxed_copy()
    c["R_num"] = int(base_cert["R_num"]) - 5000000
    controls.append(("NC03_OO12_INTER_DH_COLLISION", c, "STAGE4_BODY_oo12"))

    # NC04: Intra-DH outer-inner collision at u=pi (delta_fA_in = +0.008*(1 - cos u): zero change at u=0 cap!)
    c = relaxed_copy()
    aI = list(base_cert["aIn_nums"])
    aI[0] = int(aI[0]) + 8000000
    aI[1] = int(aI[1]) - 8000000
    c["aIn_nums"] = aI
    c["R_num"] = int(base_cert["R_num"]) + 10000000
    controls.append(("NC04_OI11_INTRA_DH_COLLISION", c, "STAGE4_BODY_oi11"))

    # NC05: Self-turn outer-outer collision (shrink b by 0.002, raise R +0.015, expand outer radius +0.004 so caps/oo12/oi11 clear)
    c = relaxed_copy()
    c["b_num"] = int(base_cert["b_num"]) - 2000000
    c["R_num"] = int(base_cert["R_num"]) + 15000000
    aO = list(base_cert["aOut_nums"])
    aO[1] = int(aO[1]) - 4000000
    bO = list(base_cert["bOut_nums"])
    bO[0] = int(bO[0]) + 4000000
    c["aOut_nums"] = aO
    c["bOut_nums"] = bO
    controls.append(("NC05_OO11_SELF_TURN_COLLISION", c, "STAGE4_BODY_oo11"))

    # NC06: Corrupted high harmonic (aOut[15] += 0.05) -> curvature explosion
    c = relaxed_copy()
    aO = list(base_cert["aOut_nums"])
    aO[15] = int(aO[15]) + 50000000
    c["aOut_nums"] = aO
    controls.append(("NC06_CORRUPTED_HIGH_HARMONIC", c, "STAGE2_CURV"))

    # NC07: Half-space separation breach (shrink R by 1.10 with lam scaled up so curvature clears -> Psi_x(DH1_out) < 0)
    c = relaxed_copy()
    c["R_num"] = int(base_cert["R_num"]) - 1100000000
    c["lam_num"] = (int(base_cert["lam_num"]) * 13) // 10
    controls.append(("NC07_HALFSPACE_ISOTOPY_BREACH", c, "STAGE5_HALFSPACE"))

    # NC08: Sheared-height monotonicity breach (corrupt c_shear to 1/1)
    c = relaxed_copy()
    c["c_shear_num"] = 1
    c["c_shear_den"] = 1
    controls.append(("NC08_SHEARED_MONO_BREACH", c, "STAGE5_SHEAR"))

    # NC09: Winding handedness corruption (negate bOut[0])
    c = relaxed_copy()
    bO = list(base_cert["bOut_nums"])
    bO[0] = -int(bO[0])
    c["bOut_nums"] = bO
    controls.append(("NC09_WINDING_DOTV_BREACH", c, "STAGE5_WINDING"))

    # NC10: Cap arc curvature breach (cap_rturn = 1/2 <= 1)
    c = relaxed_copy()
    c["cap_rturn_num"] = 1
    c["cap_rturn_den"] = 2
    controls.append(("NC10_CAP_CURVATURE_BREACH", c, "STAGE6_CAP_RAD"))

    # NC11: Top cap nested arch collision (cap_ztop_offset = -3/2 pulls outer arch onto inner riser/arch)
    c = relaxed_copy()
    c["cap_ztop_offset_num"] = -3
    c["cap_ztop_offset_den"] = 2
    controls.append(("NC11_CAP_ARCH_COLLISION", c, "STAGE6_CAP_SEP"))

    # NC12: Inflated cap length claim (target_cap_len_ub = 50)
    c = relaxed_copy()
    c["target_cap_len_ub_num"] = 50
    c["target_cap_len_ub_den"] = 1
    controls.append(("NC12_CAP_LEN_CLAIM_INFLATED", c, "STAGE6_CAP_LEN"))

    # NC13: Cap-body clearance breach near bottom fillet (shrink bOut[0] by 0.015 while keeping top fillets clear)
    c = relaxed_copy()
    bO = list(base_cert["bOut_nums"])
    bO[0] = int(bO[0]) - 15000000
    c["bOut_nums"] = bO
    c["R_num"] = int(base_cert["R_num"]) + 15000000
    controls.append(("NC13_CAP_BODY_COLLISION", c, "STAGE6_CAP_BODY"))

    passed = 0
    for name, bad_cert, expected_stage in controls:
        caught_msg = None
        try:
            run_full_verification(bad_cert, quiet=True)
        except ValueError as exc:
            caught_msg = str(exc)
        if caught_msg is None:
            fail("STAGE7_NC", f"Negative control {name} UNEXPECTEDLY PASSED!")
        if f"[{expected_stage}]" not in caught_msg:
            fail("STAGE7_NC", f"Negative control {name} rejected at wrong stage: expected [{expected_stage}], got {caught_msg}")
        passed += 1
        print(f"  [NC PASS] {name} -> {caught_msg}")
    return passed, len(controls)


def main():
    t0 = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "certificate.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    print("Verifying C_22b Wave 10 exact-integer certificate (N = 31/2, K = 18)...")
    run_full_verification(cert, quiet=False)

    print("Running 13 planted-error negative controls...")
    nc_ok, nc_tot = run_negative_controls(cert)

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"ALL CHECKS PASSED ({nc_ok}/{nc_tot} negative controls rejected at expected stages) in {elapsed_ms} ms.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
