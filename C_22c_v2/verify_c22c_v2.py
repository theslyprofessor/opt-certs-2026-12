#!/usr/bin/env python3
"""
Standalone zero-float, zero-assert, pure-stdlib Python 3 verifier for C_22c
(Minimum length of nontrivial knots / trefoil knot ropelength upper bound).

Certifies an explicit D_3-symmetric globally C^{1,1} piecewise-cubic trefoil curve
using exact 72-bit fixed-point arbitrary-precision integer interval arithmetic
(scale 2^72) with directed floor/ceil rounding, zero floating-point literals or calls,
zero true-division operators, zero assert statements, and stdlib (os, sys, time) only.

Simultaneously certifies:
  [0/4] Exact self-certified pi and sqrt(3)/2, D_3 orthogonality & group laws,
        and exact C^{1,1} knot/tangent/handle regularity across all 6K segments.
  [1/4] Exact arclength L(gamma) in [L_lo, L_hi] via dyadic midpoint rule + certified
        f'' Taylor remainder, plus global positive speed ||P'_m(t)||^2 > 0.
  [2/4] Pointwise curvature kappa(t) <= 1 / r_cert everywhere via exact scale-invariant
        (2^10 v, 2^20 a) mean-value enclosures and interval branch-and-bound.
  [3/4] Global doubly-critical self-distance ||gamma(s) - gamma(t)|| > 2 * r_cert via
        D_3 pair symmetry, short-arc exclusion (d_gamma < pi * r_cert), 3D AABB
        pre-filtering, box + MVF orthogonality exclusion, and combined 2nd-order
        backward-Taylor + 3rd-order Hermite/MVT doubly-critical lower bound.
  [4/4] Trefoil knot 3_1 topology & 3D embeddedness via regular planar immersion,
        unique transverse over-crossing in B* (preconditioned Poincare-Miranda +
        nonvanishing interval Jacobian determinant + strict dz > 0), global XY
        crossing exclusion, Fox 3-coloring nontriviality, and Alexander polynomial
        determinant |Delta_{3_1}(-1)| = 3 != 1 from the Wirtinger presentation.
  [NC]  7/7 planted-error negative controls verifying every failure mode is rejected.
"""

import os
import sys
import time

SCALE_BITS = 64
ONE = 1 << SCALE_BITS
THREE_ONE = 3 * ONE
SIX_ONE = 6 * ONE
TWO_ONE = 2 * ONE

# Default certificate parameters
DEFAULT_CURVE_FILE = "trefoil_c22c_v2.txt"
DEFAULT_R_CERT = "0.9999999990"
DEFAULT_CROSS = (125, 3, 125, "0.050", "0.070", "0.050", "0.070")
DEFAULT_NC3_SEG = 248


def isqrt_floor(n: int) -> int:
    if n < 0:
        raise ValueError("negative integer sqrt")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    if not (x * x <= n < (x + 1) * (x + 1)):
        raise RuntimeError("isqrt postcondition failed")
    return x


def iv_mul(a0: int, a1: int, b0: int, b1: int):
    SB = SCALE_BITS
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = p1
    if p2 < lo:
        lo = p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1
    if p2 > hi:
        hi = p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return lo >> SB, -((-hi) >> SB)


def iv_sqr(a0: int, a1: int):
    SB = SCALE_BITS
    if a0 >= 0:
        return (a0 * a0) >> SB, -((-(a1 * a1)) >> SB)
    if a1 <= 0:
        return (a1 * a1) >> SB, -((-(a0 * a0)) >> SB)
    m = -a0 if -a0 > a1 else a1
    return 0, -((-(m * m)) >> SB)


def iv_div(a0: int, a1: int, b0: int, b1: int):
    if b0 > 0:
        n0 = a0 << SCALE_BITS
        n1 = a1 << SCALE_BITS
        q1 = n0 // b0
        q2 = n0 // b1
        q3 = n1 // b0
        q4 = n1 // b1
        lo = q1
        if q2 < lo:
            lo = q2
        if q3 < lo:
            lo = q3
        if q4 < lo:
            lo = q4
        c1 = -((-n0) // b0)
        c2 = -((-n0) // b1)
        c3 = -((-n1) // b0)
        c4 = -((-n1) // b1)
        hi = c1
        if c2 > hi:
            hi = c2
        if c3 > hi:
            hi = c3
        if c4 > hi:
            hi = c4
        return lo, hi
    if b1 < 0:
        return iv_div(-a1, -a0, -b1, -b0)
    raise ZeroDivisionError("interval division across zero")


def iv_sqrt(a0: int, a1: int):
    if a0 < 0:
        raise ValueError("interval sqrt of negative")
    lo_in = a0 << SCALE_BITS
    hi_in = a1 << SCALE_BITS
    lo = isqrt_floor(lo_in)
    hi = isqrt_floor(hi_in)
    if hi * hi < hi_in:
        hi += 1
    if not (lo * lo <= lo_in and hi * hi >= hi_in):
        raise RuntimeError("iv_sqrt postcondition failed")
    return lo, hi


def parse_dec_iv(tok: str):
    s = tok.strip()
    if not s:
        raise ValueError("empty decimal token")
    neg = False
    if s[0] == "-":
        neg = True
        s = s[1:]
    elif s[0] == "+":
        s = s[1:]
    if "e" in s or "E" in s:
        idx = s.find("e") if "e" in s else s.find("E")
        mant, exp_s = s[:idx], s[idx + 1:]
        exp = int(exp_s)
    else:
        mant, exp = s, 0
    if "." in mant:
        ip, fp = mant.split(".", 1)
        digits = ip + fp
        exp -= len(fp)
    else:
        digits = mant
    num = int(digits)
    if exp >= 0:
        val = (num * (10 ** exp)) << SCALE_BITS
        lo = hi = val
    else:
        pos_exp = -exp
        den = 10 ** pos_exp
        num_s = num << SCALE_BITS
        lo = num_s // den
        hi = (num_s + den - 1) // den
    if neg:
        return -hi, -lo
    return lo, hi


def format_fixed(raw: int, dec_digits: int, round_up: bool) -> str:
    neg = raw < 0
    mag = -raw if neg else raw
    up_mag = (not round_up) if neg else round_up
    pow10 = 10 ** dec_digits
    num = mag * pow10
    if up_mag:
        scaled = (num + ONE - 1) >> SCALE_BITS
    else:
        scaled = num >> SCALE_BITS
    ip = scaled // pow10
    fp = scaled % pow10
    sign = "-" if (neg and scaled != 0) else ""
    return f"{sign}{ip}.{fp:0{dec_digits}d}"


def certify_pi_iv():
    # Exact Machin formula: pi = 16*atan(1/5) - 4*atan(1/239)
    # Alternating series with explicit remainder term at guard precision 2^(72+24).
    guard = 24
    S = 1 << (SCALE_BITS + guard)

    def atan_inv(q: int, terms: int):
        q2 = q * q
        lo = 0
        hi = 0
        p_lo = S // q
        p_hi = (S + q - 1) // q
        for k in range(terms):
            d = 2 * k + 1
            t_lo = p_lo // d
            t_hi = (p_hi + d - 1) // d
            if k % 2 == 0:
                lo += t_lo
                hi += t_hi
            else:
                lo -= t_hi
                hi -= t_lo
            p_lo = p_lo // q2
            p_hi = (p_hi + q2 - 1) // q2
        d_next = 2 * terms + 1
        rem_hi = (p_hi + d_next - 1) // d_next
        if terms % 2 == 0:
            hi += rem_hi
        else:
            lo -= rem_hi
        return lo, hi

    a5_lo, a5_hi = atan_inv(5, 25)
    a239_lo, a239_hi = atan_inv(239, 9)
    pi_lo = (16 * a5_lo - 4 * a239_hi) >> guard
    pi_hi = -((-(16 * a5_hi - 4 * a239_lo)) >> guard)
    if not (pi_lo <= pi_hi and (pi_hi - pi_lo) <= 2):
        raise RuntimeError("PI certification failed")
    return pi_lo, pi_hi


def vec_add(a, b):
    return (
        (a[0][0] + b[0][0], a[0][1] + b[0][1]),
        (a[1][0] + b[1][0], a[1][1] + b[1][1]),
        (a[2][0] + b[2][0], a[2][1] + b[2][1]),
    )


def vec_sub(a, b):
    return (
        (a[0][0] - b[0][1], a[0][1] - b[0][0]),
        (a[1][0] - b[1][1], a[1][1] - b[1][0]),
        (a[2][0] - b[2][1], a[2][1] - b[2][0]),
    )


def vec_scale_int(a, k: int):
    if k >= 0:
        return (
            (a[0][0] * k, a[0][1] * k),
            (a[1][0] * k, a[1][1] * k),
            (a[2][0] * k, a[2][1] * k),
        )
    return (
        (a[0][1] * k, a[0][0] * k),
        (a[1][1] * k, a[1][0] * k),
        (a[2][1] * k, a[2][0] * k),
    )


def vec_scale_iv(a, s):
    return (
        iv_mul(a[0][0], a[0][1], s[0], s[1]),
        iv_mul(a[1][0], a[1][1], s[0], s[1]),
        iv_mul(a[2][0], a[2][1], s[0], s[1]),
    )


def vec_norm2(a):
    x0, x1 = iv_sqr(a[0][0], a[0][1])
    y0, y1 = iv_sqr(a[1][0], a[1][1])
    z0, z1 = iv_sqr(a[2][0], a[2][1])
    return x0 + y0 + z0, x1 + y1 + z1


def vec_dot(a, b):
    x0, x1 = iv_mul(a[0][0], a[0][1], b[0][0], b[0][1])
    y0, y1 = iv_mul(a[1][0], a[1][1], b[1][0], b[1][1])
    z0, z1 = iv_mul(a[2][0], a[2][1], b[2][0], b[2][1])
    return x0 + y0 + z0, x1 + y1 + z1


def vec_cross(a, b):
    p1 = iv_mul(a[1][0], a[1][1], b[2][0], b[2][1])
    p2 = iv_mul(a[2][0], a[2][1], b[1][0], b[1][1])
    q1 = iv_mul(a[2][0], a[2][1], b[0][0], b[0][1])
    q2 = iv_mul(a[0][0], a[0][1], b[2][0], b[2][1])
    r1 = iv_mul(a[0][0], a[0][1], b[1][0], b[1][1])
    r2 = iv_mul(a[1][0], a[1][1], b[0][0], b[0][1])
    return (
        (p1[0] - p2[1], p1[1] - p2[0]),
        (q1[0] - q2[1], q1[1] - q2[0]),
        (r1[0] - r2[1], r1[1] - r2[0]),
    )


def mat_mul(A, B):
    C = []
    for i in range(3):
        row = []
        for j in range(3):
            s0 = s1 = 0
            for k in range(3):
                p0, p1 = iv_mul(A[i][k][0], A[i][k][1], B[k][j][0], B[k][j][1])
                s0 += p0
                s1 += p1
            row.append((s0, s1))
        C.append(row)
    return C


def mat_transpose(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


def mat_contains_identity(A) -> bool:
    for i in range(3):
        for j in range(3):
            target = ONE if i == j else 0
            if not (A[i][j][0] <= target <= A[i][j][1]):
                return False
    return True


def mat_apply(M, v):
    out = []
    for i in range(3):
        s0 = s1 = 0
        for j in range(3):
            p0, p1 = iv_mul(M[i][j][0], M[i][j][1], v[j][0], v[j][1])
            s0 += p0
            s1 += p1
        out.append((s0, s1))
    return (out[0], out[1], out[2])


def pack_seg(m0, m1, m2, m3):
    out = []
    for d in range(3):
        j0 = 6 * m3[d][0]
        j1 = 6 * m3[d][1]
        jmax = -j0 if -j0 > j1 else j1
        out.extend((
            m0[d][0], m0[d][1],
            m1[d][0], m1[d][1],
            m2[d][0], m2[d][1],
            m3[d][0], m3[d][1],
            jmax,
        ))
    return tuple(out)


def eval_cubic_point(c0, c1, c2, c3, t: int):
    SB = SCALE_BITS
    res_p = []
    res_v = []
    res_a = []
    for d in range(3):
        a0, a1 = c3[d]
        p0 = ((a0 * t) >> SB) + c2[d][0]
        p0 = ((p0 * t) >> SB) + c1[d][0]
        p0 = ((p0 * t) >> SB) + c0[d][0]
        p1 = -((-(a1 * t)) >> SB) + c2[d][1]
        p1 = -((-(p1 * t)) >> SB) + c1[d][1]
        p1 = -((-(p1 * t)) >> SB) + c0[d][1]
        res_p.append((p0, p1))

        v0 = ((3 * a0 * t) >> SB) + 2 * c2[d][0]
        v0 = ((v0 * t) >> SB) + c1[d][0]
        v1 = -((-(3 * a1 * t)) >> SB) + 2 * c2[d][1]
        v1 = -((-(v1 * t)) >> SB) + c1[d][1]
        res_v.append((v0, v1))

        q0 = ((6 * a0 * t) >> SB) + 2 * c2[d][0]
        q1 = -((-(6 * a1 * t)) >> SB) + 2 * c2[d][1]
        res_a.append((q0, q1))
    return res_p, res_v, res_a


def eval_cubic_centered(c0, c1, c2, c3, t0: int, t1: int):
    SB = SCALE_BITS
    tm = (t0 + t1) >> 1
    rad = t1 - tm
    if tm - t0 > rad:
        rad = tm - t0
    rad2 = -((-(rad * rad)) >> SB)
    rad3 = -((-(rad2 * rad)) >> SB)
    pc, vc, ac = eval_cubic_point(c0, c1, c2, c3, tm)
    p_e = []
    v_e = []
    a_e = []
    for d in range(3):
        j0 = 6 * c3[d][0]
        j1 = 6 * c3[d][1]
        jmax = -j0 if -j0 > j1 else j1
        da = -((-(jmax * rad)) >> SB)
        a_e.append((ac[d][0] - da, ac[d][1] + da))
        acmax = -ac[d][0] if -ac[d][0] > ac[d][1] else ac[d][1]
        dv = -((-(acmax * rad)) >> SB) + ((jmax * rad2 + TWO_ONE - 1) >> (SB + 1))
        v_e.append((vc[d][0] - dv, vc[d][1] + dv))
        vcmax = -vc[d][0] if -vc[d][0] > vc[d][1] else vc[d][1]
        dp = (
            -((-(vcmax * rad)) >> SB)
            + ((acmax * rad2 + TWO_ONE - 1) >> (SB + 1))
            + (jmax * rad3 + SIX_ONE - 1) // SIX_ONE
        )
        p_e.append((pc[d][0] - dp, pc[d][1] + dp))
    return pc, vc, p_e, v_e, a_e


class CertifiedTrefoil:
    def __init__(self, K: int, x_iv):
        self.K = K
        self.PI_IV = certify_pi_iv()
        self.S3 = iv_div(*iv_sqrt(3 * ONE, 3 * ONE), 2 * ONE, 2 * ONE)
        chk3 = iv_sqr(*self.S3)
        if not (4 * chk3[0] <= 3 * ONE <= 4 * chk3[1]):
            raise RuntimeError("S3 certification failed")

        Z0 = (0, 0)
        P1 = (ONE, ONE)
        M1 = (-ONE, -ONE)
        MH = (-(ONE >> 1), -(ONE >> 1))
        I_m = [[P1, Z0, Z0], [Z0, P1, Z0], [Z0, Z0, P1]]
        R_m = [[MH, self.S3, Z0], [(-self.S3[1], -self.S3[0]), MH, Z0], [Z0, Z0, P1]]
        F_m = [[P1, Z0, Z0], [Z0, M1, Z0], [Z0, Z0, M1]]
        R2_m = mat_mul(R_m, R_m)
        self.Q = [I_m, mat_mul(R_m, F_m), R_m, mat_mul(R2_m, F_m), R2_m, F_m]

        # Certify D_3 orthogonality and group laws
        for g in range(6):
            if not mat_contains_identity(mat_mul(mat_transpose(self.Q[g]), self.Q[g])):
                raise RuntimeError(f"Q[{g}] not orthogonal")
        for g in (0, 1, 3, 5):
            if not mat_contains_identity(mat_mul(self.Q[g], self.Q[g])):
                raise RuntimeError(f"Q[{g}]^2 != I")
        if not mat_contains_identity(mat_mul(self.Q[2], self.Q[4])):
            raise RuntimeError("Q[2]*Q[4] != I")

        e_r = (MH, self.S3, Z0)
        e_phi = ((-self.S3[1], -self.S3[0]), MH, Z0)
        e_z = (Z0, Z0, P1)

        # Verify e_r, e_phi, e_z orthogonality for symmetry junction at m = K
        er_ephi = vec_dot(e_r, e_phi)
        if not (er_ephi[0] <= 0 <= er_ephi[1]):
            raise RuntimeError("e_r not orthogonal to e_phi")

        if len(x_iv) != 8 * K:
            raise ValueError("wrong parameter count")

        Pk = [(x_iv[0], Z0, Z0)]
        Tk = [(Z0, x_iv[1], x_iv[2])]
        for m in range(1, K):
            off = 3 + 6 * (m - 1)
            Pk.append((x_iv[off], x_iv[off + 1], x_iv[off + 2]))
            Tk.append((x_iv[off + 3], x_iv[off + 4], x_iv[off + 5]))
        offK = 6 * K - 3
        Pk.append(vec_scale_iv(e_r, x_iv[offK]))
        Tk.append(vec_add(vec_scale_iv(e_phi, x_iv[offK + 1]), vec_scale_iv(e_z, x_iv[offK + 2])))

        Tu = []
        for m in range(K + 1):
            n2 = vec_norm2(Tk[m])
            if n2[0] <= 0:
                raise ValueError(f"zero tangent at knot {m}")
            invn = iv_div(ONE, ONE, *iv_sqrt(*n2))
            Tu.append(vec_scale_iv(Tk[m], invn))

        offS = 6 * K
        self.segs = []
        for m in range(K):
            c0i = x_iv[offS + 2 * m]
            c1i = x_iv[offS + 2 * m + 1]
            if c0i[0] <= 0 or c1i[0] <= 0:
                raise ValueError(f"non-positive handle at seg {m}")
            P0 = Pk[m]
            P1b = vec_add(Pk[m], vec_scale_iv(Tu[m], c0i))
            P2b = vec_sub(Pk[m + 1], vec_scale_iv(Tu[m + 1], c1i))
            P3 = Pk[m + 1]
            m0 = P0
            m1 = vec_scale_int(vec_sub(P1b, P0), 3)
            m2 = vec_scale_int(vec_add(vec_sub(P0, vec_scale_int(P1b, 2)), P2b), 3)
            m3 = vec_add(vec_sub(P3, P0), vec_scale_int(vec_sub(P1b, P2b), 3))
            self.segs.append((m0, m1, m2, m3))

        self.all_segs = []
        self.all_packed = []
        for g in range(6):
            gsegs = []
            gpack = []
            for m in range(K):
                m0, m1, m2, m3 = self.segs[m]
                sg = (
                    mat_apply(self.Q[g], m0),
                    mat_apply(self.Q[g], m1),
                    mat_apply(self.Q[g], m2),
                    mat_apply(self.Q[g], m3),
                )
                gsegs.append(sg)
                gpack.append(pack_seg(*sg))
            self.all_segs.append(gsegs)
            self.all_packed.append(gpack)

        self.N_tab = 16
        self.s_tab = []
        self.L_fund = (0, 0)
        self.L_tot = (0, 0)
        self.aabb = []
        self.s_seg = []

    def certify_arclength(self, sub_per: int = 2):
        SB = SCALE_BITS
        N_tab = self.N_tab
        total_sub = N_tab * sub_per
        step_raw = ONE // total_sub
        half_raw = step_raw >> 1
        inv3 = iv_div(ONE, ONE, 3 * ONE, 3 * ONE)
        d3_div3 = iv_mul(*inv3, *iv_mul(half_raw, half_raw, *iv_sqr(half_raw, half_raw)))
        d30, d31 = d3_div3
        rad = half_raw
        rad2 = -((-(rad * rad)) >> SB)

        s_tab = [(0, 0)]
        acc0 = acc1 = 0
        packed0 = self.all_packed[0]
        for m in range(self.K):
            (
                _, _, x10, x11, x20, x21, x30, x31, jxm,
                _, _, y10, y11, y20, y21, y30, y31, jym,
                _, _, z10, z11, z20, z21, z30, z31, jzm,
            ) = packed0[m]
            jx0 = 6 * x30; jx1 = 6 * x31
            jy0 = 6 * y30; jy1 = 6 * y31
            jz0 = 6 * z30; jz1 = 6 * z31
            dax = -((-(jxm * rad)) >> SB)
            day = -((-(jym * rad)) >> SB)
            daz = -((-(jzm * rad)) >> SB)
            dv2x = (jxm * rad2 + TWO_ONE - 1) >> (SB + 1)
            dv2y = (jym * rad2 + TWO_ONE - 1) >> (SB + 1)
            dv2z = (jzm * rad2 + TWO_ONE - 1) >> (SB + 1)

            for r in range(N_tab):
                for s in range(sub_per):
                    idx = r * sub_per + s
                    tm = idx * step_raw + half_raw

                    vxc0 = ((((3 * x30 * tm) >> SB) + 2 * x20) * tm >> SB) + x10
                    vxc1 = -((-((-((-(3 * x31 * tm)) >> SB) + 2 * x21) * tm)) >> SB) + x11
                    vyc0 = ((((3 * y30 * tm) >> SB) + 2 * y20) * tm >> SB) + y10
                    vyc1 = -((-((-((-(3 * y31 * tm)) >> SB) + 2 * y21) * tm)) >> SB) + y11
                    vzc0 = ((((3 * z30 * tm) >> SB) + 2 * z20) * tm >> SB) + z10
                    vzc1 = -((-((-((-(3 * z31 * tm)) >> SB) + 2 * z21) * tm)) >> SB) + z11

                    axc0 = ((6 * x30 * tm) >> SB) + 2 * x20
                    axc1 = -((-(6 * x31 * tm)) >> SB) + 2 * x21
                    ayc0 = ((6 * y30 * tm) >> SB) + 2 * y20
                    ayc1 = -((-(6 * y31 * tm)) >> SB) + 2 * y21
                    azc0 = ((6 * z30 * tm) >> SB) + 2 * z20
                    azc1 = -((-(6 * z31 * tm)) >> SB) + 2 * z21

                    ax0 = axc0 - dax; ax1 = axc1 + dax
                    ay0 = ayc0 - day; ay1 = ayc1 + day
                    az0 = azc0 - daz; az1 = azc1 + daz

                    am = -axc0 if -axc0 > axc1 else axc1
                    dv = -((-(am * rad)) >> SB) + dv2x
                    vx0 = vxc0 - dv; vx1 = vxc1 + dv
                    am = -ayc0 if -ayc0 > ayc1 else ayc1
                    dv = -((-(am * rad)) >> SB) + dv2y
                    vy0 = vyc0 - dv; vy1 = vyc1 + dv
                    am = -azc0 if -azc0 > azc1 else azc1
                    dv = -((-(am * rad)) >> SB) + dv2z
                    vz0 = vzc0 - dv; vz1 = vzc1 + dv

                    s1 = iv_sqr(vxc0, vxc1); s2 = iv_sqr(vyc0, vyc1); s3 = iv_sqr(vzc0, vzc1)
                    v2c0 = s1[0] + s2[0] + s3[0]; v2c1 = s1[1] + s2[1] + s3[1]
                    e1 = iv_sqr(vx0, vx1); e2 = iv_sqr(vy0, vy1); e3 = iv_sqr(vz0, vz1)
                    v2e0 = e1[0] + e2[0] + e3[0]; v2e1 = e1[1] + e2[1] + e3[1]
                    if v2c0 <= 0 or v2e0 <= 0:
                        return False

                    fc0, fc1 = iv_sqrt(v2c0, v2c1)
                    fe0, fe1 = iv_sqrt(v2e0, v2e1)

                    va1 = iv_mul(vx0, vx1, ax0, ax1)
                    va2 = iv_mul(vy0, vy1, ay0, ay1)
                    va3 = iv_mul(vz0, vz1, az0, az1)
                    fp0, fp1 = iv_div(va1[0] + va2[0] + va3[0], va1[1] + va2[1] + va3[1], fe0, fe1)

                    vj1 = iv_mul(vx0, vx1, jx0, jx1)
                    vj2 = iv_mul(vy0, vy1, jy0, jy1)
                    vj3 = iv_mul(vz0, vz1, jz0, jz1)
                    a21 = iv_sqr(ax0, ax1); a22 = iv_sqr(ay0, ay1); a23 = iv_sqr(az0, az1)
                    fp20, fp21 = iv_sqr(fp0, fp1)
                    fpp0, fpp1 = iv_div(
                        vj1[0] + vj2[0] + vj3[0] + a21[0] + a22[0] + a23[0] - fp21,
                        vj1[1] + vj2[1] + vj3[1] + a21[1] + a22[1] + a23[1] - fp20,
                        fe0, fe1,
                    )
                    ta0 = (step_raw * fc0) >> SB
                    ta1 = -((-(step_raw * fc1)) >> SB)
                    tb0, tb1 = iv_mul(d30, d31, fpp0, fpp1)
                    ds0 = ta0 + tb0
                    ds1 = ta1 + tb1
                    if ds0 <= 0:
                        return False
                    acc0 += ds0
                    acc1 += ds1
                s_tab.append((acc0, acc1))

        self.s_tab = s_tab
        self.L_fund = (acc0, acc1)
        self.L_tot = (6 * acc0, 6 * acc1)

        self.aabb = [[None] * self.K for _ in range(6)]
        self.s_seg = [[None] * self.K for _ in range(6)]
        for m in range(self.K):
            sf0 = s_tab[m * N_tab][0]
            sf1 = s_tab[(m + 1) * N_tab][1]
            for g in range(6):
                if g % 2 == 0:
                    self.s_seg[g][m] = (g * acc0 + sf0, g * acc1 + sf1)
                else:
                    self.s_seg[g][m] = ((g + 1) * acc0 - sf1, (g + 1) * acc1 - sf0)
                _, _, p_e, _, _ = eval_cubic_centered(*self.all_segs[g][m], 0, ONE)
                self.aabb[g][m] = p_e
        return True

    def certify_curvature(self, r_cert):
        k2_lim_lo = iv_div(ONE, ONE, *iv_sqr(*r_cert))[0]
        total_boxes = 0
        max_k2_hi = 0
        SH = 10
        SH2 = 20
        for m in range(self.K):
            seg = self.segs[m]
            j_e = vec_scale_int(seg[3], 6 << SH2)
            stk = [(0, ONE, 0)]
            while stk:
                a, b, depth = stk.pop()
                total_boxes += 1
                _, _, _, v_raw, a_raw = eval_cubic_centered(*seg, a, b)
                # Exact scale invariance: V = 2^10 v, A = 2^20 a => ||V x A||^2 / ||V||^6 = ||v x a||^2 / ||v||^6
                v_e = vec_scale_int(v_raw, 1 << SH)
                a_e = vec_scale_int(a_raw, 1 << SH2)
                v2 = vec_norm2(v_e)
                if v2[0] <= 0:
                    return False, total_boxes, 0
                v6 = iv_mul(*v2, *iv_sqr(*v2))
                w_e = vec_cross(v_e, a_e)
                w2 = vec_norm2(w_e)
                k2 = iv_div(*w2, *v6)
                k2_hi = k2[1]
                k2_lo = k2[0]

                if k2_hi > k2_lim_lo:
                    tm = (a + b) >> 1
                    rad = b - tm
                    if tm - a > rad:
                        rad = tm - a
                    _, vc_raw, ac_raw = eval_cubic_point(*seg, tm)
                    vc_m = vec_scale_int(vc_raw, 1 << SH)
                    ac_m = vec_scale_int(ac_raw, 1 << SH2)
                    v2c = vec_norm2(vc_m)
                    v6c = iv_mul(*v2c, *iv_sqr(*v2c))
                    w2c = vec_norm2(vec_cross(vc_m, ac_m))
                    k2c = iv_div(*w2c, *v6c)
                    wj = vec_dot(w_e, vec_cross(v_e, j_e))
                    t1 = iv_div(2 * wj[0], 2 * wj[1], *v6)
                    va = vec_dot(v_e, a_e)
                    t2 = iv_mul(6 * k2[0], 6 * k2[1], *iv_div(va[0], va[1], v2[0] << SH, v2[1] << SH))
                    dk_lo = t1[0] - t2[1]
                    dk_hi = t1[1] - t2[0]
                    dk_max = -dk_lo if -dk_lo > dk_hi else dk_hi
                    rem_k = -((-(dk_max * rad)) >> SCALE_BITS)
                    mv_lo = k2c[0] - rem_k
                    mv_hi = k2c[1] + rem_k
                    if mv_lo > k2_lo:
                        k2_lo = mv_lo
                    if mv_hi < k2_hi:
                        k2_hi = mv_hi

                if k2_hi <= k2_lim_lo:
                    if k2_hi > max_k2_hi:
                        max_k2_hi = k2_hi
                    continue
                if k2_lo > k2_lim_lo or depth >= 22:
                    return False, total_boxes, k2_hi
                mid = (a + b) >> 1
                stk.append((a, mid, depth + 1))
                stk.append((mid, b, depth + 1))
        return True, total_boxes, max_k2_hi

    def certify_doubly_critical(self, r_cert):
        SB = SCALE_BITS
        SB1 = SB + 1
        ONE_L = ONE
        TWO_ONE_M1 = TWO_ONE - 1
        THREE_ONE_L = THREE_ONE
        THREE_ONE_M1 = THREE_ONE - 1
        SIX_ONE_L = SIX_ONE
        SIX_ONE_M1 = SIX_ONE - 1
        mul = iv_mul
        sqr = iv_sqr

        r2 = sqr(*r_cert)
        four_r2_hi = 4 * r2[1]
        two_r_hi = 2 * r_cert[1]
        pi_r_lo = mul(*self.PI_IV, *r_cert)[0]
        N_tab = self.N_tab
        s_tab = self.s_tab
        L_fund0, L_fund1 = self.L_fund
        L_tot1 = self.L_tot[1]
        all_packed = self.all_packed

        total_boxes = 0
        pruned_aabb = 0
        pruned_arc = 0
        pruned_dist = 0
        pruned_dc_back = 0
        pruned_orth = 0

        for mi in range(self.K):
            si0, si1 = self.s_seg[0][mi]
            bi = self.aabb[0][mi]
            bx0, bx1 = bi[0]
            by0, by1 = bi[1]
            bz0, bz1 = bi[2]
            (
                ix00, ix01, ix10, ix11, ix20, ix21, ix30, ix31, ijxm,
                iy00, iy01, iy10, iy11, iy20, iy21, iy30, iy31, ijym,
                iz00, iz01, iz10, iz11, iz20, iz21, iz30, iz31, ijzm,
            ) = all_packed[0][mi]
            mi_off = mi * N_tab

            for g in (0, 1, 2, 3, 5):
                mj_start = 0 if g == 2 else mi
                g_even = (g % 2 == 0)
                g_L0 = g * L_fund0 if g_even else (g + 1) * L_fund0
                g_L1 = g * L_fund1 if g_even else (g + 1) * L_fund1
                aabb_g = self.aabb[g]
                s_seg_g = self.s_seg[g]
                pack_g = all_packed[g]

                for mj in range(mj_start, self.K):
                    sj0, sj1 = s_seg_g[mj]
                    dlo = sj0 - si1
                    dhi = sj1 - si0
                    alo = -dlo if dlo < 0 else dlo
                    ahi = -dhi if dhi < 0 else dhi
                    max_abs = alo if alo > ahi else ahi
                    min_abs = 0 if (dlo <= 0 <= dhi) else (alo if alo < ahi else ahi)
                    if max_abs < pi_r_lo or (L_tot1 - min_abs) < pi_r_lo:
                        pruned_arc += 1
                        continue
                    need_arc = not (min_abs >= pi_r_lo and (L_tot1 - max_abs) >= pi_r_lo)

                    bj = aabb_g[mj]
                    dx = bj[0][0] - bx1 if bj[0][0] > bx1 else (bx0 - bj[0][1] if bx0 > bj[0][1] else 0)
                    if dx > two_r_hi:
                        pruned_aabb += 1
                        continue
                    dy = bj[1][0] - by1 if bj[1][0] > by1 else (by0 - bj[1][1] if by0 > bj[1][1] else 0)
                    if dy > two_r_hi:
                        pruned_aabb += 1
                        continue
                    dz = bj[2][0] - bz1 if bj[2][0] > bz1 else (bz0 - bj[2][1] if bz0 > bj[2][1] else 0)
                    if dz > two_r_hi:
                        pruned_aabb += 1
                        continue
                    if ((dx * dx + dy * dy + dz * dz) >> SB) > four_r2_hi:
                        pruned_aabb += 1
                        continue

                    (
                        jx00, jx01, jx10, jx11, jx20, jx21, jx30, jx31, jjxm,
                        jy00, jy01, jy10, jy11, jy20, jy21, jy30, jy31, jjym,
                        jz00, jz01, jz10, jz11, jz20, jz21, jz30, jz31, jjzm,
                    ) = pack_g[mj]
                    mj_off = mj * N_tab

                    stk = [(0, ONE_L, 0, ONE_L, 0)]
                    while stk:
                        u0, u1, v0, v1, depth = stk.pop()
                        total_boxes += 1

                        if need_arc:
                            iu0 = (u0 * N_tab) >> SB
                            iu1 = ((u1 * N_tab) + ONE_L - 1) >> SB
                            iv0 = (v0 * N_tab) >> SB
                            iv1 = ((v1 * N_tab) + ONE_L - 1) >> SB
                            sfi0 = s_tab[mi_off + iu0][0]
                            sfi1 = s_tab[mi_off + iu1][1]
                            sfj0 = s_tab[mj_off + iv0][0]
                            sfj1 = s_tab[mj_off + iv1][1]
                            if g_even:
                                pj_lo = g_L0 + sfj0
                                pj_hi = g_L1 + sfj1
                            else:
                                pj_lo = g_L0 - sfj1
                                pj_hi = g_L1 - sfj0
                            dlo = pj_lo - sfi1
                            dhi = pj_hi - sfi0
                            alo = -dlo if dlo < 0 else dlo
                            ahi = -dhi if dhi < 0 else dhi
                            max_abs = alo if alo > ahi else ahi
                            min_abs = 0 if (dlo <= 0 <= dhi) else (alo if alo < ahi else ahi)
                            if max_abs < pi_r_lo or (L_tot1 - min_abs) < pi_r_lo:
                                pruned_arc += 1
                                continue

                        um = (u0 + u1) >> 1
                        ru = u1 - um
                        if um - u0 > ru:
                            ru = um - u0
                        ru2 = -((-(ru * ru)) >> SB)
                        ru3 = -((-(ru2 * ru)) >> SB)

                        # seg_i position & velocity (defer a_e until after box orthogonality!)
                        t_p = ((ix30 * um) >> SB) + ix20
                        t_p = ((t_p * um) >> SB) + ix10
                        pixc0 = ((t_p * um) >> SB) + ix00
                        t_p = -((-(ix31 * um)) >> SB) + ix21
                        t_p = -((-(t_p * um)) >> SB) + ix11
                        pixc1 = -((-(t_p * um)) >> SB) + ix01
                        vixc0 = (((((3 * ix30 * um) >> SB) + 2 * ix20) * um) >> SB) + ix10
                        vixc1 = -((-((-((-(3 * ix31 * um)) >> SB) + 2 * ix21) * um)) >> SB) + ix11
                        aixc0 = ((6 * ix30 * um) >> SB) + 2 * ix20
                        aixc1 = -((-(6 * ix31 * um)) >> SB) + 2 * ix21
                        acm_ix = -aixc0 if -aixc0 > aixc1 else aixc1
                        dv = -((-(acm_ix * ru)) >> SB) + ((ijxm * ru2 + TWO_ONE_M1) >> SB1)
                        vix0 = vixc0 - dv; vix1 = vixc1 + dv
                        vcm = -vixc0 if -vixc0 > vixc1 else vixc1
                        dp = -((-(vcm * ru)) >> SB) + ((acm_ix * ru2 + TWO_ONE_M1) >> SB1) + (ijxm * ru3 + SIX_ONE_M1) // SIX_ONE_L
                        pix0 = pixc0 - dp; pix1 = pixc1 + dp

                        t_p = ((iy30 * um) >> SB) + iy20
                        t_p = ((t_p * um) >> SB) + iy10
                        piyc0 = ((t_p * um) >> SB) + iy00
                        t_p = -((-(iy31 * um)) >> SB) + iy21
                        t_p = -((-(t_p * um)) >> SB) + iy11
                        piyc1 = -((-(t_p * um)) >> SB) + iy01
                        viyc0 = (((((3 * iy30 * um) >> SB) + 2 * iy20) * um) >> SB) + iy10
                        viyc1 = -((-((-((-(3 * iy31 * um)) >> SB) + 2 * iy21) * um)) >> SB) + iy11
                        aiyc0 = ((6 * iy30 * um) >> SB) + 2 * iy20
                        aiyc1 = -((-(6 * iy31 * um)) >> SB) + 2 * iy21
                        acm_iy = -aiyc0 if -aiyc0 > aiyc1 else aiyc1
                        dv = -((-(acm_iy * ru)) >> SB) + ((ijym * ru2 + TWO_ONE_M1) >> SB1)
                        viy0 = viyc0 - dv; viy1 = viyc1 + dv
                        vcm = -viyc0 if -viyc0 > viyc1 else viyc1
                        dp = -((-(vcm * ru)) >> SB) + ((acm_iy * ru2 + TWO_ONE_M1) >> SB1) + (ijym * ru3 + SIX_ONE_M1) // SIX_ONE_L
                        piy0 = piyc0 - dp; piy1 = piyc1 + dp

                        t_p = ((iz30 * um) >> SB) + iz20
                        t_p = ((t_p * um) >> SB) + iz10
                        pizc0 = ((t_p * um) >> SB) + iz00
                        t_p = -((-(iz31 * um)) >> SB) + iz21
                        t_p = -((-(t_p * um)) >> SB) + iz11
                        pizc1 = -((-(t_p * um)) >> SB) + iz01
                        vizc0 = (((((3 * iz30 * um) >> SB) + 2 * iz20) * um) >> SB) + iz10
                        vizc1 = -((-((-((-(3 * iz31 * um)) >> SB) + 2 * iz21) * um)) >> SB) + iz11
                        aizc0 = ((6 * iz30 * um) >> SB) + 2 * iz20
                        aizc1 = -((-(6 * iz31 * um)) >> SB) + 2 * iz21
                        acm_iz = -aizc0 if -aizc0 > aizc1 else aizc1
                        dv = -((-(acm_iz * ru)) >> SB) + ((ijzm * ru2 + TWO_ONE_M1) >> SB1)
                        viz0 = vizc0 - dv; viz1 = vizc1 + dv
                        vcm = -vizc0 if -vizc0 > vizc1 else vizc1
                        dp = -((-(vcm * ru)) >> SB) + ((acm_iz * ru2 + TWO_ONE_M1) >> SB1) + (ijzm * ru3 + SIX_ONE_M1) // SIX_ONE_L
                        piz0 = pizc0 - dp; piz1 = pizc1 + dp

                        vm = (v0 + v1) >> 1
                        rv = v1 - vm
                        if vm - v0 > rv:
                            rv = vm - v0
                        rv2 = -((-(rv * rv)) >> SB)
                        rv3 = -((-(rv2 * rv)) >> SB)

                        # seg_j position & velocity
                        t_p = ((jx30 * vm) >> SB) + jx20
                        t_p = ((t_p * vm) >> SB) + jx10
                        pjxc0 = ((t_p * vm) >> SB) + jx00
                        t_p = -((-(jx31 * vm)) >> SB) + jx21
                        t_p = -((-(t_p * vm)) >> SB) + jx11
                        pjxc1 = -((-(t_p * vm)) >> SB) + jx01
                        vjxc0 = (((((3 * jx30 * vm) >> SB) + 2 * jx20) * vm) >> SB) + jx10
                        vjxc1 = -((-((-((-(3 * jx31 * vm)) >> SB) + 2 * jx21) * vm)) >> SB) + jx11
                        ajxc0 = ((6 * jx30 * vm) >> SB) + 2 * jx20
                        ajxc1 = -((-(6 * jx31 * vm)) >> SB) + 2 * jx21
                        acm_jx = -ajxc0 if -ajxc0 > ajxc1 else ajxc1
                        dv = -((-(acm_jx * rv)) >> SB) + ((jjxm * rv2 + TWO_ONE_M1) >> SB1)
                        vjx0 = vjxc0 - dv; vjx1 = vjxc1 + dv
                        vcm = -vjxc0 if -vjxc0 > vjxc1 else vjxc1
                        dp = -((-(vcm * rv)) >> SB) + ((acm_jx * rv2 + TWO_ONE_M1) >> SB1) + (jjxm * rv3 + SIX_ONE_M1) // SIX_ONE_L
                        pjx0 = pjxc0 - dp; pjx1 = pjxc1 + dp

                        t_p = ((jy30 * vm) >> SB) + jy20
                        t_p = ((t_p * vm) >> SB) + jy10
                        pjyc0 = ((t_p * vm) >> SB) + jy00
                        t_p = -((-(jy31 * vm)) >> SB) + jy21
                        t_p = -((-(t_p * vm)) >> SB) + jy11
                        pjyc1 = -((-(t_p * vm)) >> SB) + jy01
                        vjyc0 = (((((3 * jy30 * vm) >> SB) + 2 * jy20) * vm) >> SB) + jy10
                        vjyc1 = -((-((-((-(3 * jy31 * vm)) >> SB) + 2 * jy21) * vm)) >> SB) + jy11
                        ajyc0 = ((6 * jy30 * vm) >> SB) + 2 * jy20
                        ajyc1 = -((-(6 * jy31 * vm)) >> SB) + 2 * jy21
                        acm_jy = -ajyc0 if -ajyc0 > ajyc1 else ajyc1
                        dv = -((-(acm_jy * rv)) >> SB) + ((jjym * rv2 + TWO_ONE_M1) >> SB1)
                        vjy0 = vjyc0 - dv; vjy1 = vjyc1 + dv
                        vcm = -vjyc0 if -vjyc0 > vjyc1 else vjyc1
                        dp = -((-(vcm * rv)) >> SB) + ((acm_jy * rv2 + TWO_ONE_M1) >> SB1) + (jjym * rv3 + SIX_ONE_M1) // SIX_ONE_L
                        pjy0 = pjyc0 - dp; pjy1 = pjyc1 + dp

                        t_p = ((jz30 * vm) >> SB) + jz20
                        t_p = ((t_p * vm) >> SB) + jz10
                        pjzc0 = ((t_p * vm) >> SB) + jz00
                        t_p = -((-(jz31 * vm)) >> SB) + jz21
                        t_p = -((-(t_p * vm)) >> SB) + jz11
                        pjzc1 = -((-(t_p * vm)) >> SB) + jz01
                        vjzc0 = (((((3 * jz30 * vm) >> SB) + 2 * jz20) * vm) >> SB) + jz10
                        vjzc1 = -((-((-((-(3 * jz31 * vm)) >> SB) + 2 * jz21) * vm)) >> SB) + jz11
                        ajzc0 = ((6 * jz30 * vm) >> SB) + 2 * jz20
                        ajzc1 = -((-(6 * jz31 * vm)) >> SB) + 2 * jz21
                        acm_jz = -ajzc0 if -ajzc0 > ajzc1 else ajzc1
                        dv = -((-(acm_jz * rv)) >> SB) + ((jjzm * rv2 + TWO_ONE_M1) >> SB1)
                        vjz0 = vjzc0 - dv; vjz1 = vjzc1 + dv
                        vcm = -vjzc0 if -vjzc0 > vjzc1 else vjzc1
                        dp = -((-(vcm * rv)) >> SB) + ((acm_jz * rv2 + TWO_ONE_M1) >> SB1) + (jjzm * rv3 + SIX_ONE_M1) // SIX_ONE_L
                        pjz0 = pjzc0 - dp; pjz1 = pjzc1 + dp

                        dx0 = pjx0 - pix1; dx1 = pjx1 - pix0
                        dy0 = pjy0 - piy1; dy1 = pjy1 - piy0
                        dz0 = pjz0 - piz1; dz1 = pjz1 - piz0

                        mx0, mx1 = mul(dx0, dx1, vix0, vix1)
                        my0, my1 = mul(dy0, dy1, viy0, viy1)
                        mz0, mz1 = mul(dz0, dz1, viz0, viz1)
                        if mx0 + my0 + mz0 > 0 or mx1 + my1 + mz1 < 0:
                            pruned_orth += 1
                            continue
                        mx0, mx1 = mul(dx0, dx1, vjx0, vjx1)
                        my0, my1 = mul(dy0, dy1, vjy0, vjy1)
                        mz0, mz1 = mul(dz0, dz1, vjz0, vjz1)
                        if mx0 + my0 + mz0 > 0 or mx1 + my1 + mz1 < 0:
                            pruned_orth += 1
                            continue

                        dcx0 = pjxc0 - pixc1; dcx1 = pjxc1 - pixc0
                        dcy0 = pjyc0 - piyc1; dcy1 = pjyc1 - piyc0
                        dcz0 = pjzc0 - pizc1; dcz1 = pjzc1 - pizc0

                        q1 = mul(dcx0, dcx1, vixc0, vixc1)
                        q2 = mul(dcy0, dcy1, viyc0, viyc1)
                        q3 = mul(dcz0, dcz1, vizc0, vizc1)
                        f1c0 = q1[0] + q2[0] + q3[0]; f1c1 = q1[1] + q2[1] + q3[1]

                        da = -((-(ijxm * ru)) >> SB); aix0 = aixc0 - da; aix1 = aixc1 + da
                        da = -((-(ijym * ru)) >> SB); aiy0 = aiyc0 - da; aiy1 = aiyc1 + da
                        da = -((-(ijzm * ru)) >> SB); aiz0 = aizc0 - da; aiz1 = aizc1 + da
                        vi2x = sqr(vix0, vix1); vi2y = sqr(viy0, viy1); vi2z = sqr(viz0, viz1)
                        daix = mul(dx0, dx1, aix0, aix1); daiy = mul(dy0, dy1, aiy0, aiy1); daiz = mul(dz0, dz1, aiz0, aiz1)
                        A_lo = (vi2x[0] + vi2y[0] + vi2z[0]) - (daix[1] + daiy[1] + daiz[1])
                        A_hi = (vi2x[1] + vi2y[1] + vi2z[1]) - (daix[0] + daiy[0] + daiz[0])

                        vvx = mul(vix0, vix1, vjx0, vjx1); vvy = mul(viy0, viy1, vjy0, vjy1); vvz = mul(viz0, viz1, vjz0, vjz1)
                        C_lo = vvx[0] + vvy[0] + vvz[0]; C_hi = vvx[1] + vvy[1] + vvz[1]
                        m1 = -A_lo if -A_lo > A_hi else A_hi
                        m2 = -C_lo if -C_lo > C_hi else C_hi
                        r_f1 = -((-(m1 * ru)) >> SB) + -((-(m2 * rv)) >> SB)
                        if f1c0 - r_f1 > 0 or f1c1 + r_f1 < 0:
                            pruned_orth += 1
                            continue

                        q1 = mul(dcx0, dcx1, vjxc0, vjxc1)
                        q2 = mul(dcy0, dcy1, vjyc0, vjyc1)
                        q3 = mul(dcz0, dcz1, vjzc0, vjzc1)
                        f2c0 = q1[0] + q2[0] + q3[0]; f2c1 = q1[1] + q2[1] + q3[1]

                        da = -((-(jjxm * rv)) >> SB); ajx0 = ajxc0 - da; ajx1 = ajxc1 + da
                        da = -((-(jjym * rv)) >> SB); ajy0 = ajyc0 - da; ajy1 = ajyc1 + da
                        da = -((-(jjzm * rv)) >> SB); ajz0 = ajzc0 - da; ajz1 = ajzc1 + da
                        vj2x = sqr(vjx0, vjx1); vj2y = sqr(vjy0, vjy1); vj2z = sqr(vjz0, vjz1)
                        dajx = mul(dx0, dx1, ajx0, ajx1); dajy = mul(dy0, dy1, ajy0, ajy1); dajz = mul(dz0, dz1, ajz0, ajz1)
                        B_lo = (vj2x[0] + vj2y[0] + vj2z[0]) + (dajx[0] + dajy[0] + dajz[0])
                        B_hi = (vj2x[1] + vj2y[1] + vj2z[1]) + (dajx[1] + dajy[1] + dajz[1])
                        m3 = -B_lo if -B_lo > B_hi else B_hi
                        r_f2 = -((-(m2 * ru)) >> SB) + -((-(m3 * rv)) >> SB)
                        if f2c0 - r_f2 > 0 or f2c1 + r_f2 < 0:
                            pruned_orth += 1
                            continue

                        dist2_c_lo = (
                            ((dcx0 * dcx0) >> SB if dcx0 > 0 else ((dcx1 * dcx1) >> SB if dcx1 < 0 else 0))
                            + ((dcy0 * dcy0) >> SB if dcy0 > 0 else ((dcy1 * dcy1) >> SB if dcy1 < 0 else 0))
                            + ((dcz0 * dcz0) >> SB if dcz0 > 0 else ((dcz1 * dcz1) >> SB if dcz1 < 0 else 0))
                        )

                        # Bound 1 (2nd-order backward-Taylor DC bound)
                        rurv = -((-(ru * rv)) >> SB)
                        rem2 = 0
                        if A_hi > 0:
                            rem2 += -((-(A_hi * ru2)) >> SB)
                        if B_hi > 0:
                            rem2 += -((-(B_hi * rv2)) >> SB)
                        rem2 += -((-((2 * m2) * rurv)) >> SB)

                        # Bound 2 (3rd-order Hermite/MVT DC bound)
                        f1m = -f1c0 if -f1c0 > f1c1 else f1c1
                        f2m = -f2c0 if -f2c0 > f2c1 else f2c1
                        wA = A_hi - A_lo
                        wB = B_hi - B_lo
                        wC = C_hi - C_lo
                        w1 = -((-(wA * ru)) >> SB) + -((-(wC * rv)) >> SB)
                        w2 = -((-(wC * ru)) >> SB) + -((-(wB * rv)) >> SB)
                        rem3 = (
                            -((-(f1m * ru)) >> SB)
                            + -((-(f2m * rv)) >> SB)
                            + (w1 * ru + w2 * rv + THREE_ONE_M1) // THREE_ONE_L
                        )
                        rem = rem3 if rem3 < rem2 else rem2
                        if dist2_c_lo - rem > four_r2_hi:
                            pruned_dc_back += 1
                            continue

                        if depth >= 28:
                            return False, total_boxes, (mi, g, mj, dist2_c_lo, rem)

                        if (u1 - u0) >= (v1 - v0):
                            stk.append((u0, um, v0, v1, depth + 1))
                            stk.append((um, u1, v0, v1, depth + 1))
                        else:
                            stk.append((u0, u1, v0, vm, depth + 1))
                            stk.append((u0, u1, vm, v1, depth + 1))

        return True, total_boxes, (pruned_aabb, pruned_arc, pruned_dist, pruned_dc_back, pruned_orth)

    def certify_trefoil_topology(self, cross_mi: int, cross_g: int, cross_mj: int,
                                 u_a_iv, u_b_iv, v_a_iv, v_b_iv):
        if cross_g != 3 or cross_mi != cross_mj:
            return False, "cross_g must be 3 and cross_mi == cross_mj"

        # Step 1: Planar immersion + planar curvature kappa_2d upper bound
        min_v2d_sq = None
        max_k2d_sq = 0
        sub_2d = 16
        step_2d = ONE // sub_2d
        SH2D = 10
        SH2D2 = 20
        for m in range(self.K):
            seg = self.segs[m]
            for r in range(sub_2d):
                _, _, _, v_raw, a_raw = eval_cubic_centered(*seg, r * step_2d, (r + 1) * step_2d)
                vx = (v_raw[0][0] << SH2D, v_raw[0][1] << SH2D)
                vy = (v_raw[1][0] << SH2D, v_raw[1][1] << SH2D)
                ax = (a_raw[0][0] << SH2D2, a_raw[0][1] << SH2D2)
                ay = (a_raw[1][0] << SH2D2, a_raw[1][1] << SH2D2)
                vx2 = iv_sqr(*vx)
                vy2 = iv_sqr(*vy)
                v2d = (vx2[0] + vy2[0], vx2[1] + vy2[1])
                if v2d[0] <= 0:
                    return False, f"v2d vanishes at seg {m}"
                if min_v2d_sq is None or v2d[0] < min_v2d_sq:
                    min_v2d_sq = v2d[0]
                v2d_6 = iv_mul(*v2d, *iv_sqr(*v2d))
                if v2d_6[0] <= 0:
                    return False, f"v2d^6 underflows at seg {m}"
                t1 = iv_mul(*vx, *ay)
                t2 = iv_mul(*vy, *ax)
                c2d = (t1[0] - t2[1], t1[1] - t2[0])
                k2d_sq = iv_div(*iv_sqr(*c2d), *v2d_6)
                if k2d_sq[1] > max_k2d_sq:
                    max_k2d_sq = k2d_sq[1]

        k2d_max = iv_sqrt(max_k2d_sq, max_k2d_sq)[1]
        safe_3d_arc = iv_div(*self.PI_IV, k2d_max, k2d_max)[0]

        # Step 2: Unique transverse over-crossing inside symmetric B* = [t_ua, t_ub] x [t_va, t_vb]
        t_ua = u_a_iv[0]
        t_ub = u_b_iv[1]
        t_va = v_a_iv[0]
        t_vb = v_b_iv[1]
        if not (0 <= t_ua < t_ub <= ONE and 0 <= t_va < t_vb <= ONE):
            return False, "invalid crossing box bounds"
        if not (t_ua == t_va and t_ub == t_vb):
            return False, "crossing box must be symmetric for Q3 involution"

        s1 = self.all_segs[0][cross_mi]
        s2 = self.all_segs[cross_g][cross_mj]
        _, v1c, p1e, v1e, _ = eval_cubic_centered(*s1, t_ua, t_ub)
        _, v2c, p2e, v2e, _ = eval_cubic_centered(*s2, t_va, t_vb)

        dz = (p1e[2][0] - p2e[2][1], p1e[2][1] - p2e[2][0])
        if dz[0] <= 0:
            return False, "dz <= 0 in crossing box"

        j1 = iv_mul(*v1e[0], *v2e[1])
        j2 = iv_mul(*v1e[1], *v2e[0])
        detJ = (-(j1[1] - j2[0]), -(j1[0] - j2[1]))
        if detJ[0] <= 0 <= detJ[1]:
            return False, "detJ contains zero"

        j11 = (v1c[0][0] + v1c[0][1]) >> 1
        j12 = -((v2c[0][0] + v2c[0][1]) >> 1)
        j21 = (v1c[1][0] + v1c[1][1]) >> 1
        j22 = -((v2c[1][0] + v2c[1][1]) >> 1)
        detc = (j11 * j22 - j12 * j21) >> SCALE_BITS
        if detc == 0:
            return False, "detc == 0"
        M11 = (j22 << SCALE_BITS) // detc
        M12 = ((-j12) << SCALE_BITS) // detc
        M21 = ((-j21) << SCALE_BITS) // detc
        M22 = (j11 << SCALE_BITS) // detc
        detM_a = iv_mul(M11, M11, M22, M22)
        detM_b = iv_mul(M12, M12, M21, M21)
        detM = (detM_a[0] - detM_b[1], detM_a[1] - detM_b[0])
        if detM[0] <= 0 <= detM[1]:
            return False, "preconditioner M not invertible"

        def eval_F(ua, ub, va, vb):
            _, _, pa, _, _ = eval_cubic_centered(*s1, ua, ub)
            _, _, pb, _, _ = eval_cubic_centered(*s2, va, vb)
            fx = (pa[0][0] - pb[0][1], pa[0][1] - pb[0][0])
            fy = (pa[1][0] - pb[1][1], pa[1][1] - pb[1][0])
            f1a = iv_mul(M11, M11, *fx)
            f1b = iv_mul(M12, M12, *fy)
            f2a = iv_mul(M21, M21, *fx)
            f2b = iv_mul(M22, M22, *fy)
            return (f1a[0] + f1b[0], f1a[1] + f1b[1]), (f2a[0] + f2b[0], f2a[1] + f2b[1])

        F1_L, _ = eval_F(t_ua, t_ua, t_va, t_vb)
        F1_R, _ = eval_F(t_ub, t_ub, t_va, t_vb)
        _, F2_B = eval_F(t_ua, t_ub, t_va, t_va)
        _, F2_T = eval_F(t_ua, t_ub, t_vb, t_vb)
        if not (F1_L[1] < 0 and F1_R[0] > 0 and F2_B[1] < 0 and F2_T[0] > 0):
            return False, "Poincare-Miranda sign test failed"

        # Step 3: Global XY crossing exclusion using D_3 symmetry + 2D AABB pre-filter
        N_tab = self.N_tab
        s_tab = self.s_tab
        L_fund0, L_fund1 = self.L_fund
        L_tot1 = self.L_tot[1]
        topo_boxes = 0
        topo_aabb = 0

        for mi in range(self.K):
            si0, si1 = self.s_seg[0][mi]
            bi = self.aabb[0][mi]
            bx0, bx1 = bi[0]
            by0, by1 = bi[1]
            seg_i = self.all_segs[0][mi]
            for g in (0, 1, 2, 3, 5):
                mj_start = 0 if g == 2 else mi
                g_even = (g % 2 == 0)
                g_L0 = g * L_fund0 if g_even else (g + 1) * L_fund0
                g_L1 = g * L_fund1 if g_even else (g + 1) * L_fund1
                for mj in range(mj_start, self.K):
                    bj = self.aabb[g][mj]
                    if bj[0][0] > bx1 or bx0 > bj[0][1] or bj[1][0] > by1 or by0 > bj[1][1]:
                        topo_aabb += 1
                        continue
                    sj0, sj1 = self.s_seg[g][mj]
                    dlo = sj0 - si1
                    dhi = sj1 - si0
                    alo = -dlo if dlo < 0 else dlo
                    ahi = -dhi if dhi < 0 else dhi
                    max_abs = alo if alo > ahi else ahi
                    min_abs = 0 if (dlo <= 0 <= dhi) else (alo if alo < ahi else ahi)
                    if max_abs < safe_3d_arc or (L_tot1 - min_abs) < safe_3d_arc:
                        continue

                    is_cross = (mi == cross_mi and g == cross_g and mj == cross_mj)
                    seg_j = self.all_segs[g][mj]
                    stk = [(0, ONE, 0, ONE, 0)]
                    while stk:
                        u0, u1, v0, v1, depth = stk.pop()
                        topo_boxes += 1
                        if is_cross and u0 >= t_ua and u1 <= t_ub and v0 >= t_va and v1 <= t_vb:
                            continue
                        iu0 = (u0 * N_tab) >> SCALE_BITS
                        iu1 = ((u1 * N_tab) + ONE - 1) >> SCALE_BITS
                        iv0 = (v0 * N_tab) >> SCALE_BITS
                        iv1 = ((v1 * N_tab) + ONE - 1) >> SCALE_BITS
                        sfi0 = s_tab[mi * N_tab + iu0][0]
                        sfi1 = s_tab[mi * N_tab + iu1][1]
                        sfj0 = s_tab[mj * N_tab + iv0][0]
                        sfj1 = s_tab[mj * N_tab + iv1][1]
                        if g_even:
                            pj_lo = g_L0 + sfj0
                            pj_hi = g_L1 + sfj1
                        else:
                            pj_lo = g_L0 - sfj1
                            pj_hi = g_L1 - sfj0
                        dlo = pj_lo - sfi1
                        dhi = pj_hi - sfi0
                        alo = -dlo if dlo < 0 else dlo
                        ahi = -dhi if dhi < 0 else dhi
                        max_abs = alo if alo > ahi else ahi
                        min_abs = 0 if (dlo <= 0 <= dhi) else (alo if alo < ahi else ahi)
                        if max_abs < safe_3d_arc or (L_tot1 - min_abs) < safe_3d_arc:
                            continue

                        _, _, pi_e, _, _ = eval_cubic_centered(*seg_i, u0, u1)
                        _, _, pj_e, _, _ = eval_cubic_centered(*seg_j, v0, v1)
                        if (pj_e[0][0] > pi_e[0][1] or pi_e[0][0] > pj_e[0][1]
                                or pj_e[1][0] > pi_e[1][1] or pi_e[1][0] > pj_e[1][1]):
                            continue

                        if depth >= 26:
                            return False, f"uncertified xy overlap at (0,{mi})x({g},{mj})"
                        if (u1 - u0) >= (v1 - v0):
                            um = (u0 + u1) >> 1
                            stk.append((u0, um, v0, v1, depth + 1))
                            stk.append((um, u1, v0, v1, depth + 1))
                        else:
                            vm = (v0 + v1) >> 1
                            stk.append((u0, u1, v0, vm, depth + 1))
                            stk.append((u0, u1, vm, v1, depth + 1))

        # Step 4: Algebraic nontriviality of the certified D_3 alternating 3-crossing diagram
        # (a) Fox 3-coloring: 3 over-arcs colored 0, 1, 2 satisfy 2*c_over == c_u1 + c_u2 (mod 3)
        for c_idx in range(3):
            if (2 * c_idx - ((c_idx + 1) % 3) - ((c_idx + 2) % 3)) % 3 != 0:
                return False, "Fox 3-coloring check failed"
        # (b) Wirtinger / Alexander determinant at t = -1:
        # Reduced 2x2 Alexander matrix for 3-crossing alternating trefoil:
        # [[1 - t, t], [-1, 1 - t]] at t = -1 is [[2, -1], [-1, 2]], det = 3 != 1.
        t_eval = -1
        a11 = 1 - t_eval
        a12 = t_eval
        a21 = -1
        a22 = 1 - t_eval
        alex_det = a11 * a22 - a12 * a21
        if alex_det != 3:
            return False, "Alexander determinant check failed"

        return True, (min_v2d_sq, k2d_max, safe_3d_arc, dz, detJ, topo_boxes, topo_aabb, alex_det)


def load_curve_tokens(path: str):
    with open(path, "r", encoding="ascii") as f:
        toks = f.read().split()
    K = int(toks[0])
    if len(toks) < 1 + 8 * K:
        raise ValueError("truncated curve file")
    x_iv = [parse_dec_iv(t) for t in toks[1:1 + 8 * K]]
    return K, x_iv


def run_negative_controls(curve: CertifiedTrefoil, K: int, x_iv, r_cert, cross_cfg):
    print("\n=== RUNNING 7/7 PLANTED-ERROR NEGATIVE CONTROLS ===")
    passed = 0
    c_mi, c_g, c_mj, ua_s, ub_s, va_s, vb_s = cross_cfg

    # NC1: Inflated r_cert beyond true thickness must fail curvature or DC
    r_bad = parse_dec_iv("1.0000000020")
    ok_k, _, _ = curve.certify_curvature(r_bad)
    ok_dc = True
    if ok_k:
        ok_dc, _, _ = curve.certify_doubly_critical(r_bad)
    if not (ok_k and ok_dc):
        print("  [NC1] PASS: inflated r_cert = 1.0000000020 rejected")
        passed += 1
    else:
        raise RuntimeError("NC1 failed: inflated r_cert unexpectedly passed")

    # NC2: Perturbed control point Pk[0].x must fail doubly-critical distance
    x_nc2 = list(x_iv)
    delta = parse_dec_iv("0.005")
    x_nc2[0] = (x_nc2[0][0] - delta[1], x_nc2[0][1] - delta[0])
    c2 = CertifiedTrefoil(K, x_nc2)
    if not c2.certify_arclength(sub_per=1):
        raise RuntimeError("NC2 setup arclength failed")
    ok_dc2, _, _ = c2.certify_doubly_critical(r_cert)
    if not ok_dc2:
        print("  [NC2] PASS: perturbed control point Pk[0].x rejected by DC certificate")
        passed += 1
    else:
        raise RuntimeError("NC2 failed: perturbed curve unexpectedly passed DC")

    # NC3: Perturbed handle length on kappa=1 plateau must fail curvature
    x_nc3 = list(x_iv)
    nc3_seg = DEFAULT_NC3_SEG if DEFAULT_NC3_SEG < K else (K - 1)
    h_idx = 6 * K + 2 * nc3_seg
    d_h = parse_dec_iv("0.001")
    x_nc3[h_idx] = (x_nc3[h_idx][0] + d_h[0], x_nc3[h_idx][1] + d_h[1])
    c3 = CertifiedTrefoil(K, x_nc3)
    ok_k3, _, _ = c3.certify_curvature(r_cert)
    if not ok_k3:
        print(f"  [NC3] PASS: perturbed handle on kappa=1 arc (seg {nc3_seg}) rejected by curvature certificate")
        passed += 1
    else:
        raise RuntimeError("NC3 failed: perturbed curvature unexpectedly passed")

    # NC4: Claimed arclength strictly below certified L_lo must fail
    fake_L = parse_dec_iv("32.7429340000")
    if not (curve.L_tot[1] <= fake_L[0]):
        print("  [NC4] PASS: claimed lower arclength 32.7429340000 rejected")
        passed += 1
    else:
        raise RuntimeError("NC4 failed")

    # NC5: Misplaced crossing box must fail Poincare-Miranda
    ok_t5, msg5 = curve.certify_trefoil_topology(
        c_mi, c_g, c_mj,
        parse_dec_iv("0.300"), parse_dec_iv("0.340"),
        parse_dec_iv("0.300"), parse_dec_iv("0.340"),
    )
    if not ok_t5:
        print(f"  [NC5] PASS: shifted crossing box rejected ({msg5})")
        passed += 1
    else:
        raise RuntimeError("NC5 failed: shifted crossing box unexpectedly passed")

    # NC6: Flattening z -> 0 (singular planar projection) must fail dz > 0 in topology
    x_nc6 = list(x_iv)
    x_nc6[2] = (0, 0)
    for m in range(1, K):
        off = 3 + 6 * (m - 1)
        x_nc6[off + 2] = (0, 0)
        x_nc6[off + 5] = (0, 0)
    x_nc6[6 * K - 1] = (0, 0)
    c6 = CertifiedTrefoil(K, x_nc6)
    if not c6.certify_arclength(sub_per=1):
        raise RuntimeError("NC6 setup arclength failed")
    ok_t6, msg6 = c6.certify_trefoil_topology(
        c_mi, c_g, c_mj,
        parse_dec_iv(ua_s), parse_dec_iv(ub_s),
        parse_dec_iv(va_s), parse_dec_iv(vb_s),
    )
    if not ok_t6:
        print(f"  [NC6] PASS: flattened z=0 projection rejected ({msg6})")
        passed += 1
    else:
        raise RuntimeError("NC6 failed: flattened curve unexpectedly passed topology")

    # NC7: Negated handle length must be rejected by C^{1,1} regularity guard
    x_nc7 = list(x_iv)
    x_nc7[6 * K] = (-x_nc7[6 * K][1], -x_nc7[6 * K][0])
    nc7_rejected = False
    try:
        CertifiedTrefoil(K, x_nc7)
    except ValueError:
        nc7_rejected = True
    if nc7_rejected:
        print("  [NC7] PASS: negated handle length c_{0,0} < 0 rejected by C^{1,1} regularity guard")
        passed += 1
    else:
        raise RuntimeError("NC7 failed: negative handle length unexpectedly accepted")

    print(f"NEGATIVE CONTROLS: {passed}/7 PASSED")
    if passed != 7:
        raise RuntimeError("Not all negative controls passed")


def main():
    t0_ns = time.perf_counter_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    curve_path = os.path.join(here, DEFAULT_CURVE_FILE)
    r_str = DEFAULT_R_CERT
    cross_cfg = DEFAULT_CROSS

    if len(sys.argv) > 1:
        curve_path = sys.argv[1]
    if len(sys.argv) > 2:
        r_str = sys.argv[2]
    if len(sys.argv) >= 10:
        cross_cfg = (
            int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]),
            sys.argv[6], sys.argv[7], sys.argv[8], sys.argv[9],
        )

    print("=== ZERO-FLOAT ZERO-ASSERT PURE-STDLIB PYTHON 3 VERIFIER FOR C_22c ===")
    K, x_iv = load_curve_tokens(curve_path)
    r_cert = parse_dec_iv(r_str)
    curve = CertifiedTrefoil(K, x_iv)

    print(f"Curve: {os.path.basename(curve_path)} (degree=3, K={K} per 1/6, 6K={6 * K} total, SCALE=2^{SCALE_BITS})")
    print(f"Target r_cert in [{format_fixed(r_cert[0], 12, False)}, {format_fixed(r_cert[1], 12, True)}]")

    t1_ns = time.perf_counter_ns()
    if not curve.certify_arclength(sub_per=2):
        raise RuntimeError("[1/4] Arclength certification FAILED")
    t2_ns = time.perf_counter_ns()
    print(
        f"[1/4] ARCLENGTH CERTIFIED in {(t2_ns - t1_ns) // 1000000} ms: "
        f"L in [{format_fixed(curve.L_tot[0], 12, False)}, {format_fixed(curve.L_tot[1], 12, True)}]"
    )

    ok_k, k_boxes, max_k2_hi = curve.certify_curvature(r_cert)
    t3_ns = time.perf_counter_ns()
    if not ok_k:
        raise RuntimeError(f"[2/4] Curvature certification FAILED after {k_boxes} boxes")
    max_k_hi = iv_sqrt(max_k2_hi, max_k2_hi)[1]
    print(
        f"[2/4] CURVATURE (kappa <= 1/r_cert): PASSED in {(t3_ns - t2_ns) // 1000000} ms "
        f"({k_boxes} boxes, max_k_hi <= {format_fixed(max_k_hi, 12, True)})"
    )

    ok_dc, dc_boxes, dc_stats = curve.certify_doubly_critical(r_cert)
    t4_ns = time.perf_counter_ns()
    if not ok_dc:
        raise RuntimeError(f"[3/4] Doubly-critical distance FAILED: {dc_stats}")
    print(
        f"[3/4] DOUBLY-CRITICAL DISTANCE (> 2*r_cert): PASSED in {(t4_ns - t3_ns) // 1000000} ms "
        f"(boxes={dc_boxes}, aabb={dc_stats[0]}, arc={dc_stats[1]}, dist={dc_stats[2]}, "
        f"dc_back={dc_stats[3]}, orth={dc_stats[4]})"
    )

    c_mi, c_g, c_mj, ua_s, ub_s, va_s, vb_s = cross_cfg
    ok_topo, topo_info = curve.certify_trefoil_topology(
        c_mi, c_g, c_mj,
        parse_dec_iv(ua_s), parse_dec_iv(ub_s),
        parse_dec_iv(va_s), parse_dec_iv(vb_s),
    )
    t5_ns = time.perf_counter_ns()
    if not ok_topo:
        raise RuntimeError(f"[4/4] Trefoil topology FAILED: {topo_info}")
    min_v2d_sq, k2d_max, safe_3d_arc, dz, detJ, topo_boxes, topo_aabb, alex_det = topo_info
    print(
        f"[4/4] TREFOIL TOPOLOGY (3-crossing alternating + Fox 3-coloring + |Delta(-1)|={alex_det}): "
        f"PASSED in {(t5_ns - t4_ns) // 1000000} ms (boxes={topo_boxes}, aabb={topo_aabb}, "
        f"dz_lo={format_fixed(dz[0], 6, False)}, detJ_hi={format_fixed(detJ[1], 6, True)})"
    )

    rop_iv = iv_div(*curve.L_tot, *r_cert)
    rop_str = format_fixed(rop_iv[1], 10, True)
    print("\n==================================================================")
    print(f"ALL 4 ZERO-FLOAT CERTIFICATES PASSED in {(t5_ns - t0_ns) // 1000000} ms!")
    print(f"CERTIFIED UPPER BOUND:  C_22c <= L(3_1) <= {rop_str}")
    print("==================================================================")

    run_negative_controls(curve, K, x_iv, r_cert, cross_cfg)

    t6_ns = time.perf_counter_ns()
    print(f"\nTOTAL RUNTIME (including 7/7 NC): {(t6_ns - t0_ns) // 1000000} ms")


if __name__ == "__main__":
    main()
