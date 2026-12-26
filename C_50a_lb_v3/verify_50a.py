#!/usr/bin/env python3
"""Standalone pure-Python-stdlib ZERO-FLOAT, ZERO-ASSERT verifier for Constant 50a
(Quantum Max Cut approximation ratio lower bound: C_50a >= 313/500 = 0.626).

Properties:
  - Pure Python 3 stdlib ONLY (ZERO float literals, ZERO float/round calls,
    ZERO ast.Div '/' operator, ZERO assert statements, ZERO math/decimal/numpy).
  - Strict JSON loader rejecting any float literal or NaN/Infinity constant.
  - Verifies exact 8x8 Z[i] Pauli triangle positivity identity D^2 = 6D (D = D^*).
  - Verifies exact 4x4 Z[i] Bell-basis rank-1 partial-singlet identities.
  - Certifies multi-shell piecewise-radial + polynomial-angular axisymmetric 3D
    Gaussian rounding maps via:
      (a) Exact polynomial positivity P_m(t)/t > 0 on [0, 1].
      (b) Exact Chebyshev l1-residual + IVT positivity Q_m(2*t^2 - 1) > 0 and
          1 - delta_m <= Q_m(2*t^2 - 1)^2 * D_m(t^2) <= 1 + delta_m for all t in [0, 1],
          implying (1 - delta_m) Q_m(2*t^2 - 1) <= D_m(t^2)^(-1/2) <= (1 + delta_m) Q_m(2*t^2 - 1).
      (c) Exact outward-rounded all-positive Kummer incomplete-gamma radial shell weights
          (via halved alternating exp(-R^2/2) and exact geometric tail bound).
      (d) Exact trig-Chebyshev integral recurrence I(a, b, k) and Parseval-bounded
          Mehler-Hermite series with explicit nonnegativity & opposite-parity zero checks.
  - Certifies exp_unif and continuous-threshold hyb_cont (single global tau ~ Unif[tau_a, tau_b],
    1/2 <= tau_a < tau_b <= 1, deterministic matching with zero Edmonds) gap-free
    over the entire closed interval s in [-1, 1/3] via adaptive rational subdivision.
  - Executes 20/20 planted-error adversarial negative controls (including real margin-failing
    evaluator mutations, exact 8x8 3-qubit commuting-circuit matrix check, and two-parity anchors).
"""

import argparse
import copy
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
import os
import sys
import tempfile


D_SCALE = 10 ** 24
D_COEFF = 10 ** 26


class VerificationError(Exception):
    """Raised whenever any mathematical, structural, or policy check fails."""


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


def reject_json_float(s):
    raise VerificationError(f"Floating-point literal forbidden in exact JSON: {s!r}")


def reject_json_constant(s):
    raise VerificationError(f"Non-finite JSON constant forbidden: {s!r}")


def reject_duplicate_keys(pairs):
    out = {}
    for k, v in pairs:
        check(k not in out, f"Duplicate JSON key forbidden: {k!r}")
        out[k] = v
    return out


def load_strict_json(path):
    with open(path, "rb") as f:
        raw = f.read()
    digest = hashlib.sha256(raw).hexdigest()
    data = json.loads(
        raw.decode("utf-8"),
        parse_float=reject_json_float,
        parse_constant=reject_json_constant,
        object_pairs_hook=reject_duplicate_keys,
    )
    return data, digest


def frac_div(a, b):
    check(b != 0, "Division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def to_lo_i(fr, scale=D_SCALE):
    return (fr.numerator * scale) // fr.denominator


def to_hi_i(fr, scale=D_SCALE):
    return (fr.numerator * scale + fr.denominator - 1) // fr.denominator


def imul_lo(a_i, b_i, scale=D_SCALE):
    return (a_i * b_i) // scale


def imul_hi(a_i, b_i, scale=D_SCALE):
    return (a_i * b_i + scale - 1) // scale


def isqrt_exact(n):
    check(isinstance(n, int) and n >= 0, "isqrt domain error")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b, scale=D_SCALE):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    lo = min(p0, p1, p2, p3)
    hi = max(p0, p1, p2, p3)
    return (lo // scale, (hi + scale - 1) // scale)


def iv_scale_rat(c_fr, iv, scale=D_COEFF):
    c_lo = to_lo_i(c_fr, scale)
    c_hi = to_hi_i(c_fr, scale)
    return iv_mul((c_lo, c_hi), iv, scale=scale)


def iv_sq_int(iv, scale=D_COEFF):
    lo, hi = iv
    if lo >= 0:
        return ((lo * lo) // scale, (hi * hi + scale - 1) // scale)
    if hi <= 0:
        return ((hi * hi) // scale, (lo * lo + scale - 1) // scale)
    m = -lo if -lo > hi else hi
    return (0, (m * m + scale - 1) // scale)


def iv_sqrt_frac(y, prec_denom=10 ** 24):
    check(y >= 0, "sqrt of negative rational")
    if y == 0:
        return (Fraction(0), Fraction(0))
    p = y.numerator
    q = y.denominator
    m_int = p * q * prec_denom * prec_denom
    r = isqrt_exact(m_int)
    denom = q * prec_denom
    return (Fraction(r, denom), Fraction(r + 1, denom))


def iv_sqrt_int(iv, scale=D_COEFF):
    check(iv[0] >= 0, "iv_sqrt_int requires nonnegative lower bound")
    lo = isqrt_exact(iv[0] * scale)
    hi_sq = iv[1] * scale
    hi = isqrt_exact(hi_sq)
    if hi * hi < hi_sq:
        hi += 1
    return (lo, hi)


def iv_div_pos_int(a_iv, b_iv, scale=D_COEFF):
    check(b_iv[0] > 0, "iv_div_pos_int requires strictly positive denominator")
    p0 = (a_iv[0] * scale) // b_iv[0]
    p1 = (a_iv[0] * scale) // b_iv[1]
    p2 = (a_iv[1] * scale) // b_iv[0]
    p3 = (a_iv[1] * scale) // b_iv[1]
    q0 = (a_iv[0] * scale + b_iv[0] - 1) // b_iv[0]
    q1 = (a_iv[0] * scale + b_iv[1] - 1) // b_iv[1]
    q2 = (a_iv[1] * scale + b_iv[0] - 1) // b_iv[0]
    q3 = (a_iv[1] * scale + b_iv[1] - 1) // b_iv[1]
    return (min(p0, p1, p2, p3), max(q0, q1, q2, q3))


@lru_cache(None)
def factorial(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


@lru_cache(None)
def comb(n, k):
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


@lru_cache(None)
def double_factorial(n):
    if n <= 0:
        return 1
    out = 1
    for k in range(n, 0, -2):
        out *= k
    return out


# --- Exact 8x8 Z[i] Pauli triangle & 4x4 Z[i] Bell rank-1 checks ---

def verify_pauli_triangle_8x8(corrupt_sign=False):
    def cmul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def cadd(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def kron(A, B):
        na, nb = len(A), len(B)
        out = [[(0, 0)] * (na * nb) for _ in range(na * nb)]
        for i in range(na):
            for j in range(na):
                for k in range(nb):
                    for l in range(nb):
                        out[i * nb + k][j * nb + l] = cmul(A[i][j], B[k][l])
        return out

    def kron3(A, B, C):
        return kron(kron(A, B), C)

    def m_add(A, B):
        n = len(A)
        return [[cadd(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]

    def m_mul(A, B):
        n = len(A)
        out = [[(0, 0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                s = (0, 0)
                for k in range(n):
                    s = cadd(s, cmul(A[i][k], B[k][j]))
                out[i][j] = s
        return out

    I2 = [[(1, 0), (0, 0)], [(0, 0), (1, 0)]]
    X2 = [[(0, 0), (1, 0)], [(1, 0), (0, 0)]]
    Y2 = [[(0, 0), (0, -1)], [(0, 1), (0, 0)]]
    Z2 = [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]]
    if corrupt_sign:
        Y2 = [[(0, 0), (0, 1)], [(0, 1), (0, 0)]]

    T12 = m_add(m_add(kron3(X2, X2, I2), kron3(Y2, Y2, I2)), kron3(Z2, Z2, I2))
    T13 = m_add(m_add(kron3(X2, I2, X2), kron3(Y2, I2, Y2)), kron3(Z2, I2, Z2))
    T23 = m_add(m_add(kron3(I2, X2, X2), kron3(I2, Y2, Y2)), kron3(I2, Z2, Z2))
    I8 = kron3(I2, I2, I2)
    I8_3 = [[(3 * I8[i][j][0], 3 * I8[i][j][1]) for j in range(8)] for i in range(8)]
    D = m_add(m_add(I8_3, T12), m_add(T13, T23))

    for i in range(8):
        for j in range(8):
            check(D[i][j][0] == D[j][i][0] and D[i][j][1] == -D[j][i][1],
                  f"8x8 Pauli D not Hermitian at ({i},{j})")

    tr_re = 0
    tr_im = 0
    for i in range(8):
        tr_re += D[i][i][0]
        tr_im += D[i][i][1]
    check(tr_re == 24 and tr_im == 0, f"8x8 Pauli tr(D) != 24: ({tr_re}, {tr_im})")

    D2 = m_mul(D, D)
    for i in range(8):
        for j in range(8):
            check(D2[i][j] == (6 * D[i][j][0], 6 * D[i][j][1]),
                  f"8x8 Pauli D^2 != 6D at ({i},{j})")
    return True


def verify_bell_rank1_4x4(corrupt_bell=False):
    def cmul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def cadd(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def csub(a, b):
        return (a[0] - b[0], a[1] - b[1])

    def kron2(A, B):
        out = [[(0, 0)] * 4 for _ in range(4)]
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    for l in range(2):
                        out[2 * i + k][2 * j + l] = cmul(A[i][j], B[k][l])
        return out

    def m_mul(A, B):
        out = [[(0, 0)] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(4):
                s = (0, 0)
                for k in range(4):
                    s = cadd(s, cmul(A[i][k], B[k][j]))
                out[i][j] = s
        return out

    def m_add(A, B):
        return [[cadd(A[i][j], B[i][j]) for j in range(4)] for i in range(4)]

    def m_sub(A, B):
        return [[csub(A[i][j], B[i][j]) for j in range(4)] for i in range(4)]

    def m_dag(A):
        return [[(A[j][i][0], -A[j][i][1]) for j in range(4)] for i in range(4)]

    I2 = [[(1, 0), (0, 0)], [(0, 0), (1, 0)]]
    X2 = [[(0, 0), (1, 0)], [(1, 0), (0, 0)]]
    Y2 = [[(0, 0), (0, -1)], [(0, 1), (0, 0)]]
    Z2 = [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]]
    if corrupt_bell:
        X2 = [[(0, 0), (-1, 0)], [(1, 0), (0, 0)]]

    U = [
        [(0, 0), (1, 0), (-1, 0), (0, 0)],
        [(1, 0), (0, 0), (0, 0), (1, 0)],
        [(1, 0), (0, 0), (0, 0), (-1, 0)],
        [(0, 0), (1, 0), (1, 0), (0, 0)],
    ]
    Ud = m_dag(U)

    UUd = m_mul(U, Ud)
    for i in range(4):
        for j in range(4):
            exp = (2, 0) if i == j else (0, 0)
            check(UUd[i][j] == exp, "4x4 Bell basis orthogonality failed")

    I4 = kron2(I2, I2)
    fourH = m_sub(m_sub(m_sub(I4, kron2(X2, X2)), kron2(Y2, Y2)), kron2(Z2, Z2))
    fourH_b = m_mul(m_mul(U, fourH), Ud)
    for i in range(4):
        for j in range(4):
            exp = (8, 0) if (i == 0 and j == 0) else (0, 0)
            check(fourH_b[i][j] == exp, f"4x4 Bell 4H_12 check failed at ({i},{j})")

    Zp_b = m_mul(m_mul(U, m_add(kron2(Z2, I2), kron2(I2, Z2))), Ud)
    for i in range(4):
        for j in range(4):
            exp = (4, 0) if ((i == 1 and j == 2) or (i == 2 and j == 1)) else (0, 0)
            check(Zp_b[i][j] == exp, f"4x4 Bell Z1+Z2 check failed at ({i},{j})")

    Xm_b = m_mul(m_mul(U, m_sub(kron2(X2, I2), kron2(I2, X2))), Ud)
    for i in range(4):
        for j in range(4):
            exp = (-4, 0) if ((i == 0 and j == 2) or (i == 2 and j == 0)) else (0, 0)
            check(Xm_b[i][j] == exp, f"4x4 Bell X1-X2 check failed at ({i},{j})")

    Zm_b = m_mul(m_mul(U, m_sub(kron2(Z2, I2), kron2(I2, Z2))), Ud)
    Xp_b = m_mul(m_mul(U, m_add(kron2(X2, I2), kron2(I2, X2))), Ud)
    Y1_b = m_mul(m_mul(U, kron2(Y2, I2)), Ud)
    Y2_b = m_mul(m_mul(U, kron2(I2, Y2)), Ud)
    # Pin ALL 16 complex entries of Zm_b, Xp_b, Y1_b, and Y2_b
    exp_Zm = {(0, 3): (4, 0), (3, 0): (4, 0)}
    exp_Xp = {(1, 3): (4, 0), (3, 1): (4, 0)}
    exp_Y1 = {(0, 1): (0, -2), (1, 0): (0, 2), (2, 3): (0, -2), (3, 2): (0, 2)}
    exp_Y2 = {(0, 1): (0, 2), (1, 0): (0, -2), (2, 3): (0, -2), (3, 2): (0, 2)}
    for i in range(4):
        for j in range(4):
            check(Zm_b[i][j] == exp_Zm.get((i, j), (0, 0)), f"4x4 Bell Z1-Z2 entry mismatch at ({i},{j})")
            check(Xp_b[i][j] == exp_Xp.get((i, j), (0, 0)), f"4x4 Bell X1+X2 entry mismatch at ({i},{j})")
            check(Y1_b[i][j] == exp_Y1.get((i, j), (0, 0)), f"4x4 Bell Y1 entry mismatch at ({i},{j})")
            check(Y2_b[i][j] == exp_Y2.get((i, j), (0, 0)), f"4x4 Bell Y2 entry mismatch at ({i},{j})")
    return True


def verify_commuting_circuit_3qubit_8x8(corrupt_circuit=False):
    """Exact non-circular 8x8 Z[i] matrix verification of the 3-qubit commuting circuit
      U = exp(+i (a/2) Y0 Y1) * exp(+i (b/2) Y1 Y2) applied to |000>
    at distinct rational Pythagorean half-angles cos(a/2)=4/5, sin(a/2)=3/5 (cos a=7/25, sin a=24/25)
    and cos(b/2)=12/13, sin(b/2)=5/13 (cos b=119/169, sin b=120/169).
    Explicitly builds the 8x8 Z[i] gate matrices G_a = 4*I8 + i*3*(Y0 x Y1 x I2) and
    G_b = 12*I8 + i*5*(I2 x Y1 x Y2), computes psi = G_a * (G_b * |000>) by matrix multiplication,
    and machine-verifies <ZZI>=cos b, <XYI>=-sin a, <YXI>=-sin a cos b, <ZIZ>=cos a cos b,
    <XIX>=+sin a sin b, and <YIY>=<XIY>=<YIX>=0 identically.
    """
    def cmul(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def cadd(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def kron(A, B):
        na, nb = len(A), len(B)
        out = [[(0, 0)] * (na * nb) for _ in range(na * nb)]
        for i in range(na):
            for j in range(na):
                for k in range(nb):
                    for l in range(nb):
                        out[i * nb + k][j * nb + l] = cmul(A[i][j], B[k][l])
        return out

    def mat_vec(M, v):
        out = []
        for i in range(8):
            s = (0, 0)
            for j in range(8):
                s = cadd(s, cmul(M[i][j], v[j]))
            out.append(s)
        return out

    I2 = [[(1, 0), (0, 0)], [(0, 0), (1, 0)]]
    X2 = [[(0, 0), (1, 0)], [(1, 0), (0, 0)]]
    Y2 = [[(0, 0), (0, -1)], [(0, 1), (0, 0)]]
    Z2 = [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]]
    P_map = {"I": I2, "X": X2, "Y": Y2, "Z": Z2}

    ca_n, sa_n, da = 4, 3, 5
    cb_n, sb_n, db = 12, 5, 13
    # Gate sign +i (corrupt_circuit flips +i to -i to test sign sensitivity!)
    sgn_i = -1 if corrupt_circuit else 1

    I8 = kron(kron(I2, I2), I2)
    YYI = kron(kron(Y2, Y2), I2)
    IYY = kron(kron(I2, Y2), Y2)
    # Build exact 8x8 Z[i] scaled gates: G_a = ca_n*I8 + i*(sgn_i*sa_n)*YYI, G_b = cb_n*I8 + i*(sgn_i*sb_n)*IYY
    G_a = [[cadd(cmul((ca_n, 0), I8[i][j]), cmul((0, sgn_i * sa_n), YYI[i][j])) for j in range(8)] for i in range(8)]
    G_b = [[cadd(cmul((cb_n, 0), I8[i][j]), cmul((0, sgn_i * sb_n), IYY[i][j])) for j in range(8)] for i in range(8)]

    e0 = [(1, 0)] + [(0, 0)] * 7
    psi = mat_vec(G_a, mat_vec(G_b, e0))
    # Also verify commutativity G_a * G_b * e0 == G_b * G_a * e0
    psi_alt = mat_vec(G_b, mat_vec(G_a, e0))
    check(psi == psi_alt, "3-qubit commuting gates failed to commute")

    def exp_pauli_zi(p0, p1, p2):
        Op = kron(kron(P_map[p0], P_map[p1]), P_map[p2])
        v = mat_vec(Op, psi)
        re_acc = 0
        im_acc = 0
        for i in range(8):
            br, bi_c = psi[i]
            vr, vi = v[i]
            re_acc += br * vr + bi_c * vi
            im_acc += br * vi - bi_c * vr
        return re_acc, im_acc

    den2 = (da * db) * (da * db)
    cos_a = Fraction(ca_n * ca_n - sa_n * sa_n, da * da)
    sin_a = Fraction(2 * ca_n * sa_n, da * da)
    cos_b = Fraction(cb_n * cb_n - sb_n * sb_n, db * db)
    sin_b = Fraction(2 * cb_n * sb_n, db * db)

    expected = {
        "III": Fraction(1),
        "ZZI": cos_b,
        "XYI": -sin_a,
        "YXI": -sin_a * cos_b,
        "ZIZ": cos_a * cos_b,
        "XIX": sin_a * sin_b,
        "YIY": Fraction(0),
        "XIY": Fraction(0),
        "YIX": Fraction(0),
    }
    for pstr, exp_fr in expected.items():
        re_v, im_v = exp_pauli_zi(pstr[0], pstr[1], pstr[2])
        check(im_v == 0, f"3-qubit circuit <{pstr}> imaginary part nonzero")
        check(Fraction(re_v, den2) == exp_fr,
              f"3-qubit circuit <{pstr}> mismatch: got {Fraction(re_v, den2)} != {exp_fr}")
    return True


# --- Elementary transcendental interval enclosures (Machin pi, exp, erf) ---

@lru_cache(None)
def pi_bounds_int(scale=D_COEFF):
    ext = scale * (10 ** 6)

    def atan_inv(m_int, pairs):
        lo = 0
        hi = 0
        p = m_int
        m2 = m_int * m_int
        for k in range(2 * pairs):
            den = (2 * k + 1) * p
            if k % 2 == 0:
                lo += ext // den
                hi += (ext + den - 1) // den
            else:
                lo -= (ext + den - 1) // den
                hi -= ext // den
            p *= m2
        rem_den = (4 * pairs + 1) * p
        hi += (ext + rem_den - 1) // rem_den
        return (lo // (10 ** 6), (hi + 10 ** 6 - 1) // (10 ** 6))

    a5 = atan_inv(5, 28)
    a239 = atan_inv(239, 10)
    pi_lo = 16 * a5[0] - 4 * a239[1]
    pi_hi = 16 * a5[1] - 4 * a239[0]
    check(pi_lo * 1000000000000000 > 3141592653589793 * scale, "Machin pi lo check failed")
    check(pi_hi * 1000000000000000 < 3141592653589794 * scale, "Machin pi hi check failed")
    return (pi_lo, pi_hi)


@lru_cache(maxsize=2048)
def exp_neg_int(x_fr, scale=D_COEFF):
    """Exact outward-rounded enclosure for exp(-x_fr) for any rational x_fr >= 0.
    Soundness of the Taylor bracket on u in [0, 1/2]: with even N = 32,
      S_33'(v) = -S_32(v) < 0 on [0, 1), so s_lo <= S_33(u_hi) <= S_33(u) <= exp(-u),
      S_32'(v) = -S_31(v) < 0 on [0, 1), so s_hi >= S_32(u_lo) >= S_32(u) >= exp(-u).
    """
    check(x_fr >= 0, "exp_neg_int requires x >= 0")
    if x_fr == 0:
        return (scale, scale)
    # Halve until u <= 1/2 so alternating series terms strictly decrease from term 0
    k_halve = 0
    u = x_fr
    while u > Fraction(1, 2):
        u = u * Fraction(1, 2)
        k_halve += 1

    ext = scale * (10 ** 6)
    u_lo = (u.numerator * ext) // u.denominator
    u_hi = (u.numerator * ext + u.denominator - 1) // u.denominator
    terms = 32
    check(terms % 2 == 0, "exp_neg_int requires even terms")
    s_lo = ext
    s_hi = ext
    t_hi_lo = ext
    t_hi_hi = ext
    t_lo_lo = ext
    t_lo_hi = ext
    for k in range(1, terms + 1):
        den = ext * k
        t_hi_lo = (t_hi_lo * u_hi) // den
        t_hi_hi = (t_hi_hi * u_hi + den - 1) // den
        t_lo_lo = (t_lo_lo * u_lo) // den
        t_lo_hi = (t_lo_hi * u_lo + den - 1) // den
        if k % 2 == 1:
            s_lo -= t_hi_hi
            s_hi -= t_lo_lo
        else:
            s_lo += t_hi_lo
            s_hi += t_lo_hi
    # After even k = terms, next term is odd (negative), so subtract from s_lo
    next_hi = (t_hi_hi * u_hi + ext * (terms + 1) - 1) // (ext * (terms + 1))
    s_lo -= next_hi
    if s_lo < 0:
        s_lo = 0
    res = (s_lo // (10 ** 6), (s_hi + 10 ** 6 - 1) // (10 ** 6))
    for _ in range(k_halve):
        res = iv_sq_int(res, scale=scale)
    return res


def hermite_he_coeffs(n):
    res = {}
    for k in range(n // 2 + 1):
        deg = n - 2 * k
        res[deg] = Fraction(((-1) ** k) * factorial(n), (1 << k) * factorial(k) * factorial(deg))
    return res


def gen_laguerre_coeffs(p, alpha):
    check(isinstance(p, int) and not isinstance(p, bool) and p >= 0, "gen_laguerre_coeffs requires int p >= 0")
    check(isinstance(alpha, int) and not isinstance(alpha, bool) and alpha >= 0,
          "gen_laguerre_coeffs requires non-negative integer alpha")
    return {
        j: Fraction(((-1) ** j) * comb(p + alpha, p - j), factorial(j))
        for j in range(p + 1)
    }


def rad_cdf_int(d, R_fr, scale=D_COEFF):
    """Exact outward-rounded enclosure for the uniform 3D Gaussian partial moment
      E[|g|^d; |g| <= R] = sqrt(2/pi) * int_0^R r^(d+2) exp(-r^2/2) dr
    for EVERY integer d >= 0 (both even and odd) using the all-positive Kummer series:
      d even: sqrt(2/pi) * exp(-R^2/2) * R^(d+3) * sum_{n>=0} R^(2n) / ((d+3)(d+5)...(d+2n+3))
      d odd:  sqrt(2/pi) * 2^q * exp(-R^2/2) * x^(q+1) * sum_{n>=0} x^n / ((q+1)...(q+n+1)),
              where q = (d+1)//2, x = R^2/2.
    Because every term is strictly positive and ratios strictly decrease with n,
    once next ratio r_tail < 1/2 the infinite tail is strictly bounded by term_N * r_tail / (1 - r_tail).
    """
    check(isinstance(d, int) and not isinstance(d, bool) and d >= 0, "rad_cdf_int requires int d >= 0")
    if R_fr == 0:
        return (0, 0)
    pi_iv = pi_bounds_int(scale)
    sqrt_2_pi = iv_sqrt_int(iv_div_pos_int((2 * scale, 2 * scale), pi_iv, scale=scale), scale=scale)
    if R_fr is None:
        if d % 2 == 0:
            v = double_factorial(d + 1) * scale
            return (v, v)
        mm = (d + 1) // 2
        fac_int = (1 << mm) * factorial(mm)
        return (sqrt_2_pi[0] * fac_int, sqrt_2_pi[1] * fac_int)

    check(R_fr > Fraction(0), "rad_cdf_int requires R_fr > 0 or R_fr is None")
    x_fr = R_fr * R_fr * Fraction(1, 2)
    e_iv = exp_neg_int(x_fr, scale=scale)
    x_ceil = int(x_fr.numerator // x_fr.denominator) + 1
    N_terms = max(48, 4 * x_ceil + 32)
    ext = scale * (10 ** 8)

    if d % 2 == 0:
        r2 = R_fr * R_fr
        term = (R_fr ** (d + 3)) * Fraction(1, d + 3)
        s_lo = (term.numerator * ext) // term.denominator
        s_hi = (term.numerator * ext + term.denominator - 1) // term.denominator
        for n in range(1, N_terms + 1):
            term = term * r2 * Fraction(1, d + 2 * n + 3)
            s_lo += (term.numerator * ext) // term.denominator
            s_hi += (term.numerator * ext + term.denominator - 1) // term.denominator
        r_tail = r2 * Fraction(1, d + 2 * (N_terms + 1) + 3)
        check(r_tail < Fraction(1, 2), "Kummer even tail ratio >= 1/2")
        tail_rat = frac_div(term * r_tail, Fraction(1) - r_tail)
        s_hi += (tail_rat.numerator * ext + tail_rat.denominator - 1) // tail_rat.denominator
        s_iv = (s_lo // (10 ** 8), (s_hi + 10 ** 8 - 1) // (10 ** 8))
        return iv_mul(iv_mul(sqrt_2_pi, e_iv, scale=scale), s_iv, scale=scale)
    else:
        q = (d + 1) // 2
        term = Fraction(1 << q, q + 1) * (x_fr ** (q + 1))
        s_lo = (term.numerator * ext) // term.denominator
        s_hi = (term.numerator * ext + term.denominator - 1) // term.denominator
        for n in range(1, N_terms + 1):
            term = term * x_fr * Fraction(1, q + n + 1)
            s_lo += (term.numerator * ext) // term.denominator
            s_hi += (term.numerator * ext + term.denominator - 1) // term.denominator
        r_tail = x_fr * Fraction(1, q + N_terms + 2)
        check(r_tail < Fraction(1, 2), "Kummer odd tail ratio >= 1/2")
        tail_rat = frac_div(term * r_tail, Fraction(1) - r_tail)
        s_hi += (tail_rat.numerator * ext + tail_rat.denominator - 1) // tail_rat.denominator
        s_iv = (s_lo // (10 ** 8), (s_hi + 10 ** 8 - 1) // (10 ** 8))
        return iv_mul(iv_mul(sqrt_2_pi, e_iv, scale=scale), s_iv, scale=scale)


# --- Exact Chebyshev polynomial certification & trig integral table I(a,b,k) ---

def cheb_mul_exact(a, b):
    """Exact multiplication in Chebyshev T_k(x) basis: T_i * T_j = (1/2)*(T_{i+j} + T_{|i-j|})."""
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    half = Fraction(1, 2)
    for i, va in enumerate(a):
        if va == 0:
            continue
        for j, vb in enumerate(b):
            if vb == 0:
                continue
            prod = va * vb * half
            out[i + j] += prod
            diff = i - j if i >= j else j - i
            out[diff] += prod
    return out


def u_poly_to_cheb_exact(p_u):
    """Convert polynomial in u = (x + 1)/2 to exact Chebyshev basis in x = 2u - 1."""
    # u = (1/2) T_0 + (1/2) T_1
    u_cheb = [Fraction(1, 2), Fraction(1, 2)]
    out = [Fraction(0)]
    u_pow = [Fraction(1)]
    for coeff in p_u:
        if coeff != 0:
            if len(out) < len(u_pow):
                out.extend([Fraction(0)] * (len(u_pow) - len(out)))
            for i, v in enumerate(u_pow):
                out[i] += coeff * v
        u_pow = cheb_mul_exact(u_pow, u_cheb)
    return out


def poly_mul_exact(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
        if va == 0:
            continue
        for j, vb in enumerate(b):
            if vb != 0:
                out[i + j] += va * vb
    return out


def certify_shell_enclosure(P_odd, Q_cheb, delta_fr, label):
    """Rigorously prove on ALL u = t^2 in [0, 1] (x = 2u - 1 in [-1, 1]) in exact Fraction arithmetic:
      1. P_even(u) = P(t)/t > 0 for all u in [0, 1] (exact quadratic positivity).
      2. |Q(x)^2 * D(x) - 1| <= delta_fr for all x in [-1, 1], via exact Chebyshev-basis
         expansion R(x) = Q(x)^2 * D(x) - 1 = sum r_k T_k(x) and sum |r_k| <= delta_fr.
      3. Q(-1) = sum (-1)^k c_k > 0; together with Q(x)^2 * D(x) >= 1 - delta_fr > 0 on [-1, 1],
         the Intermediate Value Theorem proves Q(x) > 0 everywhere on [-1, 1].
      4. With 0 < delta_fr <= 1/4, (1-d)^2(1+d) <= 1 and (1+d)^2(1-d) >= 1 algebraically imply:
         (1 - delta_fr) * Q(2*t^2 - 1) <= 1 / sqrt(D(t^2)) <= (1 + delta_fr) * Q(2*t^2 - 1)
         for every t in [0, 1].
    """
    check(Fraction(0) < delta_fr <= Fraction(1, 4), f"{label}: delta out of (0, 1/4]")
    check((Fraction(1) - delta_fr) ** 2 * (Fraction(1) + delta_fr) <= Fraction(1), f"{label}: lower sq check failed")
    check((Fraction(1) + delta_fr) ** 2 * (Fraction(1) - delta_fr) >= Fraction(1), f"{label}: upper sq check failed")

    # 1. Exact positivity of P_even(u) = a1 + a3*u + a5*u^2 on [0, 1]
    check(1 <= len(P_odd) <= 3, f"{label}: P_even must have degree <= 2 in u")
    a1 = P_odd[0]
    a3 = P_odd[1] if len(P_odd) > 1 else Fraction(0)
    a5 = P_odd[2] if len(P_odd) > 2 else Fraction(0)
    check(a1 > Fraction(0), f"{label}: P_even(0) <= 0")
    check(a1 + a3 + a5 > Fraction(0), f"{label}: P_even(1) <= 0")
    if a5 > Fraction(0):
        # Vertex at u* = -a3 / (2*a5); if in (0, 1), check value > 0
        if a3 < Fraction(0) and (-a3) < 2 * a5:
            # P_even(u*) = a1 - a3^2 / (4*a5) > 0 <=> 4*a1*a5 > a3^2
            check(4 * a1 * a5 > a3 * a3, f"{label}: P_even vertex <= 0 on (0, 1)")

    # 2. Exact D(u) = u * P_even(u)^2 + 1 - u converted to exact Chebyshev basis in x = 2u - 1
    P2 = poly_mul_exact(P_odd, P_odd)
    D_u = [Fraction(0)] * max(2, len(P2) + 1)
    D_u[0] += Fraction(1)
    D_u[1] -= Fraction(1)
    for i, v in enumerate(P2):
        D_u[i + 1] += v
    D_cheb = u_poly_to_cheb_exact(D_u)

    # 3. Exact R_cheb = Q_cheb^2 * D_cheb - 1 and Chebyshev l1-norm bound sum |r_k| <= delta_fr
    Q2_cheb = cheb_mul_exact(Q_cheb, Q_cheb)
    R_cheb = cheb_mul_exact(Q2_cheb, D_cheb)
    R_cheb[0] -= Fraction(1)
    l1_err = sum(abs(c) for c in R_cheb)
    check(l1_err <= delta_fr, f"{label}: Chebyshev l1 residual {l1_err} > delta {delta_fr}")

    # 4. Exact point check Q(-1) > 0 => Q(x) > 0 on all [-1, 1] by IVT since Q(x)^2 D(x) >= 1 - delta > 0
    q_m1 = Fraction(0)
    for k, c in enumerate(Q_cheb):
        if k % 2 == 0:
            q_m1 += c
        else:
            q_m1 -= c
    check(q_m1 > Fraction(0), f"{label}: Q(-1) <= 0")
    return len(R_cheb)


@lru_cache(None)
def build_trig_cheb_table(a_max, b_max, k_deg_max, scale=D_COEFF):
    """Build exact outward-rounded interval table I(a, b, k) = int_0^{pi/2} sin^a cos^b cos(2*k*th) dth
    for 0 <= a <= a_max, 0 <= b <= b_max, 0 <= k <= k_deg_max via exact trig recurrences:
      I(a, b+2, k) = (2*I(a,b,k) + I(a,b,k+1) + I(a,b,|k-1|)) / 4
      I(a+2, b, k) = (2*I(a,b,k) - I(a,b,k+1) - I(a,b,|k-1|)) / 4
    with exact closed-form base rows (0,0), (1,0), (0,1), (1,1).
    """
    k_need = k_deg_max + (a_max // 2) + (b_max // 2) + 2
    pi_iv = pi_bounds_int(scale)
    half_pi = (pi_iv[0] // 2, (pi_iv[1] + 1) // 2)

    def div4_iv(iv):
        return (iv[0] // 4, (iv[1] + 3) // 4)

    # Base rows for (a0, b0) in {(0,0), (1,0), (0,1), (1,1)}
    I_tab = {}
    for a0 in (0, 1):
        for b0 in (0, 1):
            row = []
            for k in range(k_need + 1):
                if a0 == 0 and b0 == 0:
                    row.append(half_pi if k == 0 else (0, 0))
                elif a0 == 1 and b0 == 0:
                    fr = Fraction(1, 1 - 4 * k * k)
                    row.append((to_lo_i(fr, scale), to_hi_i(fr, scale)))
                elif a0 == 0 and b0 == 1:
                    sgn = 1 if (k % 2 == 0) else -1
                    fr = Fraction(sgn, 1 - 4 * k * k)
                    row.append((to_lo_i(fr, scale), to_hi_i(fr, scale)))
                else:
                    if k % 2 == 1:
                        row.append((0, 0))
                    else:
                        fr = Fraction(1, 2 * (1 - k * k))
                        row.append((to_lo_i(fr, scale), to_hi_i(fr, scale)))
            I_tab[(a0, b0)] = row

    # Step b upward by 2 for a in {0, 1}
    for a0 in (0, 1):
        for b in range(2, b_max + 1):
            prev = I_tab[(a0, b - 2)]
            lim = len(prev) - 1
            row = []
            for k in range(lim):
                km = k - 1 if k > 0 else 1
                s1 = (2 * prev[k][0], 2 * prev[k][1])
                s2 = iv_add(prev[k + 1], prev[km])
                row.append(div4_iv(iv_add(s1, s2)))
            I_tab[(a0, b)] = row

    # Step a upward by 2 for all b in 0..b_max
    for b in range(0, b_max + 1):
        for a in range(2, a_max + 1):
            prev = I_tab[(a - 2, b)]
            lim = len(prev) - 1
            row = []
            for k in range(lim):
                km = k - 1 if k > 0 else 1
                s1 = (2 * prev[k][0], 2 * prev[k][1])
                s2 = iv_add(prev[k + 1], prev[km])
                row.append(div4_iv(iv_sub(s1, s2)))
            I_tab[(a, b)] = row

    return {k: tuple(v) for k, v in I_tab.items()}


def compute_multishell_mh_exact(map_spec, k_max, map_name, max_q_deg):
    """Compute exact outward-rounded Mehler-Hermite series (c0, cth, cph) for a
    multi-shell piecewise-radial + polynomial-angular axisymmetric 3D Gaussian map."""
    radii_raw = map_spec["radii"]
    shells_raw = map_spec["shells"]
    check(isinstance(radii_raw, list) and isinstance(shells_raw, list), f"map {map_name}: invalid structure")
    M = len(shells_raw)
    check(M >= 1 and len(radii_raw) == M - 1, f"map {map_name}: need len(radii) == len(shells) - 1")

    radii = [parse_rat(r, f"map {map_name} radius[{i}]") for i, r in enumerate(radii_raw)]
    for i, r in enumerate(radii):
        check(r > Fraction(0), f"map {map_name}: radius[{i}] must be positive")
        if i > 0:
            check(r > radii[i - 1], f"map {map_name}: radii not strictly increasing")

    edges = [Fraction(0)] + radii + [None]
    rad_cdf_table = [[rad_cdf_int(d, e, scale=D_COEFF) for d in range(k_max + 4)] for e in edges]
    rad_m = []
    for m in range(M):
        row = []
        for d in range(k_max + 4):
            diff_iv = iv_sub(rad_cdf_table[m + 1][d], rad_cdf_table[m][d])
            row.append((max(0, diff_iv[0]), diff_iv[1]))
        rad_m.append(row)

    max_p_len = max(len(sh["P"]) for sh in shells_raw)
    check(1 <= max_p_len <= 3, f"map {map_name}: invalid P length {max_p_len}")
    I_tab = build_trig_cheb_table(k_max + 3, k_max + 2 * max_p_len + 2, max_q_deg, scale=D_COEFF)
    pi_iv = pi_bounds_int(D_COEFF)
    total_cheb_terms = 0
    A_cos = []
    A_sin = []
    for m, sh in enumerate(shells_raw):
        check(set(sh.keys()) == {"P", "Q_cheb", "delta"}, f"map {map_name} sh {m}: unexpected keys {sorted(sh.keys())}")
        P_odd = [parse_rat(c, f"map {map_name} sh {m} P[{i}]") for i, c in enumerate(sh["P"])]
        Q_cheb = [parse_rat(c, f"map {map_name} sh {m} Q_cheb[{i}]") for i, c in enumerate(sh["Q_cheb"])]
        delta_fr = parse_rat(sh["delta"], f"map {map_name} sh {m} delta")
        check(len(P_odd) >= 1 and len(Q_cheb) >= 1, f"map {map_name} sh {m}: empty P or Q_cheb")
        total_cheb_terms += certify_shell_enclosure(P_odd, Q_cheb, delta_fr, f"map {map_name} sh {m}")

        q_iv = [(to_lo_i(c, D_COEFF), to_hi_i(c, D_COEFF)) for c in Q_cheb]
        fac_iv = (to_lo_i(Fraction(1) - delta_fr, D_COEFF), to_hi_i(Fraction(1) + delta_fr, D_COEFF))

        # S_q(a, b) = sum_k Q_cheb[k] * I(a, b, k)
        sq_cache = {}

        def get_Sq(a_pow, b_pow):
            key = (a_pow, b_pow)
            if key in sq_cache:
                return sq_cache[key]
            row = I_tab[key]
            acc = (0, 0)
            for k, c_iv in enumerate(q_iv):
                if c_iv != (0, 0):
                    acc = iv_add(acc, iv_mul(c_iv, row[k], scale=D_COEFF))
            sq_cache[key] = acc
            return acc

        ac_m = {}
        as_m = {}
        for a_pow in range(1, k_max + 3):
            for b_pow in range(0, k_max + 1):
                if a_pow + b_pow <= k_max + 2:
                    # A_cos: int sin^a cos^b * P_m(cos) * Q_m(2cos^2-1) dth
                    cos_base = (0, 0)
                    for idx_p, c_p in enumerate(P_odd):
                        if c_p != 0:
                            cos_base = iv_add(cos_base, iv_scale_rat(c_p, get_Sq(a_pow, b_pow + 2 * idx_p + 1), scale=D_COEFF))
                    check(cos_base[1] >= 0, f"map {map_name} sh {m}: negative A_cos upper bound")
                    cos_base = (max(0, cos_base[0]), cos_base[1])
                    ac_m[(a_pow, b_pow)] = iv_mul(cos_base, fac_iv, scale=D_COEFF)

                    # A_sin: int sin^(a+1) cos^b * Q_m(2cos^2-1) dth
                    sin_base = get_Sq(a_pow + 1, b_pow)
                    check(sin_base[1] >= 0, f"map {map_name} sh {m}: negative A_sin upper bound")
                    sin_base = (max(0, sin_base[0]), sin_base[1])
                    as_m[(a_pow, b_pow)] = iv_mul(sin_base, fac_iv, scale=D_COEFF)
        A_cos.append(ac_m)
        A_sin.append(as_m)

    # 3. Exact Mehler-Hermite projections in D_COEFF integer interval arithmetic
    # Note: rad_m[m][d] already includes sqrt(2/pi) uniformly for both even and odd d.
    h_polys = [hermite_he_coeffs(n) for n in range(k_max + 1)]
    l0_polys = [gen_laguerre_coeffs(p, 0) for p in range(k_max // 2 + 1)]
    l1_polys = [gen_laguerre_coeffs(p, 1) for p in range(k_max // 2 + 1)]

    def project_sq(p, m_mode, nz, use_cos, sign_f):
        l_poly = l0_polys[p] if m_mode == 0 else l1_polys[p]
        h_poly = h_polys[nz]
        A_tab = A_cos if use_cos else A_sin
        tot_iv = (0, 0)
        for j, cj in l_poly.items():
            c_l = cj * Fraction(1, 1 << j)
            a_idx = 2 * j + m_mode + 1
            for dz, cz in h_poly.items():
                d_rad = 2 * j + m_mode + dz
                dot_iv = (0, 0)
                for m in range(M):
                    dot_iv = iv_add(dot_iv, iv_mul(rad_m[m][d_rad], A_tab[m][(a_idx, dz)], scale=D_COEFF))
                coeff_rat = Fraction(sign_f) * c_l * cz
                tot_iv = iv_add(tot_iv, iv_scale_rat(coeff_rat, dot_iv, scale=D_COEFF))
        sq_iv = iv_sq_int(tot_iv, scale=D_COEFF)
        norm_rat = Fraction(1, factorial(nz))
        if m_mode == 1:
            norm_rat *= Fraction(1, 2 * (p + 1))
        sq_iv = iv_scale_rat(norm_rat, sq_iv, scale=D_COEFF)
        check(sq_iv[1] >= 0, "project_sq negative upper bound")
        return (max(0, sq_iv[0]), sq_iv[1])

    c0_raw = [(0, 0) for _ in range(k_max + 1)]
    cth_raw = [(0, 0) for _ in range(k_max + 1)]
    for k in range(k_max + 1):
        for p in range(k // 2 + 1):
            nz = k - 2 * p
            if nz % 2 == 1:
                c0_raw[k] = iv_add(c0_raw[k], project_sq(p, 0, nz, True, 1))
            if nz % 2 == 0:
                cth_raw[k] = iv_add(cth_raw[k], project_sq(p, 0, nz, False, -1))
        if k >= 1:
            for p in range((k - 1) // 2 + 1):
                nz = k - 1 - 2 * p
                if nz % 2 == 0:
                    c0_raw[k] = iv_add(c0_raw[k], project_sq(p, 1, nz, False, 1))
                if nz % 2 == 1:
                    cth_raw[k] = iv_add(cth_raw[k], project_sq(p, 1, nz, True, 1))

    # Parseval sanity check: sum c_k <= 1!
    sum_c0_lo = sum(iv[0] for iv in c0_raw)
    sum_cth_lo = sum(iv[0] for iv in cth_raw)
    check(sum_c0_lo <= D_COEFF, f"map {map_name}: Parseval violated for c0")
    check(sum_cth_lo <= D_COEFF, f"map {map_name}: Parseval violated for cth")

    # Rescale from D_COEFF to D_SCALE outward-rounded
    check(D_COEFF % D_SCALE == 0, "D_COEFF must be an exact multiple of D_SCALE")
    step = D_COEFF // D_SCALE
    c0_s = [(lo // step, (hi + step - 1) // step) for lo, hi in c0_raw]
    cth_s = [(lo // step, (hi + step - 1) // step) for lo, hi in cth_raw]

    # Exact f_phi coefficients (identical for ALL axisymmetric maps!)
    cph_s = [(0, 0) for _ in range(k_max + 1)]
    poch = Fraction(1)
    for m in range(k_max // 2 + 1):
        k = 2 * m + 1
        if k > k_max:
            break
        if m > 0:
            poch *= Fraction(2 * m - 1, 2)
        rat = (poch * poch) * Fraction(1, 4 * factorial(m) * factorial(m + 1))
        iv_c = iv_scale_rat(rat, pi_iv, scale=D_COEFF)
        cph_s[k] = (iv_c[0] // step, (iv_c[1] + step - 1) // step)

    return c0_s, cth_s, cph_s, total_cheb_terms


# --- Parsers & certificate verifier ---

def parse_rat(pair, label):
    check(isinstance(pair, list) and len(pair) == 2, f"{label} must be [num, den]")
    check(not isinstance(pair[0], bool) and not isinstance(pair[1], bool), f"{label} cannot be bool")
    check(isinstance(pair[0], int) and isinstance(pair[1], int), f"{label} must be exact ints")
    num, den = pair[0], pair[1]
    check(den > 0, f"{label} denominator must be positive")
    return Fraction(num, den)


def validate_pyth_triple(triple, label):
    check(isinstance(triple, list) and len(triple) == 3, f"{label} must be [a, b, c]")
    for x in triple:
        check(not isinstance(x, bool) and isinstance(x, int), f"{label} must be exact ints")
    pa, pb, pc = triple[0], triple[1], triple[2]
    check(pa > 0 and pb > 0 and pc > 0 and pa * pa + pb * pb == pc * pc,
          f"{label} invalid Pythagorean triple: {pa}^2 + {pb}^2 != {pc}^2")
    return pa, pb, pc


def unif_cdf_exact(t, a, b):
    if t <= a:
        return Fraction(0)
    if t >= b:
        return Fraction(1)
    return frac_div(t - a, b - a)


def verify_unit_vector_anchor():
    """Closed-form two-sided normalization anchor across BOTH parities and higher modes:
    for the isotropic single-shell unit-vector map v(g) = g / |g| (P = [1], Q_cheb = [1],
    delta = 10^-20), verifies from BOTH sides:
      1. c_0[1] brackets 8 / (3*pi)       (odd d=1, p=0, nz<=1).
      2. c_0[3] brackets 4 / (15*pi)      (odd d<=3, Laguerre p=1, Hermite nz=3).
      3. c_th[0] brackets pi^2 / 16       (even d=0, m=0 sin path, (0,0) pi trig row).
    Also verifies finite-radius odd-d=1 Kummer moment at R=1 against closed form
    sqrt(2/pi) * (2 - 3*exp(-1/2)).
    """
    anchor_spec = {
        "radii": [],
        "shells": [{"P": [[1, 1]], "Q_cheb": [[1, 1]], "delta": [1, 10 ** 20]}],
    }
    c0_s, cth_s, _, _ = compute_multishell_mh_exact(anchor_spec, 4, "_anchor_unit_sphere", 0)
    pi_iv = pi_bounds_int(D_SCALE)
    tol = D_SCALE // (10 ** 18)

    # 1. c_0[1] = 8 / (3*pi)
    a1_iv = iv_div_pos_int((8 * D_SCALE, 8 * D_SCALE), (3 * pi_iv[0], 3 * pi_iv[1]), scale=D_SCALE)
    check(c0_s[1][0] <= a1_iv[1] and a1_iv[0] <= c0_s[1][1] and c0_s[1][1] - c0_s[1][0] < tol,
          f"8/(3*pi) anchor mismatch: c0[1]={c0_s[1]}, target={a1_iv}")

    # 2. c_0[3] = 4 / (15*pi)
    a3_iv = iv_div_pos_int((4 * D_SCALE, 4 * D_SCALE), (15 * pi_iv[0], 15 * pi_iv[1]), scale=D_SCALE)
    check(c0_s[3][0] <= a3_iv[1] and a3_iv[0] <= c0_s[3][1] and c0_s[3][1] - c0_s[3][0] < tol,
          f"4/(15*pi) anchor mismatch: c0[3]={c0_s[3]}, target={a3_iv}")

    # 3. c_th[0] = (E[sin theta])^2 = (pi/4)^2 = pi^2 / 16 (even d=0!)
    pi2_iv = iv_sq_int(pi_iv, scale=D_SCALE)
    ath0_iv = (pi2_iv[0] // 16, (pi2_iv[1] + 15) // 16)
    check(cth_s[0][0] <= ath0_iv[1] and ath0_iv[0] <= cth_s[0][1] and cth_s[0][1] - cth_s[0][0] < tol,
          f"pi^2/16 anchor mismatch: cth[0]={cth_s[0]}, target={ath0_iv}")

    # 4. Finite-R radial Kummer cross-check at d=1, R=1: mu_1(1) = sqrt(2/pi) * (2 - 3*exp(-1/2))
    rad1_iv = rad_cdf_int(1, Fraction(1), scale=D_COEFF)
    pi_c = pi_bounds_int(D_COEFF)
    s2p_c = iv_sqrt_int(iv_div_pos_int((2 * D_COEFF, 2 * D_COEFF), pi_c, scale=D_COEFF), scale=D_COEFF)
    emhalf = exp_neg_int(Fraction(1, 2), scale=D_COEFF)
    cf_iv = iv_mul(s2p_c, (2 * D_COEFF - 3 * emhalf[1], 2 * D_COEFF - 3 * emhalf[0]), scale=D_COEFF)
    check(rad1_iv[0] <= cf_iv[1] and cf_iv[0] <= rad1_iv[1],
          f"Finite-R d=1 Kummer anchor mismatch: {rad1_iv} vs {cf_iv}")
    return True


def verify_certificate(cert, corrupt_pauli=False, corrupt_bell=False,
                       corrupt_circuit=False, corrupt_neg_coeff=False,
                       eval_mutation=None, quiet=False):
    check(eval_mutation in (None, "flip_r1_yx_sign", "double_xx_penalty", "scale_c0_lo_99pct"),
          f"Unknown eval_mutation {eval_mutation!r}")
    verify_pauli_triangle_8x8(corrupt_sign=corrupt_pauli)
    verify_bell_rank1_4x4(corrupt_bell=corrupt_bell)
    verify_commuting_circuit_3qubit_8x8(corrupt_circuit=corrupt_circuit)
    verify_unit_vector_anchor()

    check(isinstance(cert, dict), "Certificate root must be JSON object")
    req_root = {"schema", "claimed_lb", "weight_den", "k_max", "maps", "components"}
    opt_root = {"notes", "metadata"}
    check(req_root.issubset(cert.keys()), f"Missing required root keys: {sorted(req_root - set(cert.keys()))}")
    check(set(cert.keys()).issubset(req_root | opt_root), f"Unexpected root keys: {sorted(set(cert.keys()) - req_root - opt_root)}")
    check(cert.get("schema") == "c50a-multishell-polywarp-hybcont-v1", "Unexpected certificate schema")
    claimed_lb = parse_rat(cert["claimed_lb"], "claimed_lb")
    check(Fraction(0) < claimed_lb < Fraction(1), "claimed_lb out of (0, 1)")

    w_den = cert["weight_den"]
    k_max = cert["k_max"]
    for nm, val in (("weight_den", w_den), ("k_max", k_max)):
        check(not isinstance(val, bool) and isinstance(val, int), f"{nm} must be exact int")
    check(w_den > 0, "weight_den must be positive")
    check(k_max >= 20, "k_max too small")

    maps_raw = cert.get("maps")
    check(isinstance(maps_raw, dict) and len(maps_raw) >= 1, "maps must be non-empty dict")
    comps_raw = cert.get("components")
    check(isinstance(comps_raw, list) and len(comps_raw) >= 1, "components must be non-empty list")

    comps = []
    w_sum = 0
    maps_used = set()
    breakpoints = {Fraction(-1), Fraction(-2, 3), Fraction(-1, 3), Fraction(0), Fraction(1, 3)}

    for idx, raw_c in enumerate(comps_raw):
        check(isinstance(raw_c, dict) and "kind" in raw_c, f"component {idx}: malformed")
        kind = raw_c["kind"]
        check(kind in ("exp_unif", "hyb_cont"), f"component {idx}: unknown kind {kind!r}")
        exp_keys = {"kind", "weight_num", "map", "frame", "lam", "a", "b"}
        if kind == "hyb_cont":
            exp_keys |= {"tau_a", "tau_b", "bloch"}
        check(set(raw_c.keys()) == exp_keys, f"component {idx}: keys {sorted(raw_c.keys())} != {sorted(exp_keys)}")
        wn = raw_c["weight_num"]
        check(not isinstance(wn, bool) and isinstance(wn, int) and wn > 0, f"component {idx}: weight_num must be positive int")
        w_sum += wn
        w = Fraction(wn, w_den)
        w_lo_i = to_lo_i(w)

        mname = raw_c.get("map")
        check(isinstance(mname, str) and mname in maps_raw, f"component {idx}: unknown map {mname!r}")
        maps_used.add(mname)

        pa, pb, pc = validate_pyth_triple(raw_c["frame"], f"component {idx} frame")
        sin2phi = Fraction(2 * pa * pb, pc * pc)
        sin2_p = Fraction(pa * pa, pc * pc)
        cos2_p = Fraction(pb * pb, pc * pc)
        lam = parse_rat(raw_c["lam"], f"component {idx} lam")
        a = parse_rat(raw_c["a"], f"component {idx} a")
        b = parse_rat(raw_c["b"], f"component {idx} b")
        check(Fraction(0) < lam <= Fraction(1, 2), f"component {idx}: lam out of (0, 1/2]")
        check(Fraction(0) < a < b <= Fraction(1, 2), f"component {idx}: invalid bin [{a}, {b}]")

        entry = {
            "kind": kind, "map": mname, "lam": lam, "a": a, "b": b,
            "w": w, "w_lo_i": w_lo_i,
            "s2p_lo_i": to_lo_i(sin2phi),
            "sp2_hi_i": to_hi_i(sin2_p), "sp2_lo_i": to_lo_i(sin2_p),
            "cp2_lo_i": to_lo_i(cos2_p), "cp2_hi_i": to_hi_i(cos2_p),
        }
        for t in (a, b):
            for s_pt in (
                -(Fraction(1) + 2 * t) * Fraction(1, 3),
                -(Fraction(1) + 2 * (Fraction(1) - t)) * Fraction(1, 3),
                (4 * t - Fraction(1)) * Fraction(1, 3),
            ):
                if Fraction(-1) <= s_pt <= Fraction(1, 3):
                    breakpoints.add(s_pt)

        if kind == "hyb_cont":
            ta = parse_rat(raw_c["tau_a"], f"component {idx} tau_a")
            tb = parse_rat(raw_c["tau_b"], f"component {idx} tau_b")
            # Enforce 1/2 <= tau_a < tau_b <= 1 so M_tau is deterministically a valid matching!
            check(Fraction(1, 2) <= ta < tb <= Fraction(1),
                  f"component {idx}: hyb_cont requires 1/2 <= tau_a < tau_b <= 1, got [{ta}, {tb}]")
            cn, sn, cd = validate_pyth_triple(raw_c["bloch"], f"component {idx} bloch")
            c_fr = Fraction(cn, cd)
            sc_fr = Fraction(sn, cd)
            entry["tau_a"] = ta
            entry["tau_b"] = tb
            entry["c_lo_i"] = to_lo_i(c_fr)
            entry["c2_lo_i"] = to_lo_i(c_fr * c_fr)
            entry["one_plus_sc_lo_i"] = to_lo_i(Fraction(1) + sc_fr)
            for t in (ta, tb, Fraction(1) - ta, Fraction(1) - tb):
                s_pt = -(Fraction(1) + 2 * t) * Fraction(1, 3)
                if Fraction(-1) <= s_pt <= Fraction(1, 3):
                    breakpoints.add(s_pt)
        comps.append(entry)

    check(w_sum == w_den, f"Weight sum mismatch: {w_sum} != {w_den}")

    # Precompute exact Mehler-Hermite series for each used map
    max_q_deg = max(
        len(sh["Q_cheb"]) - 1
        for mname in maps_used
        for sh in maps_raw[mname]["shells"]
    )
    mh_int = {}
    total_cheb_terms = 0
    check(set(maps_raw.keys()) == maps_used, f"Unused maps present: {sorted(set(maps_raw.keys()) - maps_used)}")
    for mname in sorted(maps_used):
        check(set(maps_raw[mname].keys()) == {"radii", "shells"}, f"map {mname}: unexpected keys")
        c0_s, cth_s, cph_s, cterms = compute_multishell_mh_exact(maps_raw[mname], k_max, mname, max_q_deg)
        if corrupt_neg_coeff:
            c0_s = list(c0_s)
            c0_s[1] = (-1, c0_s[1][1])
        if eval_mutation == "scale_c0_lo_99pct":
            c0_s = [((lo * 99) // 100, hi) for lo, hi in c0_s]
        mh_int[mname] = (c0_s, cth_s, cph_s)
        total_cheb_terms += cterms

    def eval_series_int(coeffs_i, x_lo, x_hi, is_even):
        check(Fraction(0) <= x_lo <= x_hi <= Fraction(1), "eval_series_int domain error")
        x_lo_i = to_lo_i(x_lo)
        x_hi_i = to_hi_i(x_hi)
        # Hard precondition: opposite-parity coefficients MUST be identically (0, 0),
        # and every retained coefficient MUST satisfy 0 <= c_lo_i <= c_hi_i!
        start = 0 if is_even else 1
        opp = 1 if is_even else 0
        for k_opp in range(opp, k_max + 1, 2):
            check(coeffs_i[k_opp] == (0, 0), f"Nonzero opposite-parity coefficient at k={k_opp}")
        sum_lo_c_i = 0
        f_lo_i = 0
        f_hi_i = 0
        p_lo_i = D_SCALE if is_even else x_lo_i
        p_hi_i = D_SCALE if is_even else x_hi_i
        x_lo2_i = (x_lo_i * x_lo_i) // D_SCALE
        x_hi2_i = (x_hi_i * x_hi_i + D_SCALE - 1) // D_SCALE
        for k in range(start, k_max + 1, 2):
            c_lo_i, c_hi_i = coeffs_i[k]
            check(0 <= c_lo_i <= c_hi_i, f"Invalid series coefficient bounds at k={k}: ({c_lo_i}, {c_hi_i})")
            sum_lo_c_i += c_lo_i
            f_lo_i += (c_lo_i * p_lo_i) // D_SCALE
            f_hi_i += (c_hi_i * p_hi_i + D_SCALE - 1) // D_SCALE
            p_lo_i = (p_lo_i * x_lo2_i) // D_SCALE
            p_hi_i = (p_hi_i * x_hi2_i + D_SCALE - 1) // D_SCALE
        # Hard Parseval precondition: sum of nonnegative lower bounds <= 1!
        check(sum_lo_c_i <= D_SCALE, f"Parseval sum_lo_c_i={sum_lo_c_i} exceeds D_SCALE")
        rem_c_i = D_SCALE - sum_lo_c_i
        if rem_c_i > 0:
            f_hi_i += (rem_c_i * p_hi_i + D_SCALE - 1) // D_SCALE
        return f_lo_i, f_hi_i

    exp1lam_lo_i = {}
    exp2lam_lo_i = {}
    step_ce = D_COEFF // D_SCALE
    for c in comps:
        lam = c["lam"]
        if lam not in exp2lam_lo_i:
            e1_c = exp_neg_int(lam, scale=D_COEFF)[0]
            e2_c = exp_neg_int(2 * lam, scale=D_COEFF)[0]
            exp1lam_lo_i[lam] = e1_c // step_ce
            exp2lam_lo_i[lam] = e2_c // step_ce

    claimed_hi_i = to_hi_i(claimed_lb)

    def eval_comm_r1_i(c, f0_lo, fsum_lo, z_lo, one_minus_z_hi, exp_cache):
        lam = c["lam"]
        if lam not in exp_cache:
            e1_i = exp_neg_int(lam * one_minus_z_hi, scale=D_COEFF)[0] // step_ce
            e2_i = imul_lo(e1_i, e1_i)
            e2z_hi_c = exp_neg_int(2 * lam * z_lo, scale=D_COEFF)[1]
            e2z_hi_i = (e2z_hi_c + step_ce - 1) // step_ce
            rad_lo_i = D_SCALE - e2z_hi_i
            if rad_lo_i <= 0:
                sin_i = 0
            else:
                sin_i = isqrt_exact(rad_lo_i * D_SCALE)
            exp_cache[lam] = (e1_i, e2_i, sin_i)
        e1_i, e2_i, sin_i = exp_cache[lam]
        a, b = c["a"], c["b"]
        p_act = unif_cdf_exact(z_lo, a, b)
        p_lt_1mz = unif_cdf_exact(one_minus_z_hi, a, b)
        p_free = Fraction(1) - p_lt_1mz
        p_both = p_act - p_lt_1mz if p_act > p_lt_1mz else Fraction(0)
        p_act_only = p_act - p_both
        pf_i = to_lo_i(p_free)
        pb_i = to_lo_i(p_both)
        po_i = to_lo_i(p_act_only)
        e_c2_i = e2_i + imul_lo(pf_i, D_SCALE - e2_i)
        e_act_c_i = pb_i + imul_lo(po_i, e1_i)
        yx_i = imul_lo(imul_lo(imul_lo(e_act_c_i, sin_i), c["s2p_lo_i"]), fsum_lo)
        if eval_mutation == "flip_r1_yx_sign":
            yx_i = -yx_i
        e_comm_i = (D_SCALE + imul_lo(e_c2_i, f0_lo) + yx_i) // 2
        return e_comm_i, e1_i, pf_i

    def eval_r1_subinterval_lb(s_lo, s_hi, is_r1a):
        x_lo = -s_hi
        z_lo = (-Fraction(1) - 3 * s_hi) * Fraction(1, 2)
        z_hi = (-Fraction(1) - 3 * s_lo) * Fraction(1, 2)
        one_minus_z_hi = Fraction(1) - z_lo

        f_vals = {}
        for mname, (c0_i, cth_i, cph_i) in mh_int.items():
            f0_lo, _ = eval_series_int(c0_i, x_lo, x_lo, is_even=False)
            fth_lo, _ = eval_series_int(cth_i, x_lo, x_lo, is_even=True)
            fph_lo, _ = eval_series_int(cph_i, x_lo, x_lo, is_even=False)
            check(f0_lo >= 0 and fth_lo >= 0 and fph_lo >= 0, "R1 sign precondition failed")
            f_vals[mname] = (f0_lo, fth_lo + fph_lo)

        exp_cache = {}
        eng_lo_i = 0
        for c in comps:
            f0_lo, fsum_lo = f_vals[c["map"]]
            e_comm_i, e1_i, pf_i = eval_comm_r1_i(c, f0_lo, fsum_lo, z_lo, one_minus_z_hi, exp_cache)
            if c["kind"] == "exp_unif":
                check(e_comm_i >= 0, "R1 negative e_comm_i before weight multiply")
                eng_lo_i += imul_lo(c["w_lo_i"], e_comm_i)
            else:
                # hyb_cont: tau ~ Unif[tau_a, tau_b] with tau_a >= 1/2
                if is_r1a:
                    e_in_i = imul_lo((D_SCALE + f0_lo) // 2, c["one_plus_sc_lo_i"])
                    p1_lo_fr = unif_cdf_exact(z_lo, c["tau_a"], c["tau_b"])
                    p1_hi_fr = unif_cdf_exact(z_hi, c["tau_a"], c["tau_b"])
                    p1_lo_i = to_lo_i(p1_lo_fr)
                    om_p1_lo_i = to_lo_i(Fraction(1) - p1_lo_fr)
                    p1_hi_i = to_lo_i(p1_hi_fr)
                    om_p1_hi_i = to_lo_i(Fraction(1) - p1_hi_fr)
                    v1 = imul_lo(p1_lo_i, e_in_i) + imul_lo(om_p1_lo_i, e_comm_i)
                    v2 = imul_lo(p1_hi_i, e_in_i) + imul_lo(om_p1_hi_i, e_comm_i)
                    e_m_i = v1 if v1 < v2 else v2
                else:
                    ec1_i = e1_i + imul_lo(pf_i, D_SCALE - e1_i)
                    e_3b_i = (D_SCALE + imul_lo(imul_lo(c["c_lo_i"], ec1_i), f0_lo)) // 2
                    e_3c_i = (D_SCALE + imul_lo(c["c2_lo_i"], f0_lo)) // 2
                    e_c3_i = e_comm_i
                    if e_3b_i < e_c3_i:
                        e_c3_i = e_3b_i
                    if e_3c_i < e_c3_i:
                        e_c3_i = e_3c_i
                    p3_hi_fr = unif_cdf_exact(one_minus_z_hi, c["tau_a"], c["tau_b"])
                    p2_lo_fr = Fraction(0) if eval_mutation == "drop_p2_r1b" else (Fraction(1) - p3_hi_fr)
                    e_m_i = e_c3_i + imul_lo(to_lo_i(p2_lo_fr), e_comm_i - e_c3_i)
                check(e_m_i >= 0, "R1 negative e_m_i before weight multiply")
                eng_lo_i += imul_lo(c["w_lo_i"], e_m_i)

        sdp_hi_i = to_hi_i((Fraction(1) - 3 * s_lo) * Fraction(1, 2))
        return Fraction(eng_lo_i - imul_hi(claimed_hi_i, sdp_hi_i), D_SCALE)

    def eval_r2_subinterval_lb(s_lo, s_hi):
        x_lo = -s_hi
        x_hi = -s_lo
        yy_arg_hi = (Fraction(1) + 3 * s_hi) * Fraction(1, 4)

        f_vals = {}
        for mname, (c0_i, cth_i, cph_i) in mh_int.items():
            f0_lo, _ = eval_series_int(c0_i, x_lo, x_lo, is_even=False)
            _, fth_hi = eval_series_int(cth_i, x_hi, x_hi, is_even=True)
            fph_lo, _ = eval_series_int(cph_i, x_lo, x_lo, is_even=False)
            check(f0_lo >= 0 and fth_hi >= 0 and fph_lo >= 0, "R2 sign precondition failed")
            f_vals[mname] = (f0_lo, fth_hi, fph_lo)

        eng_lo_i = 0
        for c in comps:
            f0_lo, fth_hi, fph_lo = f_vals[c["map"]]
            e2_i = exp2lam_lo_i[c["lam"]]
            nxx_lo_i = imul_lo(c["cp2_lo_i"], fph_lo) - imul_hi(c["sp2_hi_i"], fth_hi)
            if nxx_lo_i < 0:
                p_xx_hi_i = to_hi_i(unif_cdf_exact(yy_arg_hi, c["a"], c["b"]))
                om_e2_hi_i = D_SCALE - e2_i
                xx_lo_i = -imul_hi(imul_hi(p_xx_hi_i, om_e2_hi_i), -nxx_lo_i)
                if eval_mutation == "double_xx_penalty":
                    xx_lo_i = 2 * xx_lo_i
            else:
                xx_lo_i = 0
            e_comm_i = (D_SCALE + imul_lo(e2_i, f0_lo) + xx_lo_i) // 2
            if c["kind"] == "exp_unif":
                e_m_i = e_comm_i
            else:
                e1_i = exp1lam_lo_i[c["lam"]]
                e_3b_i = (D_SCALE + imul_lo(imul_lo(c["c_lo_i"], e1_i), f0_lo)) // 2
                e_3c_i = (D_SCALE + imul_lo(c["c2_lo_i"], f0_lo)) // 2
                e_m_i = e_comm_i
                if e_3b_i < e_m_i:
                    e_m_i = e_3b_i
                if e_3c_i < e_m_i:
                    e_m_i = e_3c_i
            check(e_m_i >= 0, "R2 negative e_m_i before weight multiply")
            eng_lo_i += imul_lo(c["w_lo_i"], e_m_i)

        sdp_hi_i = to_hi_i((Fraction(1) - 3 * s_lo) * Fraction(1, 2))
        return Fraction(eng_lo_i - imul_hi(claimed_hi_i, sdp_hi_i), D_SCALE)

    def eval_r3_subinterval_lb(s_lo, s_hi):
        x_hi = s_hi
        yy_arg_hi = (Fraction(1) + 3 * s_hi) * Fraction(1, 4)

        f_vals = {}
        for mname, (c0_i, cth_i, cph_i) in mh_int.items():
            _, f0_hi = eval_series_int(c0_i, x_hi, x_hi, is_even=False)
            _, fth_hi = eval_series_int(cth_i, x_hi, x_hi, is_even=True)
            _, fph_hi = eval_series_int(cph_i, x_hi, x_hi, is_even=False)
            check(f0_hi >= 0 and fth_hi >= 0 and fph_hi >= 0, "R3 sign precondition failed")
            f_vals[mname] = (f0_hi, fth_hi, fph_hi)

        eng_lo_i = 0
        for c in comps:
            f0_hi, fth_hi, fph_hi = f_vals[c["map"]]
            e2_i = exp2lam_lo_i[c["lam"]]
            nxx_lo_i = -imul_hi(c["sp2_hi_i"], fth_hi) - imul_hi(c["cp2_hi_i"], fph_hi)
            p_xx_hi_i = to_hi_i(unif_cdf_exact(yy_arg_hi, c["a"], c["b"]))
            om_e2_hi_i = D_SCALE - e2_i
            xx_lo_i = -imul_hi(imul_hi(p_xx_hi_i, om_e2_hi_i), -nxx_lo_i) if nxx_lo_i < 0 else 0
            if eval_mutation == "double_xx_penalty":
                xx_lo_i = 2 * xx_lo_i
            e_m_i = (D_SCALE - f0_hi + xx_lo_i) // 2
            check(e_m_i >= 0, "R3 negative e_m_i before weight multiply")
            eng_lo_i += imul_lo(c["w_lo_i"], e_m_i)

        sdp_hi_i = to_hi_i((Fraction(1) - 3 * s_lo) * Fraction(1, 2))
        return Fraction(eng_lo_i - imul_hi(claimed_hi_i, sdp_hi_i), D_SCALE)

    sorted_pts = sorted(breakpoints)
    check(sorted_pts[0] == Fraction(-1) and sorted_pts[-1] == Fraction(1, 3),
          "Breakpoints must span [-1, 1/3]")

    leaves = {"R1a": 0, "R1b": 0, "R2": 0, "R3": 0}
    min_margin = Fraction(10)
    max_depth = 20
    covered_right = Fraction(-1)

    for i in range(len(sorted_pts) - 1):
        seg_lo = sorted_pts[i]
        seg_hi = sorted_pts[i + 1]
        if seg_hi <= Fraction(-2, 3):
            reg = "R1a"
        elif seg_hi <= Fraction(-1, 3):
            reg = "R1b"
        elif seg_hi <= Fraction(0):
            reg = "R2"
        else:
            reg = "R3"

        stack = [(seg_lo, seg_hi, 0)]
        while stack:
            lo, hi, depth = stack.pop()
            if reg == "R1a":
                margin = eval_r1_subinterval_lb(lo, hi, is_r1a=True)
            elif reg == "R1b":
                margin = eval_r1_subinterval_lb(lo, hi, is_r1a=False)
            elif reg == "R2":
                margin = eval_r2_subinterval_lb(lo, hi)
            else:
                margin = eval_r3_subinterval_lb(lo, hi)

            if margin > 0:
                check(lo == covered_right, f"Gap detected: {lo} != {covered_right}")
                covered_right = hi
                leaves[reg] += 1
                if margin < min_margin:
                    min_margin = margin
            else:
                check(depth < max_depth, f"Certification failed in {reg} on [{lo}, {hi}]: margin={margin}")
                mid = (lo + hi) * Fraction(1, 2)
                stack.append((mid, hi, depth + 1))
                stack.append((lo, mid, depth + 1))

    check(covered_right == Fraction(1, 3), f"Incomplete coverage: ended at {covered_right} != 1/3")
    # Also verify exact boundary point s = -2/3 with R1b formula (continuous across s = -2/3)
    m_bdy = eval_r1_subinterval_lb(Fraction(-2, 3), Fraction(-2, 3), is_r1a=False)
    check(m_bdy > 0, f"Point check failed at s=-2/3: margin={m_bdy}")

    if not quiet:
        mm_e12 = (min_margin.numerator * (10 ** 12)) // min_margin.denominator
        print(f"=== C_50a ZERO-FLOAT EXACT VERIFICATION PASSED ===")
        print(f"  Claimed lower bound:   {claimed_lb.numerator}/{claimed_lb.denominator} = {claimed_lb.numerator * 10**9 // claimed_lb.denominator}e-9")
        print(f"  Exact 8x8 Z[i] D^2=6D: PASS | 4x4 Bell: PASS | 8x8 3q-circuit: PASS | 8/(3pi) anchor: PASS")
        print(f"  Maps certified:        {len(maps_used)} ({total_cheb_terms} exact Chebyshev l1 residual terms)")
        print(f"  Active components:     {len(comps)}")
        print(f"  Gap-free leaves:       {sum(leaves.values())} ({leaves})")
        print(f"  Min certified margin:  >= {mm_e12}e-12")

    return {
        "claimed_lb": claimed_lb,
        "leaves": leaves,
        "total_leaves": sum(leaves.values()),
        "cheb_terms": total_cheb_terms,
        "min_margin": min_margin,
        "num_components": len(comps),
    }


def run_negative_controls(cert):
    """Run 20 planted-error adversarial negative controls; ALL 20 must be rejected."""
    exp_i = next((i for i, c in enumerate(cert["components"]) if c["kind"] == "exp_unif"), None)
    hyb_i = next((i for i, c in enumerate(cert["components"]) if c["kind"] == "hyb_cont"), None)
    multi_map = next((k for k, v in cert["maps"].items() if len(v["radii"]) >= 2), None)
    check(exp_i is not None and hyb_i is not None and multi_map is not None,
          "Certificate missing expected component/map shapes for negative controls")

    controls = []

    c1 = copy.deepcopy(cert)
    c1["components"][0]["weight_num"] += 1
    controls.append(("NC01_weight_sum_mismatch", c1, {}))

    c2 = copy.deepcopy(cert)
    c2["components"][0]["weight_num"] = 0
    controls.append(("NC02_zero_weight", c2, {}))

    c3 = copy.deepcopy(cert)
    c3["components"][exp_i]["frame"][2] += 1
    controls.append(("NC03_pythagorean_frame_corrupt", c3, {}))

    c4 = copy.deepcopy(cert)
    c4["components"][hyb_i]["bloch"][0] += 1
    controls.append(("NC04_bloch_triple_corrupt", c4, {}))

    c5 = copy.deepcopy(cert)
    c5["components"][hyb_i]["tau_a"] = [49, 100]
    controls.append(("NC05_hyb_tau_a_below_half", c5, {}))

    c6 = copy.deepcopy(cert)
    c6["maps"][multi_map]["radii"][1] = c6["maps"][multi_map]["radii"][0]
    controls.append(("NC06_shell_radii_non_increasing", c6, {}))

    c7 = copy.deepcopy(cert)
    c7["maps"][multi_map]["shells"][0]["P"][0] = [-1, 10]
    controls.append(("NC07_shell_P_negative", c7, {}))

    c8 = copy.deepcopy(cert)
    c8["maps"][multi_map]["shells"][0]["delta"] = [1, 10 ** 18]
    controls.append(("NC08_shell_Q_delta_overtight", c8, {}))

    c8b = copy.deepcopy(cert)
    c8b["maps"][multi_map]["shells"][0]["delta"] = [-1, 1000]
    controls.append(("NC09_shell_negative_delta", c8b, {}))

    controls.append(("NC10_corrupt_8x8_pauli", copy.deepcopy(cert), {"corrupt_pauli": True}))
    controls.append(("NC11_corrupt_4x4_bell", copy.deepcopy(cert), {"corrupt_bell": True}))
    controls.append(("NC12_corrupt_8x8_3q_circuit", copy.deepcopy(cert), {"corrupt_circuit": True}))

    c13 = copy.deepcopy(cert)
    c13["claimed_lb"] = [626003, 1000000]
    controls.append(("NC13_tight_overclaim_0.626003", c13, {}))

    controls.append(("NC14_eval_neg_series_coeff", copy.deepcopy(cert), {"corrupt_neg_coeff": True}))
    # Real margin-failing evaluator mutations (no check(False) stubs; rejected strictly by margin!)
    controls.append(("NC15_mut_flip_r1_yx_margin_fail", copy.deepcopy(cert), {"eval_mutation": "flip_r1_yx_sign"}))
    controls.append(("NC16_mut_double_xx_margin_fail", copy.deepcopy(cert), {"eval_mutation": "double_xx_penalty"}))
    controls.append(("NC17_mut_scale_c0_99pct_margin", copy.deepcopy(cert), {"eval_mutation": "scale_c0_lo_99pct"}))

    total_nc = len(controls) + 3
    print(f"\n=== RUNNING {total_nc} ADVERSARIAL NEGATIVE CONTROLS ===")
    rejected = 0
    for name, c_bad, kwargs in controls:
        try:
            verify_certificate(c_bad, quiet=True, **kwargs)
        except VerificationError as exc:
            if name.startswith("NC15_") or name.startswith("NC16_") or name.startswith("NC17_"):
                check("Certification failed" in str(exc),
                      f"Evaluator mutation {name} was rejected by guard instead of margin: {exc}")
            rejected += 1
            print(f"  [PASS REJECT] {name:34s} -> {exc}")
        else:
            raise VerificationError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    # Exercise production load_strict_json directly via temporary files for float, NaN, and duplicate key!
    for label_j, raw_j in (
        ("NC18_load_strict_json_float", '{"claimed_lb": 0.626}'),
        ("NC19_load_strict_json_nan", '{"claimed_lb": NaN}'),
        ("NC20_load_strict_json_dup_key", '{"a": 1, "a": 2}'),
    ):
        fd, tmp_path = tempfile.mkstemp(suffix=".json")
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(raw_j)
            try:
                load_strict_json(tmp_path)
            except VerificationError as exc:
                rejected += 1
                print(f"  [PASS REJECT] {label_j:34s} -> {exc}")
            else:
                raise VerificationError(f"NEGATIVE CONTROL FAILED TO REJECT: {label_j}")
        finally:
            if os.path.exists(tmp_path):
                os.unlink(tmp_path)

    print(f"ALL {rejected}/{total_nc} ADVERSARIAL NEGATIVE CONTROLS REJECTED CLEANLY!")
    return rejected, total_nc


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json"))
    ap.add_argument("--skip-neg-controls", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    ns = ap.parse_args()

    cert, sha = load_strict_json(ns.cert)
    if not ns.quiet:
        print(f"Certificate SHA-256: {sha}")
    verify_certificate(cert, quiet=ns.quiet)
    if not ns.skip_neg_controls:
        run_negative_controls(cert)


if __name__ == "__main__":
    main()
