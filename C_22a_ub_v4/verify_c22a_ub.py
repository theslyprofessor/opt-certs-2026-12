#!/usr/bin/env python3
"""Zero-float pure-Python stdlib certificate verifier for C_22a < 8.56883943.

Certifies the tight knot constant upper bound C_22a < 856883943 / 10^8 using
pure Python 3 standard library integer and exact rational (Fraction) arithmetic,
with zero floating-point literals, zero float/math/numpy/scipy/flint imports,
and zero assert statements.

Mathematical model (Model A, pure (r, w) polynomial vortex core touching the
z-axis along the vertical segment {r = 0, |z| <= F(0)}):
  - Domain: D = {(r, z) : 0 < r < 1, |z| < sqrt(1 - r) * F(r)}
  - Normalized height: s = z / (sqrt(1 - r) * F(r)), w = s^2, t = 1 - w
  - Flux function: psi(r, z) = r^2 * (1 - r) * (1 - w) * Phi(r, w),
    where Phi(r, w) = 1 + (1 - r) * Q(r, w), and F(r), Q(r, w) are exact
    rational polynomials in the shifted Chebyshev basis T_k^*(x) = T_k(2x - 1).
  - Derived polynomials:
      A = Phi - t * Phi_w
      U = (2 - 3*r) * Phi + r * (1 - r) * Phi_r
      X = F * (t * U - r * w * A) + 2 * r * (1 - r) * w * A * F'
      K = F^2 - X^2 - 4 * r^2 * (1 - r) * w * A^2
      E = K / (1 - r)  (exact polynomial; verified by (1 - r) * E == K)
  - Identities in D:
      psi_r / r = X / F,  psi_z / r = -2 * r * sqrt(1 - r) * s * A / F,
      b = sqrt(1 - |grad psi|^2 / r^2) = sqrt((1 - r) * E) / F.
  - Volume and helicity:
      V = 2*pi * int_D r dr dz = 4*pi * int_0^1 r * sqrt(1 - r) * F(r) dr
      H = 4*pi * int_D psi * b dr dz
        = 8*pi * int_0^1 int_0^1 r^2 * (1 - r)^2 * (1 - s^2) * Phi * sqrt(E) dr ds.
  - Pointwise algebraic lower bound (valid for all E > 0 and all real P):
      sqrt(E) - (3 * E * P^2 - E^2 * P^6) / 2
        = sqrt(E) * (sqrt(E) * P^2 - 1)^2 * (sqrt(E) * P^2 + 2) / 2 >= 0.
  - By Section 2 of Gu (2026), if D is bounded in {r > 0}, psi is smooth and > 0
    in D, continuous on closure(D) with boundary value 0, has a unique critical
    point in D which is a nondegenerate maximum, and b > 0 in D, then
      C_22a <= (2 * sqrt(3))^(1/2) * V / H^(3/4),
    so 12 * V_hi^4 < C_target^4 * H_lo^3 with 0 < V < V_hi and 0 < H_lo < H
    proves C_22a < C_target strictly.
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from fractions import Fraction
from functools import lru_cache
from operator import mul
from pathlib import Path


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def igcd(a: int, b: int) -> int:
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


def ilcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return abs((a // igcd(a, b)) * b)


def ilcm_list(vals: list[int]) -> int:
    res = 1
    for v in vals:
        if v != 0:
            res = ilcm(res, v)
    return res


@lru_cache(maxsize=None)
def pascal_row(n: int) -> tuple[int, ...]:
    row = [1] * (n + 1)
    for k in range(1, n):
        row[k] = (row[k - 1] * (n - k + 1)) // k
    return tuple(row)


def icomb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return pascal_row(n)[k]


# ---------------------------------------------------------------------------
# Exact bivariate polynomials in shifted Chebyshev basis T_i^*(r) T_j^*(w)
# ---------------------------------------------------------------------------

class Poly2D:
    __slots__ = ("c", "scale", "nr", "nw")

    def __init__(self, c: list[list[int]], scale: int = 1) -> None:
        check(scale > 0, "Poly2D scale must be positive")
        nr = len(c)
        nw = len(c[0]) if nr > 0 else 0
        check(nr >= 1 and nw >= 1, "Poly2D cannot be empty")
        while nr > 1 and all(v == 0 for v in c[nr - 1]):
            nr -= 1
        while nw > 1 and all(c[i][nw - 1] == 0 for i in range(nr)):
            nw -= 1
        trimmed = [row[:nw] for row in c[:nr]]
        if scale > 1:
            g = scale
            for row in trimmed:
                for v in row:
                    if v != 0:
                        g = igcd(g, v)
                        if g == 1:
                            break
                if g == 1:
                    break
            if g > 1:
                trimmed = [[v // g for v in row] for row in trimmed]
                scale //= g
        self.c = trimmed
        self.scale = scale
        self.nr = nr
        self.nw = nw

    @staticmethod
    def const(num: int, den: int = 1) -> "Poly2D":
        return Poly2D([[num]], den)

    @staticmethod
    def r_var() -> "Poly2D":
        return Poly2D([[1], [1]], 2)

    @staticmethod
    def one_minus_r() -> "Poly2D":
        return Poly2D([[1], [-1]], 2)

    @staticmethod
    def w_var() -> "Poly2D":
        return Poly2D([[1, 1]], 2)

    @staticmethod
    def one_minus_w() -> "Poly2D":
        return Poly2D([[1, -1]], 2)


def poly_add(a: Poly2D, b: Poly2D, sign_b: int = 1) -> Poly2D:
    nr = max(a.nr, b.nr)
    nw = max(a.nw, b.nw)
    g = igcd(a.scale, b.scale)
    fa = b.scale // g
    fb = (a.scale // g) * sign_b
    sc = a.scale * fa
    out = [[0] * nw for _ in range(nr)]
    for i in range(a.nr):
        row_a = a.c[i]
        row_o = out[i]
        for j in range(a.nw):
            row_o[j] += row_a[j] * fa
    for i in range(b.nr):
        row_b = b.c[i]
        row_o = out[i]
        for j in range(b.nw):
            row_o[j] += row_b[j] * fb
    return Poly2D(out, sc)


def poly_sub(a: Poly2D, b: Poly2D) -> Poly2D:
    return poly_add(a, b, -1)


def poly_scale(a: Poly2D, num: int, den: int = 1) -> Poly2D:
    check(den > 0, "poly_scale denominator must be positive")
    return Poly2D([[v * num for v in row] for row in a.c], a.scale * den)


def poly_eq(a: Poly2D, b: Poly2D) -> bool:
    if a.nr != b.nr or a.nw != b.nw:
        return False
    sa, sb = a.scale, b.scale
    for i in range(a.nr):
        ra, rb = a.c[i], b.c[i]
        for j in range(a.nw):
            if ra[j] * sb != rb[j] * sa:
                return False
    return True


def _pack_rect_2d(A: list[list[int]], stride: int, byte_w: int) -> int:
    """Pack 2D signed integer array A into a single Python int in O(N) via bytearray."""
    rows = len(A)
    cols = len(A[0])
    total_slots = (rows - 1) * stride + cols
    buf = bytearray(total_slots * byte_w + 1)
    bits = 8 * byte_w
    mask = (1 << bits) - 1
    carry = 0
    for i in range(rows):
        row = A[i]
        base_slot = i * stride
        for j in range(cols):
            val = row[j] + carry
            low = val & mask
            carry = val >> bits
            pos = (base_slot + j) * byte_w
            buf[pos : pos + byte_w] = low.to_bytes(byte_w, "little")
        if i < rows - 1:
            for j in range(cols, stride):
                if carry == 0:
                    break
                val = carry
                low = val & mask
                carry = val >> bits
                pos = (base_slot + j) * byte_w
                buf[pos : pos + byte_w] = low.to_bytes(byte_w, "little")
    check(carry in (-1, 0, 1), "Kronecker pack carry out of range")
    buf[total_slots * byte_w] = carry & 0xFF
    return int.from_bytes(buf, "little", signed=True)


def _unpack_rect_2d(prod: int, R: int, C: int, byte_w: int) -> list[list[int]]:
    """Unpack single Python int prod into R x C signed 2D array in O(N)."""
    total_slots = R * C
    raw = prod.to_bytes(total_slots * byte_w + 1, "little", signed=True)
    bits = 8 * byte_w
    base = 1 << bits
    half = 1 << (bits - 1)
    out = [[0] * C for _ in range(R)]
    carry = 0
    pos = 0
    for i in range(R):
        row = out[i]
        for j in range(C):
            chunk = int.from_bytes(raw[pos : pos + byte_w], "little")
            pos += byte_w
            val = chunk + carry
            if val >= half:
                row[j] = val - base
                carry = 1
            else:
                row[j] = val
                carry = 0
    top_byte = raw[total_slots * byte_w]
    top_signed = top_byte - 256 if top_byte >= 128 else top_byte
    check(top_signed + carry == 0, "Kronecker unpack top carry mismatch")
    return out


def poly_mul(a: Poly2D, b: Poly2D) -> Poly2D:
    """Exact bivariate shifted-Chebyshev multiplication via 4-quadrant Kronecker."""
    # Pack the larger operand ONCE and reflect the smaller operand 4 times.
    if a.nr * a.nw < b.nr * b.nw:
        a, b = b, a
    R1, C1 = a.nr, a.nw
    R2, C2 = b.nr, b.nw
    R = R1 + R2 - 1
    C = C1 + C2 - 1
    m2 = R2 - 1
    n2 = C2 - 1

    max_a = max(max(abs(v) for v in row) for row in a.c)
    max_b = max(max(abs(v) for v in row) for row in b.c)
    if max_a == 0 or max_b == 0:
        return Poly2D([[0]], 1)

    bound = max_a * max_b * min(R1, R2) * min(C1, C2)
    bits_needed = (2 * bound + 1).bit_length() + 2
    byte_w = (bits_needed + 7) // 8

    pa = _pack_rect_2d(a.c, C, byte_w)
    B_pp = b.c
    B_pm = [row[::-1] for row in b.c]
    B_mp = b.c[::-1]
    B_mm = [row[::-1] for row in B_mp]

    P_pp = _unpack_rect_2d(pa * _pack_rect_2d(B_pp, C, byte_w), R, C, byte_w)
    P_pm = _unpack_rect_2d(pa * _pack_rect_2d(B_pm, C, byte_w), R, C, byte_w)
    P_mp = _unpack_rect_2d(pa * _pack_rect_2d(B_mp, C, byte_w), R, C, byte_w)
    P_mm = _unpack_rect_2d(pa * _pack_rect_2d(B_mm, C, byte_w), R, C, byte_w)

    out = [[0] * C for _ in range(R)]
    for i in range(R):
        oi = out[i]
        pp_i = P_pp[i]
        pm_i = P_pm[i]
        for j in range(C):
            oi[j] += pp_i[j]
            oi[abs(j - n2)] += pm_i[j]
    for i in range(R):
        oi = out[abs(i - m2)]
        mp_i = P_mp[i]
        mm_i = P_mm[i]
        for j in range(C):
            oi[j] += mp_i[j]
            oi[abs(j - n2)] += mm_i[j]
    return Poly2D(out, 4 * a.scale * b.scale)


def poly_der_r(p: Poly2D) -> Poly2D:
    """Exact derivative d/dr in shifted Chebyshev basis T_k^*(r) = T_k(2r - 1)."""
    if p.nr <= 1:
        return Poly2D([[0]], 1)
    nr = p.nr - 1
    nw = p.nw
    out = [[0] * nw for _ in range(nr)]
    for j in range(nw):
        d = [0] * nr
        for k in range(p.nr - 1, 0, -1):
            nxt = d[k + 1] if k + 1 < nr else 0
            d[k - 1] = 4 * k * p.c[k][j] + nxt
        check(d[0] % 2 == 0, "Chebyshev r-derivative parity error")
        d[0] //= 2
        for i in range(nr):
            out[i][j] = d[i]
    return Poly2D(out, p.scale)


def poly_der_w(p: Poly2D) -> Poly2D:
    """Exact derivative d/dw in shifted Chebyshev basis T_k^*(w) = T_k(2w - 1)."""
    if p.nw <= 1:
        return Poly2D([[0]], 1)
    nr = p.nr
    nw = p.nw - 1
    out = [[0] * nw for _ in range(nr)]
    for i in range(nr):
        row = p.c[i]
        d = [0] * nw
        for k in range(p.nw - 1, 0, -1):
            nxt = d[k + 1] if k + 1 < nw else 0
            d[k - 1] = 4 * k * row[k] + nxt
        check(d[0] % 2 == 0, "Chebyshev w-derivative parity error")
        d[0] //= 2
        out[i] = d
    return Poly2D(out, p.scale)


def poly_div_one_minus_r(K: Poly2D) -> Poly2D:
    """Exact polynomial division E = K / (1 - r) with explicit forward identity check."""
    check(K.nr >= 2, "K degree in r too small for division by (1 - r)")
    d = K.nr - 1
    nw = K.nw
    e_hat = [[0] * nw for _ in range(d)]
    for j in range(nw):
        e = [0] * d
        e[d - 1] = -8 * K.c[d][j]
        for i in range(d - 1, 1, -1):
            e_next = e[i + 1] if i + 1 < d else 0
            e[i - 1] = 2 * e[i] - e_next - 8 * K.c[i][j]
        e2 = e[2] if d > 2 else 0
        check(e2 % 2 == 0, "Division by (1 - r) parity error")
        e[0] = e[1] - (e2 // 2) - 4 * K.c[1][j]
        check(2 * e[0] - e[1] == 8 * K.c[0][j], "K is not divisible by (1 - r)")
        for i in range(d):
            e_hat[i][j] = e[i]
    E = Poly2D(e_hat, 2 * K.scale)
    check(poly_eq(poly_mul(Poly2D.one_minus_r(), E), K), "Forward check (1 - r) * E == K failed")
    return E


# ---------------------------------------------------------------------------
# Exact shifted-Chebyshev -> Power -> Bernstein conversion & subdivision
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def cheb_to_power_mat(n: int) -> tuple[tuple[int, ...], ...]:
    """(n+1)x(n+1) integer matrix M where M[p][k] = coeff of x^p in T_k^*(x)."""
    cols: list[list[int]] = []
    t_prev = [0] * (n + 1)
    t_prev[0] = 1
    cols.append(t_prev)
    if n >= 1:
        t_curr = [0] * (n + 1)
        t_curr[0] = -1
        t_curr[1] = 2
        cols.append(t_curr)
    for _ in range(2, n + 1):
        t_next = [0] * (n + 1)
        for p in range(n + 1):
            t_next[p] -= 2 * t_curr[p] + t_prev[p]
            if p > 0:
                t_next[p] += 4 * t_curr[p - 1]
        cols.append(t_next)
        t_prev, t_curr = t_curr, t_next
    return tuple(tuple(cols[k][p] for k in range(n + 1)) for p in range(n + 1))


@lru_cache(maxsize=None)
def power_to_bern_mat(n: int) -> tuple[tuple[int, ...], ...]:
    """Positive integer multiple of power-to-Bernstein conversion matrix of degree n."""
    row_n = pascal_row(n)
    z = ilcm_list(list(row_n))
    scales = [z // row_n[j] for j in range(n + 1)]
    return tuple(
        tuple(icomb(i, j) * scales[j] if j <= i else 0 for j in range(n + 1))
        for i in range(n + 1)
    )


def _mat_mul_left(M: tuple[tuple[int, ...], ...], A: list[list[int]]) -> list[list[int]]:
    rows = len(M)
    inner = len(A)
    cols = len(A[0])
    out = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        Mi = M[i]
        oi = out[i]
        for k in range(inner):
            mik = Mi[k]
            if mik != 0:
                Ak = A[k]
                for j in range(cols):
                    oi[j] += mik * Ak[j]
    return out


def _mat_mul_right_T(A: list[list[int]], M: tuple[tuple[int, ...], ...]) -> list[list[int]]:
    rows = len(A)
    cols = len(M)
    out = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        Ai = A[i]
        oi = out[i]
        for j in range(cols):
            oi[j] = sum(map(mul, Ai, M[j]))
    return out


def to_bernstein_2d(p: Poly2D) -> list[list[int]]:
    """Convert Poly2D to a strictly positive scalar multiple of its 2D Bernstein net."""
    dr = p.nr - 1
    dw = p.nw - 1
    tmp = _mat_mul_left(cheb_to_power_mat(dr), p.c)
    pwr = _mat_mul_right_T(tmp, cheb_to_power_mat(dw))
    tmp2 = _mat_mul_left(power_to_bern_mat(dr), pwr)
    return _mat_mul_right_T(tmp2, power_to_bern_mat(dw))


def to_bernstein_1d(vec: list[int]) -> list[int]:
    """Convert 1D shifted-Chebyshev vector to strictly positive scalar multiple of Bernstein net."""
    d = len(vec) - 1
    C2P = cheb_to_power_mat(d)
    P2B = power_to_bern_mat(d)
    pwr = [sum(map(mul, C2P[p], vec)) for p in range(d + 1)]
    return [sum(map(mul, P2B[i][: i + 1], pwr[: i + 1])) for i in range(d + 1)]


def split_1d_exact(c: list[int]) -> tuple[list[int], list[int]]:
    """Exact integer De Casteljau bisection of degree-n Bernstein vector (scaled by 2^n)."""
    n = len(c) - 1
    left = [0] * (n + 1)
    right = [0] * (n + 1)
    cur = list(c)
    left[0] = cur[0] << n
    right[n] = cur[n] << n
    for step in range(1, n + 1):
        m = n + 1 - step
        cur = [cur[j] + cur[j + 1] for j in range(m)]
        sh = n - step
        left[step] = cur[0] << sh
        right[n - step] = cur[-1] << sh
    return left, right


def split_rows_2d(A: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
    """Exact integer De Casteljau bisection along axis 0 (r)."""
    nr = len(A)
    nw = len(A[0])
    n = nr - 1
    L = [[0] * nw for _ in range(nr)]
    R = [[0] * nw for _ in range(nr)]
    cur = [list(row) for row in A]
    L[0] = [v << n for v in cur[0]]
    R[n] = [v << n for v in cur[n]]
    for step in range(1, nr):
        m = nr - step
        cur = [[cur[i][j] + cur[i + 1][j] for j in range(nw)] for i in range(m)]
        sh = n - step
        L[step] = [v << sh for v in cur[0]]
        R[n - step] = [v << sh for v in cur[-1]]
    return L, R


def split_cols_2d(A: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
    """Exact integer De Casteljau bisection along axis 1 (w)."""
    nr = len(A)
    L: list[list[int]] = []
    R: list[list[int]] = []
    for i in range(nr):
        li, ri = split_1d_exact(A[i])
        L.append(li)
        R.append(ri)
    return L, R


def floor_shift_2d(A: list[list[int]], keep_bits: int = 128) -> list[list[int]]:
    """Conservative lower-bound right shift: (v >> s) <= v / 2^s for every int v.

    Since all Bernstein basis functions B_i(r) B_j(w) are nonnegative on [0, 1]^2,
    replacing every coefficient v by floor(v / 2^s) = (v >> s) yields a pointwise
    lower bound on 2^(-s) * f(r, w). Proving the shifted net strictly positive
    therefore rigorously proves f(r, w) > 0 on the sub-box.
    """
    mx = max(max(abs(v) for v in row) for row in A)
    bl = mx.bit_length()
    if bl <= keep_bits + 24:
        return A
    sh = bl - keep_bits
    return [[v >> sh for v in row] for row in A]


def prove_positive_2d(A: list[list[int]], name: str, max_boxes: int = 4000) -> int:
    """Certify 2D polynomial > 0 everywhere on [0, 1]^2 via Bernstein subdivision."""
    stack: list[tuple[list[list[int]], int]] = [(floor_shift_2d(A), 0)]
    boxes = 0
    while stack:
        M, axis = stack.pop()
        boxes += 1
        check(boxes <= max_boxes, f"{name}: exceeded {max_boxes} Bernstein boxes")
        nr = len(M)
        nw = len(M[0])
        if min(min(row) for row in M) > 0:
            continue
        check(
            M[0][0] > 0 and M[0][nw - 1] > 0 and M[nr - 1][0] > 0 and M[nr - 1][nw - 1] > 0,
            f"{name}: non-positive corner in Bernstein box",
        )
        if nw == 1:
            c1, c2 = split_rows_2d(M)
            stack.append((floor_shift_2d(c2), 0))
            stack.append((floor_shift_2d(c1), 0))
        elif nr == 1:
            c1, c2 = split_cols_2d(M)
            stack.append((floor_shift_2d(c2), 1))
            stack.append((floor_shift_2d(c1), 1))
        elif axis == 0:
            c1, c2 = split_rows_2d(M)
            stack.append((floor_shift_2d(c2), 1))
            stack.append((floor_shift_2d(c1), 1))
        else:
            c1, c2 = split_cols_2d(M)
            stack.append((floor_shift_2d(c2), 0))
            stack.append((floor_shift_2d(c1), 0))
    return boxes


def prove_separate_2d(A: list[list[int]], U: list[list[int]], max_boxes: int = 4000) -> int:
    """Certify on every box of [0, 1]^2 that A > 0 or U > 0 or U < 0 (exact int)."""
    stack: list[tuple[list[list[int]], list[list[int]], int]] = [(A, U, 0)]
    boxes = 0
    while stack:
        Ma, Mu, axis = stack.pop()
        boxes += 1
        check(boxes <= max_boxes, f"separate(A, U): exceeded {max_boxes} boxes")
        if min(min(row) for row in Ma) > 0:
            continue
        umin = min(min(row) for row in Mu)
        umax = max(max(row) for row in Mu)
        if umin > 0 or umax < 0:
            continue
        # Fail fast if any corner violates A > 0 and U == 0, or if A <= 0 everywhere while U changes sign
        nr = len(Ma)
        nw = len(Ma[0])
        u_corners = (Mu[0][0], Mu[0][nw - 1], Mu[nr - 1][0], Mu[nr - 1][nw - 1])
        for ci in (0, nr - 1):
            for cj in (0, nw - 1):
                check(Ma[ci][cj] > 0 or Mu[ci][cj] != 0, "separate(A, U): corner has A <= 0 and U == 0")
        if max(max(row) for row in Ma) <= 0:
            check(
                not (min(u_corners) <= 0 <= max(u_corners)),
                "separate(A, U): A <= 0 on box while U changes sign across corners",
            )
        if axis == 0:
            a1, a2 = split_rows_2d(Ma)
            u1, u2 = split_rows_2d(Mu)
            stack.append((a2, u2, 1))
            stack.append((a1, u1, 1))
        else:
            a1, a2 = split_cols_2d(Ma)
            u1, u2 = split_cols_2d(Mu)
            stack.append((a2, u2, 0))
            stack.append((a1, u1, 0))
    return boxes


def count_simple_pos_to_neg_crossings_1d(c: list[int], depth: int = 0) -> int:
    """Certify exact count of zeros on [0, 1], requiring every zero to be simple + to -.

    On a terminal subinterval where c[0] > 0, c[-1] < 0, every c[j] != 0, and
    the sign changes exactly once (at index k in 1..d), substituting y = v/(1-v)
    and dividing by (1-v)^d * y^(k-1) > 0 yields a rational function with strictly
    negative derivative on (0, +inf) tending from +inf to -inf, proving a unique
    simple zero with strictly negative derivative.
    """
    check(depth < 35, "1D crossing subdivision depth exceeded (possible multiple root or wrong sign)")
    if min(c) > 0 or max(c) < 0:
        return 0
    if c[0] > 0 and c[-1] < 0 and all(v != 0 for v in c):
        changes = sum(1 for x, y in zip(c, c[1:]) if x * y < 0)
        if changes == 1:
            return 1
    check(c[0] != 0 and c[-1] != 0, "Zero at subdivision endpoint of U(r, 0)")
    l, r = split_1d_exact(c)
    return count_simple_pos_to_neg_crossings_1d(l, depth + 1) + count_simple_pos_to_neg_crossings_1d(r, depth + 1)


# ---------------------------------------------------------------------------
# Exact Machin pi bracket, exact volume, and exact bilinear helicity integral
# ---------------------------------------------------------------------------

def machin_pi_bracket(terms: int = 12) -> tuple[Fraction, Fraction]:
    """Proved exact rational bracket pi_lo < pi < pi_hi via Machin's formula."""
    check(terms >= 4, "Machin terms must be >= 4")

    def atan_bounds(inv_x: int, m: int) -> tuple[Fraction, Fraction]:
        s = Fraction(0)
        p = inv_x
        inv_x2 = inv_x * inv_x
        for k in range(2 * m):
            term = Fraction(1, (2 * k + 1) * p)
            if k % 2 == 0:
                s += term
            else:
                s -= term
            p *= inv_x2
        lo = s
        hi = s + Fraction(1, (4 * m + 1) * p)
        return lo, hi

    a5_lo, a5_hi = atan_bounds(5, terms)
    a239_lo, a239_hi = atan_bounds(239, terms)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    verify_pi_bracket(pi_lo, pi_hi)
    return pi_lo, pi_hi


def verify_pi_bracket(pi_lo: Fraction, pi_hi: Fraction) -> None:
    check(pi_lo > Fraction(314159265, 10**8), "pi_lo below 3.14159265")
    check(pi_hi < Fraction(314159266, 10**8), "pi_hi above 3.14159266")
    check(pi_lo < pi_hi, "pi bracket inverted")


def exact_volume_over_pi(f_int: list[int], D: int) -> Fraction:
    """Exact V / pi = 4 * int_0^1 r * sqrt(1 - r) * F(r) dr in Q."""
    deg_F = len(f_int) - 1
    I = [Fraction(2, 3)]
    for k in range(1, deg_F + 2):
        I.append(I[-1] * Fraction(2 * k, 2 * k + 3))
    C2P = cheb_to_power_mat(deg_F)
    total = Fraction(0)
    for k in range(deg_F + 1):
        fk = f_int[k]
        if fk == 0:
            continue
        mk = Fraction(0)
        for p in range(k + 1):
            cp = C2P[p][k]
            if cp != 0:
                mk += cp * I[p + 1]
        total += fk * mk
    return Fraction(4, D) * total


def _pack_1d_signed(vec: list[int], byte_w: int) -> int:
    n = len(vec)
    buf = bytearray(n * byte_w + 1)
    bits = 8 * byte_w
    mask = (1 << bits) - 1
    carry = 0
    for i in range(n):
        val = vec[i] + carry
        low = val & mask
        carry = val >> bits
        pos = i * byte_w
        buf[pos : pos + byte_w] = low.to_bytes(byte_w, "little")
    check(carry in (-1, 0, 1), "1D Kronecker pack carry out of range")
    buf[n * byte_w] = carry & 0xFF
    return int.from_bytes(buf, "little", signed=True)


def _to_laurent_1d(col: list[int]) -> list[int]:
    m = len(col) - 1
    L = [0] * (2 * m + 1)
    L[m] = 2 * col[0]
    for i in range(1, m + 1):
        v = col[i]
        L[m + i] = v
        L[m - i] = v
    return L


def bilinear_integral_rs(A: Poly2D, B: Poly2D) -> Fraction:
    """Exact int_0^1 int_0^1 A(r, s^2) B(r, s^2) dr ds via w-Gram + 1D r-Kronecker."""
    if A.nw < B.nw:
        A, B = B, A
    ar, aw = A.nr, A.nw
    br, bw = B.nr, B.nw
    max_w = (aw - 1) + (bw - 1)

    w_dens = [abs(1 - 4 * k * k) for k in range(1, max_w + 1)]
    Dw = 2 * ilcm_list(w_dens) if w_dens else 2
    half_Dw = Dw // 2
    Dw_ell = [half_Dw] + [-(half_Dw // (4 * k * k - 1)) for k in range(1, max_w + 1)]
    Lw_T = [[Dw_ell[c + d] + Dw_ell[abs(c - d)] for c in range(aw)] for d in range(bw)]

    C_cols = [[0] * ar for _ in range(bw)]
    max_c = 0
    for d in range(bw):
        Lwd = Lw_T[d]
        Cd = C_cols[d]
        for a in range(ar):
            s = sum(map(mul, A.c[a], Lwd))
            Cd[a] = s
            av = abs(s)
            if av > max_c:
                max_c = av

    B_cols = [[B.c[b][d] for b in range(br)] for d in range(bw)]
    max_b = max(max(abs(v) for v in col) for col in B_cols)
    if max_c == 0 or max_b == 0:
        return Fraction(0)

    R1 = 2 * ar - 1
    R2 = 2 * br - 1
    R_out = R1 + R2 - 1
    bound = (2 * max_c) * (2 * max_b) * min(R1, R2) * bw
    bits_needed = (2 * bound + 1).bit_length() + 2
    byte_w = (bits_needed + 7) // 8
    bits = 8 * byte_w

    total_packed = 0
    for d in range(bw):
        pc = _pack_1d_signed(_to_laurent_1d(C_cols[d]), byte_w)
        pb = _pack_1d_signed(_to_laurent_1d(B_cols[d]), byte_w)
        total_packed += pc * pb

    raw = total_packed.to_bytes(R_out * byte_w + 1, "little", signed=True)
    base = 1 << bits
    half = 1 << (bits - 1)
    M = (ar - 1) + (br - 1)
    r_coeffs = [0] * (M + 1)
    carry = 0
    for idx in range(R_out):
        pos = idx * byte_w
        chunk = int.from_bytes(raw[pos : pos + byte_w], "little")
        val = chunk + carry
        if val >= half:
            v = val - base
            carry = 1
        else:
            v = val
            carry = 0
        if idx >= M:
            ii = idx - M
            if ii == 0:
                check(v % 2 == 0, "1D Kronecker parity error at i=0")
                r_coeffs[0] = v // 2
            else:
                r_coeffs[ii] = v
    top_byte = raw[R_out * byte_w]
    top_signed = top_byte - 256 if top_byte >= 128 else top_byte
    check(top_signed + carry == 0, "1D Kronecker unpack top carry mismatch")

    total_frac = Fraction(0)
    for i in range(0, M + 1, 2):
        ci = r_coeffs[i]
        if ci != 0:
            total_frac += Fraction(ci, 1 - i * i)
    return total_frac / Fraction(2 * Dw * A.scale * B.scale)


def build_model_polynomials(
    f_int: list[int], Q_int: list[list[int]], D: int
) -> tuple[Poly2D, Poly2D, Poly2D, Poly2D, Poly2D, Poly2D, Poly2D]:
    """Construct (F, Phi, A, U, K, E, M) in exact shifted Chebyshev arithmetic."""
    F = Poly2D([[v] for v in f_int], D)
    Q = Poly2D(Q_int, D)
    one = Poly2D.const(1, 1)
    r = Poly2D.r_var()
    omr = Poly2D.one_minus_r()
    w = Poly2D.w_var()
    t = Poly2D.one_minus_w()

    Phi = poly_add(one, poly_mul(omr, Q))
    Phir = poly_der_r(Phi)
    Phiw = poly_der_w(Phi)
    A = poly_sub(Phi, poly_mul(t, Phiw))
    two_minus_3r = poly_sub(Poly2D.const(2, 1), poly_scale(r, 3, 1))
    r_omr = poly_mul(r, omr)
    U = poly_add(poly_mul(two_minus_3r, Phi), poly_mul(r_omr, Phir))
    Fp = poly_der_r(F)
    rwA = poly_mul(poly_mul(r, w), A)
    X = poly_add(
        poly_mul(F, poly_sub(poly_mul(t, U), rwA)),
        poly_scale(poly_mul(poly_mul(omr, rwA), Fp), 2, 1),
    )
    r2_omr_w = poly_mul(poly_mul(r, r_omr), w)
    K = poly_sub(
        poly_sub(poly_mul(F, F), poly_mul(X, X)),
        poly_scale(poly_mul(r2_omr_w, poly_mul(A, A)), 4, 1),
    )
    E = poly_div_one_minus_r(K)
    M = poly_mul(poly_mul(poly_mul(r_omr, r_omr), t), Phi)
    return F, Phi, A, U, K, E, M


def compute_helicity_over_pi_lo(M: Poly2D, E: Poly2D, P: Poly2D) -> Fraction:
    """Exact H_lo / pi = 4 * int_0^1 int_0^1 M * (3*E*P^2 - E^2*P^6) dr ds."""
    P2 = poly_mul(P, P)
    P3 = poly_mul(P2, P)
    ME = poly_mul(M, E)
    EP3 = poly_mul(E, P3)
    M_EP3 = poly_mul(M, EP3)
    term1 = bilinear_integral_rs(ME, P2)
    term2 = bilinear_integral_rs(M_EP3, EP3)
    return 4 * (3 * term1 - term2)


def verify_target_inequality(
    V_over_pi: Fraction, H_over_pi_lo: Fraction, pi_lo: Fraction, pi_hi: Fraction, target: Fraction
) -> None:
    verify_pi_bracket(pi_lo, pi_hi)
    check(V_over_pi > 0, "Volume V/pi must be positive")
    check(H_over_pi_lo > 0, "Helicity lower bound H_lo/pi must be positive")
    check(target > 0, "Target constant must be positive")
    V_hi = V_over_pi * pi_hi
    H_lo = H_over_pi_lo * pi_lo
    lhs = 12 * (V_hi ** 4)
    rhs = (target ** 4) * (H_lo ** 3)
    check(lhs < rhs, f"Bound failed: 12*V_hi^4 >= target^4*H_lo^3 for target={target}")


def self_check_primitives() -> None:
    """Deterministic unit checks of exact Chebyshev multiply, derivative, and integration."""
    r = Poly2D.r_var()
    w = Poly2D.w_var()
    # Check (2r - 1)*(2w - 1) = T_1^*(r) T_1^*(w)
    a = Poly2D([[1, -2], [3, 5]], 7)
    b = Poly2D([[-4, 1, 2], [6, -3, 1]], 5)
    # Naive schoolbook Chebyshev product in exact Fraction
    prod = poly_mul(a, b)
    naive = [[Fraction(0)] * (a.nw + b.nw - 1) for _ in range(a.nr + b.nr - 1)]
    for i in range(a.nr):
        for j in range(a.nw):
            for p in range(b.nr):
                for q in range(b.nw):
                    val = Fraction(a.c[i][j] * b.c[p][q], 4 * a.scale * b.scale)
                    naive[i + p][j + q] += val
                    naive[i + p][abs(j - q)] += val
                    naive[abs(i - p)][j + q] += val
                    naive[abs(i - p)][abs(j - q)] += val
    for i in range(len(naive)):
        for j in range(len(naive[0])):
            got = Fraction(prod.c[i][j], prod.scale) if (i < prod.nr and j < prod.nw) else Fraction(0)
            check(got == naive[i][j], f"poly_mul mismatch at ({i},{j})")

    # Check exact integral of r^2 * s^4 = r^2 * w^2 over [0, 1]^2 = (1/3)*(1/5) = 1/15
    r2 = poly_mul(r, r)
    w2 = poly_mul(w, w)
    got_int = bilinear_integral_rs(r2, w2)
    check(got_int == Fraction(1, 15), f"bilinear_integral_rs(r^2, w^2) = {got_int}, expected 1/15")
    # Check exact derivative d/dr (r^3) = 3 r^2
    r3 = poly_mul(r2, r)
    check(poly_eq(poly_der_r(r3), poly_scale(r2, 3, 1)), "poly_der_r(r^3) != 3 r^2")


def expect_rejected(label: str, fn) -> None:
    try:
        fn()
    except ValueError as exc:
        print(f"  [NEG-PASS] {label}: rejected ({exc})", flush=True)
        return
    raise RuntimeError(f"NEGATIVE CONTROL FAILED (unexpectedly accepted): {label}")


def run_negative_controls(
    f_int: list[int],
    Q_int: list[list[int]],
    D: int,
    F: Poly2D,
    Phi: Poly2D,
    A: Poly2D,
    U: Poly2D,
    K: Poly2D,
    E: Poly2D,
    M: Poly2D,
    V_over_pi: Fraction,
    H_over_pi_lo: Fraction,
    pi_lo: Fraction,
    pi_hi: Fraction,
    target: Fraction,
) -> None:
    print("Running 9 planted-error negative controls...", flush=True)

    # NEG-1: Flipped/negative F(r)
    f_neg = list(f_int)
    f_neg[0] -= 2 * D
    expect_rejected("NEG-1 negative F(r)", lambda: prove_positive_2d(to_bernstein_2d(Poly2D([[v] for v in f_neg], D)), "F_neg"))

    # NEG-2: Negative Phi(r, w)
    Phi_neg = poly_sub(Phi, Poly2D.const(2, 1))
    expect_rejected("NEG-2 negative Phi(r,w)", lambda: prove_positive_2d(to_bernstein_2d(Phi_neg), "Phi_neg"))

    # NEG-3: Broken E(r, w) > 0 (perturbed Q keeping (1 - r) | K exact, pushing E negative)
    Q_bad = [list(row) for row in Q_int]
    Q_bad[0][0] += D // 50
    def _neg3() -> None:
        _, _, _, _, _, E_bad, _ = build_model_polynomials(f_int, Q_bad, D)
        prove_positive_2d(to_bernstein_2d(E_bad), "E_bad")
    expect_rejected("NEG-3 broken E > 0 (|grad psi| > r)", _neg3)

    # NEG-4: Broken exact divisibility (1 - r) | K
    K_bad = poly_add(K, Poly2D.const(1, 1000))
    expect_rejected("NEG-4 broken (1 - r) | K divisibility", lambda: poly_div_one_minus_r(K_bad))

    # NEG-5: Corrupted (A, U) separation (force A <= 0 where U == 0)
    A_bad = poly_sub(A, Poly2D.const(5, 1))
    expect_rejected("NEG-5 corrupted (A, U) separation", lambda: prove_separate_2d(to_bernstein_2d(A_bad), to_bernstein_2d(U)))

    # NEG-6: Broken unique simple crossing of U(r, 0) (3 cases: reversed sign, 2 roots, double root)
    U_w0 = [sum((-1 if (j & 1) else 1) * U.c[i][j] for j in range(U.nw)) for i in range(U.nr)]
    expect_rejected(
        "NEG-6a reversed-sign U(r, 0)",
        lambda: check(count_simple_pos_to_neg_crossings_1d(to_bernstein_1d([-v for v in U_w0])) == 1, "not 1"),
    )
    # (r - 1/3)*(r - 2/3) = r^2 - r + 2/9 -> two roots in (0, 1)
    # In Bernstein of deg 2: [2, -5, 2]
    expect_rejected(
        "NEG-6b two-root polynomial on [0, 1]",
        lambda: check(count_simple_pos_to_neg_crossings_1d([2, -5, 2]) == 1, "two roots"),
    )
    # -(2r - 1)^3 = (1 - 2r)^3 has a TRIPLE root at r = 1/2 (not simple!) -> must fail depth/endpoint check
    # (1 - 2r)^3 in deg-3 Bernstein: [1, -1/3, -1/3, -1]? Wait: B_0=1, B_1=1-2=-1?
    # Let's build (1 - 2r)^3 = -T_1^*(r)^3 explicitly: at r=0 val=1, r=1 val=-1, r=1/2 val=0 (triple!).
    # Wait: (1 - 2r)^3 = (1 - r - r)^3 = (1-r)^3 - 3 r (1-r)^2 + 3 r^2 (1-r) - r^3 -> Bernstein coeffs [1, -1, 1, -1]!
    expect_rejected(
        "NEG-6c triple root (1 - 2r)^3 at r = 1/2",
        lambda: check(count_simple_pos_to_neg_crossings_1d([1, -1, 1, -1]) == 1, "triple root"),
    )

    # NEG-7: Perturbed auxiliary polynomial P_bad = 2 breaking helicity lower bound
    def _neg7() -> None:
        H_bad = compute_helicity_over_pi_lo(M, E, Poly2D.const(2, 1))
        verify_target_inequality(V_over_pi, H_bad, pi_lo, pi_hi, target)
    expect_rejected("NEG-7 perturbed P breaking bound", _neg7)

    # NEG-8: Tightened target bound 1 ULP below certified value (856883942 / 10^8)
    tight_target = Fraction(target.numerator - 1, target.denominator)
    expect_rejected(
        "NEG-8 tightened target 1 ULP below certified bound",
        lambda: verify_target_inequality(V_over_pi, H_over_pi_lo, pi_lo, pi_hi, tight_target),
    )

    # NEG-9: Inverted / corrupted Machin pi bracket
    expect_rejected(
        "NEG-9 inverted Machin pi bracket",
        lambda: verify_target_inequality(V_over_pi, H_over_pi_lo, pi_hi, pi_lo, target),
    )
    print("All 9 planted-error negative controls REJECTED as required.", flush=True)


def verify_certificate(cert_path: Path) -> None:
    t0 = time.perf_counter()
    raw = cert_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))

    self_check_primitives()

    D = int(cert["D"])
    Z = int(cert["Z"])
    f_int = [int(v) for v in cert["f_int"]]
    Q_int = [[int(v) for v in row] for row in cert["Q_int"]]
    P_int = [[int(v) for v in row] for row in cert["P_int"]]
    target = Fraction(int(cert["target_num"]), int(cert["target_den"]))
    check(len(f_int) == int(cert["deg_F"]) + 1, "deg_F mismatch")
    check(len(Q_int) == int(cert["deg_Qr"]) + 1, "deg_Qr mismatch")
    check(all(len(row) == int(cert["deg_Qw"]) + 1 for row in Q_int), "deg_Qw mismatch")
    check(len(P_int) == int(cert["P_mr"]) + 1, "P_mr mismatch")
    check(all(len(row) == int(cert["P_mw"]) + 1 for row in P_int), "P_mw mismatch")

    F, Phi, A, U, K, E, M = build_model_polynomials(f_int, Q_int, D)
    t_poly = time.perf_counter()

    # Exact Bernstein geometry certification
    bF = prove_positive_2d(to_bernstein_2d(F), "F")
    bPhi = prove_positive_2d(to_bernstein_2d(Phi), "Phi")
    bE = prove_positive_2d(to_bernstein_2d(E), "E")
    bSep = prove_separate_2d(to_bernstein_2d(A), to_bernstein_2d(U))
    U_w0 = [sum((-1 if (j & 1) else 1) * U.c[i][j] for j in range(U.nw)) for i in range(U.nr)]
    cross = count_simple_pos_to_neg_crossings_1d(to_bernstein_1d(U_w0))
    check(cross == 1, f"Expected 1 simple crossing of U(r, 0), got {cross}")
    t_geo = time.perf_counter()

    # Exact volume, Machin pi bracket, and helicity lower bound
    pi_lo, pi_hi = machin_pi_bracket(12)
    V_over_pi = exact_volume_over_pi(f_int, D)
    P = Poly2D(P_int, Z)
    H_over_pi_lo = compute_helicity_over_pi_lo(M, E, P)
    verify_target_inequality(V_over_pi, H_over_pi_lo, pi_lo, pi_hi, target)
    t_int = time.perf_counter()

    # Compute exact 15-decimal integer display strings (zero floats, outward rounded!)
    def fmt_frac_floor(x: Fraction, digits: int = 15) -> str:
        scale = 10 ** digits
        scaled = (x.numerator * scale) // x.denominator
        return f"{scaled // scale}.{scaled % scale:0{digits}d}"

    def fmt_frac_ceil(x: Fraction, digits: int = 15) -> str:
        scale = 10 ** digits
        num = x.numerator * scale
        den = x.denominator
        scaled = (num + den - 1) // den
        return f"{scaled // scale}.{scaled % scale:0{digits}d}"

    V_hi = V_over_pi * pi_hi
    H_lo = H_over_pi_lo * pi_lo
    print(f"Certificate SHA-256: {sha}", flush=True)
    print(f"Polynomials built in {t_poly - t0:.2f}s: deg(F)={F.nr-1}, deg(Phi)=({Phi.nr-1},{Phi.nw-1}), deg(E)=({E.nr-1},{E.nw-1}), deg(P)=({P.nr-1},{P.nw-1})", flush=True)
    print(f"Geometry CERTIFIED in {t_geo - t_poly:.2f}s: F>0 ({bF} boxes), Phi>0 ({bPhi}), E>0 ({bE}), Sep(A,U) ({bSep}), crossings(U(r,0))={cross}", flush=True)
    print(f"Integrals CERTIFIED in {t_int - t_geo:.2f}s:", flush=True)
    print(f"  V < V_hi = {fmt_frac_ceil(V_hi, 15)} (exact V/pi in Q)", flush=True)
    print(f"  H > H_lo = {fmt_frac_floor(H_lo, 15)} (exact H_lo/pi in Q)", flush=True)
    print(f"  12 * V_hi^4 < ({target.numerator} / {target.denominator})^4 * H_lo^3 : TRUE", flush=True)

    run_negative_controls(
        f_int, Q_int, D, F, Phi, A, U, K, E, M,
        V_over_pi, H_over_pi_lo, pi_lo, pi_hi, target,
    )
    t_end = time.perf_counter()
    print(f"TOTAL VERIFICATION PASSED in {t_end - t0:.2f}s -> C_22a < {fmt_frac_floor(target, 8)}", flush=True)


def main() -> int:
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent / "certificate.json"
    verify_certificate(cert_path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
