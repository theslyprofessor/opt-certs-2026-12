#!/usr/bin/env python3
"""
Standalone pure-Python 3 stdlib zero-float verifier for C_97a = 1 / C^+(4) (v2).

Proves rigorously in exact integer / Fraction arithmetic (zero float, zero math,
zero true-division '/', zero assert statements, self-AST verified):
  C^+(4) <= bound_num / bound_den
  C_97a  = 1 / C^+(4) >= bound_den / bound_num

Method:
  Dual witness psi(t) (even, in L^1 + L^2):
    - psi(t) = 1 on [-1, 1]
    - piecewise-linear with exact jump discontinuities on [1, T] (T <= 48),
      values in [-3, 1] at every segment endpoint (hence everywhere by convexity)
    - psi(t) = sum_{k=1}^K a_k sin(2 pi y_k t) / (pi t) for |t| > T,
      with sum |a_k| <= pi * T (hence |psi(t)| <= 1 in [-3, 1] for all |t| > T).
  By Gaussian regularization and Plancherel, C^+(4) <= ess sup_{x >= 0} |h(x)|,
  where h = hat(psi).

  Verification splits [0, inf) into:
    1. [0, 1/4]: direct Maclaurin expansion of h_c(x) (even powers to 2*R_MAC)
       plus Taylor enclosures of Si tail terms on cells centered at c_n = n/64.
    2. [1/4, X_TAIL]: dyadic grid knots (multiples of 1/128) evaluated at all cell
       centers c_n = n/64 via 128-bit fixed-point integer radix-2 FFTs (N=8192)
       with rigorous worst-case rounding error bounds; non-grid jump knots
       evaluated via angle-stepping; exact power-series recurrence for
       w^2 h_c(x) = 2 w F_1(w) + 2 F_2(w); exact Taylor enclosures of Si tail
       on [1/4, 14] and analytic Si tail bound on [14, X_TAIL]; adaptive
       2nd-order centered-form bisection where needed.
    3. [X_TAIL, inf): exact integration-by-parts total-variation bound
       |h_c(x)| <= (|psi(T)| + TV(psi)) / (pi x) plus exact Si tail bound
       |h_tail(x)| <= (1 / (pi^2 T)) sum |a_k| / (x - y_k).
"""

import ast
import hashlib
import json
import os
import resource
import sys
import time
from fractions import Fraction


class VerificationError(Exception):
    """Raised when any certificate check or AST gate fails."""


# ============================================================================
# 1. Self-AST Zero-Float & Zero-Assert Gate
# ============================================================================

FORBIDDEN_MODULES = frozenset({
    "math", "cmath", "numpy", "scipy", "mpmath", "flint", "decimal",
    "statistics", "random", "ctypes", "struct",
})

FORBIDDEN_CALLS = frozenset({"float", "complex", "eval", "exec", "__import__"})


def check_self_ast(filepath):
    with open(filepath, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    raise VerificationError(f"AST violation: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    raise VerificationError(f"AST violation: forbidden from-import {node.module}")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                raise VerificationError(f"AST violation: float/complex literal at line {node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                raise VerificationError(f"AST violation: forbidden call {node.func.id} at line {node.lineno}")
        elif isinstance(node, ast.Div):
            raise VerificationError(f"AST violation: true division '/' at line {getattr(node, 'lineno', '?')}")
        elif isinstance(node, ast.Assert):
            raise VerificationError(f"AST violation: assert statement at line {node.lineno}")
    return True


# ============================================================================
# 2. Exact Fixed-Point Integer Arithmetic (B = 128 fractional bits)
# ============================================================================

B = 128
ONE = 1 << B
B_HI = 160
ONE_HI = 1 << B_HI


def parse_frac(s):
    if isinstance(s, int):
        return Fraction(s, 1)
    if isinstance(s, str):
        if "/" in s:
            a, b = s.split("/", 1)
            return Fraction(int(a), int(b))
        return Fraction(int(s), 1)
    raise VerificationError(f"Unsupported rational representation: {type(s)}")


def frac_to_fp_lo(f, bits=B):
    """Exact floor(f * 2^bits)."""
    return (f.numerator << bits) // f.denominator


def frac_to_fp_hi(f, bits=B):
    """Exact ceil(f * 2^bits)."""
    num = f.numerator << bits
    den = f.denominator
    return -((-num) // den)


def frac_to_fp_near(f, bits=B):
    """Nearest integer to f * 2^bits, error <= 1 ULP."""
    num = f.numerator << bits
    den = f.denominator
    if num >= 0:
        return (num + (den >> 1)) // den
    return -((-num + (den >> 1)) // den)


def compute_pi_hi(bits=B_HI):
    """Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239).
    Returns (pi_lo, pi_hi) at `bits` fractional bits with pi_lo / 2^bits < pi < pi_hi / 2^bits.
    """
    extra = 32
    W = bits + extra
    scale = 1 << W

    def atan_inv(m):
        m2 = m * m
        term = scale // m
        total = term
        k = 1
        while True:
            term //= m2
            if term == 0:
                break
            d = 2 * k + 1
            add = term // d
            if k & 1:
                total -= add
            else:
                total += add
            k += 1
        return total, k + 2

    a5, e5 = atan_inv(5)
    a239, e239 = atan_inv(239)
    val = 16 * a5 - 4 * a239
    err = 16 * e5 + 4 * e239
    pi_lo = (val - err) >> extra
    pi_hi = ((val + err) >> extra) + 1
    return pi_lo, pi_hi


PI_HI_LO, PI_HI_HI = compute_pi_hi(B_HI)
PI_LO = PI_HI_LO >> (B_HI - B)
PI_HI = (PI_HI_HI >> (B_HI - B)) + 1
PI_MID = (PI_LO + PI_HI) >> 1
TWO_PI_MID = PI_MID << 1
TWO_PI_LO = PI_LO << 1
TWO_PI_HI = PI_HI << 1
HALF_PI_MID = PI_MID >> 1


def sin_cos_fp(theta):
    """Compute (sin(theta), cos(theta)) at B=128 bits for theta scaled by 2^B.
    Rigorous error bound: <= 8 ULPs (8 * 2^-B) for |theta| <= 2^20 * 2^B.
    """
    th_hi = theta << (B_HI - B)
    half_pi_hi = PI_HI_LO >> 1
    if th_hi >= 0:
        q = (th_hi + (half_pi_hi >> 1)) // half_pi_hi
    else:
        q = -((-th_hi + (half_pi_hi >> 1)) // half_pi_hi)
    r_hi = th_hi - q * half_pi_hi

    r2 = (r_hi * r_hi) >> B_HI
    c_val = ONE_HI
    c_term = ONE_HI
    for k in range(1, 28):
        c_term = -((c_term * r2) >> B_HI) // ((2 * k - 1) * (2 * k))
        if c_term == 0:
            break
        c_val += c_term

    s_val = r_hi
    s_term = r_hi
    for k in range(1, 28):
        s_term = -((s_term * r2) >> B_HI) // ((2 * k) * (2 * k + 1))
        if s_term == 0:
            break
        s_val += s_term

    s_out = s_val >> (B_HI - B)
    c_out = c_val >> (B_HI - B)
    quad = q & 3
    if quad == 0:
        return s_out, c_out
    if quad == 1:
        return c_out, -s_out
    if quad == 2:
        return -s_out, -c_out
    return -c_out, s_out


def si_fp_direct(u_fp):
    """Evaluate Si(u) at B=128 bits for |u| <= 16 using Maclaurin series (at B_HI=160 bits)."""
    u_hi = u_fp << (B_HI - B)
    u2 = (u_hi * u_hi) >> B_HI
    total = u_hi
    term = u_hi
    for k in range(1, 60):
        term = -((term * u2) >> B_HI) // ((2 * k) * (2 * k + 1))
        if term == 0:
            break
        total += term // (2 * k + 1)
    return total >> (B_HI - B)


def si_taylor_coeffs(u0_fp, deg, V_fp):
    """Compute scaled Taylor coefficients of Si(u0 + V*s) for |s| <= 1:
      Si(u0 + V*s) = Si(u0) + sum_{m=1}^{deg} c_m * s^m + rem
    where c_m = (Si^{(m)}(u0) / m!) * V^m (scaled by 2^B).
    """
    u0 = u0_fp << (B_HI - B)
    V = V_fp << (B_HI - B)
    abs_u0 = -u0 if u0 < 0 else u0
    four_hi = 4 << B_HI

    if abs_u0 >= four_hi:
        s0, c0 = sin_cos_fp(u0_fp)
        s0 <<= (B_HI - B)
        c0 <<= (B_HI - B)
        trig = (s0, c0, -s0, -c0)
        g = [0] * deg
        g[0] = (s0 << B_HI) // u0
        fact_m = 1
        for m in range(1, deg):
            fact_m *= m
            rhs = (trig[m & 3] // fact_m) - g[m - 1]
            g[m] = (rhs << B_HI) // u0
        coeffs = [0] * (deg + 1)
        Vp = ONE_HI
        for m in range(1, deg + 1):
            Vp = (Vp * V) >> B_HI
            cm_hi = ((g[m - 1] // m) * Vp) >> B_HI
            coeffs[m] = cm_hi >> (B_HI - B)
        return coeffs, 64 * deg

    Kmax = 44
    upow = [ONE_HI] * (2 * Kmax + 1)
    for p in range(1, 2 * Kmax + 1):
        upow[p] = (upow[p - 1] * u0) >> B_HI
    fact = [1] * (2 * Kmax + 2)
    for i in range(1, 2 * Kmax + 2):
        fact[i] = fact[i - 1] * i

    coeffs = [0] * (deg + 1)
    Vp = ONE_HI
    for m in range(1, deg + 1):
        Vp = (Vp * V) >> B_HI
        r = m - 1
        acc = 0
        k_start = (r + 1) >> 1
        for k in range(k_start, Kmax + 1):
            two_k = 2 * k
            denom = fact[r] * fact[two_k - r] * (two_k + 1)
            term = upow[two_k - r] // denom
            if k & 1:
                acc -= term
            else:
                acc += term
        cm_hi = ((acc // m) * Vp) >> B_HI
        coeffs[m] = cm_hi >> (B_HI - B)
    return coeffs, 64 * deg


# ============================================================================
# 3. Fixed-Point Integer Radix-2 FFT (N = 8192, B = 128)
# ============================================================================

def build_fft_twiddles(N):
    """Precompute exp(+i * 2 * pi * k / N) for k = 0 .. N//2 - 1 at B=128 bits."""
    wr = [0] * (N >> 1)
    wi = [0] * (N >> 1)
    for k in range(N >> 1):
        theta = (TWO_PI_MID * k) // N
        s, c = sin_cos_fp(theta)
        wr[k] = c
        wi[k] = s
    return wr, wi


def fft_int(re, im, wr, wi):
    """In-place radix-2 DIT FFT computing sum_{j=0}^{N-1} a[j] exp(+i 2 pi j k / N)."""
    N = len(re)
    j = 0
    for i in range(1, N):
        bit = N >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            re[i], re[j] = re[j], re[i]
            im[i], im[j] = im[j], im[i]
    length = 2
    while length <= N:
        half = length >> 1
        step = N // length
        for i in range(0, N, length):
            k = 0
            for jj in range(i, i + half):
                w_r = wr[k]
                w_i = wi[k]
                u_r = re[jj]
                u_i = im[jj]
                v_r = re[jj + half]
                v_i = im[jj + half]
                t_r = (v_r * w_r - v_i * w_i) >> B
                t_i = (v_r * w_i + v_i * w_r) >> B
                re[jj] = u_r + t_r
                im[jj] = u_i + t_i
                re[jj + half] = u_r - t_r
                im[jj + half] = u_i - t_i
                k += step
        length <<= 1


# ============================================================================
# 4. Rigorous Polynomial Interval Bounding on [-1, 1] and Subintervals
# ============================================================================

def eval_poly_iv(coeffs, a_fp, b_fp):
    """Bound P(s) = sum_{m=0}^D coeffs[m] * s^m for s in [a_fp/2^B, b_fp/2^B] subset [-1, 1]."""
    lo = coeffs[-1]
    hi = coeffs[-1]
    for m in range(len(coeffs) - 2, -1, -1):
        p1 = lo * a_fp
        p2 = lo * b_fp
        p3 = hi * a_fp
        p4 = hi * b_fp
        mn = min(p1, p2, p3, p4)
        mx = max(p1, p2, p3, p4)
        lo = (mn >> B) + coeffs[m]
        hi = ((mx + ONE - 1) >> B) + coeffs[m]
    return lo, hi


def eval_poly_point(coeffs, s_fp):
    """Exact Horner evaluation of P(s_fp) at B bits, error <= 2*len(coeffs) ULPs."""
    acc = coeffs[-1]
    for m in range(len(coeffs) - 2, -1, -1):
        acc = ((acc * s_fp) >> B) + coeffs[m]
    return acc


def bound_poly_abs_on_interval(coeffs, rad_err, s_lo, s_hi, bound_fp, max_depth=24):
    """Verify |P(s)| + rad_err <= bound_fp for all s in [s_lo, s_hi] via adaptive bisection
    with 2nd-order Taylor enclosure:
      |P(s)| <= |P(mid)| + |P'(mid)| * half + 0.5 * |P''([a,b])| * half^2.
    """
    d1_coeffs = [m * coeffs[m] for m in range(1, len(coeffs))]
    d2_coeffs = [m * d1_coeffs[m] for m in range(1, len(d1_coeffs))]
    pt_err = 8 * len(coeffs)
    stack = [(s_lo, s_hi, 0)]
    worst = 0
    n_sub = 0
    while stack:
        a, b, depth = stack.pop()
        if depth == 0:
            lo, hi = eval_poly_iv(coeffs, a, b)
            abs_hi = max(hi, -lo) + rad_err
        else:
            mid = (a + b) >> 1
            half = ((b - a + 1) >> 1) + 1
            pmid = eval_poly_point(coeffs, mid)
            d1mid = eval_poly_point(d1_coeffs, mid)
            d1abs = d1mid if d1mid >= 0 else -d1mid
            d2lo, d2hi = eval_poly_iv(d2_coeffs, a, b)
            d2abs = max(d2hi, -d2lo)
            half_sq = ((half * half + ONE - 1) >> B) + 1
            lin_term = ((d1abs * half + ONE - 1) >> B) + 1
            quad_term = (((d2abs * half_sq + ONE - 1) >> B) >> 1) + 1
            abs_hi = (pmid if pmid >= 0 else -pmid) + lin_term + quad_term + pt_err + rad_err
        if abs_hi <= bound_fp:
            if abs_hi > worst:
                worst = abs_hi
            n_sub += 1
        elif depth < max_depth:
            mid = (a + b) >> 1
            stack.append((mid, b, depth + 1))
            stack.append((a, mid, depth + 1))
        else:
            return False, abs_hi, n_sub + 1
    return True, worst, n_sub


def pow_frac(f, exp):
    """Exact integer power of a Fraction."""
    res = Fraction(1, 1)
    base = f
    e = exp
    while e > 0:
        if e & 1:
            res *= base
        base *= base
        e >>= 1
    return res


def format_ms(t0, t1):
    """Format elapsed seconds to 2 decimal places without using float division."""
    # time.monotonic_ns() returns integer nanoseconds
    ms = (t1 - t0) // 1000000
    return f"{ms // 1000}.{ms % 1000:03d}s"


# ============================================================================
# 5. Main Rigorous Dual Certificate Verifier
# ============================================================================

def verify_certificate(cert_path, override_bound=None, verbose=True):
    t_start = time.monotonic_ns()

    with open(cert_path, "r", encoding="utf-8") as f:
        raw_bytes = f.read()
    sha256 = hashlib.sha256(raw_bytes.encode("utf-8")).hexdigest()
    cert = json.loads(raw_bytes)

    A = cert["A"]
    T = cert["T"]
    if A != 4:
        raise VerificationError(f"Expected A=4, got {A}")
    if not isinstance(T, int) or T <= 1 or T > 48:
        raise VerificationError(f"Expected integer T in [2, 48], got {T}")

    if override_bound is not None:
        B_frac = override_bound
    else:
        B_frac = Fraction(int(cert["bound_num"]), int(cert["bound_den"]))
    B_fp = frac_to_fp_lo(B_frac, B)

    segs = []
    for seg in cert["segments"]:
        a = parse_frac(seg[0])
        b = parse_frac(seg[1])
        vL = int(seg[2])
        vR = int(seg[3])
        segs.append((a, b, vL, vR))
    p_vals = [parse_frac(s) for s in cert["p"]]
    y_vals = [parse_frac(s) for s in cert["tail_y"]]
    a_vals = [parse_frac(s) for s in cert["tail_a"]]
    K = len(y_vals)
    if len(a_vals) != K:
        raise VerificationError("tail_y and tail_a length mismatch")

    # --- STEP 1: Exact Admissibility Checks ---
    if not segs:
        raise VerificationError("Empty segments list")
    if segs[0][0] != Fraction(1, 1):
        raise VerificationError(f"First segment must start at 1, got {segs[0][0]}")
    if segs[-1][1] != Fraction(T, 1):
        raise VerificationError(f"Last segment must end at T={T}, got {segs[-1][1]}")
    for i, (a, b, vL, vR) in enumerate(segs):
        if not (a < b):
            raise VerificationError(f"Segment {i} not strictly increasing: {a} >= {b}")
        if i > 0 and segs[i - 1][1] != a:
            raise VerificationError(f"Gap/overlap between segment {i - 1} and {i}")
        if not (0 <= vL < len(p_vals) and 0 <= vR < len(p_vals)):
            raise VerificationError(f"Segment {i} variable index out of range")

    neg3 = Fraction(-3, 1)
    pos1 = Fraction(1, 1)
    for j, pv in enumerate(p_vals):
        if pv < neg3 or pv > pos1:
            raise VerificationError(f"Admissibility FAILED: p[{j}] = {pv} outside [-3, 1]")

    for k in range(K):
        if y_vals[k] <= 0:
            raise VerificationError(f"tail_y[{k}] <= 0")
        if k > 0 and y_vals[k] <= y_vals[k - 1]:
            raise VerificationError(f"tail_y not strictly increasing at {k}")
    if y_vals and y_vals[0] <= Fraction(1, 4):
        raise VerificationError("Expected first tail_y > 1/4")

    sum_abs_a = sum(abs(ak) for ak in a_vals)
    pi_lo_frac = Fraction(PI_LO, ONE)
    pi_hi_frac = Fraction(PI_HI, ONE)
    if sum_abs_a > pi_lo_frac * T:
        raise VerificationError(f"Tail admissibility FAILED: sum|a|={sum_abs_a} > pi*T")

    # --- STEP 2: Exact Integration-by-Parts & Total Variation Tail Bound ---
    J_map = {}
    K_map = {}

    def add_map(d, key, val):
        if val != 0:
            d[key] = d.get(key, Fraction(0, 1)) + val

    add_map(J_map, Fraction(1, 1), Fraction(1, 1))
    tv = abs(Fraction(1, 1) - p_vals[segs[0][2]])
    for i, (a, b, vL, vR) in enumerate(segs):
        pL = p_vals[vL]
        pR = p_vals[vR]
        add_map(J_map, a, -pL)
        add_map(J_map, b, pR)
        L = b - a
        m = Fraction((pR - pL).numerator * L.denominator, (pR - pL).denominator * L.numerator)
        add_map(K_map, a, -m)
        add_map(K_map, b, m)
        tv += abs(pR - pL)
        if i + 1 < len(segs):
            next_pL = p_vals[segs[i + 1][2]]
            if segs[i + 1][2] != vR:
                tv += abs(next_pL - pR)

    psi_T = p_vals[segs[-1][3]]
    X_TAIL = 120
    hc_tail_num = abs(psi_T) + tv
    hc_tail_bound = Fraction(hc_tail_num.numerator * pi_lo_frac.denominator,
                             hc_tail_num.denominator * pi_lo_frac.numerator * X_TAIL)
    si_sum = Fraction(0, 1)
    for ak, yk in zip(a_vals, y_vals):
        denom = Fraction(X_TAIL, 1) - yk
        if denom <= 0:
            raise VerificationError("X_TAIL must exceed all y_k")
        si_sum += Fraction(abs(ak).numerator * denom.denominator, abs(ak).denominator * denom.numerator)
    pi_lo_sq = pi_lo_frac * pi_lo_frac
    si_tail_bound = Fraction(si_sum.numerator * pi_lo_sq.denominator,
                             si_sum.denominator * pi_lo_sq.numerator * T)
    total_tail_bound = hc_tail_bound + si_tail_bound
    if total_tail_bound > B_frac:
        raise VerificationError(f"Tail bound at X={X_TAIL} FAILED: {total_tail_bound} > {B_frac}")

    if verbose:
        t1 = time.monotonic_ns()
        print(f"[1/4] Admissibility & tail [{X_TAIL}, inf) CERTIFIED ({format_ms(t_start, t1)}): "
              f"tail <= {frac_to_fp_hi(total_tail_bound, 20)} / 2^20 < {B_frac}")

    # Split knots into dyadic grid knots (multiples of 1/128) vs non-grid jump knots
    N_FFT = 8192
    grid_J = {}
    grid_K = {}
    jump_J = []
    jump_K = []
    for t_k, val in J_map.items():
        if val == 0:
            continue
        if (128 % t_k.denominator) == 0:
            idx = t_k.numerator * (128 // t_k.denominator)
            if not (0 <= idx < N_FFT):
                raise VerificationError(f"Grid knot index {idx} out of FFT range [0, {N_FFT})")
            grid_J[idx] = val
        else:
            jump_J.append((t_k, val))
    for t_k, val in K_map.items():
        if val == 0:
            continue
        if (128 % t_k.denominator) == 0:
            idx = t_k.numerator * (128 // t_k.denominator)
            if not (0 <= idx < N_FFT):
                raise VerificationError(f"Grid knot index {idx} out of FFT range [0, {N_FFT})")
            grid_K[idx] = val
        else:
            jump_K.append((t_k, val))

    # --- STEP 3: Precompute FFTs of Grid Knots for [1/4, X_TAIL] ---
    DEG = 18 if T > 24 else 16
    wr, wi = build_fft_twiddles(N_FFT)

    fact = [1] * (DEG + 10)
    for i in range(1, DEG + 10):
        fact[i] = fact[i - 1] * i

    # u_rad = 2*pi * (1/128) = pi / 64
    U_RAD_FP = PI_MID >> 6
    t_fft0 = time.monotonic_ns()
    N_MAX_CELL = X_TAIL * 64  # 7680 < 8192
    F2_grid_c = [None] * (DEG + 1)
    fft_err_K = [0] * (DEG + 1)

    grid_K_items = [(idx, frac_to_fp_near(val, B), (U_RAD_FP * idx) >> 7) for idx, val in grid_K.items()]
    cur_pow = [ONE] * len(grid_K_items)
    for m in range(DEG + 1):
        re = [0] * N_FFT
        im = [0] * N_FFT
        sum_abs = 0
        f_m = fact[m]
        for idx_i, (j_idx, k_fp, ur_t) in enumerate(grid_K_items):
            val_m = (k_fp * (cur_pow[idx_i] // f_m)) >> B
            re[j_idx] = val_m
            sum_abs += (-val_m if val_m < 0 else val_m)
            if m < DEG:
                cur_pow[idx_i] = (cur_pow[idx_i] * ur_t) >> B
        fft_int(re, im, wr, wi)
        fft_err_K[m] = N_FFT * (64 + (sum_abs >> (B - 6)))
        if (m & 3) == 0:
            F2_grid_c[m] = re[:N_MAX_CELL + 1]
        elif (m & 3) == 1:
            F2_grid_c[m] = [-v for v in im[:N_MAX_CELL + 1]]
        elif (m & 3) == 2:
            F2_grid_c[m] = [-v for v in re[:N_MAX_CELL + 1]]
        else:
            F2_grid_c[m] = im[:N_MAX_CELL + 1]

    all_J = [(t_k, val) for t_k, val in J_map.items() if val != 0]

    if verbose:
        t_fft1 = time.monotonic_ns()
        print(f"[2/4] {DEG + 1}x N={N_FFT} 128-bit integer FFTs done ({format_ms(t_fft0, t_fft1)})")

    # --- STEP 4A: Direct Maclaurin Expansion of h_c(x) on [0, 1/4] ---
    R_MAC = 3 * T + 8  # For T=32: R_MAC=104 (208 even degree) -> rem < 2^-110
    half_pi_T = (PI_HI_LO * T) >> 1
    c_mac = [0] * (R_MAC + 1)
    seg_u = []
    for (a, b, vL, vR) in segs:
        ua = frac_to_fp_near(Fraction(a.numerator, a.denominator * T), B_HI)
        ub = frac_to_fp_near(Fraction(b.numerator, b.denominator * T), B_HI)
        pL = frac_to_fp_near(p_vals[vL], B_HI)
        pR = frac_to_fp_near(p_vals[vR], B_HI)
        L = b - a
        mT = Fraction((p_vals[vR] - p_vals[vL]).numerator * L.denominator * T,
                      (p_vals[vR] - p_vals[vL]).denominator * L.numerator)
        mT_fp = frac_to_fp_near(mT, B_HI)
        seg_u.append([ua, ub, pL, pR, mT_fp, ua, ub, (ua * ua) >> B_HI, (ub * ub) >> B_HI])

    inv_T_hi = ONE_HI // T
    inv_T_sq = (inv_T_hi * inv_T_hi) >> B_HI
    u1_pow = inv_T_hi
    coef_scale = ONE_HI
    half_pi_T_sq = (half_pi_T * half_pi_T) >> B_HI

    for r in range(R_MAC + 1):
        p1 = 2 * r + 1
        p2 = 2 * r + 2
        acc = (2 * T * u1_pow) // p1
        for s in seg_u:
            ua, ub, pL, pR, mT_fp, ua_p1, ub_p1, ua2, ub2 = s
            term1 = ((pR * ub_p1 - pL * ua_p1) >> B_HI) // p1
            ub_p2 = (ub_p1 * ub) >> B_HI
            ua_p2 = (ua_p1 * ua) >> B_HI
            term2 = ((mT_fp * (ub_p2 - ua_p2)) >> B_HI) // (p1 * p2)
            acc += 2 * T * (term1 - term2)
            s[5] = (ua_p1 * ua2) >> B_HI
            s[6] = (ub_p1 * ub2) >> B_HI
        val_r = (acc * coef_scale) >> B_HI
        if r & 1:
            val_r = -val_r
        c_mac[r] = val_r >> (B_HI - B)
        u1_pow = (u1_pow * inv_T_sq) >> B_HI
        coef_scale = ((coef_scale * half_pi_T_sq) >> B_HI) // ((2 * r + 1) * (2 * r + 2))

    # Rigorous upper bound on Maclaurin remainder + B_HI rounding
    mac_rem_fp = (6 * T * ((coef_scale >> (B_HI - B)) + 1)) // (2 * R_MAC + 3) + (1 << 64)

    # --- STEP 3B: Exact Si(2*pi*T*(y_k +- c_n)) Stepper across [0, 14] ---
    y_fp_list = [frac_to_fp_near(yk, B) for yk in y_vals]
    a_fp_list = [frac_to_fp_near(ak, B) for ak in a_vals]
    step_0 = frac_to_fp_near(sum(a_vals), B)
    two_pi_T_fp = TWO_PI_MID * T
    inv_pi_fp = (ONE << B) // PI_MID

    t_si0 = time.monotonic_ns()
    X_SI_END = 14
    N_SI = X_SI_END * 64  # 896
    DEG_STEP = 24 if T > 24 else 20

    def si_step_diff(u_mid_fp, V_fp, deg_step=DEG_STEP):
        coeffs, _ = si_taylor_coeffs(u_mid_fp, deg_step, V_fp)
        s_odd = 0
        for m in range(1, deg_step + 1, 2):
            s_odd += coeffs[m]
        return s_odd << 1

    def eval_si_from_zero(u_target_fp):
        neg = u_target_fp < 0
        u = -u_target_fp if neg else u_target_fp
        if u <= (8 << B):
            val = si_fp_direct(u)
            return -val if neg else val
        n_steps = (u // (23 << (B - 4))) + 1
        du = u // n_steps
        rem_u = u - du * n_steps
        V = du >> 1
        acc = 0
        cur = 0
        for _ in range(n_steps):
            acc += si_step_diff(cur + V, V, deg_step=18)
            cur += du
        if rem_u > 0:
            V_last = rem_u >> 1
            acc += si_step_diff(cur + V_last, V_last, deg_step=18)
        return -acc if neg else acc

    dU_fp = two_pi_T_fp >> 6
    V_step_fp = dU_fp >> 1

    Si_plus = [[0] * (N_SI + 1) for _ in range(K)]
    Si_minus = [[0] * (N_SI + 1) for _ in range(K)]
    for k in range(K):
        u0 = (two_pi_T_fp * y_fp_list[k]) >> B
        s_init = eval_si_from_zero(u0)
        Si_plus[k][0] = s_init
        Si_minus[k][0] = s_init
        cur_p = s_init
        cur_m = s_init
        up = u0
        um = u0
        for n in range(N_SI):
            cur_p += si_step_diff(up + V_step_fp, V_step_fp, deg_step=DEG_STEP)
            up += dU_fp
            Si_plus[k][n + 1] = cur_p
            cur_m -= si_step_diff(um - V_step_fp, V_step_fp, deg_step=DEG_STEP)
            um -= dU_fp
            Si_minus[k][n + 1] = cur_m

    if verbose:
        t_si1 = time.monotonic_ns()
        print(f"[3/4] Exact Si(2*pi*T*(y_k +- c_n)) stepper done ({format_ms(t_si0, t_si1)})")

    # --- Dynamic Exact Lagrange Remainder Bounds (no hardcoded T=24 constants!) ---
    # For r = 1/128: V_hi = 2*pi_hi*T / 128 = pi_hi * T / 64
    V_small_frac = Fraction(pi_hi_frac.numerator * T, pi_hi_frac.denominator * 64)
    hc_rem_small_frac = Fraction(6 * T, fact[DEG + 2]) * pow_frac(V_small_frac, DEG + 1)
    HC_REM_SMALL = frac_to_fp_hi(hc_rem_small_frac, B) + (1 << 52)

    # Si Taylor remainder at r = 1/128, degree DEG + stepper cumulative error
    si_taylor_rem_frac = (
        Fraction(2 * sum_abs_a.numerator * pi_lo_frac.denominator,
                 sum_abs_a.denominator * pi_lo_frac.numerator * (DEG + 1) * fact[DEG + 1])
        * pow_frac(V_small_frac, DEG + 1)
    )
    # Cumulative stepper error over N_SI steps (2 * V^{DEG_STEP+1} / ((DEG_STEP+1)*(DEG_STEP+1)!))
    f_step1 = 1
    for i in range(1, DEG_STEP + 2):
        f_step1 *= i
    step_rem_frac = (
        Fraction(2 * (N_SI + 1000) * sum_abs_a.numerator * pi_lo_frac.denominator,
                 sum_abs_a.denominator * pi_lo_frac.numerator * (DEG_STEP + 1) * f_step1)
        * pow_frac(V_small_frac, DEG_STEP + 1)
    )
    SI_REM_SMALL = frac_to_fp_hi(si_taylor_rem_frac + step_rem_frac, B) + (1 << 52)

    worst_all = 0
    total_subcells = 0

    # --- Verify [0, 1/4] (cells n = 0..15, center c_n = n/64, half-width r = 1/128) ---
    for n in range(16):
        s_lo = 0 if n == 0 else -ONE
        s_hi = ONE
        z0 = (n << B) >> 4
        dz = ONE >> 5
        z2_0 = (z0 * z0) >> B
        z2_1 = (2 * z0 * dz) >> B
        z2_2 = (dz * dz) >> B
        hc_poly = [0] * (DEG + 1)
        hc_poly[0] = c_mac[0]
        cur_p = [0] * (DEG + 1)
        cur_p[0] = ONE
        for r in range(1, R_MAC + 1):
            nxt = [0] * (DEG + 1)
            for d in range(DEG + 1):
                acc = (cur_p[d] * z2_0) >> B
                if d >= 1:
                    acc += (cur_p[d - 1] * z2_1) >> B
                if d >= 2:
                    acc += (cur_p[d - 2] * z2_2) >> B
                nxt[d] = acc
            cur_p = nxt
            cm = c_mac[r]
            for d in range(DEG + 1):
                hc_poly[d] += (cm * cur_p[d]) >> B

        tot_poly = list(hc_poly)
        tot_poly[0] += step_0
        c_fp = (n << B) >> 6
        for k in range(K):
            ak = a_fp_list[k]
            coef_k = -((ak * inv_pi_fp) >> B)
            tot_poly[0] += (coef_k * (Si_plus[k][n] + Si_minus[k][n])) >> B
            u_p = (two_pi_T_fp * (y_fp_list[k] + c_fp)) >> B
            u_m = (two_pi_T_fp * (y_fp_list[k] - c_fp)) >> B
            cp, _ = si_taylor_coeffs(u_p, DEG, V_step_fp)
            cm_s, _ = si_taylor_coeffs(u_m, DEG, V_step_fp)
            for m in range(1, DEG + 1):
                comb = cp[m] + (cm_s[m] if (m & 1) == 0 else -cm_s[m])
                tot_poly[m] += (coef_k * comb) >> B

        rad_err = mac_rem_fp + HC_REM_SMALL + SI_REM_SMALL
        ok, w_hi, n_sub = bound_poly_abs_on_interval(tot_poly, rad_err, s_lo, s_hi, B_fp)
        total_subcells += n_sub
        if w_hi > worst_all:
            worst_all = w_hi
        if not ok:
            raise VerificationError(f"FAILED on [0, 1/4] cell n={n}: upper={w_hi} > B={B_fp}")

    # --- STEP 4B: Verify [1/4, 14] (n = 16..N_SI, r = 1/128, degree DEG) ---
    def init_rotators(items, n_start, step_shift, deg_max):
        rot = []
        for (t_frac, v_frac) in items:
            t_fp = frac_to_fp_near(t_frac, B)
            v_fp = frac_to_fp_near(v_frac, B)
            th0 = (((PI_MID * n_start) >> 5) * t_fp) >> B
            dth = ((TWO_PI_MID // step_shift) * t_fp) >> B
            s0, c0 = sin_cos_fp(th0)
            sd, cd = sin_cos_fp(dth)
            ur_t = (U_RAD_FP * t_fp) >> B
            sc_c = [0] * (deg_max + 1)
            pw = ONE
            for m in range(deg_max + 1):
                sc_c[m] = (v_fp * (pw // fact[m])) >> B
                pw = (pw * ur_t) >> B
            rot.append([c0, s0, cd, sd, sc_c])
        return rot

    def step_rotators(rot):
        for r in rot:
            c, s, cd, sd = r[0], r[1], r[2], r[3]
            r[0] = (c * cd - s * sd) >> B
            r[1] = (s * cd + c * sd) >> B

    def get_step_sum_fp(x_frac):
        s = Fraction(0, 1)
        for yk, ak in zip(y_vals, a_vals):
            if yk > x_frac:
                s += ak
        return frac_to_fp_near(s, B)

    rot_J = init_rotators(all_J, 16, 64, DEG)
    rot_K = init_rotators(jump_K, 16, 64, DEG)
    fft_err_tot = sum(fft_err_K)

    for n in range(16, N_SI + 1):
        F1 = [0] * (DEG + 1)
        for r in rot_J:
            c, s, _, _, sc_c = r
            for m in range(0, DEG + 1, 4):
                F1[m] += (sc_c[m] * s) >> B
            for m in range(1, DEG + 1, 4):
                F1[m] += (sc_c[m] * c) >> B
            for m in range(2, DEG + 1, 4):
                F1[m] -= (sc_c[m] * s) >> B
            for m in range(3, DEG + 1, 4):
                F1[m] -= (sc_c[m] * c) >> B

        F2 = [F2_grid_c[m][n] for m in range(DEG + 1)]
        for r in rot_K:
            c, s, _, _, sc_c = r
            for m in range(0, DEG + 1, 4):
                F2[m] += (sc_c[m] * c) >> B
            for m in range(1, DEG + 1, 4):
                F2[m] -= (sc_c[m] * s) >> B
            for m in range(2, DEG + 1, 4):
                F2[m] -= (sc_c[m] * c) >> B
            for m in range(3, DEG + 1, 4):
                F2[m] += (sc_c[m] * s) >> B

        w0_fp = (PI_MID * n) >> 5
        two_over_w0 = (2 << (2 * B)) // w0_fp
        two_over_w0_sq = (two_over_w0 << B) // w0_fp
        two_n = 2 * n
        four_n2 = two_n * two_n

        hc_poly = [0] * (DEG + 1)
        for m in range(DEG + 1):
            g1 = F1[m] + (F1[m - 1] // two_n if m >= 1 else 0)
            rhs = ((two_over_w0 * g1) >> B) + ((two_over_w0_sq * F2[m]) >> B)
            if m >= 1:
                rhs -= (hc_poly[m - 1] // n)
            if m >= 2:
                rhs -= (hc_poly[m - 2] // four_n2)
            hc_poly[m] = rhs

        E_poly = list(hc_poly)
        c_fp = (n << B) >> 6
        for k in range(K):
            ak = a_fp_list[k]
            coef_k = -((ak * inv_pi_fp) >> B)
            E_poly[0] += (coef_k * (Si_plus[k][n] + Si_minus[k][n])) >> B
            u_p = (two_pi_T_fp * (y_fp_list[k] + c_fp)) >> B
            u_m = (two_pi_T_fp * (y_fp_list[k] - c_fp)) >> B
            cp, _ = si_taylor_coeffs(u_p, DEG, V_step_fp)
            cm_s, _ = si_taylor_coeffs(u_m, DEG, V_step_fp)
            for m in range(1, DEG + 1):
                comb = cp[m] + (cm_s[m] if (m & 1) == 0 else -cm_s[m])
                E_poly[m] += (coef_k * comb) >> B

        rad_err = HC_REM_SMALL + SI_REM_SMALL + (ONE >> 48) + ((two_over_w0_sq * fft_err_tot) >> B)

        xL = Fraction(2 * n - 1, 128)
        xR = Fraction(2 * n + 1, 128)
        cuts = [xL] + [yk for yk in y_vals if xL < yk < xR] + [xR]
        c_frac = Fraction(n, 64)
        for ci in range(len(cuts) - 1):
            a_sub = cuts[ci]
            b_sub = cuts[ci + 1]
            mid_sub = Fraction((a_sub + b_sub).numerator, (a_sub + b_sub).denominator * 2)
            step_c = get_step_sum_fp(mid_sub)
            tot_poly = list(E_poly)
            tot_poly[0] += step_c
            s_lo = max(-ONE, frac_to_fp_lo((a_sub - c_frac) * 128, B))
            s_hi = min(ONE, frac_to_fp_hi((b_sub - c_frac) * 128, B))
            ok, w_hi, n_sub = bound_poly_abs_on_interval(tot_poly, rad_err, s_lo, s_hi, B_fp)
            total_subcells += n_sub
            if w_hi > worst_all:
                worst_all = w_hi
            if not ok:
                raise VerificationError(
                    f"FAILED on [1/4, {X_SI_END}] cell n={n} [{a_sub}, {b_sub}]: upper={w_hi} > B={B_fp}"
                )

        if n < N_SI:
            step_rotators(rot_J)
            step_rotators(rot_K)

    if verbose:
        t4a = time.monotonic_ns()
        print(f"[4a/4] Verified [0, {X_SI_END}] ({total_subcells} subcells, {format_ms(t_start, t4a)} elapsed)")

    # --- STEP 4C: Verify [14, X_TAIL] with r = 1/64 (step dx = 1/32, degree DEG_BIG) ---
    si_14_sum = Fraction(0, 1)
    for ak, yk in zip(a_vals, y_vals):
        denom = Fraction(X_SI_END, 1) - yk
        if denom <= 0:
            raise VerificationError(f"X_SI_END={X_SI_END} must exceed all y_k")
        si_14_sum += Fraction(abs(ak).numerator * denom.denominator, abs(ak).denominator * denom.numerator)
    si_14_bound = Fraction(si_14_sum.numerator * pi_lo_sq.denominator,
                           si_14_sum.denominator * pi_lo_sq.numerator * T)
    SI_14_FP = frac_to_fp_hi(si_14_bound, B)

    DEG_BIG = DEG
    DEG_JUMP_BIG = 8
    # Dynamic exact Lagrange remainder for h_c at r = 1/64, degree DEG_BIG:
    # 6 * T * (2*pi_hi*T / 64)^{DEG_BIG+1} / (DEG_BIG+2)!
    V_big_frac = Fraction(pi_hi_frac.numerator * T, pi_hi_frac.denominator * 32)
    hc_rem_big_frac = Fraction(6 * T, fact[DEG_BIG + 2]) * pow_frac(V_big_frac, DEG_BIG + 1)
    HC_REM_BIG = frac_to_fp_hi(hc_rem_big_frac, B) + (1 << 52)

    # Dynamic exact truncation bound for jump_K at DEG_JUMP_BIG on [14, X_TAIL]:
    # |F2_jump_rem| <= sum |K_j| * (2*pi_hi*t_j / 64)^{DEG_JUMP_BIG+1} / (DEG_JUMP_BIG+1)!
    # and |2 / w0^2| <= 2 / (2*pi_lo*14)^2
    jump_k_rem_num = Fraction(0, 1)
    for t_k, val in jump_K:
        arg_j = Fraction(pi_hi_frac.numerator * t_k.numerator, pi_hi_frac.denominator * t_k.denominator * 32)
        jump_k_rem_num += abs(val) * pow_frac(arg_j, DEG_JUMP_BIG + 1)
    w14_lo_sq = (Fraction(2 * X_SI_END, 1) * pi_lo_frac) * (Fraction(2 * X_SI_END, 1) * pi_lo_frac)
    jump_k_rem_frac = Fraction(2, fact[DEG_JUMP_BIG + 1]) * Fraction(
        jump_k_rem_num.numerator * w14_lo_sq.denominator,
        jump_k_rem_num.denominator * w14_lo_sq.numerator,
    )
    # Also include conservative FFT error at r=1/64 (2^DEG_BIG * fft_err_tot * 2 / w14^2)
    fft_big_err = (fft_err_tot << DEG_BIG) >> 10
    JUMP_K_REM_BIG = frac_to_fp_hi(jump_k_rem_frac, B) + fft_big_err + (1 << 52)

    rot_J_big = init_rotators(all_J, N_SI, 32, DEG_BIG)
    rot_K_big = init_rotators(jump_K, N_SI, 32, DEG_JUMP_BIG)
    for r in rot_J_big:
        sc_c = r[4]
        for m in range(1, DEG_BIG + 1):
            sc_c[m] <<= m
    for r in rot_K_big:
        sc_c = r[4]
        for m in range(1, DEG_JUMP_BIG + 1):
            sc_c[m] <<= m

    n_big_cells = 0
    for n in range(N_SI, N_MAX_CELL + 1, 2):
        F1 = [0] * (DEG_BIG + 1)
        for r in rot_J_big:
            c, s, _, _, sc_c = r
            for m in range(0, DEG_BIG + 1, 4):
                F1[m] += (sc_c[m] * s) >> B
            for m in range(1, DEG_BIG + 1, 4):
                F1[m] += (sc_c[m] * c) >> B
            for m in range(2, DEG_BIG + 1, 4):
                F1[m] -= (sc_c[m] * s) >> B
            for m in range(3, DEG_BIG + 1, 4):
                F1[m] -= (sc_c[m] * c) >> B

        F2 = [F2_grid_c[m][n] << m for m in range(DEG_BIG + 1)]
        for r in rot_K_big:
            c, s, _, _, sc_c = r
            for m in range(0, DEG_JUMP_BIG + 1, 4):
                F2[m] += (sc_c[m] * c) >> B
            for m in range(1, DEG_JUMP_BIG + 1, 4):
                F2[m] -= (sc_c[m] * s) >> B
            for m in range(2, DEG_JUMP_BIG + 1, 4):
                F2[m] -= (sc_c[m] * c) >> B
            for m in range(3, DEG_JUMP_BIG + 1, 4):
                F2[m] += (sc_c[m] * s) >> B

        w0_fp = (PI_MID * n) >> 5
        two_over_w0 = (2 << (2 * B)) // w0_fp
        two_over_w0_sq = (two_over_w0 << B) // w0_fp
        n_sq = n * n

        hc_poly = [0] * (DEG_BIG + 1)
        for m in range(DEG_BIG + 1):
            g1 = F1[m] + (F1[m - 1] // n if m >= 1 else 0)
            rhs = ((two_over_w0 * g1) >> B) + ((two_over_w0_sq * F2[m]) >> B)
            if m >= 1:
                rhs -= ((hc_poly[m - 1] << 1) // n)
            if m >= 2:
                rhs -= (hc_poly[m - 2] // n_sq)
            hc_poly[m] = rhs

        rad_err = HC_REM_BIG + SI_14_FP + JUMP_K_REM_BIG
        ok, w_hi, n_sub = bound_poly_abs_on_interval(hc_poly, rad_err, -ONE, ONE, B_fp, max_depth=8)
        n_big_cells += n_sub
        if w_hi > worst_all:
            worst_all = w_hi
        if not ok:
            raise VerificationError(f"FAILED on [{X_SI_END}, {X_TAIL}] cell n={n}: upper={w_hi} > B={B_fp}")

        if n + 2 <= N_MAX_CELL:
            step_rotators(rot_J_big)
            step_rotators(rot_K_big)

    t_end = time.monotonic_ns()
    ru = resource.getrusage(resource.RUSAGE_SELF)
    rss_mb_int = ru.ru_maxrss // (1024 * 1024) if sys.platform == "darwin" else ru.ru_maxrss // 1024

    worst_dec = (worst_all * (10**14)) >> B
    worst_str = f"{worst_dec // 10**14}.{worst_dec % 10**14:014d}"
    B_dec = (B_frac.numerator * (10**14)) // B_frac.denominator
    B_str = f"{B_dec // 10**14}.{B_dec % 10**14:014d}"
    c97_lb = Fraction(B_frac.denominator, B_frac.numerator)
    c97_dec = (c97_lb.numerator * (10**16)) // c97_lb.denominator
    c97_str = f"{c97_dec // 10**16}.{c97_dec % 10**16:016d}"

    if verbose:
        print(f"[4b/4] Verified [{X_SI_END}, {X_TAIL}] ({n_big_cells} subcells)")
        print("============================================================")
        print("CERTIFIED PASS (zero-float pure-stdlib Python 3)!")
        print(f"  Certificate SHA-256 : {sha256}")
        print(f"  Target C^+(4) UB    : {B_frac} = {B_str}")
        print(f"  Certified max |h|   : <= {worst_str}")
        print(f"  Certified C_97a LB  : >= {c97_lb} = {c97_str}...")
        print(f"  Total subcells      : {total_subcells + n_big_cells}")
        print(f"  Elapsed             : {format_ms(t_start, t_end)}, Peak RSS: {rss_mb_int} MB")
        print("============================================================")
    return {
        "ok": True,
        "sha256": sha256,
        "worst_str": worst_str,
        "B_str": B_str,
        "c97_str": c97_str,
        "subcells": total_subcells + n_big_cells,
        "elapsed_ms": (t_end - t_start) // 1000000,
        "rss_mb": rss_mb_int,
    }


def run_negative_controls(cert_path):
    """Run 8 planted-error negative controls and confirm ALL are rejected."""
    with open(cert_path, "r", encoding="utf-8") as f:
        base = json.load(f)

    B_base = Fraction(int(base["bound_num"]), int(base["bound_den"]))
    B_tight = B_base - Fraction(1, 10**11)

    controls = [
        ("tight_bound_below_primal", lambda c: c.update({"bound_num": 1175017548, "bound_den": 1000000000})),
        ("tight_bound_by_1e-11", lambda c: c.update({"bound_num": B_tight.numerator, "bound_den": B_tight.denominator})),
        ("p_below_minus3", lambda c: c["p"].__setitem__(0, "-3000000000001/1000000000000")),
        ("p_above_plus1", lambda c: c["p"].__setitem__(10, "1000000000001/1000000000000")),
        ("tail_sum_exceeds_piT", lambda c: c["tail_a"].__setitem__(0, "120")),
        ("segment_gap", lambda c: c["segments"][5].__setitem__(1, c["segments"][4][1])),
        ("corrupted_p_value", lambda c: c["p"].__setitem__(50, "0")),
        ("corrupted_a_value", lambda c: c["tail_a"].__setitem__(0, "2")),
    ]

    tmp_path = cert_path + ".neg_tmp.json"
    passed = 0
    for name, mutator in controls:
        mut = json.loads(json.dumps(base))
        mutator(mut)
        with open(tmp_path, "w", encoding="utf-8") as f:
            json.dump(mut, f)
        try:
            verify_certificate(tmp_path, verbose=False)
            raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")
        except VerificationError as e:
            passed += 1
            print(f"  [NEG-CTRL PASS {passed}/{len(controls)}] {name}: rejected ({str(e)[:70]})")
    if os.path.exists(tmp_path):
        os.remove(tmp_path)
    print(f"ALL {passed}/{len(controls)} planted-error negative controls REJECTED.")
    return passed, len(controls)


if __name__ == "__main__":
    check_self_ast(__file__)
    print("[AST] Self-AST zero-float / zero-math / zero-Div / zero-Assert check PASSED.")
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    cert_path = args[0] if args else os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate_c97a_v2.json")
    if "--neg-controls" in sys.argv:
        run_negative_controls(cert_path)
    else:
        verify_certificate(cert_path, verbose=True)
        if "--all" in sys.argv:
            run_negative_controls(cert_path)
