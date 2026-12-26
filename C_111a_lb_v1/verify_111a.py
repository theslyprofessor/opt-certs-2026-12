#!/usr/bin/env python3
"""
Standalone zero-float exact verifier for C_111 (111a LB, Maximum number of
triangulations of a planar point set):
  C_111 := limsup_{v -> inf} tr_max(v)^(1/v) > 18166193 / 2000000 = 9.0830965

Strictly beats the live JACM 2023 world record 9.083095 ([RW2023] Theorem
thm:lowerbound, introduction.tex, and Table tab:polytwinkochchain, polytwin.tex,
from twin-K_21 with m = 2^21 = 2,097,152 chain edges) by certifying the
twin-K_32 chain (m = 2^32 = 4,294,967,296 chain edges) in pure integer
arithmetic. Note that [RW2023] Theorem thm:kochlimit only established
9.082799 <= lim_{s->inf} tr(K_s)^(1/2^s) <= 9.083139 via their O(n^2) DP
algorithm up to s = 21.

Pure Python 3 standard library ONLY (ast, copy, fractions, hashlib, json,
pathlib, struct, sys, time). ZERO float literals, ZERO float() calls,
ZERO math module imports, ZERO assert statements, ZERO '/' division operators.

Mathematical foundation:
  1. By Rutschmann & Wettstein [RW2023] (JACM 70(3) 2023, arXiv:2203.07584):
     - A chain C with n chain edges is a set of v = n + 1 points in general
       position in R^2 (Def def:chain, introduction.tex; realized via
       Prop prop:flip, prop:convexsum, prop:concavesum, structure.tex).
     - Its upper triangulation polynomial T_C(x) = sum_{k=0}^{n-1} t_k(C) x^k
       has degree at most n - 1 (t_n(C) = 0 identically because a triangulation
       of an (n+1)-vertex chain region has at most n - 1 triangles).
     - For any fixed chain C_0 with m chain edges and N >= 2, the twin-C_0
       chain C_twin(C_0, N) = flip(C_poly(C_0, N)) v E v flip(C_poly(C_0, N))
       (polytwin.tex, Defs 1-2) is a valid chain with n = 2*N*m + 1 chain edges
       (hence v = n + 1 = 2*N*m + 2 points in general position).
     - By Theorem theo:polytwinasym (polytwin.tex), C_twin(C_0, N) has
       Theta~((lam * tau)^n) complete triangulations as N -> inf, where:
         tau^m = sum_{k=1}^m 2^k * t_{m-k}(C_0) = 2^m * sum_{u=0}^{m-1} A_U[u]
         lam^m = sum_{k=1}^m 2^k * (k+1) * t_{m-k}(flip(C_0))
               = 2^m * sum_{u=0}^{m-1} (u+2) * A_L[u]
       with reversed tilted coefficients A_C[u] := 2^{-(m-1-u)} * t_{m-1-u}(C)
       (u = 0..m-1, setting k = u + 1 so 2^k t_{m-k} = 2^m A_C[u]).
     - Since tr_max(2*N*m + 2) >= tr(C_twin(C_0, N)) and
       lim_{N->inf} (2*N*m + 1) / (2*N*m + 2) = 1, C_111 >= lam(C_0) * tau(C_0).
  2. For Koch chains K_0 = E, K_s = flip(K_{s-1}) v flip(K_{s-1}) (Def def:kochchain),
     De Morgan's law (Lem lem:algebraiclaws) gives flip(K_s) = K_{s-1} ^ K_{s-1}.
     Using Lem lem:concavesum (T_{C^C} = T_C^2, noting t_m(C) = 0) and
     Prop prop:convexsumdp (DP[l][r] = t_{n-1-l} t_{n-1-r} + DP[l+1][r] + DP[l][r+1]),
     setting D[l][r] := 2^{-(2n-1-l-r)} DP[l][r] yields
       D[l][r] = (1/2) A[l] A[r] + (1/2) D[l+1][r] + (1/2) D[l][r+1].
     Unrolling D[l][r] over nonnegative lattice paths shows that both
     A_{C^C} and A_{C v C} are entrywise monotone increasing in A >= 0 and
     satisfy the exact 1D identities (verified algebraically for all n and
     checked bit-for-bit against literal DP for s = 0..8):
       - Concave self-sum (mul_self):
           A_mul[0] = 0,  A_mul[S] = (A * A)[S - 1]  (1 <= S <= 2n - 1).
       - Convex self-sum (vee_self):
           V[S] = A_mul[S] + (1/2) * sum_{T >= S} (A * A)[T]
                  - sum_{u >= 1} A[S + u] * H(A)[u],
         where H(A)[u] = sum_{l >= 0} A[l] * G(l, u) and
           G(l, u) = P(Bin(l + u, 1/2) <= u - 1)
                   = 2^{-(l+u)} * sum_{j=0}^{u-1} C(l + u, j).
  3. Monotone lower-bound certification:
     By positivity of the lattice-path expansion of D[l][r], replacing A >= 0
     by any step-function lower bound 0 <= A_tilde[u] = c[u // d] * 2^e <= A[u]
     (u < M*d <= n, 0 beyond) yields rigorous lower bounds at every step:
       - Exact integer convolution Q = c * c via Kronecker substitution
         (with explicit carry-free lane-capacity check).
       - Rigorous integer upper bounds H_hi >= H(A_tilde) using:
           * Exact incremental binomial-ratio walk (s = 0..14, d = 1),
           * Exact midpoint binomial walk on blocks of size B (s = 15..19, d = 1),
           * Exact elementary left-band lemma (G(l, u) <= 1/2 + (u-1-l)/(2*isqrt(3u-2)))
             plus symmetry + rational Hoeffding upper bound
             G(l, u) <= min(1/2, (32*(l+u) / (32*(l+u) + (l-u+2)^2))^16)
             for coarse blocks (s = 20..31, d >= 2).
       - Coarsening d -> 2*d via c_new[j] = min(c[2*j], c[2*j+1]).
  4. Final target verification:
     (lam(K_32) * tau(K_32))^{2^32} >= 2^{2*m + e_U + e_L} * S_U * S_L
     is compared strictly against an exact 200-bit outward-rounded dyadic upper
     bound on (18166193 / 2000000)^{2^32} obtained via 32 ceiling squarings.
  5. Mandatory self-tests (exact K_0..K_8 DP == 1D identity, lossy-mode exact
     dominance on K_4..K_8, exact rational binomial-tail dominance across every
     scheduled F_bits, positive control reproducing [RW2023] 9.083095 at s = 21)
     and 10 planted-error negative controls are executed on every run.
"""

from fractions import Fraction
from pathlib import Path
import ast
import copy
import hashlib
import json
import struct
import sys
import time


class VerificationError(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


BANNED_MODULES = frozenset({
    "math", "cmath", "numpy", "scipy", "mpmath", "decimal",
    "statistics", "random", "torch", "jax", "tensorflow", "numba",
})
BANNED_CALL_NAMES = frozenset({"float", "complex", "round", "N", "__import__", "eval", "exec"})
BANNED_ATTR_CALLS = frozenset({
    "evalf", "as_float", "to_float", "float64", "float32", "float16",
    "log", "log2", "log10", "exp", "sqrt", "sin", "cos", "tan",
    "asin", "acos", "atan", "atan2",
})


def self_ast_audit(path):
    src = Path(path).read_text(encoding="ascii")
    tree = ast.parse(src, filename=str(path))
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            violations.append(f"L{node.lineno}: assert statement forbidden")
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"L{node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".", 1)[0] in BANNED_MODULES:
                    violations.append(f"L{node.lineno}: banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".", 1)[0] in BANNED_MODULES:
                violations.append(f"L{node.lineno}: banned import from {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in BANNED_CALL_NAMES:
                violations.append(f"L{node.lineno}: banned call {node.func.id}")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in BANNED_ATTR_CALLS:
                violations.append(f"L{node.lineno}: banned attr call .{node.func.attr}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"L{node.lineno}: '/' true-division operator forbidden")
    require(len(violations) == 0, "Self AST audit failed: " + "; ".join(violations))


def isqrt_floor(n):
    require(isinstance(n, int) and n >= 0, "isqrt_floor requires nonnegative int")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def ceil_rshift(x, s):
    require(isinstance(x, int) and x >= 0, "ceil_rshift requires nonnegative int")
    require(isinstance(s, int) and s >= 0, "ceil_rshift requires nonnegative shift s")
    if s == 0:
        return x
    return (x + (1 << s) - 1) >> s


def format_fixed(val, digits):
    scale = 10 ** digits
    whole = val // scale
    frac = val % scale
    return f"{whole}.{frac:0{digits}d}"


def validate_state(n, d, e, c):
    require(isinstance(n, int) and n >= 1, "n must be positive int")
    require(isinstance(d, int) and d >= 1 and (n % d == 0), "d must divide n")
    require(isinstance(e, int), "e must be int")
    require(isinstance(c, list) and len(c) >= 1, "c must be nonempty list")
    require(len(c) * d <= n, "support len(c) * d exceeds n")
    for v in c:
        require(isinstance(v, int) and v >= 0, "all entries of c must be nonnegative int")


def convolve_exact(a, b, force_byte_width=None):
    la = len(a)
    lb = len(b)
    if la == 0 or lb == 0:
        return []
    ma = 0
    for v in a:
        require(isinstance(v, int) and v >= 0, "convolve_exact requires nonnegative ints")
        if v > ma:
            ma = v
    mb = ma if (a is b) else 0
    if a is not b:
        for v in b:
            require(isinstance(v, int) and v >= 0, "convolve_exact requires nonnegative ints")
            if v > mb:
                mb = v
    min_len = la if la <= lb else lb
    max_entry = ma * mb * min_len
    max_in = ma if ma >= mb else mb
    out_len = la + lb - 1
    if force_byte_width is not None:
        bw = force_byte_width
        require(bw in (8, 16), "unsupported byte width")
        cap = (1 << 64) if bw == 8 else (1 << 128)
        require(max_entry < cap and max_in < cap,
                f"Kronecker lane overflow: value >= 2^{8 * bw}")
    else:
        if max_entry < (1 << 64) and max_in < (1 << 64):
            bw = 8
        elif max_entry < (1 << 128) and max_in < (1 << 128):
            bw = 16
        else:
            raise VerificationError("Kronecker lane overflow: value >= 2^128")

    if bw == 8:
        pa = int.from_bytes(struct.pack(f"<{la}Q", *a), "little")
        pb = pa if (a is b) else int.from_bytes(struct.pack(f"<{lb}Q", *b), "little")
        prod = pa * pb
        raw = prod.to_bytes(8 * out_len, "little")
        return list(struct.unpack(f"<{out_len}Q", raw))

    mask64 = (1 << 64) - 1
    buf_a = bytearray(16 * la)
    for i, v in enumerate(a):
        struct.pack_into("<QQ", buf_a, 16 * i, v & mask64, v >> 64)
    pa = int.from_bytes(buf_a, "little")
    if a is b:
        pb = pa
    else:
        buf_b = bytearray(16 * lb)
        for i, v in enumerate(b):
            struct.pack_into("<QQ", buf_b, 16 * i, v & mask64, v >> 64)
        pb = int.from_bytes(buf_b, "little")
    prod = pa * pb
    raw = prod.to_bytes(16 * out_len, "little")
    u64 = struct.unpack(f"<{2 * out_len}Q", raw)
    return [u64[2 * i] | (u64[2 * i + 1] << 64) for i in range(out_len)]


def coarsen_once(n, d, e, c):
    validate_state(n, d, e, c)
    require(n % (2 * d) == 0, "2*d must divide n for coarsening")
    nM = len(c) // 2
    require(nM >= 1, "coarsen_once needs len(c) >= 2")
    nc = [c[2 * j] if c[2 * j] <= c[2 * j + 1] else c[2 * j + 1] for j in range(nM)]
    return n, 2 * d, e, nc


def normalize_and_coarsen(n, d, e, c, p_bits, M_cap, trim_shift):
    validate_state(n, d, e, c)
    require(isinstance(p_bits, int) and 8 <= p_bits <= 60, "invalid p_bits")
    require(isinstance(M_cap, int) and M_cap >= 1, "invalid M_cap")
    require(isinstance(trim_shift, int) and trim_shift >= 1, "invalid trim_shift")
    mx = max(c)
    require(mx > 0, "all-zero lower-bound polynomial")
    sh = mx.bit_length() - p_bits
    if sh > 0:
        c = [v >> sh for v in c]
        e += sh
    elif sh < 0:
        c = [v << (-sh) for v in c]
        e += sh
    thresh = max(c) >> trim_shift
    while len(c) > 1 and c[-1] <= thresh:
        c.pop()
    while len(c) > M_cap:
        n, d, e, c = coarsen_once(n, d, e, c)
        thresh = max(c) >> trim_shift
        while len(c) > 1 and c[-1] <= thresh:
            c.pop()
    validate_state(n, d, e, c)
    return n, d, e, c


def mul_step(n, d, e, c, p_bits, M_cap, trim_shift):
    validate_state(n, d, e, c)
    Q = convolve_exact(c, c)
    qlen = len(Q)
    out_M = min(qlen + 1, (2 * n) // d)
    out = [0] * out_M
    if d == 1:
        for k in range(1, out_M):
            out[k] = Q[k - 1]
    else:
        dm1 = d - 1
        for k in range(1, out_M):
            qm1 = Q[k - 1]
            qk = Q[k] if k < qlen else 0
            v1 = d * qm1
            v2 = dm1 * qk + qm1
            out[k] = v1 if v1 <= v2 else v2
    return normalize_and_coarsen(2 * n, d, 2 * e, out, p_bits, M_cap, trim_shift)


def g_hoeffding_int(l, u, F_bits):
    """
    Rigorous integer upper bound on G(l, u) * 2^F_bits for l > u >= 1.
    Since l > u, u - 1 < (l + u) / 2 strictly, so:
      (1) Symmetry of Bin(l+u, 1/2) gives G(l, u) <= 1/2.
      (2) Hoeffding's inequality gives G(l, u) <= exp(-(l - u + 2)^2 / (2*(l + u)))
          <= (32*(l + u) / (32*(l + u) + (l - u + 2)^2))^16
          using e^y >= (1 + y/16)^16 for all y >= 0.
    Computed via 4 ceiling squarings at 64-bit precision.
    """
    require(isinstance(l, int) and isinstance(u, int) and u >= 1 and l > u,
            "g_hoeffding_int requires l > u >= 1")
    require(isinstance(F_bits, int) and 2 <= F_bits <= 60, "invalid F_bits")
    N = l + u
    diff = l - u + 2
    num = 32 * N
    den = num + diff * diff
    r = ((num << 64) + den - 1) // den
    mask64 = (1 << 64) - 1
    r = (r * r + mask64) >> 64
    r = (r * r + mask64) >> 64
    r = (r * r + mask64) >> 64
    r = (r * r + mask64) >> 64
    sh = 64 - F_bits
    val = (r + (1 << sh) - 1) >> sh
    half = 1 << (F_bits - 1)
    return val if val <= half else half


def g_left_band_int(l, u, F_bits):
    """
    Rigorous integer upper bound on G(l, u) * 2^F_bits for u >= 2, 0 <= l <= u - 1.
    Uses G(u - 1, u) = 1/2 and p(j, u) <= (1/2) * C(2u-2, u-1) * 2^{-(2u-2)}
    <= 1 / (2 * sqrt(3*u - 2)) <= 1 / (2 * isqrt_floor(3*u - 2)),
    which follows by induction on k = u - 1 from
      (2k + 2)^2 * (3k + 1) - (2k + 1)^2 * (3k + 4) = k >= 0.
    """
    require(isinstance(l, int) and isinstance(u, int) and u >= 2 and 0 <= l <= u - 1,
            "g_left_band_int requires u >= 2 and 0 <= l <= u - 1")
    require(isinstance(F_bits, int) and 2 <= F_bits <= 60, "invalid F_bits")
    sq3 = isqrt_floor(3 * u - 2)
    half_f = 1 << (F_bits - 1)
    one_f = 1 << F_bits
    delta = u - 1 - l
    if delta == 0:
        return half_f
    den = 2 * sq3
    val = half_f + (((delta << F_bits) + den - 1) // den)
    return val if val <= one_f else one_f


def vee_step_d1_inc(n, e, c, p_bits, M_cap, trim_shift, F_bits):
    validate_state(n, 1, e, c)
    require(isinstance(F_bits, int) and 2 <= F_bits <= 78, "vee_step_d1_inc requires 2 <= F_bits <= 78")
    L = len(c)
    Q = convolve_exact(c, c)
    qlen = len(Q)
    sufQ = [0] * (qlen + 1)
    acc = 0
    for i in range(qlen - 1, -1, -1):
        acc += Q[i]
        sufQ[i] = acc
    prefC = [0] * (L + 1)
    acc = 0
    for i, v in enumerate(c):
        acc += v
        prefC[i + 1] = acc
    totC = acc

    W_BITS = 80
    SHIFT_WF = W_BITS - F_bits
    MASK_WF = (1 << SHIFT_WF) - 1
    H_int = [0] * L
    # w(u - 1, u) = C(2u - 2, u - 1) * 2^{-(2u - 1)}; at u = 1, w(0, 1) = 1/2
    w_mid = 1 << (W_BITS - 1)
    h_cum = 0
    max_h = totC << F_bits
    for u in range(1, L):
        if u > 1:
            den = 2 * u - 2
            w_mid = (w_mid * (2 * u - 3) + den - 1) // den
        rad = 7 * isqrt_floor(u) + 32
        l_lo = max(0, u - 1 - rad)
        l_hi = min(L - 1, u - 1 + rad)
        acc_h = c[u - 1] * ((w_mid + MASK_WF) >> SHIFT_WF)
        w = w_mid
        for l in range(u, l_hi + 1):
            den = 2 * l
            w = (w * (l + u - 1) + den - 1) // den
            acc_h += c[l] * ((w + MASK_WF) >> SHIFT_WF)
        if l_hi + 1 < L:
            acc_h += (totC - prefC[l_hi + 1]) * ((w + MASK_WF) >> SHIFT_WF)
        w = w_mid
        for l in range(u - 2, l_lo - 1, -1):
            den = l + u
            w = (w * (2 * (l + 1)) + den - 1) // den
            acc_h += c[l] * ((w + MASK_WF) >> SHIFT_WF)
        if l_lo > 0:
            acc_h += prefC[l_lo] * ((w + MASK_WF) >> SHIFT_WF)
        h_cum += acc_h
        if h_cum > max_h:
            h_cum = max_h
        H_int[u] = h_cum

    h_max = max(H_int) if L > 1 else 0
    h_sh = max(0, h_max.bit_length() - p_bits)
    H_rev = [0] * L
    for u in range(1, L):
        H_rev[L - 1 - u] = ceil_rshift(H_int[u], h_sh)
    corr = convolve_exact(c, H_rev)

    out_M = min(qlen + 1, 2 * n)
    out = [0] * out_M
    for k in range(out_M):
        t1v = (Q[k - 1] << F_bits) if (k >= 1 and k - 1 < qlen) else 0
        t2v = (sufQ[k] << (F_bits - 1)) if (k < qlen) else 0
        t3v = (corr[k + L - 1] << h_sh) if (k < L) else 0
        v = t1v + t2v - t3v
        out[k] = v if v > 0 else 0
    return normalize_and_coarsen(2 * n, 1, 2 * e - F_bits, out, p_bits, M_cap, trim_shift)


def vee_step_d1_blk(n, e, c, p_bits, M_cap, trim_shift, B_block, F_bits):
    validate_state(n, 1, e, c)
    require(isinstance(B_block, int) and B_block >= 1, "B_block must be >= 1")
    require(isinstance(F_bits, int) and 2 <= F_bits <= 54, "vee_step_d1_blk requires 2 <= F_bits <= 54")
    L = len(c)
    Q = convolve_exact(c, c)
    qlen = len(Q)
    sufQ = [0] * (qlen + 1)
    acc = 0
    for i in range(qlen - 1, -1, -1):
        acc += Q[i]
        sufQ[i] = acc
    prefC = [0] * (L + 1)
    acc = 0
    for i, v in enumerate(c):
        acc += v
        prefC[i + 1] = acc
    totC = acc

    W_BITS = 56
    SHIFT_WF = W_BITS - F_bits
    ONE_F = 1 << F_bits
    HALF_W = 1 << (W_BITS - 1)
    MASK_WF = (1 << SHIFT_WF) - 1

    H_int = [0] * L
    pm_lo = 1 << (W_BITS - 2)
    pm_hi = 1 << (W_BITS - 2)
    cur_u = 1
    u_start = 1
    skip_thresh = totC >> 20
    while u_start < L:
        u_hi = min(L - 1, u_start + B_block - 1)
        while cur_u < u_hi:
            cur_u += 1
            num = 2 * cur_u - 1
            den = 2 * cur_u
            pm_lo = (pm_lo * num) // den
            pm_hi = (pm_hi * num + den - 1) // den
        u = u_hi
        rad = 7 * isqrt_floor(u) + 28
        l_lo = max(0, u - 1 - rad)
        l_hi = min(L - 1, u - 1 + rad)
        if totC - prefC[l_lo] <= skip_thresh:
            h_val = totC << F_bits
        else:
            h_val = 0
            if l_lo <= u - 1 <= l_hi:
                h_val += c[u - 1] << (F_bits - 1)
            g = HALF_W
            p = pm_lo
            if u <= l_hi:
                for l in range(u, l_hi + 1):
                    g -= p
                    if g < 0:
                        g = 0
                    h_val += c[l] * ((g + MASK_WF) >> SHIFT_WF)
                    p = (p * (l + u)) // (2 * (l + 1))
                g_last_f = (g + MASK_WF) >> SHIFT_WF
            else:
                g_last_f = ONE_F
            if l_hi + 1 < L:
                h_val += (totC - prefC[l_hi + 1]) * g_last_f
            left_done = l_lo
            if u - 2 >= l_lo:
                g = HALF_W
                p = pm_hi
                for l in range(u - 2, l_lo - 1, -1):
                    den = l + u + 1
                    p = (p * (2 * (l + 2)) + den - 1) // den
                    g += p
                    gf = (g + MASK_WF) >> SHIFT_WF
                    if gf >= ONE_F:
                        left_done = l + 1
                        break
                    h_val += c[l] * gf
            h_val += prefC[left_done] << F_bits
        for uu in range(u_start, u_hi + 1):
            H_int[uu] = h_val
        u_start = u_hi + 1

    h_max = max(H_int) if L > 1 else 0
    h_sh = max(0, h_max.bit_length() - p_bits)
    H_rev = [0] * L
    for u in range(1, L):
        H_rev[L - 1 - u] = ceil_rshift(H_int[u], h_sh)
    corr = convolve_exact(c, H_rev)

    out_M = min(qlen + 1, 2 * n)
    out = [0] * out_M
    for k in range(out_M):
        t1v = (Q[k - 1] << F_bits) if (k >= 1 and k - 1 < qlen) else 0
        t2v = (sufQ[k] << (F_bits - 1)) if (k < qlen) else 0
        t3v = (corr[k + L - 1] << h_sh) if (k < L) else 0
        v = t1v + t2v - t3v
        out[k] = v if v > 0 else 0
    return normalize_and_coarsen(2 * n, 1, 2 * e - F_bits, out, p_bits, M_cap, trim_shift)


def vee_step_coarse(n, d, e, c, p_bits, M_cap, trim_shift, F_bits):
    validate_state(n, d, e, c)
    require(d >= 2 and isinstance(F_bits, int) and 2 <= F_bits <= 60,
            "vee_step_coarse requires d >= 2 and 2 <= F_bits <= 60")
    M = len(c)
    Q = convolve_exact(c, c)
    qlen = len(Q)
    sufQ = [0] * (qlen + 1)
    acc = 0
    for i in range(qlen - 1, -1, -1):
        acc += Q[i]
        sufQ[i] = acc
    prefC = [0] * (M + 1)
    acc = 0
    for i, v in enumerate(c):
        acc += v
        prefC[i + 1] = acc
    totC = acc

    H_int = [0] * M
    mask64 = (1 << 64) - 1
    sh_f = 64 - F_bits
    mask_f = (1 << sh_f) - 1
    half_f = 1 << (F_bits - 1)
    one_f = 1 << F_bits
    for m in range(M):
        u_hi = (m + 1) * d - 1
        if u_hi >= 2:
            sq3 = isqrt_floor(3 * u_hi - 2)
            b_left_start = min(m + 1, max(0, (u_hi - 1 - sq3) // d + 1))
            acc_h = prefC[b_left_start] << F_bits
            den_l = 2 * sq3
            for b in range(b_left_start, m + 1):
                delta = u_hi - 1 - b * d
                if delta <= 0:
                    val = half_f
                else:
                    val = half_f + (((delta << F_bits) + den_l - 1) // den_l)
                    if val > one_f:
                        val = one_f
                acc_h += c[b] * val
        else:
            acc_h = prefC[m + 1] << F_bits

        b_split = m + 1
        rad_u = 8 * isqrt_floor(u_hi) + 48
        b_hi = min(M - 1, (u_hi + rad_u) // d + 1)
        for b in range(b_split, b_hi + 1):
            l = b * d
            num = 32 * (l + u_hi)
            diff = l - u_hi + 2
            den = num + diff * diff
            r = ((num << 64) + den - 1) // den
            r = (r * r + mask64) >> 64
            r = (r * r + mask64) >> 64
            r = (r * r + mask64) >> 64
            r = (r * r + mask64) >> 64
            val = (r + mask_f) >> sh_f
            acc_h += c[b] * (val if val <= half_f else half_f)
        if b_hi + 1 < M:
            l = (b_hi + 1) * d
            num = 32 * (l + u_hi)
            diff = l - u_hi + 2
            den = num + diff * diff
            r = ((num << 64) + den - 1) // den
            r = (r * r + mask64) >> 64
            r = (r * r + mask64) >> 64
            r = (r * r + mask64) >> 64
            r = (r * r + mask64) >> 64
            val = (r + mask_f) >> sh_f
            acc_h += (totC - prefC[b_hi + 1]) * (val if val <= half_f else half_f)
        H_int[m] = d * acc_h

    h_max = max(H_int) if M > 0 else 0
    h_sh = max(0, h_max.bit_length() - p_bits)
    H_small = [ceil_rshift(v, h_sh) for v in H_int]
    H_rev = [0] * M
    for m in range(1, M):
        H_rev[M - 1 - m] = H_small[m]
    corr = convolve_exact(c, H_rev)

    out_M = min(qlen + 1, (2 * n) // d)
    out = [0] * out_M
    dm1 = d - 1
    dd1 = d * (d + 1)
    d2_2 = 2 * d * d
    for k in range(out_M):
        qm1 = Q[k - 1] if (k >= 1 and k - 1 < qlen) else 0
        qk = Q[k] if k < qlen else 0
        if k == 0:
            t1v = 0
        else:
            v1 = d * qm1
            v2 = dm1 * qk + qm1
            t1v = (v1 if v1 <= v2 else v2) << F_bits
        suf_next = sufQ[k + 1] if k + 1 < qlen else 0
        t2v = (dd1 * qk + d2_2 * suf_next) << (F_bits - 2)
        t3v = ((dm1 * c[k] * H_small[0] + d * corr[k + M - 1]) << h_sh) if k < M else 0
        v = t1v + t2v - t3v
        out[k] = v if v > 0 else 0
    return normalize_and_coarsen(2 * n, d, 2 * e - F_bits, out, p_bits, M_cap, trim_shift)


def apply_koch_step(U, L, step):
    """Single canonical Koch doubling step K_{s+1} = flip(K_s) v flip(K_s), flip(K_{s+1}) = K_s ^ K_s."""
    mode = step["mode"]
    pb = step["p_bits"]
    trim = step["trim_shift"]
    cap = step["M_cap"]
    fb = step["F_bits"]
    if mode == "d1_inc":
        require(L[1] == 1, "d1_inc mode requires d == 1")
        nU = vee_step_d1_inc(L[0], L[2], L[3], pb, cap, trim, fb)
    elif mode == "d1_blk":
        require(L[1] == 1, "d1_blk mode requires d == 1")
        nU = vee_step_d1_blk(L[0], L[2], L[3], pb, cap, trim, step["B_block"], fb)
    elif mode == "coarse":
        require(L[1] >= 2, "coarse mode requires d >= 2")
        nU = vee_step_coarse(L[0], L[1], L[2], L[3], pb, cap, trim, fb)
    else:
        raise VerificationError(f"unknown schedule mode: {mode}")
    nL = mul_step(U[0], U[1], U[2], U[3], pb, cap, trim)
    require(nU[0] == 2 * L[0] and nL[0] == 2 * U[0], "chain length did not double")
    return nU, nL


def witness_sums(U, L):
    nU, dU, eU, cU = U
    nL, dL, eL, cL = L
    validate_state(nU, dU, eU, cU)
    validate_state(nL, dL, eL, cL)
    require(nU == nL, "U and L chain lengths must match")
    sumU = dU * sum(cU)
    # Exact sum over block j: sum_{r=0}^{dL-1} (j*dL + r + 2) = dL*(j*dL + 2) + dL*(dL - 1)//2
    block_offset = (dL * (dL - 1)) // 2
    sumL = 0
    for j, v in enumerate(cL):
        sumL += v * (dL * (j * dL + 2) + block_offset)
    require(sumU > 0 and sumL > 0, "witness sums must be strictly positive")
    return nU, sumU, eU, sumL, eL


def check_target(S, U, L, target_num, target_den, dyadic_bits=200):
    """
    Certify strictly: (lam(K_S) * tau(K_S))^(2^S) > (target_num / target_den)^(2^S).
    LHS lower bound: lhs_m * 2^lhs_e <= (lam * tau)^(2^S).
    RHS upper bound: u * 2^f >= (target_num / target_den)^(2^S) via S ceiling squarings.
    Exact integer comparison with zero magic-constant shortcuts.
    """
    require(isinstance(S, int) and S >= 1, "S must be >= 1")
    require(isinstance(target_num, int) and target_num > 0, "target_num must be > 0")
    require(isinstance(target_den, int) and target_den > 0, "target_den must be > 0")
    require(isinstance(dyadic_bits, int) and 64 <= dyadic_bits <= 512,
            "dyadic_bits must be in [64, 512]")
    m, sumU, eU, sumL, eL = witness_sums(U, L)
    require(m == (1 << S), "m must equal 2^S")
    lhs_m = sumU * sumL
    lhs_e = 2 * m + eU + eL

    P = dyadic_bits
    f = -P
    u = ((target_num << P) + target_den - 1) // target_den
    for _ in range(S):
        sq = u * u
        sh = max(0, sq.bit_length() - P)
        u = ceil_rshift(sq, sh)
        f = 2 * f + sh

    # Exact bit-magnitude check before shifting:
    # 2^(lhs_e + lhs_m.bit_length() - 1) <= lhs_m * 2^lhs_e < 2^(lhs_e + lhs_m.bit_length())
    # 2^(f + u.bit_length() - 1) <= u * 2^f < 2^(f + u.bit_length())
    lhs_lo_bit = lhs_e + lhs_m.bit_length() - 1
    lhs_hi_bit = lhs_e + lhs_m.bit_length()
    rhs_lo_bit = f + u.bit_length() - 1
    rhs_hi_bit = f + u.bit_length()
    if lhs_lo_bit >= rhs_hi_bit:
        return True
    if lhs_hi_bit <= rhs_lo_bit:
        return False
    diff = lhs_e - f
    if diff >= 0:
        return (lhs_m << diff) > u
    return lhs_m > (u << (-diff))


def certified_decimal_lb(S, U, L, digits=9, dyadic_bits=200):
    scale = 10 ** digits
    lo = 9 * scale
    hi = 10 * scale
    require(check_target(S, U, L, lo, scale, dyadic_bits),
            "witness failed lower bracket 9.0 in certified_decimal_lb")
    require(not check_target(S, U, L, hi, scale, dyadic_bits),
            "witness unexpectedly certified upper bracket 10.0")
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if check_target(S, U, L, mid, scale, dyadic_bits):
            lo = mid
        else:
            hi = mid
    return lo


# Exact O(n^2) literal DP from [RW2023] Prop prop:convexsumdp + Lem lem:concavesum
def exact_mul(T1, T2):
    res = [0] * (len(T1) + len(T2))
    for i, a in enumerate(T1):
        for j, b in enumerate(T2):
            res[i + j] += a * b
    return res


def exact_dp_vee(T1, T2):
    n1 = len(T1)
    n2 = len(T2)
    dp = [[0] * (n2 + 1) for _ in range(n1 + 1)]
    for l in range(n1 - 1, -1, -1):
        t1 = T1[n1 - 1 - l]
        row = dp[l]
        row_next = dp[l + 1]
        for r in range(n2 - 1, -1, -1):
            row[r] = t1 * T2[n2 - 1 - r] + row_next[r] + row[r + 1]
    out = exact_mul(T1, T2)
    for l in range(n1):
        for r in range(n2):
            out[n1 + n2 - l - r - 1] += dp[l][r]
    return out


def exact_1d_vee_int(T):
    n = len(T)
    require(1 <= n <= 256, "exact_1d_vee_int intended only for small-n cross-checks (n <= 256)")
    B = [T[n - 1 - u] << u for u in range(n)]
    BB = [0] * (2 * n - 1)
    for i, bi in enumerate(B):
        for j, bj in enumerate(B):
            BB[i + j] += bi * bj
    sufBB = [0] * (2 * n)
    acc = 0
    for i in range(2 * n - 2, -1, -1):
        acc += BB[i]
        sufBB[i] = acc
    comb = [[0] * (2 * n) for _ in range(2 * n)]
    for i in range(2 * n):
        comb[i][0] = 1
        for j in range(1, i + 1):
            comb[i][j] = comb[i - 1][j - 1] + comb[i - 1][j]
    H_int = [0] * n
    for u in range(1, n):
        acc = 0
        for l in range(n):
            acc += B[l] * (comb[l + u - 1][u - 1] << (2 * n - 1 - l - u))
        H_int[u] = H_int[u - 1] + acc
    T_out = [0] * (2 * n)
    for S in range(2 * n):
        val = ((BB[S - 1] << (2 * n - 1)) if S >= 1 else 0) + (sufBB[S] << (2 * n - 2))
        for u in range(1, n - S):
            val -= B[S + u] * H_int[u]
        sh = 2 * n - 2 + S
        require((val & ((1 << sh) - 1)) == 0, f"non-exact 1D division at S={S}")
        T_out[2 * n - 1 - S] = val >> sh
    return T_out


def verify_entrywise_lb_against_exact(state, T_exact):
    """Verify c[u // d] * 2^e <= 2^{-(n - 1 - u)} * T_exact[n - 1 - u] for all u."""
    n, d, e, c = state
    validate_state(n, d, e, c)
    require(len(T_exact) == n, "exact polynomial length mismatch")
    M = len(c)
    for u in range(M * d):
        cv = c[u // d]
        tk = T_exact[n - 1 - u]
        sh = e + n - 1 - u
        if sh >= 0:
            ok = (cv << sh) <= tk
        else:
            ok = cv <= (tk << (-sh))
        require(ok, f"Lower-bound invariant violated at u={u}: state exceeds exact A[u]")


def verify_k0_k8_exact(cert, schedule):
    expected = cert["k0_k8_exact"]
    require(len(expected) == 9, "k0_k8_exact must have 9 entries (s = 0..8)")
    TU, TL = [1], [1]
    U_lb = (1, 1, 0, [1])
    L_lb = (1, 1, 0, [1])
    exact_polys = []
    # Published [RW2023] Table tab:polytwinkochchain (rounded down to 6 decimals) for s=1..8
    rw_table_lb = {
        1: (8485281, 1000000),
        2: (8656787, 1000000),
        3: (8875335, 1000000),
        4: (8955727, 1000000),
        5: (9024469, 1000000),
        6: (9049019, 1000000),
        7: (9067752, 1000000),
        8: (9074351, 1000000),
    }
    for s in range(9):
        m = 1 << s
        require(len(TU) == m and len(TL) == m, f"exact length mismatch at s={s}")
        tau_pow = sum((1 << k) * TU[m - k] for k in range(1, m + 1))
        lam_pow = sum((1 << k) * (k + 1) * TL[m - k] for k in range(1, m + 1))
        sha_u = hashlib.sha256(",".join(map(str, TU)).encode("ascii")).hexdigest()
        sha_l = hashlib.sha256(",".join(map(str, TL)).encode("ascii")).hexdigest()
        sha_tau = hashlib.sha256(str(tau_pow).encode("ascii")).hexdigest()
        sha_lam = hashlib.sha256(str(lam_pow).encode("ascii")).hexdigest()
        rec = expected[s]
        require(rec["s"] == s and rec["m"] == m, f"k0_k8 metadata mismatch at s={s}")
        require(rec["U_leading"] == str(TU[-1]) and rec["L_leading"] == str(TL[-1]),
                f"leading coeff mismatch at s={s}")
        require(rec["TU_sha256"] == sha_u and rec["TL_sha256"] == sha_l,
                f"polynomial SHA-256 mismatch at s={s}")
        require(rec["tau_pow_sha256"] == sha_tau and rec["lam_pow_sha256"] == sha_lam,
                f"tau/lam power SHA-256 mismatch at s={s}")
        verify_entrywise_lb_against_exact(U_lb, TU)
        verify_entrywise_lb_against_exact(L_lb, TL)
        # Directly verify witness_sums inequality: 2^{2m + eU + eL} * sumU * sumL <= tau_pow * lam_pow
        _, sumU, eU, sumL, eL = witness_sums(U_lb, L_lb)
        sh_tot = 2 * m + eU + eL
        prod_ex = tau_pow * lam_pow
        if sh_tot >= 0:
            ok_sum = ((sumU * sumL) << sh_tot) <= prod_ex
        else:
            ok_sum = (sumU * sumL) <= (prod_ex << (-sh_tot))
        require(ok_sum, f"witness_sums exceeded exact tau^m * lam^m at s={s}")
        if s in rw_table_lb:
            rn, rd = rw_table_lb[s]
            require(prod_ex * (rd ** m) > (rn ** m),
                    f"exact K_{s} product fell below [RW2023] Table tab:polytwinkochchain")
        exact_polys.append((TU, TL))
        if s < 8:
            nTU_dp = exact_dp_vee(TL, TL)
            nTL_dp = exact_mul(TU, TU)
            nTU_1d = exact_1d_vee_int(TL)
            require(nTU_1d == nTU_dp, f"exact 1D formula != literal RW2023 DP at s={s+1}")
            U_lb, L_lb = apply_koch_step(U_lb, L_lb, schedule[s])
            TU, TL = nTU_dp, nTL_dp
    return exact_polys, (U_lb, L_lb)


def verify_lossy_modes_against_exact(exact_polys):
    """
    Directly exercise ALL production code paths (vee_step_d1_inc, vee_step_d1_blk with
    B_block=2,4,8, coarsen_once to d=2,4,8, vee_step_coarse with left-band + Hoeffding,
    mul_step with d=1,2,4,8, and M_cap / trim_shift truncation) against exact K_5..K_8!
    """
    for s in (4, 5, 6, 7):
        TU, TL = exact_polys[s]
        TU_next, TL_next = exact_polys[s + 1]
        n = 1 << s
        # Exact integer tilted representation: c[u] = T[n-1-u] << u, e = -(n - 1)
        cU_ex = [TU[n - 1 - u] << u for u in range(n)]
        cL_ex = [TL[n - 1 - u] << u for u in range(n)]
        U_ex = normalize_and_coarsen(n, 1, -(n - 1), cU_ex, 23, n, 26)
        L_ex = normalize_and_coarsen(n, 1, -(n - 1), cL_ex, 23, n, 26)
        verify_entrywise_lb_against_exact(U_ex, TU)
        verify_entrywise_lb_against_exact(L_ex, TL)

        # 0. Test vee_step_d1_inc and mul_step at d = 1 with lossy 23-bit mantissas
        U_inc = vee_step_d1_inc(L_ex[0], L_ex[2], L_ex[3], 23, 2 * n, 26, 36)
        L_d1 = mul_step(U_ex[0], U_ex[1], U_ex[2], U_ex[3], 23, 2 * n, 26)
        verify_entrywise_lb_against_exact(U_inc, TU_next)
        verify_entrywise_lb_against_exact(L_d1, TL_next)

        # 1. Test vee_step_d1_blk across B_block in (2, 4, 8)
        for B_blk in (2, 4, 8):
            U_blk = vee_step_d1_blk(L_ex[0], L_ex[2], L_ex[3], 23, 2 * n, 26, B_blk, 32)
            verify_entrywise_lb_against_exact(U_blk, TU_next)

        # 2. Test coarsen_once + vee_step_coarse + mul_step for d = 2, 4, 8
        Uc, Lc = U_ex, L_ex
        for target_d in (2, 4, 8):
            if len(Uc[3]) < 2 or len(Lc[3]) < 2:
                break
            Uc = coarsen_once(Uc[0], Uc[1], Uc[2], Uc[3])
            Lc = coarsen_once(Lc[0], Lc[1], Lc[2], Lc[3])
            require(Uc[1] == target_d and Lc[1] == target_d, "unexpected coarsened d")
            verify_entrywise_lb_against_exact(Uc, TU)
            verify_entrywise_lb_against_exact(Lc, TL)
            U_crs = vee_step_coarse(Lc[0], Lc[1], Lc[2], Lc[3], 23, max(2, len(Lc[3])), 26, 36)
            L_crs = mul_step(Uc[0], Uc[1], Uc[2], Uc[3], 23, max(2, len(Uc[3])), 26)
            verify_entrywise_lb_against_exact(U_crs, TU_next)
            verify_entrywise_lb_against_exact(L_crs, TL_next)


def exact_G_fraction(l, u):
    N = l + u
    c = 1
    s = 1
    for j in range(1, u):
        c = (c * (N - j + 1)) // j
        s += c
    return Fraction(s, 1 << N)


def verify_binomial_dominance(F_bits_list=(36,), subtract_bias=0):
    mask64 = (1 << 64) - 1
    for F_bits in F_bits_list:
        scale = 1 << F_bits
        sh_f = 64 - F_bits
        mask_f = (1 << sh_f) - 1
        half_f = 1 << (F_bits - 1)
        for u in (1, 2, 3, 5, 10, 25, 60):
            # Right tail: l > u -> g_hoeffding_int (and cross-check inlined coarse expression)
            for l in (u + 1, u + 2, u + 5, u + 15, 2 * u + 1):
                g_ex = exact_G_fraction(l, u)
                g_hi = g_hoeffding_int(l, u, F_bits)
                num = 32 * (l + u)
                diff = l - u + 2
                den = num + diff * diff
                r = ((num << 64) + den - 1) // den
                r = (r * r + mask64) >> 64
                r = (r * r + mask64) >> 64
                r = (r * r + mask64) >> 64
                r = (r * r + mask64) >> 64
                val = (r + mask_f) >> sh_f
                inlined = val if val <= half_f else half_f
                require(inlined == g_hi, f"inlined Hoeffding != g_hoeffding_int at l={l}, u={u}")
                require(Fraction(g_hi - subtract_bias, scale) >= g_ex,
                        f"Hoeffding bound failed dominance at l={l}, u={u}, F={F_bits}")
            # Left band: u >= 2, 0 <= l <= u - 1 -> g_left_band_int
            if u >= 2:
                for l in (0, u // 2, u - 2, u - 1):
                    g_ex = exact_G_fraction(l, u)
                    g_hi = g_left_band_int(l, u, F_bits) - subtract_bias
                    require(Fraction(g_hi, scale) >= g_ex,
                            f"Left-band lemma failed dominance at l={l}, u={u}, F={F_bits}")


def run_certified_recursion(cert, expected_s8_states):
    s_target = cert["s_target"]
    schedule = cert["schedule"]
    require(isinstance(s_target, int) and s_target == 32 and s_target == len(schedule),
            "s_target must equal 32 and match len(schedule)")
    U = (1, 1, 0, [1])
    L = (1, 1, 0, [1])
    ckpts_by_s = {rec["s"]: rec for rec in cert["witness_checkpoints"]}
    saved_states = {}
    for idx, step in enumerate(schedule):
        require(step["s_in"] == idx, f"schedule s_in mismatch at {idx}")
        U, L = apply_koch_step(U, L, step)
        s_out = idx + 1
        if s_out == 8:
            require(U == expected_s8_states[0] and L == expected_s8_states[1],
                    "determinism check failed: Stage 5 s=8 state != Stage 3 s=8 state")
        if s_out in ckpts_by_s:
            rec = ckpts_by_s[s_out]
            m, sumU, eU, sumL, eL = witness_sums(U, L)
            require(rec["m"] == m, f"checkpoint m mismatch at s={s_out}")
            require(rec["d_U"] == U[1] and rec["M_U"] == len(U[3]) and rec["e_U"] == eU,
                    f"checkpoint U shape mismatch at s={s_out}")
            require(rec["d_L"] == L[1] and rec["M_L"] == len(L[3]) and rec["e_L"] == eL,
                    f"checkpoint L shape mismatch at s={s_out}")
            require(rec["sumU"] == str(sumU) and rec["sumL"] == str(sumL),
                    f"checkpoint sum mismatch at s={s_out}")
            saved_states[s_out] = (U, L)
    require(21 in saved_states and s_target in saved_states,
            "certificate must pin witness checkpoints for s=21 and s_target")
    return U, L, saved_states


def run_negative_controls(cert, exact_polys, U_final, L_final, saved_states):
    results = []

    def expect_reject(name, fn):
        rejected = False
        reason = ""
        try:
            res = fn()
            if res is False:
                rejected = True
                reason = "returned False"
        except VerificationError as exc:
            rejected = True
            reason = str(exc)
        require(rejected, f"Negative control {name} was NOT rejected!")
        results.append((name, reason))

    s_target = cert["s_target"]
    t_num = cert["target_num"]
    t_den = cert["target_den"]
    dyadic_bits = cert["dyadic_compare_bits"]

    # NC1: Overtight target above our certified witness floor (and above 9.08309659)
    expect_reject("NC1_overtight_target",
                  lambda: check_target(s_target, U_final, L_final, 908309659, 100000000, dyadic_bits))

    # NC2: Algorithmic DP bug (dropping DP[l][r+1] transition) fails exact 1D identity & digest
    def nc2():
        _, TL5 = exact_polys[5]
        n1 = len(TL5)
        dp_bug = [[0] * (n1 + 1) for _ in range(n1 + 1)]
        for l in range(n1 - 1, -1, -1):
            t1 = TL5[n1 - 1 - l]
            for r in range(n1 - 1, -1, -1):
                dp_bug[l][r] = t1 * TL5[n1 - 1 - r] + dp_bug[l + 1][r]
        bad_dp = exact_mul(TL5, TL5)
        for l in range(n1):
            for r in range(n1):
                bad_dp[2 * n1 - l - r - 1] += dp_bug[l][r]
        ref_1d = exact_1d_vee_int(TL5)
        require(bad_dp == ref_1d, "broken DP transition caught by 1D identity")
    expect_reject("NC2_broken_dp_transition", nc2)

    # NC3: Negative coefficient injected into monotone step
    expect_reject("NC3_negative_coefficient",
                  lambda: mul_step(4, 1, 0, [1, -1, 2, 1], 24, 100, 20))

    # NC4: Block size d not dividing n
    expect_reject("NC4_bad_block_divisibility",
                  lambda: validate_state(16, 3, 0, [1, 1, 1]))

    # NC5: K_21 witness cannot certify the new K_32 record 9.0830965
    U21, L21 = saved_states[21]
    expect_reject("NC5_k21_cannot_reach_new_record",
                  lambda: check_target(21, U21, L21, t_num, t_den, dyadic_bits))

    # NC6: Hoeffding bound called outside valid domain (l <= u)
    expect_reject("NC6_hoeffding_invalid_domain",
                  lambda: g_hoeffding_int(10, 10, 36))

    # NC7: Underestimated G upper bound fails exact Fraction binomial dominance
    expect_reject("NC7_underestimated_G_bound",
                  lambda: verify_binomial_dominance(F_bits_list=(36,), subtract_bias=1))

    # NC8: Kronecker 8-byte lane overflow guard
    expect_reject("NC8_kronecker_lane_overflow",
                  lambda: convolve_exact([1 << 32, 1 << 32], [1 << 32, 1 << 32], force_byte_width=8))

    # NC9: Coarsening with max instead of min violates entrywise LB on exact K_6
    def nc9():
        TU6, _ = exact_polys[6]
        c_exact = [TU6[63 - u] << u for u in range(64)]
        c_bad = [c_exact[2 * j] if c_exact[2 * j] >= c_exact[2 * j + 1] else c_exact[2 * j + 1]
                 for j in range(32)]
        verify_entrywise_lb_against_exact((64, 2, -63, c_bad), TU6)
    expect_reject("NC9_coarsen_max_violates_exact_lb", nc9)

    # NC10: Tampered certificate SHA-256 digest in k0_k8_exact
    def nc10():
        bad_cert = copy.deepcopy(cert)
        bad_cert["k0_k8_exact"][8]["TU_sha256"] = "0" * 64
        verify_k0_k8_exact(bad_cert, bad_cert["schedule"])
    expect_reject("NC10_tampered_certificate_digest", nc10)

    return results


def main():
    t_start_ns = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    cert_path = here.joinpath("certificate.json")

    print("=== Constant 111a LB Zero-Float Verifier (Twin-K_32) ===")

    # Stage 1: Self-AST audit
    self_ast_audit(__file__)
    print("[PASS] Stage 1: Self-AST audit (0 floats, 0 asserts, 0 math imports, 0 '/' divisions)")

    # Stage 2: Load and validate certificate.json
    cert = json.loads(cert_path.read_text(encoding="ascii"))
    require(cert["constant_id"] == "111a" and cert["direction"] == "LB",
            "unexpected constant_id or direction")
    require(cert["s_target"] == 32, "s_target must be 32")
    t_num = cert["target_num"]
    t_den = cert["target_den"]
    prev_num = cert["previous_record_num"]
    prev_den = cert["previous_record_den"]
    require(prev_num == 9083095 and prev_den == 1000000,
            "previous record must be pinned to [RW2023] 9083095/1000000")
    require(t_num == 18166193 and t_den == 2000000,
            "unexpected target fraction")
    require((t_num * (10 ** 7)) % t_den == 0 and
            cert["target_decimal"] == format_fixed((t_num * (10 ** 7)) // t_den, 7),
            "target_decimal does not match exact target_num/target_den")
    require(t_num * prev_den > prev_num * t_den,
            "target does not strictly beat previous record")
    dyadic_bits = cert["dyadic_compare_bits"]
    require(isinstance(dyadic_bits, int) and 64 <= dyadic_bits <= 512,
            "invalid dyadic_compare_bits")
    print(f"[PASS] Stage 2: Certificate loaded (target {t_num}/{t_den} = {cert['target_decimal']} > {prev_num}/{prev_den})")

    # Stage 3: Exact K_0..K_8 DP == 1D identity == monotone LB dominance + lossy-mode exact checks
    t3 = time.monotonic_ns()
    exact_polys, s8_states = verify_k0_k8_exact(cert, cert["schedule"])
    verify_lossy_modes_against_exact(exact_polys)
    dt3_ms = (time.monotonic_ns() - t3) // 1000000
    print(f"[PASS] Stage 3: Exact K_0..K_8 literal [RW2023] DP == 1D formula == LB + lossy-mode dominance ({dt3_ms} ms)")

    # Stage 4: Exact Fraction binomial dominance check across ALL distinct F_bits in schedule
    t4 = time.monotonic_ns()
    distinct_fb = sorted({st["F_bits"] for st in cert["schedule"]})
    verify_binomial_dominance(F_bits_list=distinct_fb)
    dt4_ms = (time.monotonic_ns() - t4) // 1000000
    print(f"[PASS] Stage 4: Spot-check cross-validation of analytic binomial bounds across F_bits={distinct_fb} ({dt4_ms} ms)")

    # Stage 5: Certified 32-level monotone recursion (K_0 -> K_32)
    t5 = time.monotonic_ns()
    U_final, L_final, saved_states = run_certified_recursion(cert, s8_states)
    dt5_ms = (time.monotonic_ns() - t5) // 1000000
    s_target = cert["s_target"]
    # Positive control: K_21 witness strictly reproduces published [RW2023] 9.083095
    U21, L21 = saved_states[21]
    require(check_target(21, U21, L21, prev_num, prev_den, dyadic_bits),
            "Positive control failed: K_21 witness did not reproduce 9.083095")
    ok_target = check_target(s_target, U_final, L_final, t_num, t_den, dyadic_bits)
    require(ok_target, "Certified K_32 witness failed target inequality!")
    dec9 = certified_decimal_lb(s_target, U_final, L_final, digits=9, dyadic_bits=dyadic_bits)
    margin = Fraction(t_num, t_den) - Fraction(prev_num, prev_den)
    print(f"[PASS] Stage 5: Twin-K_{s_target} (m = 2^{s_target} = {1 << s_target}) certified ({dt5_ms} ms)")
    print(f"       Positive control: Twin-K_21 witness reproduces > {prev_num}/{prev_den} (9.083095)")
    print(f"       Certified bound: C_111 > {t_num}/{t_den} = {cert['target_decimal']}")
    print(f"       Certified 9-digit lower bound: {format_fixed(dec9, 9)}")
    print(f"       Strict margin vs [RW2023] (9.083095): +{margin.numerator}/{margin.denominator}")

    # Stage 6: 10 planted-error negative controls
    t6 = time.monotonic_ns()
    nc_results = run_negative_controls(cert, exact_polys, U_final, L_final, saved_states)
    dt6_ms = (time.monotonic_ns() - t6) // 1000000
    require(len(nc_results) == 10, "expected 10 negative controls")
    print(f"[PASS] Stage 6: Planted-error negative controls {len(nc_results)}/{len(nc_results)} rejected ({dt6_ms} ms)")
    for name, reason in nc_results:
        print(f"       [REJECTED] {name}: {reason}")

    tot_ms = (time.monotonic_ns() - t_start_ns) // 1000000
    print(f"=== ALL CHECKS PASSED (total {tot_ms} ms) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
