#!/usr/bin/env python3
"""Standalone pure-Python zero-float verifier for C_90 <= 12864.

Proves that every finite distinct covering system of the integers has
minimum modulus at most 12864 (strictly beating the 12899 upper bound of
[Zhou2026-90a-v2] by 35 integers).

Architecture:
  - Pure Python 3 standard library only (zero external packages, no math import).
  - Zero floating-point arithmetic, zero float/complex literals, zero ast.Assert.
  - Self-audits its own AST before running and checks SHA-256 digests of all
    pinned upstream reference files in ./refs/.
  - Combines:
      (1) Method B (uncovered-defect bound) for the three P_0-smooth moduli
          {12896, 12880, 12870} in [12865, 12899], keeping all old rows,
          Shearer weights, binary marginals, depth 1..4 paths, and the
          7168x7168 PSD matrix of [Zhou2026-90a-v2] unchanged while adding
          sum_{m in S} W_{S_m} / m to the excess ceiling G^+.
      (2) Method A (directional-convexity perturbation with hybrid P_0-exact
          excluded-divisor DP, excluded-divisor B_up continuation, and
          piecewise secant split) for all 32 non-P_0-smooth moduli in
          [12865, 12899], which have pairwise distinct simple largest primes
          >= 37. Tracks Delta G^+, Delta J_odd^+ (verifying c_*^new >= 855/1000),
          and exact rank-1 shift Delta_rank = 4 * tau * Delta_G * (R_* + Delta_G).
      (3) Exact pure-Python Section 16 (linked-labels) perturbation penalty
          Delta_mono via a 6-cutoff 1D unexcluded lower/upper recursion
          (A_lo, A_hi, and pure-monotonicity D^(2) propagation) and the exact
          perfect-square ratio bound max_{r in [0,1]} (4 r(1-r) eps + 4 r^2 eps^2).
  - Independently corroborates C_90 <= 12875 on the Section-16-free Depth-4
    route (12900.log) from the same per-modulus bounds.
  - Executes and requires rejection of 11 planted-error negative controls
    (including live tightness failure at TARGET_MIN_MOD = 12864).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import sys
import time
from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

# ---------------------------------------------------------------------------
# Pinned constants and SHA-256 digests
# ---------------------------------------------------------------------------

K_PARENT = 12900
TARGET_MIN_MOD = 12865  # Proves C_90 <= 12864
TIGHTNESS_MIN_MOD = 12864  # Must fail (tightness negative control)
DEPTH4_CORROB_MIN_MOD = 12876  # Independent Sec-16-free Depth-4 bound: C_90 <= 12875

UNIT = 1 << 64
FUTURE_UNIT = 10 ** 35
S11 = 10 ** 11
S60 = 1 << 60
LOG_DEC_PAD = F(1, 10 ** 15)  # Outward padding on every 16-digit decimal parsed from logs

EXPECTED_SHA256 = {
    "cert_90a_ub.json": "5d5b71771a6b115f152cc7798a1fefd3faf9951d9c733213e4e5c11049bfe707",
    "labels12900.log": "6eeccbdd7a04eefad1dc4d7ed87ff8f765075c062aaee47c30efd23de6a7cf7b",
    "labels12900.txt": "52a08069302336e25ef265066180c7fbcb26ee861d1f9cb4617a021cf230b6e6",
    "12900.log": "0bd19fb031a48836a0d50fdf7b0bc2d75b007c9b6ca7403245c34bd989f3e19a",
}

BANNED_MODULES = frozenset({
    "math",
    "cmath",
    "numpy",
    "scipy",
    "mpmath",
    "decimal",
    "statistics",
    "random",
    "torch",
    "jax",
    "tensorflow",
    "numba",
})
BANNED_CALL_NAMES = frozenset({"float", "complex", "round", "N"})
BANNED_ATTR_CALLS = frozenset({
    "evalf",
    "n",
    "as_float",
    "to_float",
    "float64",
    "float32",
    "float16",
    "log",
    "log2",
    "log10",
    "exp",
    "sqrt",
    "sin",
    "cos",
    "tan",
    "asin",
    "acos",
    "atan",
    "atan2",
})


class VerificationError(RuntimeError):
    """Raised whenever any verification check or invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# Pure-integer helpers (zero math import, zero floats)
# ---------------------------------------------------------------------------

def ceil_div(num: int, den: int) -> int:
    require(den > 0, "ceil_div denominator must be positive")
    return -((-num) // den)


def int_isqrt(n: int) -> int:
    require(n >= 0, "int_isqrt domain")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def int_prod(vals) -> int:
    res = 1
    for x in vals:
        res *= x
    return res


def frac_prod(vals) -> F:
    res = F(1)
    for x in vals:
        res *= x
    return res


def factorize(n: int) -> dict[int, int]:
    require(n >= 2, "factorize domain")
    facs: dict[int, int] = {}
    d = 2
    t = n
    while d * d <= t:
        while t % d == 0:
            facs[d] = facs.get(d, 0) + 1
            t //= d
        d += 1
    if t > 1:
        facs[t] = facs.get(t, 0) + 1
    return facs


def parse_decimal_exact(token: str) -> F:
    """Parse a non-negative decimal string into an exact Fraction without floats."""
    s = token.strip()
    require(len(s) > 0, "empty decimal token")
    neg = False
    if s[0] == "-":
        neg = True
        s = s[1:]
    parts = s.split(".")
    require(len(parts) in (1, 2), f"malformed decimal token: {token}")
    whole = parts[0]
    frac = parts[1] if len(parts) == 2 else ""
    require(whole.isdigit() and (frac == "" or frac.isdigit()), f"non-digit decimal: {token}")
    num = int(whole + frac)
    den = 10 ** len(frac)
    return F(-num if neg else num, den)


def fmt_dec(val: F, places: int = 15, upper: bool = True) -> str:
    """Format an exact Fraction to fixed decimal places with outward rounding."""
    scale = 10 ** places
    if upper:
        scaled = ceil_div(val.numerator * scale, val.denominator)
    else:
        scaled = (val.numerator * scale) // val.denominator
    neg = scaled < 0
    if neg:
        scaled = -scaled
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{places}d}"


# ---------------------------------------------------------------------------
# Self-AST audit (zero floats, zero banned imports, zero raw int '/', zero assert)
# ---------------------------------------------------------------------------

def _is_int_literal(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return True
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return _is_int_literal(node.operand)
    return False


def audit_python_source(source: str, filename: str = "<string>") -> list[str]:
    tree = ast.parse(source, filename=filename)
    errs: list[str] = []
    for node in ast.walk(tree):
        ln = getattr(node, "lineno", 0)
        if isinstance(node, ast.Assert):
            errs.append(f"L{ln}: forbidden ast.Assert")
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errs.append(f"L{ln}: forbidden float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".", 1)[0]
                if root in BANNED_MODULES:
                    errs.append(f"L{ln}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".", 1)[0]
            if root in BANNED_MODULES:
                errs.append(f"L{ln}: forbidden import from {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in BANNED_CALL_NAMES:
                errs.append(f"L{ln}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in BANNED_ATTR_CALLS:
                errs.append(f"L{ln}: forbidden attr call .{node.func.attr}()")
            elif isinstance(node.func, ast.Name) and node.func.id == "pow" and len(node.args) >= 2:
                exp_arg = node.args[1]
                if isinstance(exp_arg, ast.UnaryOp) and isinstance(exp_arg.op, ast.USub) and _is_int_literal(exp_arg):
                    errs.append(f"L{ln}: negative int pow()")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if _is_int_literal(node.left) or _is_int_literal(node.right):
                errs.append(f"L{ln}: raw '/' with int literal")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if _is_int_literal(node.left) and isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                errs.append(f"L{ln}: negative int literal power")
    return errs


def verify_self_ast(path: Path) -> None:
    errs = audit_python_source(path.read_text(encoding="utf-8"), str(path))
    require(len(errs) == 0, "Self-AST audit failed: " + "; ".join(errs))


# ---------------------------------------------------------------------------
# Pinned reference loading & log parsing
# ---------------------------------------------------------------------------

def load_verified_bytes(path: Path, expected_sha256: str) -> bytes:
    require(path.is_file(), f"Missing reference file: {path}")
    raw = path.read_bytes()
    actual = hashlib.sha256(raw).hexdigest()
    require(
        actual == expected_sha256,
        f"SHA-256 mismatch on {path.name}: expected {expected_sha256}, got {actual}",
    )
    return raw


def parse_labels_log(text: str) -> dict[str, F | int]:
    out: dict[str, F | int] = {}
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("Uniform cutoff "):
            out["cutoff"] = int(s.split()[-1])
        elif s.startswith("Q lower "):
            toks = s.split()
            out["Q_lower"] = parse_decimal_exact(toks[2])
            out["Q_odd_lower"] = parse_decimal_exact(toks[5])
        elif s.startswith("Odd interval "):
            toks = s.split()
            out["M0_lower"] = parse_decimal_exact(toks[2])
            out["M_upper"] = parse_decimal_exact(toks[3])
        elif s.startswith("Tail upper "):
            toks = s.split()
            out["tail_upper"] = parse_decimal_exact(toks[2])
            out["odd_baseline_upper"] = parse_decimal_exact(toks[6])
        elif s.startswith("Available coefficient lower "):
            out["c_avail_lower"] = parse_decimal_exact(s.split()[-1])
        elif s.startswith("Gap upper "):
            out["gap_upper"] = parse_decimal_exact(s.split()[-1])
        elif s.startswith("Label comparisons "):
            toks = s.split()
            out["label_comparisons"] = int(toks[2])
            out["nonzero_multipliers"] = int(toks[5])
        elif s.startswith("Conditional credit at least "):
            out["credit_lab_lower"] = parse_decimal_exact(s.split()[-1])
        elif s.startswith("Upper endpoint "):
            out["upper_endpoint"] = parse_decimal_exact(s.split()[-1])
    for key in (
        "cutoff",
        "Q_lower",
        "Q_odd_lower",
        "M0_lower",
        "tail_upper",
        "odd_baseline_upper",
        "c_avail_lower",
        "gap_upper",
        "label_comparisons",
        "credit_lab_lower",
        "upper_endpoint",
    ):
        require(key in out, f"Missing '{key}' in labels12900.log")
    require(out["cutoff"] == K_PARENT, "labels12900.log cutoff != 12900")
    require(out["label_comparisons"] == 10240, "Expected all 10240 label comparisons")
    return out


def parse_depth4_log(text: str) -> dict[str, F]:
    out: dict[str, F] = {}
    in_d4 = False
    for line in text.splitlines():
        s = line.strip()
        if s == "Maximum witness depth 4":
            in_d4 = True
        elif in_d4:
            if s.startswith("imbalance ceiling "):
                toks = s.split()
                out["R_star"] = parse_decimal_exact(toks[2])
                out["rank_term"] = parse_decimal_exact(toks[5])
            elif s.startswith("Conditional credit at least "):
                out["credit_d4_lower"] = parse_decimal_exact(s.split()[-1])
            elif s.startswith("Upper endpoint "):
                out["upper_d4"] = parse_decimal_exact(s.split()[-1])
    for key in ("R_star", "rank_term", "credit_d4_lower", "upper_d4"):
        require(key in out, f"Missing '{key}' in 12900.log depth-4 section")
    return out


# ---------------------------------------------------------------------------
# Stage 1: Prime sieve, elementary Chebyshev tail bound, backward U_p^(2)
# ---------------------------------------------------------------------------

def verify_chebyshev_and_u2_tail(cert: dict, base: list[int], ps_ge37: list[int]) -> F:
    """Prove p_j - 1 > 13 j for all j > pi(10^7) from first principles and
    derive an exact rational upper bound on U_{>10^7}^(2)."""
    require(cert["P_1"] == 10 ** 7 and cert["P_R"] == 239999, "unexpected horizons")
    require(base == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31], "unexpected P0")
    require(cert["p0"] == 37 and cert["delta_scale"] == 10 ** 6, "unexpected schedule params")
    total_primes = len(base) + len(ps_ge37)
    require(total_primes == 664579 and cert["pi_P1"] == 664579, "pi(10^7) mismatch")

    bit_sum = sum(p.bit_length() - 1 for p in base) + sum(p.bit_length() - 1 for p in ps_ge37)
    require(bit_sum == 14094680, "prime bit-length checksum mismatch")

    # Elementary Chebyshev weights (period 30)
    for j in range(30):
        v = j - j // 2 - j // 3 - j // 5 + j // 30
        require(v >= 0 and (not (1 <= j <= 5) or v == 1), "Chebyshev weights check")

    def log_interval(n: int) -> tuple[F, F]:
        x = F(n - 1, n + 1)
        x2 = x * x
        term = x
        acc = F(0)
        for idx in range(1, 122, 2):
            acc += F(2, idx) * term
            term *= x2
        rem = F(2, 123) * term / (F(1) - x2)
        return acc, acc + rem

    l2, u2_l = log_interval(2)
    l3, u3_l = log_interval(3)
    l5, u5_l = log_interval(5)
    require(l2 > F(693, 1000) and u2_l < F(7, 10) and l2 + l3 > F(1), "log bounds")
    require(u2_l / F(2) + u3_l / F(3) + u5_l / F(5) - (l2 + l3 + l5) / F(30) < F(923, 1000), "Chebyshev constant")
    require(F(14094680) * l2 > F(146, 10) * F(total_primes) and F(23) * l2 > F(146, 10), "theta slope")
    require(F(6, 5) * F(923, 1000) + F(5 * 18 * 18, 10 ** 7) < F(111, 100), "theta upper bound")
    require(F(146, 10) / F(111, 100) > F(13) + F(1, total_primes), "p_j - 1 > 13 j failed")

    # Exact rational telescoping upper bound on U_{>10^7}^(2):
    #   c_tail = 1 / (1 - delta_tail), and for all i >= k0 = pi(10^7) + 1:
    #   c_tail * (3 p_i - 1) / (p_i - 1)^2 < (c_tail / 13) * (3 + 2 / P_1) / i <= (12/25) / i,
    #   and (1 + 12/(25 i))^2 < (i + 1) / i for all i >= 6, so the product <= sqrt(j / k0).
    #   Sum_{j >= k0} j^(-3/2) < 2 / sqrt(k0 - 1), yielding:
    #   U_{>10^7}^(2) < c_tail / (2 * delta_tail * 169 * pi(10^7)).
    d_tail = F(cert["delta_tail_num"], cert["delta_tail_den"])
    require(F(0) < d_tail < F(1), "delta_tail domain")
    c_tail = F(1) / (F(1) - d_tail)
    alpha_bound = (c_tail / F(13)) * (F(3) + F(2, cert["P_1"]))
    require(alpha_bound <= F(12, 25), "quadratic tail growth exponent > 12/25")
    require(25 * total_primes > 144, "square comparison threshold")
    u2_tail_bound = c_tail / (F(2) * d_tail * F(169) * F(total_primes))
    require(u2_tail_bound < F(1, 50000000), "u2 tail bound exceeds 2e-8")
    return u2_tail_bound


def validate_distortion_param(p: int, a: int, b: int) -> None:
    require(0 < a < b and (b - a) * p > b, f"invalid distortion parameter at p={p}: a={a}, b={b}")


def build_schedule_and_u2(cert: dict) -> tuple[dict[int, tuple[int, int]], list[tuple[int, int, int]], dict[int, F], list[int], F]:
    base = cert["P0"]
    limit = cert["P_1"]
    half = limit // 2
    sieve = bytearray(b"\x01") * half
    sieve[0] = 0
    for i in range(1, int_isqrt(limit) // 2 + 1):
        if sieve[i]:
            p = 2 * i + 1
            start_idx = (p * p) // 2
            sieve[start_idx::p] = bytes((half - 1 - start_idx) // p + 1)

    ps_ge37 = [2 * i + 1 for i in range(18, half) if sieve[i]]
    require(ps_ge37[0] == 37, "first prime >= 37 mismatch")
    del sieve

    u2_tail_bound = verify_chebyshev_and_u2_tail(cert, base, ps_ge37)

    pr = cert["P_R"]
    d_scale = cert["delta_scale"]
    deltas = cert["deltas_num"]
    m_breaks = cert["mid_breaks"]
    m_num = cert["mid_deltas_num"]
    m_den = cert["mid_deltas_den"]
    n_early = len(deltas)
    require(n_early == 21210, "deltas_num length mismatch")

    rows_early: dict[int, tuple[int, int]] = {}
    early_list: list[tuple[int, int, int]] = []
    for idx_e in range(n_early):
        p = ps_ge37[idx_e]
        a = deltas[idx_e]
        validate_distortion_param(p, a, d_scale)
        rows_early[p] = (a, d_scale)
        early_list.append((p, a, d_scale))
    require(early_list[-1][0] == pr, "P_R endpoint mismatch")

    # Validate all mid-band distortion parameters and run backward U_p^(2)
    for a_m in m_num:
        require(0 < a_m < m_den, "invalid mid distortion")
    bound = ceil_div(u2_tail_bound.numerator * FUTURE_UNIT, u2_tail_bound.denominator)
    u2: dict[int, F] = {}
    band = len(m_breaks) - 1
    for idx_p in range(len(ps_ge37) - 1, -1, -1):
        q = ps_ge37[idx_p]
        if q <= K_PARENT:
            u2[q] = F(bound, FUTURE_UNIT)
        if idx_p < n_early:
            a = deltas[idx_p]
            b = d_scale
        else:
            while band > 0 and m_breaks[band - 1] >= q:
                band -= 1
            a = m_num[band]
            b = m_den
            validate_distortion_param(q, a, b)
        den = 4 * a * (b - a) * (q - 1) * (q - 1)
        extra = b * b * FUTURE_UNIT + 4 * a * b * (3 * q - 1) * bound
        bound += ceil_div(extra, den)
    del ps_ge37
    primes_k = [p for p, _, _ in early_list if p <= K_PARENT]
    return rows_early, early_list, u2, primes_k, u2_tail_bound


# ---------------------------------------------------------------------------
# Stage 2: Exact rational Shearer weights at K = 12900
# ---------------------------------------------------------------------------

def compute_shearer(k: int, base: list[int]) -> tuple[list[F], list[F], list[F]]:
    size = 1 << len(base)
    w_sh = [F(0)] + [
        F(1, int_prod(q - 1 for i, q in enumerate(base) if b >> i & 1))
        for b in range(1, size)
    ]
    for n in range(2, k):
        mask = 0
        m = n
        for i, q in enumerate(base):
            if m % q == 0:
                mask |= 1 << i
                while m % q == 0:
                    m //= q
        if m == 1:
            w_sh[mask] -= F(1, n)
    require(min(w_sh) >= F(0), "negative Shearer activity")

    q_arr = [F(1)]
    for b in range(1, size):
        rest = b ^ (1 << (b.bit_length() - 1))
        val = q_arr[rest]
        r = rest
        while True:
            val -= w_sh[b ^ r] * q_arr[r]
            if r == 0:
                break
            r = (r - 1) & rest
        q_arr.append(val)
    require(min(q_arr) > F(0), "nonpositive Shearer survival probability")

    density = frac_prod(F(q - 1, q) for q in base)
    weights: list[F] = []
    mass = F(0)
    for t in range(size):
        u_m = (size - 1) ^ t
        val = q_arr[u_m]
        pref = F(1)
        for i, q in enumerate(base):
            if t >> i & 1:
                break
            pref *= F(q - 1, q)
            val -= (q_arr[u_m ^ (1 << i)] - q_arr[u_m]) / (pref * F(q))
        require(F(0) < val <= F(1), "Theorem 1++ weight out of (0, 1]")
        weights.append(val)
        w_supp = F(1, int_prod(q - 1 for i, q in enumerate(base) if t >> i & 1))
        mass += val * w_supp * density
    require(mass == q_arr[-1], "Theorem 1++ total-mass identity failed")

    # Verify odd-support weight identity W(T U {2}) == Q_{O \ S}
    odd_weights: list[F] = []
    for s in range(1024):
        w_s = q_arr[((size - 1) ^ 1) ^ (2 * s)]
        require(weights[2 * s + 1] == w_s, "W_{S} identity mismatch")
        odd_weights.append((weights[2 * s] + w_s) / F(2))
    return q_arr, weights, odd_weights


# ---------------------------------------------------------------------------
# Stage 3: Pure-Python Section 16 marginal lower bounds m_lo[j] (j = 0..2047)
# ---------------------------------------------------------------------------

def compute_sec16_marginal_lowers(
    early_list: list[tuple[int, int, int]],
    odd_primes: list[int],
    k_parent: int,
) -> list[int]:
    """Compute rigorous lower bounds m_lo_int[j] <= UNIT * m_j^(K=12900) for all
    nonempty odd supports S subset O in Group 1 (e=1) and Group 2 (e>=2)."""
    xs = [0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144]
    nx = len(xs)
    x_max = xs[-1]

    lu_lo = []
    lu_both = []
    for j in range(1, nx):
        h = xs[j]
        rl = []
        rh = []
        for d in (4, 3, 2):
            t = d * h
            if t >= x_max:
                rl.append((nx - 1, t, x_max))
                rh.append((True, nx - 1, t, 0, 1))
            else:
                pos = bisect_right(xs, t) - 1
                xl = xs[pos]
                xr = xs[pos + 1]
                rl.append((pos, t, xl))
                rh.append((False, pos, t, t - xl, xr - xl))
        lu_lo.append((j, h, rl[0][0], rl[0][1], rl[0][2], rl[1][0], rl[1][1], rl[1][2], rl[2][0], rl[2][1], rl[2][2]))
        lu_both.append((
            j, h,
            rl[0][0], rl[0][1], rl[0][2],
            rl[1][0], rl[1][1], rl[1][2],
            rl[2][0], rl[2][1], rl[2][2],
            rh[0][0], rh[0][1], rh[0][2], rh[0][3], rh[0][4],
            rh[1][0], rh[1][1], rh[1][2], rh[1][3], rh[1][4],
            rh[2][0], rh[2][1], rh[2][2], rh[2][3], rh[2][4],
        ))

    cutoffs = [37, 80, 180, 400, 900, 2000]
    cuts_desc = sorted(cutoffs, reverse=True)
    m_lo = [0] * nx
    m_hi = [0] * nx
    slope_hi = 0
    d2_by_cut: dict[int, list[int]] = {}
    a1_by_cut: dict[int, list[int]] = {}

    def eval_lo_arr(arr: list[int], h: int) -> int:
        if h <= 0:
            return 0
        if h >= x_max:
            return (arr[-1] * h) // x_max
        pos = bisect_right(xs, h) - 1
        return (arr[pos] * h) // xs[pos]

    def eval_mono_arr(arr: list[int], h: int) -> int:
        if h <= 0:
            return 0
        if h >= x_max:
            return arr[-1]
        pos = bisect_right(xs, h) - 1
        return arr[pos]

    def eval_hi_arr(arr: list[int], slp: int, h: int) -> int:
        if h <= 0:
            return 0
        if h >= x_max:
            return slp * h
        pos = bisect_right(xs, h) - 1
        xl = xs[pos]
        xr = xs[pos + 1]
        v_ch = arr[pos] - ((-(arr[pos + 1] - arr[pos]) * (h - xl)) // (xr - xl))
        v_ln = slp * h
        return v_ch if v_ch < v_ln else v_ln

    def step_k1_convex(arr: list[int], p: int) -> list[int]:
        pm1 = p - 1
        nxt = [0] * nx
        for j, _, p4, t4, x4, p3, t3, x3, p2, t2, x2 in lu_lo:
            s = arr[j]
            y = (pm1 * ((arr[p4] * t4) // x4)) // p
            y = (pm1 * ((arr[p3] * t3) // x3) + y) // p
            y = (pm1 * ((arr[p2] * t2) // x2) + y) // p
            diff = y - s
            nxt[j] = s + (diff // p if diff > 0 else 0)
        return nxt

    def step_k1_mono(arr: list[int], p: int) -> list[int]:
        # Pure monotonicity propagation for D^(2)(h) = A(2h) - A(h) (zero convexity assumption).
        pm1 = p - 1
        nxt = [0] * nx
        for j, _, p4, _, _, p3, _, _, p2, _, _ in lu_lo:
            s = arr[j]
            y = (pm1 * arr[p4]) // p
            y = (pm1 * arr[p3] + y) // p
            y = (pm1 * arr[p2] + y) // p
            diff = y - s
            nxt[j] = s + (diff // p if diff > 0 else 0)
        return nxt

    cut_idx = 0
    for p, a, b in reversed(early_list):
        while cut_idx < len(cuts_desc) and p < cuts_desc[cut_idx]:
            pc = cuts_desc[cut_idx]
            d2_init = [0] * nx
            for j in range(1, nx):
                v_diff = eval_lo_arr(m_lo, 2 * xs[j]) - m_hi[j]
                d2_init[j] = v_diff if v_diff > 0 else 0
            d2_by_cut[pc] = d2_init
            a1_by_cut[pc] = list(m_lo)
            cut_idx += 1
        if d2_by_cut:
            for pc in d2_by_cut:
                d2_by_cut[pc] = step_k1_mono(d2_by_cut[pc], p)
                a1_by_cut[pc] = step_k1_convex(a1_by_cut[pc], p)
        ba = b - a
        pm1 = p - 1
        p_ba = p * ba
        ba_pm1 = ba * pm1
        apm1 = a * pm1
        p54 = 5 * p - 4
        ml = m_lo
        mh = m_hi
        sh_slp = slope_hi
        nxt_lo = [0] * nx
        nxt_hi = [0] * nx
        for (
            j, h,
            p4, t4, x4, p3, t3, x3, p2, t2, x2,
            f4, q4, u4, r4, sp4,
            f3, q3, u3, r3, sp3,
            f2, q2, u2_t, r2, sp2,
        ) in lu_both:
            sl = ml[j]
            yl = (pm1 * ((ml[p4] * t4) // x4)) // p
            yl = (pm1 * ((ml[p3] * t3) // x3) + yl) // p
            yl = (pm1 * ((ml[p2] * t2) // x2) + yl) // p
            diffl = yl - sl
            if diffl < 0:
                diffl = 0
            bh_apm1 = b * h - apm1
            v2 = sl + (b * diffl) // p_ba + (S11 * bh_apm1) // ba_pm1
            if bh_apm1 < 0:
                v1 = sl + (pm1 * diffl) // (p * (pm1 - h))
                nxt_lo[j] = v2 if v2 > v1 else v1
            else:
                nxt_lo[j] = v2 if v2 > sl else sl

            sh = mh[j]
            yh = -((-sh_slp * h * p54) // pm1)
            su4 = sh_slp * u4
            if f4:
                vh4 = su4
            else:
                c4 = mh[q4] - ((-(mh[q4 + 1] - mh[q4]) * r4) // sp4)
                vh4 = c4 if c4 < su4 else su4
            yh = -((-(pm1 * vh4 + yh)) // p)
            su3 = sh_slp * u3
            if f3:
                vh3 = su3
            else:
                c3 = mh[q3] - ((-(mh[q3 + 1] - mh[q3]) * r3) // sp3)
                vh3 = c3 if c3 < su3 else su3
            yh = -((-(pm1 * vh3 + yh)) // p)
            su2 = sh_slp * u2_t
            if f2:
                vh2 = su2
            else:
                c2 = mh[q2] - ((-(mh[q2 + 1] - mh[q2]) * r2) // sp2)
                vh2 = c2 if c2 < su2 else su2
            yh = -((-(pm1 * vh2 + yh)) // p)
            diffh = yh - sh
            vh2_b = sh - ((-(b * diffh)) // p_ba) - ((-(S11 * bh_apm1)) // ba_pm1)
            if bh_apm1 < 0:
                vh1_b = sh - ((-(pm1 * diffh)) // (p * (pm1 - h)))
                vh_res = vh2_b if vh2_b > vh1_b else vh1_b
            else:
                vh_res = vh2_b
            nxt_hi[j] = vh_res if vh_res > 0 else 0
        m_lo = nxt_lo
        m_hi = nxt_hi
        slope_hi = sh_slp - ((-((sh_slp + S11) * b)) // ba_pm1)

    for j in range(1, nx):
        require(0 <= m_lo[j] <= m_hi[j] <= slope_hi * xs[j], "A_lo <= A_hi enclosure failed")

    d2_37 = [0] * nx
    for j in range(1, nx):
        v_diff = eval_lo_arr(m_lo, 2 * xs[j]) - m_hi[j]
        d2_37[j] = v_diff if v_diff > 0 else 0
    d2_by_cut[37] = d2_37
    a1_by_cut[37] = list(m_lo)

    d2_tab = {pc: [0] + [eval_mono_arr(d2_by_cut[pc], h) for h in range(1, 4097)] for pc in cutoffs}
    a1_tab = {pc: [0] + [eval_lo_arr(a1_by_cut[pc], h) for h in range(1, 4097)] for pc in cutoffs}
    lo37_tab = [0] + [eval_lo_arr(m_lo, h) for h in range(1, 4097)]
    hi37_tab = [0] + [eval_hi_arr(m_hi, slope_hi, h) for h in range(1, 4097)]

    s_m = 1 << 30
    d_reqs = [(pc, (k_parent + pc - 1) // pc) for pc in cutoffs]
    cond_g1 = [0] * 1024
    cond_g2 = [0] * 1024

    for s in range(1, 1024):
        ps_s = [odd_primes[k] for k in range(10) if s >> k & 1]
        q0 = ps_s[0]
        rest_divs = [1]
        for q in ps_s[1:]:
            rest_divs = rest_divs + [d * q for d in rest_divs]
        g1_acc = 0
        g2_acc = 0
        max_a = 10 if len(ps_s) <= 3 else 3
        q_pow = q0
        for a in range(max_a):
            pr_int = ((q0 - 1) * s_m) // q_pow if a < max_a - 1 else s_m // (q_pow // q0)
            if pr_int == 0:
                break
            q_pows = [q0 ** j for j in range(a + 2)]
            all_d = sorted(d * qp for d in rest_divs for qp in q_pows)
            n_d = len(all_d)
            best1 = 0
            for pc, dr in d_reqs:
                h0 = n_d - bisect_left(all_d, dr)
                dh = n_d - bisect_left(all_d, (dr + 1) >> 1)
                if dh > 0:
                    vc = a1_tab[pc][dh if dh <= 4096 else 4096]
                    if vc > best1:
                        best1 = vc
                if h0 > 0:
                    vc = d2_tab[pc][h0 if h0 <= 4096 else 4096]
                    if vc > best1:
                        best1 = vc
                if pc == 37 and dh > 0 and h0 + dh <= 4096:
                    vc = lo37_tab[h0 + dh] - hi37_tab[h0]
                    if vc > best1:
                        best1 = vc
            g1_acc += (pr_int * best1) >> 1
            h0_by_pc = {
                pc: (n_d - bisect_left(all_d, dr)) + (n_d - bisect_left(all_d, (dr + 1) >> 1))
                for pc, dr in d_reqs
            }
            for e in range(2, 10):
                beste = 0
                for pc, dr in d_reqs:
                    dh = n_d - bisect_left(all_d, (dr + (1 << e) - 1) >> e)
                    h0 = h0_by_pc[pc]
                    if dh > 0:
                        vc = a1_tab[pc][dh if dh <= 4096 else 4096]
                        if vc > beste:
                            beste = vc
                        if pc == 37 and h0 + dh <= 4096:
                            vc2 = lo37_tab[h0 + dh] - hi37_tab[h0]
                            if vc2 > beste:
                                beste = vc2
                    h0_by_pc[pc] = h0 + dh
                g2_acc += (pr_int * beste) >> e
            # Tail e >= 10: 2^10 = 1024 >= ceil(12900/37) = 349, so all n_d divisors qualify.
            require(1024 >= (k_parent + 36) // 37, "tail threshold")
            h0_t = h0_by_pc[37]
            v_tail = a1_tab[37][n_d if n_d <= 4096 else 4096]
            if h0_t + n_d <= 4096:
                v_t2 = lo37_tab[h0_t + n_d] - hi37_tab[h0_t]
                if v_t2 > v_tail:
                    v_tail = v_t2
            g2_acc += (pr_int * v_tail) >> 9
            q_pow *= q0
        cond_g1[s] = g1_acc
        cond_g2[s] = g2_acc

    m_lo_int = [0] * 2048
    for s in range(1, 1024):
        pr = F(1)
        for k, q in enumerate(odd_primes):
            pr *= F(1, q) if (s >> k & 1) else F(q - 1, q)
        v1 = pr * F(cond_g1[s], S11 * s_m)
        v2 = pr * F(cond_g2[s], S11 * s_m)
        m_lo_int[s] = (v1.numerator * UNIT) // v1.denominator
        m_lo_int[1024 + s] = (v2.numerator * UNIT) // v2.denominator
        require(m_lo_int[s] > 0 and m_lo_int[1024 + s] > 0, f"zero marginal lower bound at s={s}")
    return m_lo_int


def parse_label_multipliers(raw_text: str) -> list[int]:
    vals = [int(tok) for tok in raw_text.split()]
    require(len(vals) == 7168 + 10240, f"labels12900.txt length mismatch: {len(vals)}")
    mults = vals[7168:]
    require(all(0 <= v < S60 for v in mults), "label multiplier out of range")
    lam_j = [0] * 2048
    idx_e = 0
    for i in range(2048):
        for k in range(10):
            if i >> k & 1:
                continue
            lam_j[i | (1 << k)] += mults[idx_e]
            idx_e += 1
    require(idx_e == 10240, "edge count mismatch")
    return lam_j


# ---------------------------------------------------------------------------
# Stage 4: Perturbation engine (Method B + Hybrid Method A + Sec 16 penalty)
# ---------------------------------------------------------------------------

class PerturbationEngine:
    def __init__(
        self,
        base: list[int],
        rows_early: dict[int, tuple[int, int]],
        u2: dict[int, F],
        primes_k: list[int],
        q_arr: list[F],
        weights: list[F],
        odd_weights: list[F],
    ) -> None:
        self.base = base
        self.odd_primes = base[1:]
        self.size = 1 << len(base)
        self.rows_early = rows_early
        self.u2 = u2
        self.primes_k = primes_k
        self.q_arr = q_arr
        self.weights = weights
        self.odd_weights = odd_weights
        self.w_int = [(x.numerator * UNIT) // x.denominator for x in weights]
        self.ow_int = [(x.numerator * UNIT) // x.denominator for x in odd_weights]
        self.shared_pmf: dict[int, list[tuple[int, int]]] = {}
        self.h_cap_shared = 256
        self.cur_s_cache: dict[tuple[tuple[int, ...], int], dict[int, dict[int, int]]] = {}

    def precompute_shared_pmf(self, target_mps: set[int]) -> None:
        needed = sorted(p for p in target_mps if p not in self.shared_pmf)
        if not needed:
            return
        max_need = needed[-1]
        pmf_cur: dict[int, int] = {1: UNIT}
        for r in self.primes_k:
            if r in target_mps and r not in self.shared_pmf:
                self.shared_pmf[r] = list(pmf_cur.items())
            if r >= max_need:
                break
            xr, yr = self.rows_early[r]
            p1_lo = (UNIT * (r * (yr - xr) - yr)) // (r * (yr - xr))
            r_masses = []
            d = 2
            r_pow = r * r
            while d <= self.h_cap_shared:
                rm = (UNIT * yr * (r - 1)) // ((yr - xr) * r_pow)
                if rm == 0:
                    break
                r_masses.append((d, rm))
                d += 1
                r_pow *= r
            nxt: dict[int, int] = defaultdict(int)
            for hm, val in pmf_cur.items():
                v0 = (val * p1_lo) // UNIT
                if v0:
                    nxt[hm] += v0
                for d_val, rm in r_masses:
                    nhm = hm * d_val
                    if nhm <= self.h_cap_shared:
                        add = (val * rm) // UNIT
                        if add:
                            nxt[nhm] += add
            pmf_cur = nxt

    def build_pmf_mid_exact(self, mp: int, facs: dict[int, int], tau_m1: int, h_cap: int) -> list[tuple[int, int]]:
        if tau_m1 == 1 and mp in self.shared_pmf and h_cap <= self.h_cap_shared:
            return [(hm, val) for hm, val in self.shared_pmf[mp] if hm <= h_cap]
        pmf: dict[int, int] = {tau_m1: UNIT}
        for r in self.primes_k:
            if r >= mp:
                break
            sh = facs.get(r, 0)
            xr, yr = self.rows_early[r] if sh == 0 else (0, 1)
            p1_lo = (UNIT * (r * (yr - xr) - yr)) // (r * (yr - xr))
            r_masses = [(sh + 1, p1_lo)]
            d = 2
            r_pow = r * r
            while True:
                rm = (UNIT * yr * (r - 1)) // ((yr - xr) * r_pow)
                if rm == 0:
                    break
                if sh == 0 and d > h_cap:
                    break
                if sh > 0 and (tau_m1 * (sh + d)) // (sh + 1) > h_cap:
                    break
                r_masses.append((sh + d, rm))
                d += 1
                r_pow *= r
            nxt: dict[int, int] = defaultdict(int)
            for hm, val in pmf.items():
                v0 = (val * p1_lo) // UNIT
                if v0:
                    nxt[hm] += v0
                for mult_num, rm in r_masses[1:]:
                    if sh > 0:
                        require((hm * mult_num) % (sh + 1) == 0, "non-exact tau_m1 division")
                        nhm = (hm * mult_num) // (sh + 1)
                    else:
                        nhm = hm * mult_num
                    if nhm <= h_cap:
                        add = (val * rm) // UNIT
                        if add:
                            nxt[nhm] += add
            pmf = nxt
        return list(pmf.items())

    def exact_b_upper_excl(self, p: int, m_divs: list[int], h_max: int, min_mod: int, q_cut: int = 450) -> list[F]:
        bp = F(3 * p - 1, (p - 1) * (p - 1)) + F(1, p)
        u2_p = self.u2[p]
        if p >= q_cut or h_max <= 0:
            return [F(h * h) * bp * u2_p for h in range(h_max + 1)]
        k_max = min(h_max * 4, 340)
        ey_hi = UNIT
        ey2_hi = UNIT
        pmf_hi: dict[int, int] = {1: UNIT}
        v_up = [0] * (k_max + 1)
        y_max = max(
            ((self.rows_early[q][0] * q + 2 * len(m_divs) * self.rows_early[q][1]) * (q - 1))
            // (self.rows_early[q][1] * q)
            for q in self.primes_k
            if p < q <= q_cut
        )
        prev_q = p
        for q in self.primes_k:
            if q <= p:
                continue
            if q > q_cut:
                tail_u = self.u2[prev_q]
                t_num, t_den = tail_u.numerator, tail_u.denominator
                for k in range(1, k_max + 1):
                    v_up[k] += ceil_div(k * k * ey2_hi * t_num, t_den)
                break
            prev_q = q
            aq, bq = self.rows_early[q]
            ba = bq - aq
            qm1 = q - 1
            excl_q = sum(1 for d in m_divs if d * q < min_mod) + sum(1 for d in m_divs if d * p * q < min_mod)
            x_num = (aq * q + excl_q * bq) * qm1
            x_den = bq * q
            lim_1 = x_num // x_den
            require(lim_1 <= y_max, "y_max under-sized for excl_q")
            small_y = [(y, pr) for y, pr in pmf_hi.items() if y <= lim_1]
            den_ex = ba * qm1 * q
            den_quad = 4 * aq * ba * qm1 * qm1
            bq2 = bq * bq
            for k in range(1, k_max + 1):
                lim_k = x_num // (x_den * k)
                s_num = k * ey_hi * x_den - x_num * UNIT
                for y, pr in small_y:
                    if y <= lim_k:
                        s_num += pr * (x_num - x_den * k * y)
                term_ex = 0 if s_num <= 0 else ceil_div(s_num, den_ex)
                term_quad = ceil_div(k * k * ey2_hi * bq2, den_quad)
                v_up[k] += term_ex if term_ex < term_quad else term_quad
            ey_hi = ceil_div(ey_hi * (ba * qm1 + bq), ba * qm1)
            ey2_hi = ceil_div(ey2_hi * (ba * qm1 * qm1 + bq * (3 * q - 1)), ba * qm1 * qm1)
            p1_hi = ceil_div(UNIT * (q * ba - bq), q * ba)
            pd_list = []
            d = 2
            q_pow = q * q
            while d <= y_max:
                pd_hi = ceil_div(UNIT * bq * qm1, ba * q_pow)
                pd_list.append((d, pd_hi))
                if pd_hi == 1:
                    for d2 in range(d + 1, y_max + 1):
                        pd_list.append((d2, 1))
                    break
                d += 1
                q_pow *= q
            nxt: dict[int, int] = defaultdict(int)
            for y, pr in pmf_hi.items():
                nxt[y] += ceil_div(pr * p1_hi, UNIT)
                for d_val, pd_hi in pd_list:
                    yd = y * d_val
                    if yd > y_max:
                        break
                    nxt[yd] += ceil_div(pr * pd_hi, UNIT)
            pmf_hi = nxt

        b_up = [F(0)] * (h_max + 1)
        for h in range(1, h_max + 1):
            val = F(0)
            rem_d2 = bp
            d = 2
            p_pow = p * p
            while h * d <= k_max and d <= 6:
                ww = F(p - 1, p_pow)
                val += ww * F(v_up[h * d], UNIT)
                rem_d2 -= ww * F(d * d)
                d += 1
                p_pow *= p
            require(rem_d2 >= F(0), "negative residual second moment")
            val += F(h * h) * rem_d2 * u2_p
            quad_h = F(h * h) * bp * u2_p
            if quad_h < val:
                val = quad_h
            if val < b_up[h - 1]:
                val = b_up[h - 1]
            b_up[h] = val
        return b_up

    @staticmethod
    def piecewise_one_minus_sr_int(a1: F, mp: int, dp: F, cp: F, b_val: F) -> int:
        if a1 <= F(0):
            return UNIT
        a0 = a1 - F(1, mp)
        if a0 < F(0):
            a0 = F(0)
        a_star = dp if dp < F(1) - b_val else F(1) - b_val
        if a_star <= a0:
            return 0
        if a1 <= a_star:
            sr = b_val * (a1 - a0) * F(mp) / (cp * (F(1) - a1) * (F(1) - a0))
        else:
            nonlin = b_val * (a_star - a0) / ((F(1) - a_star) * (F(1) - a0))
            sr = (nonlin + cp * (a1 - a_star)) * F(mp) / cp
        if sr >= F(1):
            return 0
        om = F(1) - sr
        return (om.numerator * UNIT) // om.denominator

    def get_cur_s(self, odd_shifts: tuple[int, ...], h_cap_s: int) -> dict[int, dict[int, int]]:
        key = (odd_shifts, h_cap_s)
        if key in self.cur_s_cache:
            return self.cur_s_cache[key]
        cur_s: dict[int, dict[int, int]] = {0: {1: UNIT}}
        for k, q in enumerate(self.odd_primes):
            sh = odd_shifts[k]
            bit = 1 << k
            d0 = (sh + 1) if sh > 0 else 2
            gm_list = []
            d = d0
            q_pow = q
            while d <= h_cap_s:
                gm = (UNIT * (q - 1)) // q_pow
                if gm == 0:
                    break
                gm_list.append((d, gm))
                d += 1
                q_pow *= q
            nxt_s: dict[int, dict[int, int]] = {}
            for sm, hd in cur_s.items():
                if sh == 0:
                    nxt_s[sm] = hd
                dst: dict[int, int] = defaultdict(int)
                for h, val in hd.items():
                    for d_val, gm in gm_list:
                        nh = h * d_val
                        if nh <= h_cap_s:
                            add = (val * gm) // UNIT
                            if add:
                                dst[nh] += add
                if dst:
                    nxt_s[sm | bit] = dst
            cur_s = nxt_s
        self.cur_s_cache[key] = cur_s
        return cur_s

    def eval_non_smooth(self, n: int, min_mod: int) -> tuple[F, F, list[int]]:
        facs = factorize(n)
        mp = max(facs)
        require(mp > 31, f"eval_non_smooth called on P0-smooth modulus {n}")
        require(facs[mp] == 1, f"largest prime factor {mp} of {n} is not simple (v_{mp}={facs[mp]})")

        a, b = self.rows_early[mp]
        dp = F(a, b)
        cp = F(b, b - a)
        full = cp / F(n)
        tau_m1 = 1
        for r, e in facs.items():
            if 37 <= r < mp:
                xr, yr = self.rows_early[r]
                full *= F(yr, yr - xr)
                tau_m1 *= e + 1

        divs_m = [1]
        for q, e in facs.items():
            if q == mp:
                continue
            divs_m = [d * (q ** j) for d in divs_m for j in range(e + 1)]
        tau_m = len(divs_m)
        tau_m0 = tau_m // tau_m1
        cap_d1 = (min_mod - 1) // mp
        cap_d2 = (min_mod - 1) // (mp * mp)
        e0_2 = facs.get(2, 0)

        m0_mask = 0
        for i, q in enumerate(self.base):
            if q in facs:
                m0_mask |= 1 << i
        m0_odd = m0_mask >> 1

        pr_odd: dict[int, F] = {}
        for s in range(1024):
            if (s & m0_odd) != m0_odd:
                continue
            pr = F(1)
            for k, q in enumerate(self.odd_primes):
                if m0_odd >> k & 1:
                    continue
                pr *= F(1, q) if (s >> k & 1) else F(q - 1, q)
            pr_odd[s] = pr

        f2_g1 = F(1, 2) if e0_2 == 0 else (F(1) if e0_2 == 1 else F(0))
        f2_g2 = F(1, 4) if e0_2 == 0 else (F(1, 2) if e0_2 == 1 else F(1))

        if mp > 400:
            proper = sum(1 for d in divs_m if d * mp < min_mod)
            h_cut = int((dp + F(proper, mp)) * F(mp - 1)) + 2
            # For large primes mp > 1000, capping the saved-divisor horizon only
            # lowers the saving (strictly conservative upper bound on cost) while
            # avoiding thousands of unused om_up evaluations.
            if mp > 1000:
                h_cap_s_lim = 256
                h_cap_mid_lim = 128
                h_eval_cap = min(h_cut, 2048)
            else:
                h_cap_s_lim = 512
                h_cap_mid_lim = 256
                h_eval_cap = h_cut
            b_up = self.exact_b_upper_excl(mp, divs_m, h_eval_cap, min_mod, q_cut=450 if mp < 450 else 1)
            om_up = [0] * (h_eval_cap + 1)
            h_lim = 0
            for h in range(1, h_eval_cap + 1):
                a1 = F(h, mp - 1) - F(proper, mp)
                if a1 < F(0):
                    a1 = F(0)
                val = self.piecewise_one_minus_sr_int(a1, mp, dp, cp, b_up[h])
                om_up[h] = val
                if val > 0:
                    h_lim = h
            pmf_mid_items = self.build_pmf_mid_exact(mp, facs, tau_m1, min(h_lim, h_cap_mid_lim))
            h_cap_s = min(h_lim // tau_m1, h_cap_s_lim)
            s_mid = [0] * (h_cap_s + 1)
            for h0 in range(1, h_cap_s + 1):
                acc = 0
                for hm, mass_hm in pmf_mid_items:
                    nh = h0 * hm
                    if nh <= h_lim:
                        acc += (mass_hm * om_up[nh]) // UNIT
                s_mid[h0] = acc
            cur_s = self.get_cur_s(tuple(facs.get(q, 0) for q in self.odd_primes), h_cap_s)
            d2_list = [(e, e + 1, UNIT >> (e - e0_2 + 1)) for e in range(e0_2, 16) if (UNIT >> (e - e0_2 + 1)) > 0]
            ew_tot = F(0)
            ew_odd = F(0)
            sav_j = F(0)
            sav_o = F(0)
            dm_int = [0] * 2048
            for s, pr_s in pr_odd.items():
                if e0_2 == 0:
                    ew_tot += pr_s * (F(1, 2) * self.weights[2 * s] + F(1, 2) * self.weights[2 * s + 1])
                    ew_odd += pr_s * self.odd_weights[s]
                else:
                    ew_tot += pr_s * self.weights[2 * s + 1]
                hd = cur_s.get(s, {})
                sav0 = 0
                sav1 = 0
                sav2 = 0
                for h, mass_h in hd.items():
                    for e, d2, p2 in d2_list:
                        nh = h * d2
                        if nh <= h_cap_s:
                            sv = (mass_h * s_mid[nh]) // UNIT
                            if e == 0:
                                sav0 += sv
                            elif e == 1:
                                sav1 += sv
                            else:
                                sav2 += (sv * p2) // UNIT
                require(sav0 <= UNIT and sav1 <= UNIT, "conditional saving exceeded 1")
                if e0_2 == 0:
                    sav_j += pr_s * (
                        F(1, 2) * self.weights[2 * s] * F(sav0, UNIT)
                        + self.weights[2 * s + 1] * F((sav1 >> 2) + sav2, UNIT)
                    )
                    sav_o += pr_s * self.odd_weights[s] * F(sav0, UNIT)
                elif e0_2 == 1:
                    sav_j += pr_s * self.weights[2 * s + 1] * F((sav1 >> 1) + sav2, UNIT)
                else:
                    sav_j += pr_s * self.weights[2 * s + 1] * F(sav2, UNIT)
                if f2_g1 > F(0):
                    rem1 = UNIT - sav1
                    if rem1 > 0:
                        val_f = full * pr_s * f2_g1 * F(rem1, UNIT)
                        dm_int[s] = ceil_div(val_f.numerator * UNIT, val_f.denominator)
                if f2_g2 > F(0):
                    rem2 = ceil_div(f2_g2.numerator * UNIT, f2_g2.denominator) - sav2
                    if rem2 > 0:
                        val_f = full * pr_s * F(rem2, UNIT)
                        dm_int[1024 + s] = ceil_div(val_f.numerator * UNIT, val_f.denominator)
            return full * (ew_tot - sav_j), (F(0) if e0_2 > 0 else full * (ew_odd - sav_o)), dm_int

        # Hybrid P_0-exact excluded-divisor DP for mp <= 400
        h_lim = min(max(int((dp + F(tau_m, mp)) * F(mp - 1)) + 50, 70), 160)
        b_up = self.exact_b_upper_excl(mp, divs_m, h_lim, min_mod, q_cut=450)
        h0_lim = h_lim // tau_m1
        small_divs_m = [d for d in divs_m if d <= cap_d1]
        p0_base_f = F(1, 2)
        for q in self.odd_primes:
            p0_base_f *= F(q - 1, q)
        p0_base_int = (p0_base_f.numerator * UNIT) // p0_base_f.denominator
        p0_states: list[tuple[int, int, int, int, int, int]] = []

        def dfs_p0(idx: int, mask: int, v2_cur: int, pr_int: int, divs: list[int], tau0: int) -> None:
            if pr_int == 0:
                return
            e1 = sum(1 for d in divs if d <= cap_d1)
            e2 = sum(1 for d in divs if d <= cap_d2)
            p0_states.append((mask >> 1, v2_cur, pr_int, tau0, e1, e2))
            for j in range(idx, 11):
                q = self.base[j]
                s_q = facs.get(q, 0)
                nmask = mask | (1 << j)
                q_s = q ** s_q
                q_s1 = q_s * q
                base_ds = None
                t_exp = 1
                q_pow = q
                while True:
                    num_t = tau0 * (s_q + 1 + t_exp)
                    require(num_t % (s_q + 1) == 0, "non-exact tau0 division")
                    ntau0 = num_t // (s_q + 1)
                    if ntau0 > h0_lim:
                        break
                    npr = pr_int // q_pow
                    if npr == 0:
                        break
                    if base_ds is None:
                        base_ds = [d for d in divs if d % q_s == 0 and d % q_s1 != 0]
                    extra_ds = [
                        d * (q ** ea)
                        for ea in range(1, t_exp + 1)
                        for d in base_ds
                        if d * (q ** ea) <= cap_d1
                    ]
                    nv2 = (v2_cur + t_exp) if j == 0 else v2_cur
                    dfs_p0(j + 1, nmask, nv2, npr, divs + extra_ds, ntau0)
                    t_exp += 1
                    q_pow *= q

        dfs_p0(0, m0_mask, e0_2, p0_base_int, small_divs_m, tau_m0)
        pmf_mid_items = self.build_pmf_mid_exact(mp, facs, tau_m1, h_lim // tau_m0)

        sav_cache: dict[tuple[int, int, int], int] = {}

        def get_sav_int(tau0_val: int, e1: int, e2: int) -> int:
            key = (tau0_val, e1, e2)
            if key in sav_cache:
                return sav_cache[key]
            acc = 0
            for hm, mass_hm in pmf_mid_items:
                nh = tau0_val * hm
                if nh > h_lim:
                    continue
                a1 = F(nh, mp - 1) - F(e1, mp) - F(e2, mp * mp)
                if a1 < F(0):
                    a1 = F(0)
                om = self.piecewise_one_minus_sr_int(a1, mp, dp, cp, b_up[nh])
                if om > 0:
                    acc += (mass_hm * om) // UNIT
            sav_cache[key] = acc
            return acc

        ew_tot = F(0)
        ew_odd = F(0)
        for s, pr_s in pr_odd.items():
            if e0_2 == 0:
                ew_tot += pr_s * (F(1, 2) * self.weights[2 * s] + F(1, 2) * self.weights[2 * s + 1])
                ew_odd += pr_s * self.odd_weights[s]
            else:
                ew_tot += pr_s * self.weights[2 * s + 1]

        sav_j_int = 0
        sav_o_int = 0
        sav_g1_int: dict[int, int] = defaultdict(int)
        sav_g2_int: dict[int, int] = defaultdict(int)
        for s, v2_cur, pr_int, tau0_val, e1, e2 in p0_states:
            sv = get_sav_int(tau0_val, e1, e2)
            if sv == 0:
                continue
            ps = (pr_int * sv) // UNIT
            if v2_cur == 0:
                sav_j_int += (ps * self.w_int[2 * s]) // UNIT
                sav_o_int += ((ps * 2) * self.ow_int[s]) // UNIT
            else:
                sav_j_int += (ps * self.w_int[2 * s + 1]) // UNIT
                if v2_cur == 1:
                    sav_g1_int[s] += ps * 2
                else:
                    sav_g2_int[s] += ps

        dm_int = [0] * 2048
        for s, pr_s in pr_odd.items():
            if f2_g1 > F(0):
                base1 = pr_s * f2_g1
                b1_int = ceil_div(base1.numerator * UNIT, base1.denominator)
                rem1 = b1_int - sav_g1_int[s]
                if rem1 > 0:
                    val_f = full * F(rem1, UNIT)
                    dm_int[s] = ceil_div(val_f.numerator * UNIT, val_f.denominator)
            if f2_g2 > F(0):
                base2 = pr_s * f2_g2
                b2_int = ceil_div(base2.numerator * UNIT, base2.denominator)
                rem2 = b2_int - sav_g2_int[s]
                if rem2 > 0:
                    val_f = full * F(rem2, UNIT)
                    dm_int[1024 + s] = ceil_div(val_f.numerator * UNIT, val_f.denominator)
        return full * (ew_tot - F(sav_j_int, UNIT)), (F(0) if e0_2 > 0 else full * (ew_odd - F(sav_o_int, UNIT))), dm_int

    def eval_smooth_method_b(self, n: int) -> F:
        facs = factorize(n)
        require(max(facs) <= 31, f"eval_smooth_method_b called on non-P0-smooth {n}")
        sm_odd = 0
        for p in facs:
            if p >= 3:
                sm_odd |= 1 << self.base.index(p)
        return self.q_arr[(self.size - 1) ^ 1 ^ sm_odd] / F(n)


def evaluate_range(
    engine: PerturbationEngine,
    moduli: list[int],
    min_mod: int,
    m_lo_int: list[int],
    lam_j: list[int],
    gap_hi: F,
    credit_lab_lo: F,
    r_star_hi: F,
    c_room_lo: F,
    credit_d4_lo: F | None = None,
) -> dict:
    seen_mps: set[int] = set()
    target_mps: set[int] = set()
    for n in moduli:
        facs = factorize(n)
        mp = max(facs)
        if mp > 31:
            require(facs[mp] == 1, f"non-simple largest prime {mp} dividing {n}")
            require(mp not in seen_mps, f"duplicate largest prime {mp} at modulus {n}")
            seen_mps.add(mp)
            target_mps.add(mp)
    engine.precompute_shared_pmf(target_mps)

    cum_g = F(0)
    cum_jo = F(0)
    cum_dm_int = [0] * 2048
    per_mod: list[dict] = []

    for n in moduli:
        facs = factorize(n)
        mp = max(facs)
        if mp <= 31:
            cj = engine.eval_smooth_method_b(n)
            cjo = F(0)
            dm_n = None
            method = "method_b_smooth_defect"
        else:
            cj, cjo, dm_n = engine.eval_non_smooth(n, min_mod)
            method = "method_a_high_mp" if mp > 400 else "method_a_hybrid_p0_dp"
        cum_g += cj
        cum_jo += cjo
        if dm_n is not None:
            for j in range(2048):
                if dm_n[j]:
                    cum_dm_int[j] += dm_n[j]
        per_mod.append({
            "n": n,
            "mp": mp,
            "factors": {str(k): v for k, v in sorted(facs.items())},
            "method": method,
            "cost_g_num": cj.numerator,
            "cost_g_den": cj.denominator,
            "cost_g_upper_1e15": ceil_div(cj.numerator * 10 ** 15, cj.denominator),
            "cost_jodd_num": cjo.numerator,
            "cost_jodd_den": cjo.denominator,
        })

    # Exact Section 16 monotonicity perturbation penalty via perfect-square bound:
    # For u = dm / m_lo and eps = dm / (m_lo + dm):
    #   max_{r in [0,1]} (4 r (1 - r) eps + 4 r^2 eps^2) = u if u <= 1 else 4 eps^2.
    d_mono_int = 0
    for j in range(2048):
        if lam_j[j] and cum_dm_int[j]:
            dm_j = cum_dm_int[j]
            mlo_j = m_lo_int[j]
            require(mlo_j > 0, f"zero m_lo_int at active label target j={j}")
            if dm_j <= mlo_j:
                fac_u = ceil_div(dm_j * UNIT, mlo_j)
            else:
                eps_u = ceil_div(dm_j * UNIT, mlo_j + dm_j)
                fac_u = ceil_div(4 * eps_u * eps_u, UNIT)
            d_mono_int += lam_j[j] * fac_u
    d_mono = F(d_mono_int, S60 * UNIT)

    tau = F(1, 16)
    delta_rank = F(4) * tau * cum_g * (r_star_hi + cum_g)
    end_lab = F(1) + gap_hi + cum_g - (credit_lab_lo - delta_rank - d_mono)
    margin_lab = F(1) - end_lab

    res = {
        "min_mod": min_mod,
        "proven_ub": min_mod - 1,
        "cum_g": cum_g,
        "cum_jo": cum_jo,
        "c_room_lo": c_room_lo,
        "delta_rank": delta_rank,
        "d_mono": d_mono,
        "end_lab": end_lab,
        "margin_lab": margin_lab,
        "cum_dm_int": cum_dm_int,
        "per_mod": per_mod,
    }
    if credit_d4_lo is not None:
        end_d4 = F(1) + gap_hi + cum_g - (credit_d4_lo - delta_rank)
        res["end_d4"] = end_d4
        res["margin_d4"] = F(1) - end_d4
    return res


# ---------------------------------------------------------------------------
# Stage 5: 11 Planted-error adversarial negative controls
# ---------------------------------------------------------------------------

def run_negative_controls(
    refs_dir: Path,
    engine: PerturbationEngine,
    m_lo_int: list[int],
    lam_j: list[int],
    gap_hi: F,
    credit_lab_lo: F,
    r_star_hi: F,
    c_room_lo: F,
    res_main: dict,
) -> list[dict]:
    results: list[dict] = []

    def expect_reject(name: str, fn) -> None:
        try:
            fn()
        except VerificationError as exc:
            results.append({"name": name, "rejected": True, "reason": str(exc)})
            return
        raise VerificationError(f"NEGATIVE CONTROL FAILED (not rejected): {name}")

    # 1. Tampered cert_90a_ub.json SHA-256
    expect_reject(
        "tamper_sha256_cert_json",
        lambda: load_verified_bytes(refs_dir / "cert_90a_ub.json", "0" * 64),
    )

    # 2. Tampered labels12900.log SHA-256
    expect_reject(
        "tamper_sha256_labels_log",
        lambda: load_verified_bytes(refs_dir / "labels12900.log", "0" * 64),
    )

    # 3. Tampered labels12900.txt SHA-256
    expect_reject(
        "tamper_sha256_labels_txt",
        lambda: load_verified_bytes(refs_dir / "labels12900.txt", "0" * 64),
    )

    # 4. Tampered 12900.log SHA-256
    expect_reject(
        "tamper_sha256_depth4_log",
        lambda: load_verified_bytes(refs_dir / "12900.log", "0" * 64),
    )

    # 5. Corrupted labels12900.txt length (missing one multiplier)
    def bad_labels_len() -> None:
        raw_txt = (refs_dir / "labels12900.txt").read_text(encoding="ascii")
        toks = raw_txt.split()[:-1]
        parse_label_multipliers(" ".join(toks))

    expect_reject("corrupted_labels_txt_length", bad_labels_len)

    # 6. Duplicate largest prime guard (synthetic pair 12865 = 5*31*83 and 83*155 = 12865, use 83*154 = 12782)
    def dup_largest_prime() -> None:
        evaluate_range(
            engine,
            [12865, 12782],  # Both have largest prime 83
            12782,
            m_lo_int,
            lam_j,
            gap_hi,
            credit_lab_lo,
            r_star_hi,
            c_room_lo,
        )

    expect_reject("duplicate_largest_prime_guard", dup_largest_prime)

    # 7. Non-simple largest prime guard (12769 = 113^2)
    def non_simple_prime() -> None:
        evaluate_range(
            engine,
            [12769],
            12769,
            m_lo_int,
            lam_j,
            gap_hi,
            credit_lab_lo,
            r_star_hi,
            c_room_lo,
        )

    expect_reject("non_simple_largest_prime_guard", non_simple_prime)

    # 8. Live tightness check at TARGET_MIN_MOD = 12864 (adding 12864 = 2^6 * 3 * 67 MUST exceed 1)
    def tightness_12864() -> None:
        cj_64, cjo_64, dm_64 = engine.eval_non_smooth(TIGHTNESS_MIN_MOD, TIGHTNESS_MIN_MOD)
        cum_g = res_main["cum_g"] + cj_64
        cum_dm = [res_main["cum_dm_int"][j] + dm_64[j] for j in range(2048)]
        d_mono_int = 0
        for j in range(2048):
            if lam_j[j] and cum_dm[j]:
                dm_j = cum_dm[j]
                mlo_j = m_lo_int[j]
                if dm_j <= mlo_j:
                    fac_u = ceil_div(dm_j * UNIT, mlo_j)
                else:
                    eps_u = ceil_div(dm_j * UNIT, mlo_j + dm_j)
                    fac_u = ceil_div(4 * eps_u * eps_u, UNIT)
                d_mono_int += lam_j[j] * fac_u
        d_mono = F(d_mono_int, S60 * UNIT)
        delta_rank = F(4) * F(1, 16) * cum_g * (r_star_hi + cum_g)
        end_64 = F(1) + gap_hi + cum_g - (credit_lab_lo - delta_rank - d_mono)
        require(end_64 < F(1), f"tightness 12864 exceeded 1 as expected: {fmt_dec(end_64, 9)}")

    expect_reject("tightness_min_mod_12864", tightness_12864)

    # 9. AST float-literal / math-import injection check
    def ast_float_inject() -> None:
        errs = audit_python_source("import math\nx = 1.5\n", "<injected>")
        require(len(errs) == 0, "; ".join(errs))

    expect_reject("ast_float_and_math_injection", ast_float_inject)

    # 10. AST assert-statement injection check
    def ast_assert_inject() -> None:
        errs = audit_python_source("assert 1 == 1\n", "<injected>")
        require(len(errs) == 0, "; ".join(errs))

    expect_reject("ast_assert_injection", ast_assert_inject)

    # 11. Corrupted distortion parameter domain check: p * (b - a) <= b at p = 37
    expect_reject(
        "corrupted_distortion_parameter",
        lambda: validate_distortion_param(37, 975000, 1000000),
    )

    return results


# ---------------------------------------------------------------------------
# Main entrypoint
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(description="Zero-float verifier for C_90 <= 12864.")
    ap.add_argument("--refs-dir", type=Path, default=Path(__file__).resolve().parent / "refs")
    ap.add_argument("--emit-cert", type=Path, default=None, help="Optional path to write certificate.json")
    args = ap.parse_args()

    t0_ns = time.monotonic_ns()

    # 0. Self-AST check (zero floats, zero math import, zero asserts)
    script_path = Path(__file__).resolve()
    verify_self_ast(script_path)

    # 1. Verify SHA-256 digests and load pinned upstream inputs
    refs_dir = args.refs_dir
    cert_bytes = load_verified_bytes(refs_dir / "cert_90a_ub.json", EXPECTED_SHA256["cert_90a_ub.json"])
    lab_log_bytes = load_verified_bytes(refs_dir / "labels12900.log", EXPECTED_SHA256["labels12900.log"])
    lab_txt_bytes = load_verified_bytes(refs_dir / "labels12900.txt", EXPECTED_SHA256["labels12900.txt"])
    d4_log_bytes = load_verified_bytes(refs_dir / "12900.log", EXPECTED_SHA256["12900.log"])

    cert = json.loads(cert_bytes)
    lab_meta = parse_labels_log(lab_log_bytes.decode("ascii"))
    d4_meta = parse_depth4_log(d4_log_bytes.decode("ascii"))
    lam_j = parse_label_multipliers(lab_txt_bytes.decode("ascii"))

    # 2. Build schedule, prove Chebyshev prime bound + U_{>10^7}^(2), compute U_p^(2)
    rows_early, early_list, u2, primes_k, u2_tail_bound = build_schedule_and_u2(cert)
    base = cert["P0"]

    # 3. Exact rational Shearer weights at K = 12900 and cross-check against Zhou logs
    q_arr, weights, odd_weights = compute_shearer(K_PARENT, base)
    q_exact = q_arr[-1]
    q_odd_exact = q_arr[-2]
    require(abs(q_exact - lab_meta["Q_lower"]) <= LOG_DEC_PAD, "Q_P mismatch vs labels12900.log")
    require(abs(q_odd_exact - lab_meta["Q_odd_lower"]) <= LOG_DEC_PAD, "Q_O mismatch vs labels12900.log")

    # Cross-check rank term R_*^2 / 16 and upper endpoint formula in pinned logs
    r_star_raw = d4_meta["R_star"]
    rank_calc = (r_star_raw * r_star_raw) / F(16)
    require(abs(rank_calc - d4_meta["rank_term"]) <= LOG_DEC_PAD, "rank term mismatch vs 12900.log")
    end_raw_calc = F(1) + lab_meta["gap_upper"] - lab_meta["credit_lab_lower"]
    require(abs(end_raw_calc - lab_meta["upper_endpoint"]) <= LOG_DEC_PAD, "upper endpoint mismatch vs labels12900.log")
    require(F(1) - lab_meta["M0_lower"] <= F(878, 1000), "eta >= 1 - M0 failed")
    require(F(878, 1000) <= F(2) * F(855, 1000), "eta <= 2 c failed")

    # Outward-padded parent quantities from pinned logs
    gap_hi = lab_meta["gap_upper"] + LOG_DEC_PAD
    credit_lab_lo = lab_meta["credit_lab_lower"] - LOG_DEC_PAD
    credit_d4_lo = d4_meta["credit_d4_lower"] - LOG_DEC_PAD
    r_star_hi = r_star_raw + LOG_DEC_PAD
    j0_plus_tail_hi = lab_meta["odd_baseline_upper"] + lab_meta["tail_upper"] + F(2) * LOG_DEC_PAD
    c_room_lo = q_exact * (F(1) - F(855, 1000)) - j0_plus_tail_hi
    require(c_room_lo > F(0), "nonpositive c_* headroom")

    # 4. Pure-Python Section 16 marginal lower bounds
    m_lo_int = compute_sec16_marginal_lowers(early_list, base[1:], K_PARENT)

    # 5. Evaluate all 35 excluded moduli [12865, 12899]
    engine = PerturbationEngine(base, rows_early, u2, primes_k, q_arr, weights, odd_weights)
    moduli_all = list(range(K_PARENT - 1, TARGET_MIN_MOD - 1, -1))
    res_main = evaluate_range(
        engine,
        moduli_all,
        TARGET_MIN_MOD,
        m_lo_int,
        lam_j,
        gap_hi,
        credit_lab_lo,
        r_star_hi,
        c_room_lo,
        credit_d4_lo=credit_d4_lo,
    )

    require(res_main["cum_jo"] <= c_room_lo, "c_*^new dropped below 0.855")
    require(res_main["end_lab"] < F(1), "Final upper endpoint failed to stay strictly below 1")

    # Independent Section-16-free Depth-4 corroboration at C_90 <= 12875
    cum_g_d4 = F(0)
    cum_jo_d4 = F(0)
    for row in res_main["per_mod"]:
        if row["n"] >= DEPTH4_CORROB_MIN_MOD:
            cum_g_d4 += F(row["cost_g_num"], row["cost_g_den"])
            cum_jo_d4 += F(row["cost_jodd_num"], row["cost_jodd_den"])
    delta_rank_d4 = F(4) * F(1, 16) * cum_g_d4 * (r_star_hi + cum_g_d4)
    end_d4_corrob = F(1) + gap_hi + cum_g_d4 - (credit_d4_lo - delta_rank_d4)
    require(cum_jo_d4 <= c_room_lo and end_d4_corrob < F(1), "Depth-4 corroboration at 12875 failed")

    # Run 11 planted-error negative controls (including live exact tightness at 12864)
    neg_results = run_negative_controls(
        refs_dir,
        engine,
        m_lo_int,
        lam_j,
        gap_hi,
        credit_lab_lo,
        r_star_hi,
        c_room_lo,
        res_main,
    )
    require(len(neg_results) == 11 and all(r["rejected"] for r in neg_results), "negative controls incomplete")

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000

    print("SELF-AST AUDIT     : PASS (0 floats, 0 banned imports, 0 raw int divs, 0 asserts)")
    print("SHA-256 PINNED REFS: PASS (4/4 exact matches)")
    print(f"CHEBYSHEV TAIL U2  : <= {fmt_dec(u2_tail_bound, 15, True)} (strictly < 2e-8)")
    print(f"SHEARER Q_P (12900): {fmt_dec(q_exact, 16, False)} (matches Zhou log <= 1e-15)")
    print(f"EXCLUDED MODULI    : {TARGET_MIN_MOD}..{K_PARENT - 1} (35 moduli: 3 Method B smooth + 32 Method A non-smooth)")
    print(f"cum_G (35 moduli)  : <= {fmt_dec(res_main['cum_g'], 15, True)}")
    print(f"cum_J_odd          : <= {fmt_dec(res_main['cum_jo'], 15, True)} <= c_room {fmt_dec(c_room_lo, 15, False)} (c_*^new >= 0.855)")
    print(f"delta_rank (tau=1/16): <= {fmt_dec(res_main['delta_rank'], 15, True)}")
    print(f"d_mono (Sec 16)    : <= {fmt_dec(res_main['d_mono'], 15, True)}")
    print(f"FINAL UPPER ENDPT  : <= {fmt_dec(res_main['end_lab'], 15, True)} < 1")
    print(f"CERTIFIED MARGIN   : >= {fmt_dec(res_main['margin_lab'], 15, False)}")
    print(f"DEPTH-4 CORROB     : C_90 <= {DEPTH4_CORROB_MIN_MOD - 1} (Sec-16-free endpoint <= {fmt_dec(end_d4_corrob, 15, True)} < 1)")
    print(f"NEGATIVE CONTROLS  : {len(neg_results)}/{len(neg_results)} REJECTED")
    print(f"WALL TIME          : {elapsed_ms} ms")
    print(f"VERIFIED THEOREM   : C_90 <= {TARGET_MIN_MOD - 1}")

    if args.emit_cert is not None:
        script_sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
        payload = {
            "constant": "C_90a",
            "theorem": f"C_90 <= {TARGET_MIN_MOD - 1}",
            "proven_upper_bound": TARGET_MIN_MOD - 1,
            "excluded_min_modulus": TARGET_MIN_MOD,
            "parent_cutoff_K": K_PARENT,
            "improvement_over_live_record": K_PARENT - TARGET_MIN_MOD,
            "verifier_file": script_path.name,
            "verifier_sha256": script_sha,
            "pinned_upstream_refs": {
                "Son2026-90a-ub": {
                    "commit": "1114c5b51b0cd78d1145a5005fed5047445457e1",
                    "file": "cert_90a_ub.json",
                    "sha256": EXPECTED_SHA256["cert_90a_ub.json"],
                },
                "Zhou2026-90a-v2": {
                    "commit": "52f907582de7ee0c6eed0a1bc4497803ee452b6e",
                    "files": {
                        "labels12900.log": EXPECTED_SHA256["labels12900.log"],
                        "labels12900.txt": EXPECTED_SHA256["labels12900.txt"],
                        "12900.log": EXPECTED_SHA256["12900.log"],
                    },
                },
            },
            "exact_rational_summary": {
                "log_decimal_pad": [LOG_DEC_PAD.numerator, LOG_DEC_PAD.denominator],
                "u2_tail_bound": [u2_tail_bound.numerator, u2_tail_bound.denominator],
                "Q_P_12900": [q_exact.numerator, q_exact.denominator],
                "Q_O_12900": [q_odd_exact.numerator, q_odd_exact.denominator],
                "gap_12900_padded_hi": [gap_hi.numerator, gap_hi.denominator],
                "credit_lab_12900_padded_lo": [credit_lab_lo.numerator, credit_lab_lo.denominator],
                "R_star_12900_padded_hi": [r_star_hi.numerator, r_star_hi.denominator],
                "c_room_lo": [c_room_lo.numerator, c_room_lo.denominator],
                "cum_G": [res_main["cum_g"].numerator, res_main["cum_g"].denominator],
                "cum_G_dec_upper": fmt_dec(res_main["cum_g"], 15, True),
                "cum_J_odd": [res_main["cum_jo"].numerator, res_main["cum_jo"].denominator],
                "cum_J_odd_dec_upper": fmt_dec(res_main["cum_jo"], 15, True),
                "delta_rank": [res_main["delta_rank"].numerator, res_main["delta_rank"].denominator],
                "delta_rank_dec_upper": fmt_dec(res_main["delta_rank"], 15, True),
                "d_mono_sec16": [res_main["d_mono"].numerator, res_main["d_mono"].denominator],
                "d_mono_sec16_dec_upper": fmt_dec(res_main["d_mono"], 15, True),
                "final_upper_endpoint": [res_main["end_lab"].numerator, res_main["end_lab"].denominator],
                "final_upper_endpoint_dec_upper": fmt_dec(res_main["end_lab"], 15, True),
                "margin": [res_main["margin_lab"].numerator, res_main["margin_lab"].denominator],
                "margin_dec_lower": fmt_dec(res_main["margin_lab"], 15, False),
            },
            "depth4_sec16_free_corroboration": {
                "proven_upper_bound": DEPTH4_CORROB_MIN_MOD - 1,
                "excluded_min_modulus": DEPTH4_CORROB_MIN_MOD,
                "cum_G": [cum_g_d4.numerator, cum_g_d4.denominator],
                "cum_J_odd": [cum_jo_d4.numerator, cum_jo_d4.denominator],
                "delta_rank": [delta_rank_d4.numerator, delta_rank_d4.denominator],
                "final_upper_endpoint": [end_d4_corrob.numerator, end_d4_corrob.denominator],
                "final_upper_endpoint_dec_upper": fmt_dec(end_d4_corrob, 15, True),
            },
            "per_modulus_bounds": res_main["per_mod"],
            "negative_controls": neg_results,
        }
        args.emit_cert.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
