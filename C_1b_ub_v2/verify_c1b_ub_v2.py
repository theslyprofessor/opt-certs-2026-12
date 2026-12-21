#!/usr/bin/env python3
"""
Standalone zero-float pure-Python verifier for the Erdos minimum overlap upper bound:
    C_1b <= 0.380854836288325093
strictly improving the live world record [Sun2026-1b] (0.380854836288326878*, N = 54,784)
by 1.784778e-15 on N = 219,136 = 4 * 54,784 equal steps on [-1, 1] with D = 2^53.

Zero-float Harness^2 discipline:
  - Pure Python 3 standard library only (int, fractions.Fraction, exact integer decimal NTT).
  - AST-audited: 0 float literals, 0 float() calls, 0 math imports, 0 assert statements.
  - Full all-(2N-1) = 438,271-shift exact integer cross-correlation + direct O(N) peak check
    + polynomial identity checks + calibration + 8/8 planted-error negative controls (< 1s).
"""

import ast
import decimal
from fractions import Fraction
import hashlib
import lzma
from pathlib import Path
import struct
import sys
import time

N_CELLS = 219136
D_DENOM = 1 << 53

LIVE_SUN2026 = {
    "name": "[Sun2026-1b]",
    "N": 54784,
    "D": 1 << 46,
    "M": 51658622214817212327091885893989,
    "k_S": 15482,
    "exact_num": 51658622214817212327091885893989,
    "exact_den": 135638614224420545960147242975232,
    "claimed_ub": Fraction("0.380854836288326878"),
}

PRIOR_TIR2026_V3 = {
    "name": "[Tir2026-1b-v3]",
    "N": 3506176,
    "D": 1 << 53,
    "M": 54167998630051392238556376804193069192,
    "k_T": 1264213,
    "exact_num": 6770999828756424029819547100524133649,
    "exact_den": 17778424443623249800088419431249608704,
    "claimed_ub": Fraction("0.380854886788634440"),
}

RECORD = {
    "name": "C_1b_ub_v2",
    "filename": "witness_c1b_n219136.i64le.xz",
    "xz_sha256": "0bb323bf33e7def6eb487d5ebcebcf29e1e72c3d133b58b691600746783ce2f5",
    "raw_sha256": "fbdabc2de36de44a896987e2be948242271499f9be8ee92aef5c40afc6c0a615",
    "N": N_CELLS,
    "D": D_DENOM,
    "M": 3385499465470244961797830882387828228,
    "k_T": -47600,
    "k_S": 47600,
    "ties": 1,
    "min_h": 0,
    "max_h": D_DENOM,
    "zeros": 41081,
    "ones": 670,
    "exact_num": 846374866367561240449457720596957057,
    "exact_den": 2222303055452906225011052428906201088,
    "claimed_ub": Fraction("0.380854836288325093"),
}


def verify_ast_hygiene(script_path):
    """Self-audit AST: 0 float literals, 0 float() calls, 0 math imports, 0 assert statements."""
    tree = ast.parse(script_path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError(f"AST hygiene violation: assert statement at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError(f"AST hygiene violation: float literal at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "math" or alias.name.startswith("math."):
                    raise RuntimeError(f"AST hygiene violation: math import at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module in ("math", "cmath"):
            raise RuntimeError(f"AST hygiene violation: math import at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise RuntimeError(f"AST hygiene violation: float() call at line {node.lineno}")


def exact_ratio(n_cells, denom_d, peak_m):
    if not (isinstance(n_cells, int) and isinstance(denom_d, int) and isinstance(peak_m, int)):
        raise TypeError("N, D, and M must be exact integers")
    if n_cells <= 0 or denom_d <= 0 or peak_m <= 0:
        raise ValueError("N, D, and M must be positive integers")
    return Fraction(2 * peak_m, n_cells * denom_d * denom_d)


def format_decimal_floor(frac, digits):
    scale = 10 ** digits
    q = (frac.numerator * scale) // frac.denominator
    return f"{q // scale}.{q % scale:0{digits}d}"


def direct_overlap_at_kT(heights, denom_d, k_t):
    """
    Direct O(N) integer sum T(k_T) = sum_{i} H[i] * (D - H[i - k_T])
    over valid indices 0 <= i < N and 0 <= i - k_T < N.
    """
    n_cells = len(heights)
    if not (-(n_cells - 1) <= k_t <= n_cells - 1):
        raise ValueError("shift k_T out of interior range [-(N-1), N-1]")
    lo = 0 if k_t <= 0 else k_t
    hi = (n_cells - 1 + k_t) if k_t < 0 else (n_cells - 1)
    total = 0
    for i in range(lo, hi + 1):
        total += heights[i] * (denom_d - heights[i - k_t])
    return total


def exact_xcorr_kronecker_base10(heights, denom_d):
    """
    Exact all-(2N-1)-shift integer cross-correlation via carry-free base-10
    Kronecker multiplication using stdlib decimal integer NTT.
    """
    n_cells = len(heights)
    if n_cells <= 0 or (n_cells & 1) != 0:
        raise ValueError("N must be a positive even integer")
    if not isinstance(denom_d, int) or denom_d <= 0:
        raise ValueError("D must be a positive integer")

    min_h = min(heights)
    max_h = max(heights)
    if min_h < 0:
        raise ValueError("C_1b requires step heights >= 0 (min_h < 0)")
    if max_h > denom_d:
        raise ValueError("C_1b requires step heights <= D (max_h > D)")

    mass_s = sum(heights)
    target_mass = (n_cells // 2) * denom_d
    if 2 * mass_s != n_cells * denom_d:
        raise ValueError(
            f"C_1b requires exact unit mass 2*sum(H) == N*D (got sum={mass_s}, expected {target_mass})"
        )

    rev_comp = [denom_d - heights[n_cells - 1 - j] for j in range(n_cells)]

    upper_coeff = target_mass * denom_d
    slot_digits = len(str(upper_coeff)) + 1

    p_str = "".join(f"{val:0{slot_digits}d}" for val in reversed(heights))
    q_str = "".join(f"{val:0{slot_digits}d}" for val in reversed(rev_comp))

    ctx = decimal.Context(
        prec=2 * n_cells * slot_digits + 128,
        Emax=decimal.MAX_EMAX,
        Emin=decimal.MIN_EMIN,
    )
    p_dec = ctx.create_decimal(p_str)
    q_dec = ctx.create_decimal(q_str)
    z_dec = ctx.multiply(p_dec, q_dec)
    if z_dec.as_tuple().exponent != 0:
        raise ArithmeticError("Kronecker product is not an exact integer")
    if ctx.flags[decimal.Inexact] or ctx.flags[decimal.Rounded]:
        raise ArithmeticError("Kronecker product triggered inexact/rounded flag")

    z_str = str(z_dec)
    num_knots = 2 * n_cells - 1
    expected_len = num_knots * slot_digits
    if len(z_str) > expected_len:
        raise ArithmeticError("Kronecker product overflowed expected digit length")
    if len(z_str) < expected_len:
        z_str = z_str.zfill(expected_len)

    best_m = -1
    best_m_idx = -1
    ties = 0
    sum_c = 0
    alt_c = 0
    for idx in range(num_knots):
        val = int(z_str[idx * slot_digits : (idx + 1) * slot_digits])
        m = num_knots - 1 - idx
        sum_c += val
        if m & 1:
            alt_c -= val
        else:
            alt_c += val
        if val > best_m:
            best_m = val
            best_m_idx = m
            ties = 1
        elif val == best_m:
            ties += 1

    expected_sum = mass_s * (n_cells * denom_d - mass_s)
    if sum_c != expected_sum:
        raise ArithmeticError("polynomial identity sum(c_m) == (N*D/2)^2 failed")

    alt_h = sum(v if (i % 2 == 0) else -v for i, v in enumerate(heights))
    alt_r = sum(v if (j % 2 == 0) else -v for j, v in enumerate(rev_comp))
    if alt_c != alt_h * alt_r:
        raise ArithmeticError("alternating identity sum((-1)^m c_m) == P(-1)*Q(-1) failed")

    best_kT = best_m_idx - (n_cells - 1)
    best_kS = -best_kT

    direct_peak = direct_overlap_at_kT(heights, denom_d, best_kT)
    if direct_peak != best_m:
        raise ArithmeticError("direct O(N) peak summation disagreed with Kronecker product")
    if best_kT > -(n_cells - 1) and direct_overlap_at_kT(heights, denom_d, best_kT - 1) > best_m:
        raise ArithmeticError("left neighbor shift exceeded reported maximum")
    if best_kT < (n_cells - 1) and direct_overlap_at_kT(heights, denom_d, best_kT + 1) > best_m:
        raise ArithmeticError("right neighbor shift exceeded reported maximum")

    return {
        "N": n_cells,
        "D": denom_d,
        "M": best_m,
        "k_T": best_kT,
        "k_S": best_kS,
        "ties": ties,
        "min_h": min_h,
        "max_h": max_h,
        "zeros": heights.count(0),
        "ones": heights.count(denom_d),
    }


def verify_certificate(cert, live_ub=None):
    n_cells = cert["N"]
    denom_d = cert["D"]
    peak_m = cert["M"]
    claimed = cert["claimed_ub"]

    ratio = exact_ratio(n_cells, denom_d, peak_m)
    if not (ratio < claimed):
        raise ArithmeticError("exact ratio 2*M/(N*D^2) is not strictly below claimed upper bound")

    if "exact_num" in cert and "exact_den" in cert:
        if ratio.numerator != cert["exact_num"] or ratio.denominator != cert["exact_den"]:
            raise ArithmeticError("reduced exact fraction does not match recorded numerator/denominator")

    if live_ub is not None:
        if not (claimed < live_ub):
            raise ArithmeticError("claimed upper bound does not strictly improve live record")

    return ratio


def verify_witness_file(path, expected=RECORD):
    xz_bytes = path.read_bytes()
    xz_sha = hashlib.sha256(xz_bytes).hexdigest()
    if xz_sha != expected["xz_sha256"]:
        raise ValueError(f"compressed witness SHA-256 mismatch: got {xz_sha}")

    raw_bytes = lzma.decompress(xz_bytes)
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    if raw_sha != expected["raw_sha256"]:
        raise ValueError(f"decompressed witness SHA-256 mismatch: got {raw_sha}")

    if len(raw_bytes) != 8 * expected["N"]:
        raise ValueError(f"expected {8 * expected['N']} raw bytes, got {len(raw_bytes)}")

    heights = list(struct.unpack(f"<{expected['N']}q", raw_bytes))
    stats = exact_xcorr_kronecker_base10(heights, expected["D"])

    for key in ("N", "D", "M", "k_T", "k_S", "ties", "min_h", "max_h", "zeros", "ones"):
        if stats[key] != expected[key]:
            raise ArithmeticError(
                f"witness stat mismatch for {key}: computed {stats[key]} != recorded {expected[key]}"
            )
    return stats


def run_negative_controls(witness_path):
    controls = []

    def expect_fail(label, fn):
        try:
            fn()
        except Exception as exc:
            controls.append((label, type(exc).__name__, str(exc)))
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {label}")

    expect_fail(
        "NC1_negative_height",
        lambda: exact_xcorr_kronecker_base10([-1, 6, 5, 10], 10),
    )
    expect_fail(
        "NC2_height_exceeds_D",
        lambda: exact_xcorr_kronecker_base10([11, 4, 3, 2], 10),
    )
    expect_fail(
        "NC3_mass_defect",
        lambda: exact_xcorr_kronecker_base10([5, 5, 5, 6], 10),
    )

    bad_tight = dict(RECORD)
    bad_tight["claimed_ub"] = Fraction(RECORD["exact_num"], RECORD["exact_den"]) - Fraction(1, 10 ** 25)
    expect_fail(
        "NC4_claimed_ub_too_tight",
        lambda: verify_certificate(bad_tight, live_ub=LIVE_SUN2026["claimed_ub"]),
    )

    bad_weak = dict(RECORD)
    bad_weak["claimed_ub"] = LIVE_SUN2026["claimed_ub"]
    expect_fail(
        "NC5_does_not_beat_live",
        lambda: verify_certificate(bad_weak, live_ub=LIVE_SUN2026["claimed_ub"]),
    )

    def nc6_wrong_shift():
        h_small = [10, 0, 0, 10]
        st = exact_xcorr_kronecker_base10(h_small, 10)
        wrong_val = direct_overlap_at_kT(h_small, 10, st["k_T"] + 1)
        if wrong_val != st["M"]:
            raise ArithmeticError("wrong shift does not match peak M")

    expect_fail("NC6_wrong_shift_mismatch", nc6_wrong_shift)

    bad_num = dict(RECORD)
    bad_num["exact_num"] = RECORD["exact_num"] - 1
    expect_fail(
        "NC7_fraction_tamper",
        lambda: verify_certificate(bad_num, live_ub=LIVE_SUN2026["claimed_ub"]),
    )

    bad_sha = dict(RECORD)
    bad_sha["xz_sha256"] = "0" * 64
    expect_fail(
        "NC8_corrupted_sha256",
        lambda: verify_witness_file(witness_path, expected=bad_sha),
    )

    return controls


def main():
    t0 = time.monotonic_ns()
    script_path = Path(__file__).resolve()
    verify_ast_hygiene(script_path)
    witness_path = script_path.parent / RECORD["filename"]

    print("=== C_1b Upper Bound Zero-Float Exact Verifier (v2) ===")
    print(f"[AST ] 0 float literals, 0 float() calls, 0 math imports, 0 assert statements")
    print(f"Witness file: {witness_path}")

    sun_ratio = verify_certificate(LIVE_SUN2026)
    tir_ratio = verify_certificate(PRIOR_TIR2026_V3)
    if not (sun_ratio < tir_ratio):
        raise ArithmeticError("calibration ordering failed: Sun2026 >= Tir2026-1b-v3")
    print(f"[CALIB] {LIVE_SUN2026['name']}:    exact = {format_decimal_floor(sun_ratio, 24)}... < {LIVE_SUN2026['claimed_ub']}")
    print(f"[CALIB] {PRIOR_TIR2026_V3['name']}: exact = {format_decimal_floor(tir_ratio, 24)}... < {PRIOR_TIR2026_V3['claimed_ub']}")

    stats = verify_witness_file(witness_path)
    our_ratio = verify_certificate(RECORD, live_ub=LIVE_SUN2026["claimed_ub"])
    if not (our_ratio < sun_ratio):
        raise ArithmeticError("exact ratio is not strictly below exact [Sun2026-1b] ratio")

    improvement = sun_ratio - our_ratio
    print(f"[PASS] Full {2 * stats['N'] - 1:,}-shift exact Kronecker + direct O(N) peak verified")
    print(f"       N = {stats['N']:,}, D = 2^53 = {stats['D']:,}, zeros = {stats['zeros']:,}, ones = {stats['ones']:,}")
    print(f"       M = {stats['M']}")
    print(f"       unique peak k_T = {stats['k_T']:+d} (k_S = {stats['k_S']:+d}), ties = {stats['ties']}")
    print(f"       reduced fraction = {our_ratio.numerator} / {our_ratio.denominator}")
    print(f"       exact decimal    = {format_decimal_floor(our_ratio, 24)}...")
    print(f"       claimed 18dp UB  = {RECORD['claimed_ub']}")
    print(f"       exact gain vs [Sun2026-1b] = {format_decimal_floor(improvement, 24)}...")

    controls = run_negative_controls(witness_path)
    for label, exc_name, msg in controls:
        print(f"[NC PASS] {label}: rejected ({exc_name}: {msg})")

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"\nALL CHECKS PASSED ({len(controls)}/{len(controls)} negative controls rejected, {elapsed_ms} ms).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
