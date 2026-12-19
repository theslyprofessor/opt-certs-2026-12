#!/usr/bin/env python3
"""
Standalone zero-float pure-Python verifier for the Sidon autocorrelation upper bound:
    C_1a <= 1.502664611463058270
strictly improving the live world record [See2026-1a] (1.502664611473647731*, N = 4,194,304)
by > 1.0589e-11 on 4x fewer cells (N = 1,048,576 = 2^20 equal steps on [-1/4, 1/4]).

Zero-float Harness^2 discipline:
  - Pure Python 3 standard library only (int, fractions.Fraction, exact integer decimal NTT).
  - Zero float literals, zero float() calls, zero math imports, zero assert statements.
  - Full all-(2N-1) = 2,097,151-knot exact integer autoconvolution + direct O(N) peak check
    + polynomial identity checks + calibration + 8/8 planted-error negative controls (< 10s).
"""

import decimal
from fractions import Fraction
import hashlib
import lzma
from pathlib import Path
import struct
import sys
import time

N_CELLS = 1048576

LIVE_SEE2026 = {
    "name": "[See2026-1a]",
    "N": 4194304,
    "S": 32297799386288582920003769828638720000000000,
    "M": 186860722483687094013932040977505830708888653263573721570483869523923150379111968,
    "k": 6929335,
    "exact_num": 5839397577615221687935376280547057209652770414486678799077620922622598449347249,
    "exact_den": 3886028547573622925240915151983141356259453211340802778726400000000000000000000,
    "claimed_ub": Fraction("1.502664611473647731"),
    "min_w": 0,
}

KANG2026 = {
    "name": "[Kang2026-1a]",
    "N": 524288,
    "S": 91795866939857498164,
    "M": 12075591165117175014653223584509726,
    "k": 402606,
    "exact_num": 791385942597119181760313660834429403136,
    "exact_den": 526655074202501425277981056443328960681,
    "claimed_ub": Fraction("1.502664611739461674"),
    "min_w": 0,
}

RECORD = {
    "name": "C_1a_v1",
    "filename": "witness_c1a_n1048576.i64le.xz",
    "xz_sha256": "b7f055ec76e1082c5f0f1097028833f5fcafc493c606c6126122af5a1c7c53fd",
    "raw_sha256": "f37dc00c1f0064c3ef86a06ac4b8d25190d9b545b5f4df8cb5351a333200a608",
    "N": N_CELLS,
    "S": 183591733878633500964,
    "M": 24151182325507391135182041206480078,
    "k": 1026169,
    "ties": 1,
    "min_w": 140,
    "max_w": 71985440394908709,
    "zeros": 0,
    "exact_num": 3165543769768904770870580505015756783616,
    "exact_den": 2106620296785186499979543140015961808081,
    "claimed_ub": Fraction("1.502664611463058270"),
}


def exact_ratio(n_cells, peak_m, mass_s):
    if not (isinstance(n_cells, int) and isinstance(peak_m, int) and isinstance(mass_s, int)):
        raise TypeError("N, M, and S must be exact integers")
    if n_cells <= 0 or peak_m <= 0 or mass_s <= 0:
        raise ValueError("N, M, and S must be positive integers")
    return Fraction(2 * n_cells * peak_m, mass_s * mass_s)


def format_decimal_floor(frac, digits):
    scale = 10 ** digits
    q = (frac.numerator * scale) // frac.denominator
    return f"{q // scale}.{q % scale:0{digits}d}"


def direct_conv_at_k(weights, k):
    n_cells = len(weights)
    if not (0 <= k < 2 * n_cells - 1):
        raise ValueError("knot index k out of range [0, 2N-2]")
    lo = 0 if k < n_cells else k - n_cells + 1
    hi = k if k < n_cells else n_cells - 1
    total = 0
    for i in range(lo, hi + 1):
        total += weights[i] * weights[k - i]
    return total


def exact_autoconv_kronecker_base10(weights):
    """
    Exact all-(2N-1)-knot autoconvolution of nonnegative integer heights via
    carry-free base-10 Kronecker squaring using stdlib decimal integer NTT
    (zero floats; verified exact integer exponent and polynomial identities).
    """
    n_cells = len(weights)
    if n_cells <= 0:
        raise ValueError("weights must be non-empty")
    min_w = min(weights)
    if min_w < 0:
        raise ValueError("C_1a requires nonnegative step heights (min_w >= 0)")
    max_w = max(weights)
    mass_s = sum(weights)
    if mass_s <= 0:
        raise ValueError("total mass S must be strictly positive")

    # Every convolution entry c_k = sum_{i+j=k} w_i w_j <= max_w * sum(w) = max_w * S
    upper_coeff = mass_s * max_w
    slot_digits = len(str(upper_coeff)) + 1

    # Pack polynomial P(X) = sum_{i=0}^{N-1} w_i X^i at X = 10^slot_digits
    packed_str = "".join(f"{val:0{slot_digits}d}" for val in reversed(weights))
    ctx = decimal.Context(
        prec=2 * n_cells * slot_digits + 128,
        Emax=decimal.MAX_EMAX,
        Emin=decimal.MIN_EMIN,
    )
    x_dec = ctx.create_decimal(packed_str)
    y_dec = ctx.multiply(x_dec, x_dec)
    if y_dec.as_tuple().exponent != 0:
        raise ArithmeticError("Kronecker product is not an exact integer")
    if ctx.flags[decimal.Inexact] or ctx.flags[decimal.Rounded]:
        raise ArithmeticError("Kronecker product triggered inexact/rounded flag")

    y_str = str(y_dec)
    expected_len = (2 * n_cells - 1) * slot_digits
    if len(y_str) > expected_len:
        raise ArithmeticError("Kronecker product overflowed expected digit length")
    if len(y_str) < expected_len:
        y_str = y_str.zfill(expected_len)

    best_m = -1
    best_k = -1
    ties = 0
    sum_c = 0
    alt_c = 0
    num_knots = 2 * n_cells - 1
    for idx in range(num_knots):
        val = int(y_str[idx * slot_digits : (idx + 1) * slot_digits])
        k = num_knots - 1 - idx
        sum_c += val
        if k & 1:
            alt_c -= val
        else:
            alt_c += val
        if val > best_m:
            best_m = val
            best_k = k
            ties = 1
        elif val == best_m:
            ties += 1

    mass_alt = sum(v if (i % 2 == 0) else -v for i, v in enumerate(weights))
    if sum_c != mass_s * mass_s:
        raise ArithmeticError("polynomial identity sum(c_k) == S^2 failed")
    if alt_c != mass_alt * mass_alt:
        raise ArithmeticError("alternating identity sum((-1)^k c_k) == S_alt^2 failed")

    # Independent direct O(N) Python int check at peak and adjacent knots
    direct_peak = direct_conv_at_k(weights, best_k)
    if direct_peak != best_m:
        raise ArithmeticError("direct O(N) peak summation disagreed with Kronecker squaring")
    if best_k > 0 and direct_conv_at_k(weights, best_k - 1) > best_m:
        raise ArithmeticError("left neighbor exceeded reported maximum")
    if best_k + 1 < num_knots and direct_conv_at_k(weights, best_k + 1) > best_m:
        raise ArithmeticError("right neighbor exceeded reported maximum")

    return {
        "N": n_cells,
        "S": mass_s,
        "M": best_m,
        "k": best_k,
        "ties": ties,
        "min_w": min_w,
        "max_w": max_w,
        "zeros": weights.count(0),
    }


def verify_certificate(cert, live_ub=None):
    n_cells = cert["N"]
    mass_s = cert["S"]
    peak_m = cert["M"]
    peak_k = cert["k"]
    claimed = cert["claimed_ub"]
    min_w = cert.get("min_w", 0)

    if min_w < 0:
        raise ValueError("C_1a requires nonnegative step heights (min_w >= 0)")
    if not (0 <= peak_k < 2 * n_cells - 1):
        raise ValueError("peak knot k out of interior range [0, 2N-2]")

    ratio = exact_ratio(n_cells, peak_m, mass_s)
    if not (ratio < claimed):
        raise ArithmeticError("exact ratio 2*N*M/S^2 is not strictly below claimed upper bound")

    if "exact_num" in cert and "exact_den" in cert:
        if ratio.numerator != cert["exact_num"] or ratio.denominator != cert["exact_den"]:
            raise ArithmeticError("reduced exact fraction does not match recorded numerator/denominator")

    if live_ub is not None:
        if not (claimed < live_ub):
            raise ArithmeticError("claimed upper bound does not strictly improve live record")

    return ratio


def verify_witness_file(path):
    xz_bytes = path.read_bytes()
    xz_sha = hashlib.sha256(xz_bytes).hexdigest()
    if xz_sha != RECORD["xz_sha256"]:
        raise ValueError(f"compressed witness SHA-256 mismatch: got {xz_sha}")

    raw_bytes = lzma.decompress(xz_bytes)
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()
    if raw_sha != RECORD["raw_sha256"]:
        raise ValueError(f"decompressed witness SHA-256 mismatch: got {raw_sha}")

    if len(raw_bytes) != 8 * RECORD["N"]:
        raise ValueError(f"expected {8 * RECORD['N']} raw bytes, got {len(raw_bytes)}")

    weights = list(struct.unpack(f"<{RECORD['N']}q", raw_bytes))
    stats = exact_autoconv_kronecker_base10(weights)

    for key in ("N", "S", "M", "k", "ties", "min_w", "max_w", "zeros"):
        if stats[key] != RECORD[key]:
            raise ArithmeticError(
                f"witness stat mismatch for {key}: computed {stats[key]} != recorded {RECORD[key]}"
            )
    return stats


def run_negative_controls():
    controls = []

    def expect_fail(label, fn):
        try:
            fn()
        except Exception as exc:
            controls.append((label, type(exc).__name__, str(exc)))
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {label}")

    # NC1: Negative cell height on direct autoconvolution verifier
    expect_fail(
        "NC1_negative_height_witness",
        lambda: exact_autoconv_kronecker_base10([10, -1, 10, 10]),
    )

    # NC2: Zero total mass witness
    expect_fail(
        "NC2_zero_mass_witness",
        lambda: exact_autoconv_kronecker_base10([0, 0, 0, 0]),
    )

    # NC3: Peak knot k out of interior knot range [0, 2N-2]
    bad_k = dict(RECORD, k=2 * RECORD["N"] - 1)
    expect_fail(
        "NC3_peak_k_out_of_range",
        lambda: verify_certificate(bad_k, live_ub=LIVE_SEE2026["claimed_ub"]),
    )

    # NC4: Claimed upper bound rounded DOWN (below exact ratio)
    bad_ub_down = dict(RECORD, claimed_ub=Fraction("1.502664611463058269"))
    expect_fail(
        "NC4_claimed_ub_rounded_down",
        lambda: verify_certificate(bad_ub_down, live_ub=LIVE_SEE2026["claimed_ub"]),
    )

    # NC5: Tampered exact numerator
    bad_num = dict(RECORD, exact_num=RECORD["exact_num"] - 1)
    expect_fail(
        "NC5_tampered_exact_numerator",
        lambda: verify_certificate(bad_num, live_ub=LIVE_SEE2026["claimed_ub"]),
    )

    # NC6: Tampered peak M (understated by 1, breaking reduced fraction)
    bad_m = dict(RECORD, M=RECORD["M"] - 1)
    expect_fail(
        "NC6_understated_peak_M",
        lambda: verify_certificate(bad_m, live_ub=LIVE_SEE2026["claimed_ub"]),
    )

    # NC7: Non-improving bound (equal to live record [See2026-1a])
    bad_live = dict(RECORD, claimed_ub=LIVE_SEE2026["claimed_ub"])
    expect_fail(
        "NC7_non_improving_bound",
        lambda: verify_certificate(bad_live, live_ub=LIVE_SEE2026["claimed_ub"]),
    )

    # NC8: Small-witness mass perturbation strictly changes exact autoconvolution peak/score
    def nc8_mass_perturbation():
        base_w = [100, 50, 50, 100]
        pert_w = [100, 50, 50, 101]
        s0 = exact_autoconv_kronecker_base10(base_w)
        s1 = exact_autoconv_kronecker_base10(pert_w)
        r0 = exact_ratio(s0["N"], s0["M"], s0["S"])
        r1 = exact_ratio(s1["N"], s1["M"], s1["S"])
        if r0 != r1:
            raise ValueError("perturbed witness changed exact ratio as expected")

    expect_fail("NC8_mass_perturbation_detected", nc8_mass_perturbation)

    return controls


def main():
    t0_ns = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    witness_path = here / RECORD["filename"]

    # 1. Calibrate against live [See2026-1a] and [Kang2026-1a]
    see_ratio = verify_certificate(LIVE_SEE2026)
    kang_ratio = verify_certificate(KANG2026)

    # 2. Full-witness exact all-(2N-1)-knot verification
    verify_witness_file(witness_path)

    # 3. Exact rational certificate verification + strict improvement over live record
    rec_ratio = verify_certificate(RECORD, live_ub=LIVE_SEE2026["claimed_ub"])
    improvement_vs_see = see_ratio - rec_ratio
    if improvement_vs_see <= 0:
        raise ArithmeticError("record does not strictly improve [See2026-1a] exact ratio")

    # 4. Planted-error negative controls
    controls = run_negative_controls()

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000

    print("C_1a_UPPER_BOUND_CERTIFIED")
    print(f"  Witness file      : {witness_path.name}")
    print(f"  N (equal cells)   : {RECORD['N']} (4x fewer than [See2026-1a] N={LIVE_SEE2026['N']})")
    print(f"  Exact mass S      : {RECORD['S']}")
    print(f"  Unique peak M     : {RECORD['M']} at knot k = {RECORD['k']} (ties = {RECORD['ties']})")
    print(f"  Height range      : [{RECORD['min_w']}, {RECORD['max_w']}], zeros = {RECORD['zeros']}")
    print(f"  Exact ratio       : {rec_ratio.numerator} / {rec_ratio.denominator}")
    print(f"  Decimal (24dp)    : {format_decimal_floor(rec_ratio, 24)}...")
    print(f"  Certified UB      : {RECORD['claimed_ub']} (exact rational {RECORD['claimed_ub'].numerator}/{RECORD['claimed_ub'].denominator})")
    print(f"  Live [See2026-1a] : {format_decimal_floor(see_ratio, 24)}... (claimed {LIVE_SEE2026['claimed_ub']})")
    print(f"  [Kang2026-1a]     : {format_decimal_floor(kang_ratio, 24)}... (claimed {KANG2026['claimed_ub']})")
    print(f"  Strict gain vs See: {format_decimal_floor(improvement_vs_see, 20)}")
    print(f"  Negative controls : {len(controls)}/{len(controls)} REJECTED")
    for label, exc_name, _ in controls:
        print(f"    PASS {label} -> rejected ({exc_name})")
    print(f"  Elapsed           : {elapsed_ms} ms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
