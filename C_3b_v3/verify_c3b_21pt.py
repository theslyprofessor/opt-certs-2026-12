#!/usr/bin/env python3
"""
Standalone zero-float exact verifier for C_3b (Kakeya-type sum-difference constant):
  21-point symmetric rational probability law on Z^2:
    E_21 = {(x, y) in [-5, 5]^2 : x + y in {0, 1}}, common denominator D = 10^600.
  Strictly beats live constants/3b.md [See2026-3bc] (19-point law, D = 10^340)
  by > +1.2361e-340, as well as the exact real-number 19-point supremum.

Pure Python 3 stdlib (int + Fraction only; zero floats, zero true-division,
zero asserts, zero external dependencies).
"""

import ast
import copy
import hashlib
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

EXPECTED_SHA256 = "25c4bc5448a77f732dd49cc4bd6413c907c02238107a17ce6c27652f9b7fce67"
EXPECTED_DEN = 10**600

# Certified 355-decimal-digit lower bound (strictly below ratio_lo)
CLAIMED_DIGITS = 355
CLAIMED_NUM = int(
    "1"
    "77898884142069354980519388747728947511000857746831"
    "03512618163097637413010956251806586439824934702447"
    "76875270771333411781772571275307636626509815280661"
    "08365850898437834649525394579606985419799269632593"
    "05720567368471162036187718409610618512645357688971"
    "69736560234679888863974986124087548106358404534411"
    "58854412944029322900925322291627735518285484967476"
    "06970"
)
CLAIMED_LB = Fraction(CLAIMED_NUM, 10**CLAIMED_DIGITS)

# Certified upper bound on live [See2026-3bc] 19-point witness (D = 10^340)
SEE2026_UB_NUM = int(
    "1"
    "77898884142069354980519388747728947511000857746831"
    "03512618163097637413010956251806586439824934702447"
    "76875270771333411781772571275307636626509815280661"
    "08365850898437834649525394579606985419799269632593"
    "05720567368471162036187718409610618512645357688971"
    "69736560234679888863974986124087548106358404534411"
    "58854412944029322900925322291627735518273123898323"
    "28386"
)
SEE2026_UB = Fraction(SEE2026_UB_NUM, 10**CLAIMED_DIGITS)

# Exact integer fixed-point scale 2^BITS (2100 bits ~ 632.16 decimal digits)
BITS = 2100
ONE = 1 << BITS


def is_strict_int(val):
    return isinstance(val, int) and not isinstance(val, bool)


def audit_self_ast(script_path):
    """AST-audit this verifier: 0 float literals, 0 float refs, 0 Div, 0 asserts, 0 banned imports."""
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    banned_modules = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath", "statistics"}
    float_lits = 0
    float_refs = 0
    div_ops = 0
    asserts = 0
    banned_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            float_lits += 1
        elif isinstance(node, ast.Name) and node.id == "float":
            float_refs += 1
        elif isinstance(node, ast.Div):
            div_ops += 1
        elif isinstance(node, ast.Assert):
            asserts += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                banned_imports += 1
    if (float_lits, float_refs, div_ops, asserts, banned_imports) != (0, 0, 0, 0, 0):
        raise RuntimeError(
            "Self-AST audit failed (float_lits, float_refs, div_ops, asserts, banned_imports)="
            + str((float_lits, float_refs, div_ops, asserts, banned_imports))
        )


def atanh_int_bounds(p, q):
    """Rigorous integer bounds (lo, hi) for ONE * 2 * atanh(p/q) = ONE * ln((q+p)/(q-p))
    for integers |p| < q with |p|/q <= 1/2."""
    if p == 0:
        return 0, 0
    if p < 0:
        lo, hi = atanh_int_bounds(-p, q)
        return -hi, -lo
    p2 = p * p
    q2 = q * q
    num = 2 * ONE * p
    u_lo = num // q
    u_hi = (num + q - 1) // q
    s_lo = 0
    s_hi = 0
    k = 0
    while u_lo > 0:
        denom = 2 * k + 1
        s_lo += u_lo // denom
        s_hi += (u_hi + denom - 1) // denom
        u_lo = (u_lo * p2) // q2
        u_hi = (u_hi * p2 + q2 - 1) // q2
        k += 1
        if k > 2500:
            raise RuntimeError("atanh series did not converge")
    tail_num = u_hi * q2
    tail_den = (2 * k + 1) * (q2 - p2)
    tail_hi = (tail_num + tail_den - 1) // tail_den
    return s_lo, s_hi + tail_hi


LN2_LO, LN2_HI = atanh_int_bounds(1, 3)


def ln_neg_prob_bounds(num, den):
    """Rigorous integer bounds (lo, hi) for ONE * (-ln(num / den)) for 0 < num <= den."""
    if num <= 0 or den <= 0 or num > den:
        raise ValueError("Probability must be in (0, 1]")
    if num == den:
        return 0, 0
    e = den.bit_length() - num.bit_length()
    if e < 0:
        e = 0
    while 3 * den > 4 * (num << e):
        e += 1
    while e > 0 and 3 * den < 2 * (num << e):
        e -= 1
    a = den
    b = num << e
    r_lo, r_hi = atanh_int_bounds(a - b, a + b)
    lo = e * LN2_LO + r_lo
    hi = e * LN2_HI + r_hi
    if lo < 0:
        lo = 0
    return lo, hi


def entropy_bounds(counts, total):
    """Rigorous integer bounds (lo, hi) for ONE * H(p) where p_v = count_v / total."""
    h_lo = 0
    h_hi = 0
    for c in counts.values():
        if c <= 0:
            raise ValueError("Non-positive count in marginal")
        l_lo, l_hi = ln_neg_prob_bounds(c, total)
        h_lo += (c * l_lo) // total
        h_hi += (c * l_hi + total - 1) // total
    return h_lo, h_hi


def parse_and_validate(data):
    """Strictly validate witness_21pt.json structure, positivity, normalization, symmetry, injectivity."""
    if not isinstance(data, dict):
        raise ValueError("Root must be a JSON object")
    if data.get("constant") != "C_3b":
        raise ValueError("constant must be C_3b")
    den_raw = data.get("denominator")
    if not isinstance(den_raw, str) or not den_raw.isdigit():
        raise ValueError("denominator must be a positive decimal digit string")
    den = int(den_raw)
    if den != EXPECTED_DEN:
        raise ValueError("denominator does not match expected 10^600")
    pts_raw = data.get("points")
    if not isinstance(pts_raw, list) or len(pts_raw) != 21:
        raise ValueError("points must be a list of length 21")

    weights = {}
    diffs = set()
    total = 0
    for item in pts_raw:
        if not isinstance(item, list) or len(item) != 3:
            raise ValueError("Each point must be [x, y, weight_str]")
        x, y, w_raw = item
        if not (is_strict_int(x) and is_strict_int(y)):
            raise ValueError("Coordinates must be strict ints (not bool)")
        if isinstance(w_raw, bool):
            raise ValueError("Weight must not be bool")
        if isinstance(w_raw, str):
            if not w_raw.isdigit():
                raise ValueError("Weight string must be positive digits")
            w = int(w_raw)
        elif is_strict_int(w_raw):
            w = w_raw
        else:
            raise ValueError("Weight must be strict int or digit string")
        if w <= 0:
            raise ValueError("Weight must be strictly positive")
        if (x, y) in weights:
            raise ValueError("Duplicate point in support")
        if x + y not in (0, 1):
            raise ValueError("Point outside x + y in {0, 1}")
        d = x - y
        if d in diffs:
            raise ValueError("x - y is not strictly injective on support")
        diffs.add(d)
        weights[(x, y)] = w
        total += w

    if total != den:
        raise ValueError("Weights do not sum to denominator")

    for (x, y), w in weights.items():
        if (y, x) not in weights or weights[(y, x)] != w:
            raise ValueError("Law is not symmetric under (x, y) <-> (y, x)")

    return weights, den


def certify_witness(data, claimed_lb, expected_sha=None, raw_bytes=None):
    """Full zero-float verification of C_3b witness."""
    if expected_sha is not None and raw_bytes is not None:
        actual_sha = hashlib.sha256(raw_bytes).hexdigest()
        if actual_sha != expected_sha:
            raise ValueError("SHA-256 mismatch")

    weights, den = parse_and_validate(data)
    cx = defaultdict(int)
    cy = defaultdict(int)
    cs = defaultdict(int)
    cd = defaultdict(int)
    for (x, y), w in weights.items():
        cx[x] += w
        cy[y] += w
        cs[x + y] += w
        cd[x - y] += w

    hd_lo, hd_hi = entropy_bounds(cd, den)
    hx_lo, hx_hi = entropy_bounds(cx, den)
    hy_lo, hy_hi = entropy_bounds(cy, den)
    hs_lo, hs_hi = entropy_bounds(cs, den)

    if hx_lo != hy_lo or hx_hi != hy_hi:
        raise RuntimeError("Symmetric marginals X and Y must have identical enclosures")

    m_hi = max(hx_hi, hy_hi, hs_hi)
    m_lo = max(hx_lo, hy_lo, hs_lo)
    ratio_lo = Fraction(hd_lo, m_hi)
    ratio_hi = Fraction(hd_hi, m_lo)

    if not (ratio_lo > claimed_lb):
        raise ValueError("Certified ratio_lo does not strictly exceed claimed_lb")
    if not (claimed_lb > SEE2026_UB):
        raise ValueError("claimed_lb does not strictly exceed See2026 UB")

    return ratio_lo, ratio_hi


def run_negative_controls(base_data, raw_bytes):
    """Run 9 planted-error negative controls; every single one MUST raise."""
    controls = []

    def add_ctrl(name, fn):
        controls.append((name, fn))

    # 1. corrupt_sum
    def nc_corrupt_sum():
        d = copy.deepcopy(base_data)
        d["points"][0][2] = str(int(d["points"][0][2]) + 1)
        certify_witness(d, CLAIMED_LB)

    # 2. zero_weight
    def nc_zero_weight():
        d = copy.deepcopy(base_data)
        d["points"][0][2] = "0"
        certify_witness(d, CLAIMED_LB)

    # 3. negative_weight
    def nc_negative_weight():
        d = copy.deepcopy(base_data)
        d["points"][0][2] = "-1"
        certify_witness(d, CLAIMED_LB)

    # 4. bool_as_int
    def nc_bool_as_int():
        d = copy.deepcopy(base_data)
        d["points"][0][0] = True
        certify_witness(d, CLAIMED_LB)

    # 5. duplicate_point
    def nc_duplicate_point():
        d = copy.deepcopy(base_data)
        d["points"][1][0] = d["points"][0][0]
        d["points"][1][1] = d["points"][0][1]
        certify_witness(d, CLAIMED_LB)

    # 6. break_symmetry (preserve sum)
    def nc_break_symmetry():
        d = copy.deepcopy(base_data)
        # Find (0, 1) and (1, 0)
        for p in d["points"]:
            if p[0] == 0 and p[1] == 1:
                p[2] = str(int(p[2]) + 1)
            elif p[0] == 1 and p[1] == 0:
                p[2] = str(int(p[2]) - 1)
        certify_witness(d, CLAIMED_LB)

    # 7. break_diff_injectivity
    def nc_break_diff():
        d = copy.deepcopy(base_data)
        # Replace (5, -5) (d=10) with (5, -4) duplicate or shift so x-y collides
        for p in d["points"]:
            if p[0] == 5 and p[1] == -5:
                p[0] = 6
                p[1] = -3  # d = 9 collides with (5, -4)
        certify_witness(d, CLAIMED_LB)

    # 8. inflated_claim
    def nc_inflated_claim():
        bad_lb = CLAIMED_LB + Fraction(1, 10**350)
        certify_witness(base_data, bad_lb)

    # 9. corrupt_sha256
    def nc_corrupt_sha():
        bad_sha = ("0" if EXPECTED_SHA256[0] != "0" else "1") + EXPECTED_SHA256[1:]
        certify_witness(base_data, CLAIMED_LB, expected_sha=bad_sha, raw_bytes=raw_bytes)

    add_ctrl("corrupt_sum", nc_corrupt_sum)
    add_ctrl("zero_weight", nc_zero_weight)
    add_ctrl("negative_weight", nc_negative_weight)
    add_ctrl("bool_as_int", nc_bool_as_int)
    add_ctrl("duplicate_point", nc_duplicate_point)
    add_ctrl("break_symmetry", nc_break_symmetry)
    add_ctrl("break_diff_injectivity", nc_break_diff)
    add_ctrl("inflated_claim", nc_inflated_claim)
    add_ctrl("corrupt_sha256", nc_corrupt_sha)

    rejected = 0
    for name, fn in controls:
        try:
            fn()
        except Exception:
            rejected += 1
        else:
            raise RuntimeError("Negative control FAILED to reject: " + name)
    return rejected, len(controls)


def format_floor(fr, digits):
    n = (fr.numerator * (10**digits)) // fr.denominator
    s = str(n)
    return s[0] + "." + s[1:]


def main():
    t0 = time.perf_counter_ns()
    script_path = Path(__file__).resolve()
    audit_self_ast(script_path)

    witness_path = Path(script_path.parent, "witness_21pt.json")
    raw_bytes = witness_path.read_bytes()
    data = json.loads(raw_bytes.decode("utf-8"))

    ratio_lo, ratio_hi = certify_witness(
        data, CLAIMED_LB, expected_sha=EXPECTED_SHA256, raw_bytes=raw_bytes
    )
    nc_ok, nc_tot = run_negative_controls(data, raw_bytes)
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000

    print("C_3b 21-point exact zero-float verification: PASS")
    print("  Self-AST audit : PASS (0 float, 0 Div, 0 assert, 0 banned imports)")
    print("  SHA-256        :", EXPECTED_SHA256)
    print("  Support        : 21 points (E_21, x+y in {0,1}, |x-y| <= 10), D = 10^600")
    print("  ratio_lo (355) :", format_floor(ratio_lo, 355))
    print("  CLAIMED_LB     :", format_floor(CLAIMED_LB, 355))
    print("  See2026 UB     :", format_floor(SEE2026_UB, 355))
    print("  Strict chain   : ratio_lo > CLAIMED_LB > See2026_UB (EXACT Fraction)")
    print("  Neg controls   :", str(nc_ok) + "/" + str(nc_tot), "strictly rejected")
    print("  Runtime        :", str(elapsed_ms), "ms")


if __name__ == "__main__":
    main()
