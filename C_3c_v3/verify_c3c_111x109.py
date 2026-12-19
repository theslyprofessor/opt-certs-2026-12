#!/usr/bin/env python3
"""
Standalone zero-float exact verifier for C_3c (4-slope Kakeya sum-difference constant):
  Two-law 111x109 centrally symmetric difference-injective carry-free base-256 law on Z^2,
  exact common integer scale D = 10^200 (both law sums and multiplicity sum equal 10^200).
  Strictly beats live constants/3c.md [See2026-3bc] (81x79, D = 10^170) by > +4.3436e-79,
  as well as the 101x99 witness by > +7.7773e-109.

Pure Python 3 stdlib (int + Fraction only; zero floats, zero true-division,
zero asserts, zero external dependencies).
"""

import ast
import copy
import hashlib
import json
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

EXPECTED_SHA256 = "cdcbbade6d0912a21e8983c5024f6b12d5a0a1cae958dbbd4c09a2cce9fd3e18"
EXPECTED_DEN = 10**200
EXPECTED_SIZES = (111, 109)

# Certified 115-decimal-digit lower bound (strictly below ratio_lo)
CLAIMED_DIGITS = 115
CLAIMED_NUM = int(
    "1"
    "67489421130711623021689080542677732350600341673190"
    "31603696848749638563060550941141778465233565701839"
    "213552245360051"
)
CLAIMED_LB = Fraction(CLAIMED_NUM, 10**CLAIMED_DIGITS)

# Certified upper bound on live [See2026-3bc] 81x79 witness (D = 10^170)
SEE2026_UB_NUM = int(
    "1"
    "67489421130711623021689080542677732350600341673190"
    "31603696848749638563060550936798138083079674394556"
    "571189083577335"
)
SEE2026_UB = Fraction(SEE2026_UB_NUM, 10**CLAIMED_DIGITS)

# Exact integer fixed-point scale 2^BITS (460 bits ~ 138.47 decimal digits)
BITS = 460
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
        if k > 1000:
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
    """Strictly validate two-law 111x109 witness: schema, positivity, sums, central symmetry,
    x - y injectivity, and carry-free base-256 bound < 128."""
    if not isinstance(data, dict):
        raise ValueError("Root must be a JSON object")
    laws_raw = data.get("points")
    mults_raw = data.get("multiplicities")
    if not isinstance(laws_raw, list) or len(laws_raw) != 2:
        raise ValueError("points must contain exactly 2 laws")
    if not isinstance(mults_raw, list) or len(mults_raw) != 2:
        raise ValueError("multiplicities must contain exactly 2 integers")

    mults = []
    for m in mults_raw:
        if not is_strict_int(m) or m <= 0:
            raise ValueError("Multiplicity must be a strictly positive strict int")
        mults.append(m)
    if sum(mults) != EXPECTED_DEN:
        raise ValueError("Multiplicities do not sum to 10^200")

    parsed_laws = []
    max_form_abs = 0
    for idx, pts_raw in enumerate(laws_raw):
        if not isinstance(pts_raw, list) or len(pts_raw) != EXPECTED_SIZES[idx]:
            raise ValueError("Unexpected support size for law " + str(idx))
        weights = {}
        diffs = set()
        total = 0
        for item in pts_raw:
            if not isinstance(item, list) or len(item) != 3:
                raise ValueError("Each point must be [x, y, weight]")
            x, y, w = item
            if not (is_strict_int(x) and is_strict_int(y) and is_strict_int(w)):
                raise ValueError("x, y, weight must be strict ints (not bool)")
            if w <= 0:
                raise ValueError("Weight must be strictly positive")
            if (x, y) in weights:
                raise ValueError("Duplicate point in law " + str(idx))
            d = x - y
            if d in diffs:
                raise ValueError("x - y is not strictly injective in law " + str(idx))
            diffs.add(d)
            mval = max(abs(x), abs(y), abs(x + y), abs(x + 2 * y), abs(d))
            if mval >= 128:
                raise ValueError("Carry-free base-256 bound violated (max form >= 128)")
            if mval > max_form_abs:
                max_form_abs = mval
            weights[(x, y)] = w
            total += w
        if total != EXPECTED_DEN:
            raise ValueError("Weights in law " + str(idx) + " do not sum to 10^200")
        for (x, y), w in weights.items():
            if (-x, -y) not in weights or weights[(-x, -y)] != w:
                raise ValueError("Central symmetry violated in law " + str(idx))
        parsed_laws.append(weights)

    return parsed_laws, mults, max_form_abs


def certify_witness(data, claimed_lb, expected_sha=None, raw_bytes=None):
    """Full zero-float verification of C_3c two-law witness."""
    if expected_sha is not None and raw_bytes is not None:
        actual_sha = hashlib.sha256(raw_bytes).hexdigest()
        if actual_sha != expected_sha:
            raise ValueError("SHA-256 mismatch")

    parsed_laws, mults, max_form_abs = parse_and_validate(data)

    ed_lo = 0
    ed_hi = 0
    ex_lo = 0
    ex_hi = 0
    ey_lo = 0
    ey_hi = 0
    es_lo = 0
    es_hi = 0
    e2_lo = 0
    e2_hi = 0

    for weights, mi in zip(parsed_laws, mults):
        cx = defaultdict(int)
        cy = defaultdict(int)
        cs = defaultdict(int)
        c2 = defaultdict(int)
        cd = defaultdict(int)
        for (x, y), w in weights.items():
            cx[x] += w
            cy[y] += w
            cs[x + y] += w
            c2[x + 2 * y] += w
            cd[x - y] += w
        l, h = entropy_bounds(cd, EXPECTED_DEN)
        ed_lo += mi * l
        ed_hi += mi * h
        l, h = entropy_bounds(cx, EXPECTED_DEN)
        ex_lo += mi * l
        ex_hi += mi * h
        l, h = entropy_bounds(cy, EXPECTED_DEN)
        ey_lo += mi * l
        ey_hi += mi * h
        l, h = entropy_bounds(cs, EXPECTED_DEN)
        es_lo += mi * l
        es_hi += mi * h
        l, h = entropy_bounds(c2, EXPECTED_DEN)
        e2_lo += mi * l
        e2_hi += mi * h

    m_hi = max(ex_hi, ey_hi, es_hi, e2_hi)
    m_lo = max(ex_lo, ey_lo, es_lo, e2_lo)
    ratio_lo = Fraction(ed_lo, m_hi)
    ratio_hi = Fraction(ed_hi, m_lo)

    if not (ratio_lo > claimed_lb):
        raise ValueError("Certified ratio_lo does not strictly exceed claimed_lb")
    if not (claimed_lb > SEE2026_UB):
        raise ValueError("claimed_lb does not strictly exceed See2026 UB")

    return ratio_lo, ratio_hi, max_form_abs


def run_negative_controls(base_data, raw_bytes):
    """Run 8 planted-error negative controls; every single one MUST raise."""
    controls = []

    def add_ctrl(name, fn):
        controls.append((name, fn))

    # 1. inflated_claim
    def nc_inflated_claim():
        bad_lb = CLAIMED_LB + Fraction(1, 10**110)
        certify_witness(base_data, bad_lb)

    # 2. break_central_symmetry (preserve sum)
    def nc_break_symmetry():
        d = copy.deepcopy(base_data)
        for p in d["points"][0]:
            if p[0] != 0 or p[1] != 0:
                x0, y0 = p[0], p[1]
                p[2] += 1
                for q in d["points"][0]:
                    if q[0] == -x0 and q[1] == -y0:
                        q[2] -= 1
                        break
                break
        certify_witness(d, CLAIMED_LB)

    # 3. duplicate_diff
    def nc_duplicate_diff():
        d = copy.deepcopy(base_data)
        # Shift last non-origin point so x-y collides with 0
        for p in d["points"][0]:
            if p[0] != 0 or p[1] != 0:
                p[0] = 1
                p[1] = 1
                break
        certify_witness(d, CLAIMED_LB)

    # 4. break_carry_free
    def nc_break_carry_free():
        d = copy.deepcopy(base_data)
        for p in d["points"][0]:
            if p[0] == 26 and p[1] == -29:
                p[0] = 65
                p[1] = -64  # x - y = 129 >= 128
            elif p[0] == -26 and p[1] == 29:
                p[0] = -65
                p[1] = 64
        certify_witness(d, CLAIMED_LB)

    # 5. zero_weight
    def nc_zero_weight():
        d = copy.deepcopy(base_data)
        d["points"][0][0][2] = 0
        certify_witness(d, CLAIMED_LB)

    # 6. corrupt_sum
    def nc_corrupt_sum():
        d = copy.deepcopy(base_data)
        d["points"][1][0][2] += 1
        certify_witness(d, CLAIMED_LB)

    # 7. bool_as_int
    def nc_bool_as_int():
        d = copy.deepcopy(base_data)
        d["multiplicities"][0] = True
        certify_witness(d, CLAIMED_LB)

    # 8. corrupt_sha256
    def nc_corrupt_sha():
        bad_sha = ("0" if EXPECTED_SHA256[0] != "0" else "1") + EXPECTED_SHA256[1:]
        certify_witness(base_data, CLAIMED_LB, expected_sha=bad_sha, raw_bytes=raw_bytes)

    add_ctrl("inflated_claim", nc_inflated_claim)
    add_ctrl("break_central_symmetry", nc_break_symmetry)
    add_ctrl("duplicate_diff", nc_duplicate_diff)
    add_ctrl("break_carry_free", nc_break_carry_free)
    add_ctrl("zero_weight", nc_zero_weight)
    add_ctrl("corrupt_sum", nc_corrupt_sum)
    add_ctrl("bool_as_int", nc_bool_as_int)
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

    witness_path = Path(script_path.parent, "witness_z_111x109.json")
    raw_bytes = witness_path.read_bytes()
    data = json.loads(raw_bytes.decode("utf-8"))

    ratio_lo, ratio_hi, max_form_abs = certify_witness(
        data, CLAIMED_LB, expected_sha=EXPECTED_SHA256, raw_bytes=raw_bytes
    )
    nc_ok, nc_tot = run_negative_controls(data, raw_bytes)
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000

    print("C_3c 111x109 exact zero-float verification: PASS")
    print("  Self-AST audit : PASS (0 float, 0 Div, 0 assert, 0 banned imports)")
    print("  SHA-256        :", EXPECTED_SHA256)
    print("  Support        : 111x109 centrally symmetric, D = 10^200, max|form| =", max_form_abs, "< 128")
    print("  ratio_lo (115) :", format_floor(ratio_lo, 115))
    print("  CLAIMED_LB     :", format_floor(CLAIMED_LB, 115))
    print("  See2026 UB     :", format_floor(SEE2026_UB, 115))
    print("  Strict chain   : ratio_lo > CLAIMED_LB > See2026_UB (EXACT Fraction)")
    print("  Neg controls   :", str(nc_ok) + "/" + str(nc_tot), "strictly rejected")
    print("  Runtime        :", str(elapsed_ms), "ms")


if __name__ == "__main__":
    main()
