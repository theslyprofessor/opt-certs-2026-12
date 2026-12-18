#!/usr/bin/env python3
"""
Standalone pure-stdlib zero-float exact integer verifier for the bidisc Bohr radius
upper bound C_59a:
    K_2 < 0.3028252794909875948218341940631738557256672769117227532257507837938813995943003792847868638896665989

Strictly improves [Tir2026-59a] (60 digits, ...5751) by 2.16206... * 10^-61,
extending the certified rational upper bound by 40 additional decimal digits
(100 certified decimal digits, degree 200, 20,300 nonconstant terms) AND certifying
an explicit finite Schur-class witness f_E = (E*D - N)/(E*D + N) in S_2 with
E = 10^105 at r_strict = r_bound - 10^-102 < r_bound.

Zero float literals, zero float calls, zero asserts, pure Python 3 stdlib only.
"""

from fractions import Fraction
import json
import os
import sys


def exact_isqrt(n):
    """Exact integer square root floor(sqrt(n)) using Newton's method in integers."""
    if n < 0:
        raise ValueError("negative integer square root")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def dot_gaussian(left, right):
    """Hermitian inner product <left, right> of Gaussian-integer vectors."""
    re = sum(a * c + b * d for (a, b), (c, d) in zip(left, right))
    im = sum(a * d - b * c for (a, b), (c, d) in zip(left, right))
    return (re, im)


def resolvent_step(matrix, colors, red, blue):
    """Apply U (z P_z + w P_w) numerator step in exact Gaussian integers."""
    source = [red[i] if color == 0 else blue[i] for i, color in enumerate(colors)]
    return tuple(
        (
            sum(a * c - b * d for (a, b), (c, d) in zip(row, source)),
            sum(a * d + b * c for (a, b), (c, d) in zip(row, source)),
        )
        for row in matrix
    )


def build_params(entry):
    t = Fraction(entry["t_str"])
    p, q = t.numerator, t.denominator
    c = q * q - p * p
    s = 2 * p * q
    den = p * p + q * q
    return {
        "t": t,
        "p": p,
        "q": q,
        "c": c,
        "s": s,
        "den": den,
        "matrix": (((c, 0), (0, s)), ((0, s), (c, 0))),
        "vector": ((1, 0), (1, 0)),
        "colors": (0, 1),
        "r_bound": Fraction(entry["r_bound_str"]),
        "r_strict": Fraction(entry["r_strict_str"]),
        "degree": int(entry["degree"]),
        "floor_digits": int(entry["floor_digits"]),
        "guard_bits": int(entry["guard_bits"]),
        "schur_E": 10 ** int(entry["schur_E_exp"]),
    }


def check_unitarity_and_cross_check(params, cross_deg=10):
    """
    1. Verify exact 2x2 unitarity M^* M == den^2 * I.
    2. Cross-check the 2x2 matrix state recursion against the symmetric scalar
       recurrence through degree cross_deg in exact Gaussian integers.
    """
    den = params["den"]
    c = params["c"]
    s = params["s"]
    matrix = params["matrix"]
    vector = params["vector"]
    colors = params["colors"]

    if den <= 0:
        raise ValueError("non-positive denominator")
    if len(matrix) != 2 or len(vector) != 2 or set(colors) != {0, 1}:
        raise ValueError("invalid two-state dimensions or color partition")
    norm = dot_gaussian(vector, vector)[0]
    if norm != 2:
        raise ValueError("test vector must have squared norm 2")

    den2 = den * den
    cols = list(zip(*matrix))
    for i, col_i in enumerate(cols):
        for j, col_j in enumerate(cols[: i + 1]):
            expected = (den2, 0) if i == j else (0, 0)
            if dot_gaussian(col_i, col_j) != expected:
                raise ValueError("matrix is not exactly unitary")

    if c * c + s * s != den2:
        raise ValueError("Pythagorean unitarity identity failed")

    # Cross-check scalar recurrence vs matrix state recursion for orders 1..cross_deg
    zero = ((0, 0), (0, 0))
    prev_mat = [vector]
    prev2_re = []
    prev2_im = []
    prev1_re = [0]
    prev1_im = [0]

    max_check = min(cross_deg, params["degree"])
    for n in range(1, max_check + 1):
        curr_mat = []
        curr_re = [0] * (n + 1)
        curr_im = [0] * (n + 1)
        for j in range(n + 1):
            k = n - j
            red = prev_mat[j - 1] if j else zero
            blue = prev_mat[j] if j < n else zero
            coeff = resolvent_step(matrix, colors, red, blue)
            curr_mat.append(coeff)
            mat_re, mat_im = dot_gaussian(vector, coeff)

            re_val = 0
            im_val = 0
            if n == 1:
                re_val = c
                im_val = s
            else:
                if n == 2 and j == 1:
                    re_val = -2 * den2
                s_re = 0
                s_im = 0
                if j >= 1:
                    s_re += prev1_re[j - 1]
                    s_im += prev1_im[j - 1]
                if k >= 1:
                    s_re += prev1_re[j]
                    s_im += prev1_im[j]
                re_val += c * s_re
                im_val += c * s_im
                if j >= 1 and k >= 1:
                    re_val -= den2 * prev2_re[j - 1]
                    im_val -= den2 * prev2_im[j - 1]
            curr_re[j] = re_val
            curr_im[j] = im_val

            if (re_val, im_val) != (mat_re, mat_im):
                raise ArithmeticError(
                    f"scalar/matrix recurrence mismatch at order={n}, j={j}"
                )
        # Also verify exact swap symmetry H[j, k] == H[k, j]
        for j in range(n + 1):
            if (curr_re[j], curr_im[j]) != (curr_re[n - j], curr_im[n - j]):
                raise ArithmeticError(f"swap symmetry failed at order={n}, j={j}")
        prev_mat = curr_mat
        prev2_re, prev2_im = prev1_re, prev1_im
        prev1_re, prev1_im = curr_re, curr_im


def certify_witness(params):
    """
    Certify:
    1. Exact 2x2 unitarity and scalar/matrix equivalence.
    2. Exact-integer lower bound on the truncated Herglotz majorant
       sum_{1 <= j+k <= degree} |h_{j,k}| r_strict^{j+k} > 1 + surplus / 10^floor_digits.
    3. Explicit finite Schur witness f_E = (E*D - N)/(E*D + N) in S_2 with
       ||f_E||_{1, r_strict} > 1 using the elementary Caratheodory bound |h_{j,k}| <= 2.
    """
    r_bound = params["r_bound"]
    r_strict = params["r_strict"]
    degree = params["degree"]
    floor_digits = params["floor_digits"]
    guard_bits = params["guard_bits"]
    E = params["schur_E"]

    if not (Fraction(0) < r_strict < r_bound < Fraction(31, 100)):
        raise ValueError("invalid radius ordering or range (need 0 < r_strict < r_bound < 31/100)")
    if degree < 1 or floor_digits < 1 or guard_bits < 64:
        raise ValueError("invalid degree, floor_digits, or guard_bits")
    if E <= 10:
        raise ValueError("Schur parameter E too small")

    check_unitarity_and_cross_check(params)

    c = params["c"]
    s = params["s"]
    den = params["den"]
    den2 = den * den

    r_num = r_strict.numerator
    r_den = r_strict.denominator
    scale = 10 ** floor_digits

    prev2_re = []
    prev2_im = []
    prev1_re = [0]
    prev1_im = [0]

    total = 0
    r_num_pow = 1
    q_pow = 1
    den_r_den = den * r_den

    for n in range(1, degree + 1):
        r_num_pow *= r_num
        q_pow *= den_r_den

        # Exact lower bound on p_coeff = scale * r_num_pow: p_lo * 2^sh_p <= p_coeff
        p_coeff = scale * r_num_pow
        sh_p = max(0, p_coeff.bit_length() - guard_bits)
        p_lo = p_coeff >> sh_p

        # Exact upper bound on q_pow: q_hi * 2^sh_q > q_pow
        sh_q = max(0, q_pow.bit_length() - guard_bits)
        q_hi = (q_pow >> sh_q) + 1

        p_lo_sq = p_lo * p_lo
        q_hi_sq = q_hi * q_hi

        half = n // 2
        curr_re = [0] * (half + 1)
        curr_im = [0] * (half + 1)
        m1 = n - 1
        m2 = n - 2

        for j in range(half + 1):
            k = n - j
            re_val = 0
            im_val = 0
            if n == 1:
                re_val = c
                im_val = s
            else:
                if n == 2 and j == 1:
                    re_val = -2 * den2
                s_re = 0
                s_im = 0
                if j >= 1:
                    i1 = j - 1
                    if i1 > m1 - i1:
                        i1 = m1 - i1
                    s_re += prev1_re[i1]
                    s_im += prev1_im[i1]
                if k >= 1:
                    i2 = j
                    if i2 > m1 - i2:
                        i2 = m1 - i2
                    s_re += prev1_re[i2]
                    s_im += prev1_im[i2]
                re_val += c * s_re
                im_val += c * s_im
                if j >= 1 and k >= 1:
                    i3 = j - 1
                    if i3 > m2 - i3:
                        i3 = m2 - i3
                    re_val -= den2 * prev2_re[i3]
                    im_val -= den2 * prev2_im[i3]
            curr_re[j] = re_val
            curr_im[j] = im_val

            ar = -re_val if re_val < 0 else re_val
            ai = -im_val if im_val < 0 else im_val
            sh_h = max(0, max(ar.bit_length(), ai.bit_length()) - guard_bits)
            ar_lo = ar >> sh_h
            ai_lo = ai >> sh_h
            mag_lo_sq = ar_lo * ar_lo + ai_lo * ai_lo

            net_sh = 2 * (sh_h + sh_p - sh_q)
            num_lo = mag_lo_sq * p_lo_sq
            if net_sh >= 0:
                q_val = (num_lo << net_sh) // q_hi_sq
            else:
                q_val = num_lo // (q_hi_sq << (-net_sh))

            term = exact_isqrt(q_val)
            if term * term > q_val:
                raise ArithmeticError("isqrt lower bound violation")

            if 2 * j < n:
                total += 2 * term
            else:
                total += term

        prev2_re, prev2_im = prev1_re, prev1_im
        prev1_re, prev1_im = curr_re, curr_im

    surplus = total - scale
    if surplus <= 0:
        raise ArithmeticError(f"Herglotz majorant did not exceed 1 (surplus={surplus})")

    # Explicit finite Schur-class witness f_E = (E*D - N)/(E*D + N) in S_2:
    # Since |h_{j,k}| <= 2 for all (j,k) != (0,0) and r_strict < 31/100,
    # ||h||_{1, r_strict} <= 2*r*(2-r)/(1-r)^2 < 3 (checked explicitly in rationals).
    caratheodory_ub = (
        Fraction(2) * r_strict * (Fraction(2) - r_strict)
        / ((Fraction(1) - r_strict) * (Fraction(1) - r_strict))
    )
    if caratheodory_ub >= Fraction(3):
        raise ArithmeticError("Caratheodory tail bound exceeded 3")

    # ||f_E||_{1, r_strict} - 1 >= 2/(E+1)^2 * (E*(||h||_{1,r} - 1) - 1 - 9*E/(E-2))
    # Exact integer check: E * surplus * (E - 2) > scale * (10 * E - 2)
    schur_lhs = E * surplus * (E - 2)
    schur_rhs = scale * (10 * E - 2)
    if schur_lhs <= schur_rhs:
        raise ArithmeticError("explicit finite Schur witness margin failed to exceed 0")

    return {
        "terms": (degree * (degree + 3)) // 2,
        "surplus": surplus,
        "scale": scale,
        "schur_E": E,
        "schur_margin_num": schur_lhs - schur_rhs,
    }


def run_negative_controls(witness_entry):
    base = build_params(witness_entry)
    controls = []

    # NC1: radius 1 ULP below true root at digit 100 (...65988 < rho*)
    nc1 = dict(base)
    nc1["r_bound"] = Fraction(
        "0.3028252794909875948218341940631738557256672769117227532257507837938813995943003792847868638896665988"
    )
    nc1["r_strict"] = Fraction(
        "0.302825279490987594821834194063173855725667276911722753225750783793881399594300379284786863889666598799"
    )
    controls.append(("NC1: radius below true root (...65988)", nc1))

    # NC2: corrupted non-unitary matrix entry (+1)
    nc2 = dict(base)
    m = [list(row) for row in base["matrix"]]
    m[0][0] = (m[0][0][0] + 1, m[0][0][1])
    nc2["matrix"] = tuple(tuple(row) for row in m)
    controls.append(("NC2: non-unitary matrix perturbation (+1)", nc2))

    # NC3: wrong denominator breaking M^* M = den^2 I
    nc3 = dict(base)
    nc3["den"] = base["den"] - 1
    controls.append(("NC3: corrupted denominator (den - 1)", nc3))

    # NC4: degenerate single-variable color partition
    nc4 = dict(base)
    nc4["colors"] = (0, 0)
    controls.append(("NC4: degenerate color partition (0, 0)", nc4))

    # NC5: insufficient truncation degree (degree 128 < needed for 100-digit target)
    nc5 = dict(base)
    nc5["degree"] = 128
    controls.append(("NC5: truncated degree 128 fails 100-digit bound", nc5))

    # NC6: Schur parameter E too small to dominate O(E^-2) remainder
    nc6 = dict(base)
    nc6["schur_E"] = 10 ** 50
    controls.append(("NC6: Schur parameter E=10^50 too small for finite-E margin", nc6))

    # NC7: invalid radius ordering r_strict >= r_bound
    nc7 = dict(base)
    nc7["r_strict"] = base["r_bound"]
    controls.append(("NC7: non-strict radius r_strict == r_bound", nc7))

    passed = 0
    for label, bad in controls:
        try:
            certify_witness(bad)
        except (ValueError, ArithmeticError) as exc:
            print(f"  [PASS REJECT] {label} -> {exc}")
            passed += 1
        else:
            raise RuntimeError(f"Negative control FAILED to reject: {label}")
    return passed, len(controls)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "cert_c59a_v2.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    print("=== Calibrations ===")
    for cal_entry in cert["calibrations"]:
        res = certify_witness(build_params(cal_entry))
        print(
            f"  [PASS CAL] {cal_entry['label']}: "
            f"degree={cal_entry['degree']}, terms={res['terms']}, "
            f"surplus_digits={len(str(res['surplus']))}"
        )

    print("=== Certification: C_59a 100-Digit Upper Bound ===")
    w = cert["witness"]
    params = build_params(w)
    res = certify_witness(params)

    prev_ub = Fraction(
        "0.302825279490987594821834194063173855725667276911722753225751"
    )
    if not (params["r_bound"] < prev_ub):
        raise RuntimeError("New bound does not strictly improve [Tir2026-59a]")

    print(f"  [PASS RECORD] K_2 <= r_strict < {w['r_bound_str']}")
    print(
        f"  degree={w['degree']}, terms={res['terms']}, "
        f"surplus={res['surplus']} * 10^-{w['floor_digits']}, "
        f"explicit finite Schur E=10^{w['schur_E_exp']} verified"
    )

    print("=== Planted-Error Negative Controls ===")
    p_cnt, tot = run_negative_controls(w)
    print(f"  All {p_cnt}/{tot} negative controls rejected.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
