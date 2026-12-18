#!/usr/bin/env python3
"""Zero-float exact rational verifier for C_70a < 1.7419 and L_sym < 0.29804.

Pure Python stdlib only. Zero float literals, zero float() calls, zero assert
statements. Runs cleanly under: python3 -W error verify_c70a_v2.py
"""

from fractions import Fraction
import json
from math import comb
from pathlib import Path
import sys


class VerificationError(RuntimeError):
    """Raised when a certificate check fails."""


def require(cond, label):
    if not cond:
        raise VerificationError(label)


def parse_frac(pair, label):
    require(
        isinstance(pair, list)
        and len(pair) == 2
        and isinstance(pair[0], int)
        and isinstance(pair[1], int)
        and not isinstance(pair[0], bool)
        and not isinstance(pair[1], bool)
        and pair[1] > 0,
        f"invalid rational encoding for {label}",
    )
    return Fraction(pair[0], pair[1])


def poly_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_add(p, q):
    n = max(len(p), len(q))
    zero = Fraction(0)
    return [
        (p[i] if i < len(p) else zero) + (q[i] if i < len(q) else zero)
        for i in range(n)
    ]


def poly_sub(p, q):
    n = max(len(p), len(q))
    zero = Fraction(0)
    return [
        (p[i] if i < len(p) else zero) - (q[i] if i < len(q) else zero)
        for i in range(n)
    ]


def poly_shift(p, x0):
    d = len(p) - 1
    out = [Fraction(0)] * (d + 1)
    for k, ck in enumerate(p):
        if ck == 0:
            continue
        for j in range(k + 1):
            out[j] += ck * comb(k, j) * (x0 ** (k - j))
    return out


def poly_scale(p, s):
    return [ck * (s ** k) for k, ck in enumerate(p)]


def bernstein_on_interval(p, left, right):
    q = poly_scale(poly_shift(p, left), right - left)
    d = len(q) - 1
    coeffs = []
    for j in range(d + 1):
        val = Fraction(0)
        for k in range(j + 1):
            val += q[k] * Fraction(comb(j, k), comb(d, k))
        coeffs.append(val)
    return coeffs


def exp_upper(x, order):
    """Exact rational upper bound on exp(x) for 0 <= x < order + 2."""
    require(x >= 0 and x < order + 2, "exp_upper domain")
    term = Fraction(1)
    total = term
    for k in range(1, order + 1):
        term = term * x / k
        total += term
    rem = (term * x / (order + 1)) / (Fraction(1) - x / (order + 2))
    return total + rem


def exp_lower(x, order):
    """Exact rational lower bound on exp(x) for x >= 0."""
    require(x >= 0 and order >= 1, "exp_lower domain")
    term = Fraction(1)
    total = term
    for k in range(1, order + 1):
        term = term * x / k
        total += term
    return total


def atan_bounds(x, terms):
    """Exact rational enclosure for atan(x) with 0 < x < 1."""
    require(x > 0 and x < 1 and terms >= 1, "atan_bounds domain")
    s = Fraction(0)
    x2 = x * x
    p = x
    for k in range(terms):
        t = p / (2 * k + 1)
        if k % 2 == 0:
            s += t
        else:
            s -= t
        p *= x2
    nxt = p / (2 * terms + 1)
    if terms % 2 == 0:
        return s, s + nxt
    return s - nxt, s


def pi_lower(terms_5, terms_239):
    """Exact rational lower bound on pi via Machin's formula."""
    lo5, _ = atan_bounds(Fraction(1, 5), terms_5)
    _, hi239 = atan_bounds(Fraction(1, 239), terms_239)
    return 16 * lo5 - 4 * hi239


def beta_naive(n, p):
    """Exact integral int_0^1 r^(n-1) (1 - r)^p dr by binomial expansion."""
    return sum(Fraction((-1) ** k * comb(p, k), n + k) for k in range(p + 1))


def build_polynomials(a0, a1, a2, c):
    """Build exact polynomials P_L(t) and P_R(t) for the 1D collapsed inequality."""
    f_poly = [a0, Fraction(0), 2 * a1, Fraction(0), 3 * a2]
    d_left = [Fraction(1), Fraction(5), Fraction(5), Fraction(1)]
    d_left_sq = poly_mul(d_left, d_left)
    r_left = poly_add(
        [Fraction(1), Fraction(5)],
        [Fraction(0), Fraction(0)] + [c * x for x in d_left],
    )
    p_left = poly_sub(poly_mul(f_poly, d_left_sq), poly_mul(r_left, r_left))

    d_right = [Fraction(1), Fraction(1)]
    d_right_sq = poly_mul(d_right, d_right)
    r_right = [Fraction(1), Fraction(0), c, c]
    p_right = poly_sub(poly_mul(f_poly, d_right_sq), poly_mul(r_right, r_right))
    return p_left, p_right


def verify_certificate(cert, beta_override=None):
    """Run all exact algebraic and rational checks on the certificate."""
    c70_target = parse_frac(cert["target_bounds"]["C_70_upper"], "C_70_upper")
    lsym_target = parse_frac(cert["target_bounds"]["L_sym_upper"], "L_sym_upper")

    tf = cert["test_function_params"]
    a0 = parse_frac(tf["a0"], "a0")
    a1 = parse_frac(tf["a1"], "a1")
    a2 = parse_frac(tf["a2"], "a2")
    c = parse_frac(tf["c"], "c")
    require(a0 >= 1 and a1 > 0 and a2 > 0 and c > 0, "positive test parameters")

    ee = cert["entropy_envelope_params"]
    v0 = parse_frac(ee["v0"], "v0")
    d0 = parse_frac(ee["d0"], "d0")
    j0 = parse_frac(ee["j0"], "j0")
    require(v0 > 0 and d0 > 0 and j0 > 0, "positive envelope parameters")

    # 1. Verify exact polynomial positivity on (0, 1] via Bernstein partition of P_L(t)/t^2.
    p_left, p_right = build_polynomials(a0, a1, a2, c)
    require(p_left[0] == 0 and p_left[1] == 0, "P_L(t) divisible by t^2")
    q_left = p_left[2:]

    parts = cert["bernstein_partition_unit_interval"]
    require(isinstance(parts, list) and len(parts) >= 1, "nonempty partition")
    prev_right = Fraction(0)
    min_bernstein = None
    for idx, seg in enumerate(parts):
        require(isinstance(seg, list) and len(seg) == 2, f"segment {idx} shape")
        left = parse_frac(seg[0], f"seg[{idx}][0]")
        right = parse_frac(seg[1], f"seg[{idx}][1]")
        require(left == prev_right and right > left, f"partition contiguous at {idx}")
        b_coeffs = bernstein_on_interval(q_left, left, right)
        seg_min = min(b_coeffs)
        require(seg_min > 0, f"Bernstein positivity failed on segment {idx}")
        if min_bernstein is None or seg_min < min_bernstein:
            min_bernstein = seg_min
        prev_right = right
    require(prev_right == Fraction(1), "partition covers [0, 1]")

    # 2. Verify exact polynomial positivity on [1, infty) via P_R(1 + s), s >= 0.
    p_right_s = poly_shift(p_right, Fraction(1))
    require(len(p_right_s) == 7, "P_R degree 6")
    r0, r1, r2 = p_right_s[0], p_right_s[1], p_right_s[2]
    require(r0 > 0 and r2 > 0, "P_R(1+s) quadratic leading/constant positive")
    disc_r = r1 * r1 - 4 * r0 * r2
    require(disc_r < 0, "P_R(1+s) quadratic block positive definite")
    for k in range(3, len(p_right_s)):
        require(p_right_s[k] > 0, f"P_R(1+s) higher coeff {k} positive")

    # 3. Verify exact quadratic envelope sqrt(v*(A0 + A1*v)) <= j0 + d0*v for all v >= 0.
    a0_env = (a0 + a1 + a2) / 2
    a1_env = a2 / 2
    # Exact cancellation of linear v-term with tangent of (1/2) log(1 + v/3) at v = v0.
    require(d0 + Fraction(1, 2) / (3 + v0) == c, "exact linear v-term cancellation")
    quad_lead = d0 * d0 - a1_env
    require(quad_lead > 0, "envelope quadratic leading coeff positive")
    quad_b = 2 * j0 * d0 - a0_env
    disc_env = quad_b * quad_b - 4 * quad_lead * j0 * j0
    require(disc_env < 0, "envelope quadratic discriminant negative")

    # 4. Verify exact rational C_70 and L_sym endpoint inequalities.
    orders = cert["taylor_orders"]
    exp_ord = orders["exp_order"]
    atan5 = orders["atan_1_5_terms"]
    atan239 = orders["atan_1_239_terms"]

    # C_70^2 <= 2*(1 + v0/3) * exp(2*j0 - v0/(3 + v0))
    prefactor_c70_sq = 2 * (Fraction(1) + v0 / 3)
    exponent_2 = 2 * j0 - v0 / (3 + v0)
    require(exponent_2 > 0, "positive C_70 exponent")
    c70_sq_upper = prefactor_c70_sq * exp_upper(exponent_2, exp_ord)
    require(c70_sq_upper < c70_target * c70_target, "C_70 endpoint inequality")

    # L_sym^2 <= (1 + v0/3) / (2*pi*e) * exp(2*j0 - v0/(3 + v0))
    #          = (1 + v0/3) / (2*pi) * exp(-(1 - exponent_2))
    neg_exp = Fraction(1) - exponent_2
    require(neg_exp > 0, "positive negative-exponent for L_sym")
    pi_lo = pi_lower(atan5, atan239)
    exp_lo = exp_lower(neg_exp, exp_ord)
    lsym_sq_upper = (Fraction(1) + v0 / 3) / (2 * pi_lo * exp_lo)
    require(lsym_sq_upper < lsym_target * lsym_target, "L_sym endpoint inequality")

    # 5. Verify 36 exact beta-moment identities supporting Section 2 weighted convex lifts.
    for n in (1, 2, 3, 7, 16, 41):
        for p in (0, 1, 2, 7, 16, 37):
            lhs = beta_naive(n + 2, p) / beta_naive(n, p)
            rhs = Fraction(n * (n + 1), (n + p + 1) * (n + p + 2))
            if beta_override is not None and (n, p) == beta_override:
                rhs += Fraction(1, 1000000)
            require(lhs == rhs, f"beta moment identity n={n}, p={p}")

    return {
        "min_bernstein": min_bernstein,
        "disc_r": disc_r,
        "disc_env": disc_env,
        "c70_sq_upper": c70_sq_upper,
        "lsym_sq_upper": lsym_sq_upper,
    }


def deep_copy_cert(cert):
    return json.loads(json.dumps(cert))


def run_negative_controls(cert):
    """Run 8 planted-error negative controls; every one must fail."""
    controls = []

    c1 = deep_copy_cert(cert)
    c1["target_bounds"]["C_70_upper"] = [17418, 10000]
    controls.append(("NC1_tighter_C70_1.7418", c1, None, "C_70 endpoint inequality"))

    c2 = deep_copy_cert(cert)
    c2["target_bounds"]["L_sym_upper"] = [29803, 100000]
    controls.append(("NC2_tighter_Lsym_0.29803", c2, None, "L_sym endpoint inequality"))

    c3 = deep_copy_cert(cert)
    c3["test_function_params"]["a1"] = [3250, 10000]
    controls.append(("NC3_decreased_a1_breaks_PL", c3, None, "Bernstein positivity failed"))

    c4 = deep_copy_cert(cert)
    c4["test_function_params"]["a1"] = [6000, 10000]
    c4["test_function_params"]["a2"] = [8300, 10000]
    controls.append(("NC4_decreased_a2_breaks_PR", c4, None, "P_R(1+s)"))

    c5 = deep_copy_cert(cert)
    c5["entropy_envelope_params"]["j0"] = [207600, 1000000]
    controls.append(("NC5_decreased_j0_breaks_disc", c5, None, "envelope quadratic discriminant"))

    c6 = deep_copy_cert(cert)
    c6["entropy_envelope_params"]["d0"] = [1350, 950]
    controls.append(("NC6_perturbed_d0_breaks_cancel", c6, None, "exact linear v-term cancellation"))

    c7 = deep_copy_cert(cert)
    c7["bernstein_partition_unit_interval"][1][0] = [4, 5]
    controls.append(("NC7_partition_gap", c7, None, "partition contiguous"))

    c8 = deep_copy_cert(cert)
    controls.append(("NC8_corrupted_beta_moment", c8, (7, 16), "beta moment identity"))

    passed = 0
    for name, mutated, beta_ov, expected_substr in controls:
        try:
            verify_certificate(mutated, beta_override=beta_ov)
        except VerificationError as exc:
            msg = str(exc)
            require(
                expected_substr in msg,
                f"{name} failed with unexpected reason: {msg}",
            )
            passed += 1
            print(f"PASS NC {name}: rejected ({msg})")
        else:
            raise VerificationError(f"{name} unexpectedly succeeded")
    return passed, len(controls)


def main():
    cert_path = Path(__file__).resolve().parent / "c70a_v2_cert.json"
    with cert_path.open("r", encoding="utf-8") as fh:
        cert = json.load(fh)

    res = verify_certificate(cert)
    print("PASS: main certificate verified (zero-float exact rational arithmetic)")
    print(f"  C_70 < 17419/10000 = 1.7419 (exact C_70^2 upper < (17419/10000)^2)")
    print(f"  L_sym < 29804/100000 = 0.29804 (exact L_sym^2 upper < (29804/100000)^2)")
    print(f"  min Bernstein coeff on [0,1] partition > 0 (num sign: {res['min_bernstein'] > 0})")
    print(f"  P_R(1+s) quadratic disc < 0 ({res['disc_r'] < 0}) and higher coeffs > 0")
    print(f"  Envelope quadratic disc < 0 ({res['disc_env'] < 0})")
    print("  36/36 exact beta-moment identities verified")

    nc_pass, nc_total = run_negative_controls(cert)
    print(f"PASS: {nc_pass}/{nc_total} planted-error negative controls rejected")


if __name__ == "__main__":
    main()
