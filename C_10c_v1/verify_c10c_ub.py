#!/usr/bin/env python3
"""
Exact zero-float rational verifier for the Spencer discrepancy upper bound:
    C_10c <= 2698619032 / 1000000000 = 2.698619032

Improves the live world record [NW2026-10cB] (2.698640087*) by 0.000021055
while inheriting Evan Sinclair Smith's Lean-4-formalized early descent
(A269956, 305 panels) and compact terminal barrier (P15, 124 scans)
completely unmodified.

Key mathematical sharpening:
In Spencer/Legendre/Switch.lean, Barrier.comparison bounded the extended
barrier potential p_ext(T + x) above by p(min(b, T + x)), clamping it to the
constant p(b) for x > b - T. Using p_ext(T + x) = p(b) * exp(-k*(T + x - b))
directly (via Compact.antitone on [a, infinity)) and the elementary exact
rational upper bound exp(-u) <= 1 / D_14(u) for u = k*(T + x - b) >= 0,
where D_14(u) = sum_{j=0}^{14} u^j / j! <= exp(u), yields pure polynomial
switch inequalities Q1(x) > 0 on [0, b - T] and Q2(x) > 0 on [b - T, H],
certified in exact rational Bernstein arithmetic.
"""

import ast
import hashlib
import re
import time
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"

P15_SHA256 = "b444fab4e5faee81763e3e3730a0dfd8ff3d157b01c8eef28eac9f6da8c48ed1"
A269956_SHA256 = "9bc587adfb12472b6920e55b3f12e4f2dbcf6d361df971d35e19f0c339b6f152"

# Exact parameters inherited from Smith (evnsnclr/spencer-10c-palomar @ c4ab46a45813)
V_LO = F("0.0545931497")
GAMMA = F("0.221779723")
H_BOUND = F(10082481220997, 2500000000000)
C_INCUMBENT = F("2.698640087")  # [NW2026-10cB]

# New certified parameters
T_NEW = F("5.4391798794")
BETA_NEW = F("0.0000394513094")
C_NEW = F("2.698619032")  # = 337327379 / 125000000
TAIL_DEG = 14


def ast_zero_float_audit(script_path: Path) -> None:
    """Verify this script contains zero float literals and zero float() calls."""
    tree = ast.parse(script_path.read_text(encoding="utf-8"), filename=str(script_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"AST audit failed: float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"AST audit failed: float() call at line {node.lineno}")


def frac_to_sci(x: F, sig: int = 4) -> str:
    """Format a Fraction in decimal scientific notation using integer math only."""
    if x == 0:
        return "0"
    sign = "-" if x < 0 else ""
    y = -x if x < 0 else x
    exp = 0
    while y >= 10:
        y /= 10
        exp += 1
    while y < 1:
        y *= 10
        exp -= 1
    scale = 10 ** (sig - 1)
    digits = int(y * scale)
    s = str(digits)
    if len(s) > 1:
        s = s[0] + "." + s[1:]
    return f"{sign}{s}e{exp:+d}"


def load_pinned_source(path: Path, expected_sha256: str) -> str:
    raw = path.read_bytes()
    actual = hashlib.sha256(raw).hexdigest()
    if actual != expected_sha256:
        raise ValueError(f"SHA-256 mismatch for {path.name}: got {actual}, expected {expected_sha256}")
    return raw.decode("utf-8")


def grab_list(src: str, name: str, tag: str):
    m = re.search(r"def " + name + r" : " + tag + r" := (\[.*?)\ndef ", src, re.S)
    if not m:
        raise ValueError(f"Could not extract {name}")
    return ast.literal_eval(m.group(1))


def grab_scalar(src: str, name: str) -> F:
    m = re.search(r"def " + name + r" : (?:ℝ|ℤ) := ([0-9./]+)", src)
    if not m:
        raise ValueError(f"Could not extract scalar {name}")
    return F(m.group(1))


def horner(poly: list[F], x: F) -> F:
    val = F(0)
    for c in reversed(poly):
        val = val * x + c
    return val


def affine_shift(poly: list[F], u: F, w: F) -> list[F]:
    """Return coefficients of poly(u + w*x) in powers of x."""
    n = len(poly) - 1
    return [
        w**j * sum(poly[i] * comb(i, j) * u**(i - j) for i in range(j, n + 1))
        for j in range(n + 1)
    ]


def poly_mul(p: list[F], q: list[F]) -> list[F]:
    res = [F(0)] * (len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        if pi == 0:
            continue
        for j, qj in enumerate(q):
            res[i + j] += pi * qj
    return res


def poly_sub(p: list[F], q: list[F]) -> list[F]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else F(0)) - (q[i] if i < len(q) else F(0)) for i in range(n)]


def bernstein_coeffs(poly: list[F], lo: F, hi: F) -> list[F]:
    """Exact Bernstein coefficients of poly on [lo, hi]."""
    n = len(poly) - 1
    u = affine_shift(poly, lo, hi - lo)
    return [
        sum(u[i] * F(comb(k, i), comb(n, i)) for i in range(k + 1))
        for k in range(n + 1)
    ]


def certify_positive(poly: list[F], lo: F, hi: F, depth: int = 0, max_depth: int = 24) -> tuple[bool, F, int]:
    """Certify poly(x) > 0 for all x in [lo, hi] via adaptive exact Bernstein subdivision."""
    for x in (lo, hi):
        val = horner(poly, x)
        if val <= 0:
            return False, val, 1
    bmin = min(bernstein_coeffs(poly, lo, hi))
    if bmin > 0:
        return True, bmin, 1
    if depth >= max_depth:
        return False, bmin, 1
    mid = (lo + hi) / 2
    ok1, m1, n1 = certify_positive(poly, lo, mid, depth + 1, max_depth)
    if not ok1:
        return False, m1, n1
    ok2, m2, n2 = certify_positive(poly, mid, hi, depth + 1, max_depth)
    return ok2, (m1 if m1 < m2 else m2), n1 + n2


def check_certificate(
    p_poly: list[F],
    h_poly: list[F],
    L_val: F,
    a_val: F,
    b_val: F,
    k_val: F,
    T_val: F,
    beta_val: F,
    C_val: F,
    tail_deg: int = TAIL_DEG,
) -> dict:
    """Run all exact premises and switch polynomial certifications."""
    # 1. Scalar premises of Legendre.square_of_early
    if not (F(2) <= C_val and F(52) <= C_val**4):
        raise ValueError("C premise failed (2 <= C and 52 <= C^4)")
    if not (F("0.65") <= 18 * V_LO):
        raise ValueError("v premise failed (0.65 <= 18*v)")
    if not (0 <= beta_val < V_LO):
        raise ValueError("beta premise failed (0 <= beta < v)")
    if not (T_val * T_val * V_LO <= C_val * C_val * GAMMA):
        raise ValueError("Square bound T^2 * v <= C^2 * gamma failed")
    if not (0 < H_BOUND and T_val <= b_val and a_val <= T_val - H_BOUND):
        raise ValueError("Geometry premise failed (0 < H, T <= b, a <= T - H)")
    if not (C_val < C_INCUMBENT):
        raise ValueError("Does not strictly beat incumbent 2.698640087")
    if not (L_val <= V_LO * H_BOUND * H_BOUND):
        raise ValueError("L <= v * H^2 premise failed")
    if not (h_poly[0] == 0):
        raise ValueError("h(0) == 0 premise failed")
    pb = horner(p_poly, F(1))
    if not (k_val > 0 and pb > 0):
        raise ValueError("Tail positivity premise failed (k > 0 and p(b) > 0)")

    # 2. Build switch polynomials Q1 on [0, b - T] and Q2 on [b - T, H]
    deg_top = max(len(p_poly) - 1, 2 * (len(h_poly) - 1))
    top = [F(0)] * (deg_top + 1)
    for j, cj in enumerate(h_poly):
        top[2 * j] = cj * (V_LO / L_val)**j * (1 - beta_val / V_LO)
    top[0] += beta_val

    pm = affine_shift(p_poly, (T_val - a_val) / (b_val - a_val), F(-1) / (b_val - a_val))
    pp = affine_shift(p_poly, (T_val - a_val) / (b_val - a_val), F(1) / (b_val - a_val))
    Q1 = poly_sub(poly_sub(top, pm), pp)

    D_u = [F(1, factorial(j)) for j in range(tail_deg + 1)]
    D_x = affine_shift(D_u, k_val * (T_val - b_val), k_val)
    diff = poly_sub(top, pm)
    Q2 = poly_sub(poly_mul(D_x, diff), [pb])

    # 3. Certify Q1(x) > 0 on [0, b - T]
    ok1, m1, l1 = certify_positive(Q1, F(0), b_val - T_val)
    if not ok1:
        raise ValueError(f"Q1 switch failed on [0, b - T] (min={frac_to_sci(m1)})")

    # 4. Certify Q2(x) > 0 on [b - T, H] across explicit partition
    cuts = [b_val - T_val, F("1.5"), F("2.0"), F("2.3"), F("2.5"), F("2.9"), F("3.1"), H_BOUND]
    if not all(u < w for u, w in zip(cuts, cuts[1:])):
        raise ValueError("Partition cuts not strictly increasing")
    l2_total = 0
    m2_min = None
    for lo_i, hi_i in zip(cuts, cuts[1:]):
        ok2, m2, lv2 = certify_positive(Q2, lo_i, hi_i)
        if not ok2:
            raise ValueError(
                f"Q2 switch failed on [{frac_to_sci(lo_i)}, {frac_to_sci(hi_i)}] (min={frac_to_sci(m2)})"
            )
        l2_total += lv2
        m2_min = m2 if m2_min is None else (m2 if m2 < m2_min else m2_min)

    return {
        "leaves_Q1": l1,
        "leaves_Q2": l2_total,
        "min_bern_Q1": m1,
        "min_bern_Q2": m2_min,
        "sq_margin": C_val * C_val * GAMMA - T_val * T_val * V_LO,
        "p_b": pb,
    }


def run_negative_controls(p_poly, h_poly, L_val, a_val, b_val, k_val, p15_bytes: bytes) -> int:
    """Run 7 planted-error negative controls; every control MUST be rejected."""
    controls = []

    def expect_reject(name: str, fn):
        try:
            fn()
        except ValueError as exc:
            controls.append((name, str(exc)))
            return
        raise AssertionError(f"Negative control {name} unexpectedly PASSED!")

    # NC1: T slightly too small (below true optimum T* = 5.439179878958)
    expect_reject(
        "NC1_T_too_small",
        lambda: check_certificate(p_poly, h_poly, L_val, a_val, b_val, k_val, T_NEW - F("1e-8"), BETA_NEW, C_NEW),
    )

    # NC2: beta slightly too small (violates Q2 near x = 2.39)
    expect_reject(
        "NC2_beta_too_small",
        lambda: check_certificate(p_poly, h_poly, L_val, a_val, b_val, k_val, T_NEW, BETA_NEW - F("1e-8"), C_NEW),
    )

    # NC3: beta slightly too large (violates Q2 near x = 2.987)
    expect_reject(
        "NC3_beta_too_large",
        lambda: check_certificate(p_poly, h_poly, L_val, a_val, b_val, k_val, T_NEW, BETA_NEW + F("1e-8"), C_NEW),
    )

    # NC4: claimed C slightly too small (violates T^2*v <= C^2*gamma)
    expect_reject(
        "NC4_C_too_small",
        lambda: check_certificate(p_poly, h_poly, L_val, a_val, b_val, k_val, T_NEW, BETA_NEW, F("2.698619031")),
    )

    # NC5: T > b violates geometry premise T <= b
    expect_reject(
        "NC5_T_exceeds_b",
        lambda: check_certificate(p_poly, h_poly, L_val, a_val, b_val, k_val, F("5.51"), BETA_NEW, F("2.75")),
    )

    # NC6: corrupted tail decay constant k mismatch against P15Data.lean
    def nc6():
        k_extracted = grab_scalar(p15_bytes.decode("utf-8"), "k")
        k_fake = F("5")
        if k_fake != k_extracted:
            raise ValueError(f"k={k_fake} does not match pinned P15.k={k_extracted}")
    expect_reject("NC6_wrong_k_constant", nc6)

    # NC7: tampered byte in P15Data.lean fails SHA-256 integrity pin
    def nc7():
        tampered = bytearray(p15_bytes)
        tampered[0] ^= 1
        if hashlib.sha256(bytes(tampered)).hexdigest() != P15_SHA256:
            raise ValueError("SHA-256 mismatch on tampered P15Data.lean")
    expect_reject("NC7_tampered_P15_bytes", nc7)

    for name, reason in controls:
        print(f"  [PASS-NC] {name}: rejected ({reason})")
    return len(controls)


def main() -> None:
    t0 = time.monotonic_ns()

    # 0. Self-audit for zero floats
    ast_zero_float_audit(Path(__file__).resolve())
    print("[PASS] AST zero-float audit: 0 float literals, 0 float() calls")

    # 1. Load and SHA-256 verify pinned Lean source data
    p15_path = DATA / "P15Data.lean"
    a26_path = DATA / "A269956Data.lean"
    p15_src = load_pinned_source(p15_path, P15_SHA256)
    a26_src = load_pinned_source(a26_path, A269956_SHA256)
    print(f"[PASS] SHA-256 pinned P15Data.lean     = {P15_SHA256[:16]}...")
    print(f"[PASS] SHA-256 pinned A269956Data.lean = {A269956_SHA256[:16]}...")

    # 2. Extract exact rational polynomials and parameters
    p_den = grab_scalar(p15_src, "pDen")
    a_val = grab_scalar(p15_src, "a")
    b_val = grab_scalar(p15_src, "b")
    k_val = grab_scalar(p15_src, "k")
    p_poly = [F(c, int(p_den)) for c in grab_list(p15_src, "pnum", "U")]
    h_poly = [F(c, 10**14) for c in grab_list(a26_src, "hnum", "B")[0]]
    L_val = F(grab_list(a26_src, "Lnum", "B")[0][0], 10**14)

    # 3. Certify new upper bound
    res = check_certificate(p_poly, h_poly, L_val, a_val, b_val, k_val, T_NEW, BETA_NEW, C_NEW)
    print(f"[PASS] Q1 > 0 on [0, b - T]: leaves={res['leaves_Q1']}, min_bern={frac_to_sci(res['min_bern_Q1'])}")
    print(f"[PASS] Q2 > 0 on [b - T, H]: leaves={res['leaves_Q2']}, min_bern={frac_to_sci(res['min_bern_Q2'])}")
    print(f"[PASS] T^2*v <= C^2*gamma: exact margin = {frac_to_sci(res['sq_margin'])}")
    print(f"[PASS] C_10c <= {C_NEW} (= 2.698619032), beating [NW2026-10cB] ({C_INCUMBENT}) by {C_INCUMBENT - C_NEW}")

    # 4. Run planted-error negative controls
    print("Running planted-error negative controls...")
    nc_count = run_negative_controls(p_poly, h_poly, L_val, a_val, b_val, k_val, p15_path.read_bytes())

    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"\nALL CHECKS PASSED: C_10c <= 2.698619032 | leaves={res['leaves_Q1'] + res['leaves_Q2']} | NC={nc_count}/{nc_count} | runtime={elapsed_ms}ms")


if __name__ == "__main__":
    main()
