"""Adversarial planted-error negative controls for verify_c90a_13080.py.

Tests 9 distinct planted errors across certificate integrity, MPFR/Arb logs,
Dusart tail inequalities, distortion domain checks, cubic majorant dominance,
AST zero-float/zero-assert audit, and bound tightness (claiming C_90 <= 13079).
"""

from fractions import Fraction as F
from pathlib import Path
import json
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_c90a_13080 as v


def expect_reject(name, fn):
    try:
        fn()
    except Exception as exc:
        print(f"[PASS] {name}: REJECTED ({type(exc).__name__}: {exc})")
        return True
    print(f"[FAIL] {name}: UNEXPECTEDLY ACCEPTED!")
    return False


def main():
    passed = 0
    total = 0

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)

        # NC1: Certificate SHA-256 tamper
        total += 1
        bad_cert = tmp_path / "bad_cert.json"
        raw_cert = v.CERT_PATH.read_bytes()
        bad_cert.write_bytes(raw_cert + b" ")
        passed += expect_reject(
            "NC1_cert_sha256_tamper",
            lambda: v.load_cert(bad_cert, v.CERT_SHA256),
        )

        # NC2: MPFR log SHA-256 tamper
        total += 1
        bad_mpfr = tmp_path / "bad_mpfr.txt"
        bad_mpfr.write_bytes(v.MPFR_PATH.read_bytes() + b"\n")
        passed += expect_reject(
            "NC2_mpfr_sha256_tamper",
            lambda: v.parse_mpfr_log(bad_mpfr, v.MPFR_SHA256),
        )

        # NC3: Arb log SHA-256 tamper
        total += 1
        bad_arb = tmp_path / "bad_arb.txt"
        bad_arb.write_bytes(v.ARB_PATH.read_bytes() + b"\n")
        passed += expect_reject(
            "NC3_arb_sha256_tamper",
            lambda: v.parse_arb_log(bad_arb, F(1, 2), v.ARB_SHA256),
        )

        # NC4: Lower L_tail_hi by 1 part in 10^9 (must fail cubic majorant dominance)
        total += 1
        low_mpfr = tmp_path / "low_mpfr.txt"
        text = v.MPFR_PATH.read_text(encoding="utf-8")
        m = re.search(r"(  L_tail_hi\s+= .*?dyadic_256 = )(\d+)( / 2\^256)", text)
        old_num = int(m.group(2))
        new_num = old_num - old_num // 10**9
        low_mpfr.write_text(
            text[: m.start(2)] + str(new_num) + text[m.end(2) :],
            encoding="utf-8",
        )
        def nc4():
            c = v.load_cert()
            rows = v.build_schedule(c)
            _, _, law, _ = v.compute_shearer_weights(v.K_PARENT, c["P0"])
            _, tail_m = v.parse_mpfr_log(low_mpfr, expected_sha=None)
            cubic = v.cubic_majorant_upper(c, rows, law)
            v.require(cubic <= tail_m, "MPFR L_tail_hi below cubic majorant")
        passed += expect_reject("NC4_lower_L_tail_hi_1e-9", nc4)

        # NC5: Raise first distortion parameter delta_37 by +1 unit (raises cubic moment above L_tail_hi)
        total += 1
        def nc5():
            c = v.load_cert()
            c["deltas_num"][0] += 1
            rows = v.build_schedule(c)
            _, _, law, _ = v.compute_shearer_weights(v.K_PARENT, c["P0"])
            _, tail_m = v.parse_mpfr_log()
            cubic = v.cubic_majorant_upper(c, rows, law)
            v.require(cubic <= tail_m, "MPFR L_tail_hi below cubic majorant")
        passed += expect_reject("NC5_raise_delta37_by_1_unit", nc5)

        # NC6: Invalid distortion domain delta_37 >= 1 - 1/37
        total += 1
        def nc6():
            c = v.load_cert()
            c["deltas_num"][0] = c["delta_scale"] - 1
            v.build_schedule(c)
        passed += expect_reject("NC6_invalid_distortion_domain", nc6)

        # NC7: Divergent Dusart cubic tail parameter
        total += 1
        def nc7():
            c = v.load_cert()
            c["delta_tail_num"] = 770
            v.check_dusart_tail(c)
        passed += expect_reject("NC7_divergent_dusart_tail", nc7)

        # NC8: AST audit rejects float literals and assert statements
        total += 1
        bad_py_float = tmp_path / "bad_float.py"
        bad_py_float.write_text("x = 1.5\n", encoding="utf-8")
        passed += expect_reject("NC8a_ast_float_literal", lambda: v.ast_audit(bad_py_float))

        total += 1
        bad_py_assert = tmp_path / "bad_assert.py"
        bad_py_assert.write_text("assert 1 == 1\n", encoding="utf-8")
        passed += expect_reject("NC8b_ast_assert_stmt", lambda: v.ast_audit(bad_py_assert))

        # NC9: Tightness control — claiming C_90 <= 13079 (min_mod = 13080) MUST fail U_tot < 1
        total += 1
        passed += expect_reject(
            "NC9_tightness_claim_C90_le_13079",
            lambda: v.verify_all(min_mod=13080, verbose=False),
        )

    print(f"\nNEGATIVE CONTROLS SUMMARY: {passed}/{total} rejected as expected.")
    if passed != total:
        sys.exit(1)


if __name__ == "__main__":
    main()
