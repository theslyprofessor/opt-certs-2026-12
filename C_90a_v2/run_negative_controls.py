"""Adversarial planted negative control suite for verify_c90a_12996.py.

Verifies that 8/8 planted faults are strictly rejected:
  1. Tampered cert_90a_ub.json SHA-256
  2. Tampered zhou_main.log SHA-256
  3. Tampered zhou_alternate.log SHA-256
  4. Tampered zhou_cross.log SHA-256
  5. Schedule corruption (delta_37 + 1 unit breaks hash / validity)
  6. Unsound P0-smooth modulus exclusion (min_mod = 12996 includes 12996 = 2^2*3^2*19^2)
  7. Injected float literal rejected by ast_audit
  8. Injected assert statement rejected by ast_audit
"""

from pathlib import Path
import json
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_c90a_12996 as v


def expect_reject(name, fn):
    try:
        fn()
    except Exception as exc:
        print(f"  [REJECTED OK] {name}: {exc}")
        return True
    raise RuntimeError(f"NEGATIVE CONTROL FAILED (not rejected): {name}")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp)

        # 1. Tampered cert SHA-256
        p_cert = td / "bad_cert.json"
        p_cert.write_bytes(v.CERT_PATH.read_bytes() + b" ")
        expect_reject("1. cert SHA-256 tamper", lambda: v.verify_all(cert_path=p_cert, verbose=False))

        # 2. Tampered main log SHA-256
        p_main = td / "bad_main.log"
        p_main.write_bytes(v.MAIN_LOG_PATH.read_bytes() + b" ")
        expect_reject("2. zhou_main.log SHA-256 tamper", lambda: v.verify_all(main_log_path=p_main, verbose=False))

        # 3. Tampered alternate log SHA-256
        p_alt = td / "bad_alt.log"
        p_alt.write_bytes(v.ALT_LOG_PATH.read_bytes() + b" ")
        expect_reject("3. zhou_alternate.log SHA-256 tamper", lambda: v.verify_all(alt_log_path=p_alt, verbose=False))

        # 4. Tampered cross log SHA-256
        p_cross = td / "bad_cross.log"
        p_cross.write_bytes(v.CROSS_LOG_PATH.read_bytes() + b" ")
        expect_reject("4. zhou_cross.log SHA-256 tamper", lambda: v.verify_all(cross_log_path=p_cross, verbose=False))

        # 5. Schedule domain corruption (delta_37 >= 36/37 violates (1 - delta_p)*p > 1)
        bad_c = json.loads(v.CERT_PATH.read_text(encoding="utf-8"))
        bad_c["deltas_num"][0] = bad_c["delta_scale"] - 1
        p_bad_sched = td / "bad_sched.json"
        p_bad_sched.write_text(json.dumps(bad_c), encoding="utf-8")
        expect_reject(
            "5. invalid distortion schedule domain",
            lambda: v.verify_all(cert_path=p_bad_sched, check_hashes=False, verbose=False),
        )

        # 6. Tightness / P0-smooth guard: attempting C_90 <= 12995 (min_mod = 12996) MUST reject
        expect_reject(
            "6. tightness / P0-smooth guard (min_mod=12996)",
            lambda: v.verify_all(min_mod=12996, verbose=False),
        )

        # 7. AST float literal injection
        p_flt = td / "bad_float.py"
        p_flt.write_text("x = 0.5\n", encoding="utf-8")
        expect_reject("7. AST float literal injection", lambda: v.ast_audit(p_flt))

        # 8. AST assert injection
        p_ass = td / "bad_assert.py"
        p_ass.write_text("assert True\n", encoding="utf-8")
        expect_reject("8. AST assert injection", lambda: v.ast_audit(p_ass))

    print("ALL 8/8 ADVERSARIAL NEGATIVE CONTROLS REJECTED!")


if __name__ == "__main__":
    main()
