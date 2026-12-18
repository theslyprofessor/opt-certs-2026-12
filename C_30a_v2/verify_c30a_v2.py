#!/usr/bin/env python3
"""
Standalone, zero-dependency, zero-float, zero-assert exact verifier for the upper bound
C_30a = lim_{n->inf} |Av_n(1324)|^{1/n} < 643557 / 50000 = 12.87114.

Method:
  1. 8th-moment 3-factor Holder reduction (exponents 15/7, 15/7, 15):
     S_n(1324) <= D_n(x, y)^{14/15} * T_n(x, y, 8)^{2/15},
     where D_n(x, y) is the weighted domino count and
     T_n(x, y, 8) = sum_{|u|+|v|=n} x^{-7*i(u,v)} y^{-7*r(u,v)} s_0(u, v)^8.
  2. Exact rational domino bound at (x, y) = (39/50, 113/125):
     R(z) = z * (x*y + (2+x)*R + 3*R^2 + R^3/y),
     (1 + R/y)*D = R*(1 - R^2/(x*y)) / (x*y*z).
     At r0 = 4232372/10000000, r0^2 < x*y and P(r0)/r0 <= M_hi = 59138801/10000000,
     certifying limsup D_n(x, y)^{1/n} <= M_hi.
  3. Symmetric Joint L^8(u, v) 1-step Minkowski Perron-Frobenius operator
     on L = 11 bit prefixes (a, b) in {0, 1}^11 x {0, 1}^11 (6,291,456 states):
     exact integer 8th-root ceiling via math.isqrt (three applications, each
     explicitly checked by 3 integer squarings r^8 >= U) certifies
     limsup T_n(x, y, 8)^{1/(8n)} <= K_hi = 115837/50000 = 2.31674.
  4. Exact rational combination:
     M_hi^14 * K_hi^16 < U_cert^15, U_cert = 643557/50000 = 12.87114.
"""

import ast
import gzip
import hashlib
import itertools
import json
import math
import struct
import sys
import time
from fractions import Fraction
from pathlib import Path


def check_ast_purity(script_path: Path) -> None:
    """Verify this script contains 0 float literals, 0 float identifiers, and 0 assert statements."""
    tree = ast.parse(script_path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise RuntimeError(f"Float literal forbidden at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise RuntimeError(f"Identifier 'float' forbidden at line {node.lineno}")
        if isinstance(node, ast.Assert):
            raise RuntimeError(f"Assert statement forbidden at line {node.lineno}")


def check_domino_bound(x: Fraction, y: Fraction, r0: Fraction, M_hi: Fraction) -> None:
    if not (0 < x < 1 and 0 < y < 1):
        raise ValueError("x and y must lie in (0, 1)")
    if not (r0 > 0 and r0 * r0 < x * y):
        raise ValueError("r0 must satisfy 0 < r0 < sqrt(x*y)")
    P_r0 = x * y + (2 + x) * r0 + 3 * r0 * r0 + (r0 * r0 * r0) / y
    M_exact = P_r0 / r0
    if M_exact > M_hi:
        raise ValueError(f"Domino bound failed: P(r0)/r0 = {M_exact} > M_hi = {M_hi}")


def check_operator_certificate(
    L: int,
    x: Fraction,
    y: Fraction,
    K_hi: Fraction,
    Z0: tuple,
    Z1_half: tuple,
) -> tuple:
    """Verify all 3 * 2^(2L-1) strict inequalities of the symmetric joint L^8 operator."""
    N = 1 << L
    half = N >> 1
    S = N * N
    mask = N - 1

    if len(Z0) != S or len(Z1_half) != N * half:
        raise ValueError("Certificate vector length mismatch")
    if min(Z0) <= 0:
        raise ValueError("Non-positive entry in Z0")
    if min(Z1_half) <= 0:
        raise ValueError("Non-positive entry in Z1")

    # Boundary domination condition: 1 + t*q < K_hi^8
    t = x ** (-7)
    q = y ** (-7)
    if not (1 + t * q < K_hi ** 8):
        raise ValueError("Boundary domination 1 + x^-7 y^-7 < K_hi^8 failed")

    # Exact integer weights with common 8th-power denominator D_alpha^8
    xn, xd = x.numerator, x.denominator
    yn, yd = y.numerator, y.denominator
    D_alpha = xn * yn
    W_0 = D_alpha ** 8
    W_11 = (xd ** 7) * xn * (yn ** 8)
    W_10 = (xd ** 7) * (yd ** 7) * xn * yn

    if Fraction(W_0, D_alpha ** 8) != Fraction(1, 1):
        raise ValueError("Weight identity W_0 failed")
    if Fraction(W_11, D_alpha ** 8) != t:
        raise ValueError("Weight identity W_11 failed")
    if Fraction(W_10, D_alpha ** 8) != t * q:
        raise ValueError("Weight identity W_10 failed")

    Z08 = [((v * v) ** 2) ** 2 for v in Z0]
    Z18_half = [((v * v) ** 2) ** 2 for v in Z1_half]

    K_num, K_den = K_hi.numerator, K_hi.denominator
    K_num_D = K_num * D_alpha
    isqrt = math.isqrt

    # Precompute per-prefix weights and shifted indices
    shift_msb = L - 1
    shift_b1 = L - 2
    w_arr = [
        W_0 if ((idx >> shift_msb) == 0) else (W_10 if (((idx >> shift_b1) & 1) == 0) else W_11)
        for idx in range(N)
    ]
    b0n_arr = [(b << 1) & mask for b in range(N)]

    checked_c0 = 0
    checked_c1 = 0
    pos1 = 0

    for a in range(N):
        b0 = a >> shift_msb
        wa = w_arr[a]
        a0 = (a << 1) & mask
        a0N = a0 * N
        a1N = a0N + N
        aN = a * N

        # First half: b in [0, half), so bmsb == 0 (no c=1 state)
        for b in range(half):
            U = wa * (Z08[a0N + b] + Z08[a1N + b])
            # Exact 3-step ceiling 8th root: ceil(ceil(ceil(U^(1/2))^(1/2))^(1/2))
            r1 = isqrt(U - 1) + 1
            r2 = isqrt(r1 - 1) + 1
            ru = isqrt(r2 - 1) + 1
            ru2 = ru * ru
            ru4 = ru2 * ru2
            if ru4 * ru4 < U:
                raise ValueError("8th root check failed for U")

            b0_n = b0n_arr[b]
            V = W_0 * (Z08[aN + b0_n] + Z08[aN + b0_n + 1])
            s1 = isqrt(V - 1) + 1
            s2 = isqrt(s1 - 1) + 1
            rv = isqrt(s2 - 1) + 1
            rv2 = rv * rv
            rv4 = rv2 * rv2
            if rv4 * rv4 < V:
                raise ValueError("8th root check failed for V")

            if not (K_den * (ru + rv) < K_num_D * Z0[aN + b]):
                raise ValueError(f"c=0 strict inequality failed at state (a={a}, b={b})")
        checked_c0 += half

        # Second half: b in [half, N), so bmsb == 1 (both c=0 and c=1 states)
        if b0 == 0:
            for b in range(half, N):
                U = wa * (Z08[a0N + b] + Z08[a1N + b])
                r1 = isqrt(U - 1) + 1
                r2 = isqrt(r1 - 1) + 1
                ru = isqrt(r2 - 1) + 1
                ru2 = ru * ru
                ru4 = ru2 * ru2
                if ru4 * ru4 < U:
                    raise ValueError("8th root check failed for U")

                b0_n = b0n_arr[b]
                V = w_arr[b] * (Z08[aN + b0_n] + Z08[aN + b0_n + 1])
                s1 = isqrt(V - 1) + 1
                s2 = isqrt(s1 - 1) + 1
                rv = isqrt(s2 - 1) + 1
                rv2 = rv * rv
                rv4 = rv2 * rv2
                if rv4 * rv4 < V:
                    raise ValueError("8th root check failed for V")

                if not (K_den * (ru + rv) < K_num_D * Z0[aN + b]):
                    raise ValueError(f"c=0 strict inequality failed at state (a={a}, b={b})")
                if not (K_den * ru < K_num_D * Z1_half[pos1]):
                    raise ValueError(f"c=1 strict inequality failed at state (a={a}, b={b})")
                pos1 += 1
        else:
            a0H = a0 * half
            a1H = a0H + half
            for b in range(half, N):
                bh = b - half
                U = wa * (Z18_half[a0H + bh] + Z18_half[a1H + bh])
                r1 = isqrt(U - 1) + 1
                r2 = isqrt(r1 - 1) + 1
                ru = isqrt(r2 - 1) + 1
                ru2 = ru * ru
                ru4 = ru2 * ru2
                if ru4 * ru4 < U:
                    raise ValueError("8th root check failed for U")

                b0_n = b0n_arr[b]
                V = w_arr[b] * (Z08[aN + b0_n] + Z08[aN + b0_n + 1])
                s1 = isqrt(V - 1) + 1
                s2 = isqrt(s1 - 1) + 1
                rv = isqrt(s2 - 1) + 1
                rv2 = rv * rv
                rv4 = rv2 * rv2
                if rv4 * rv4 < V:
                    raise ValueError("8th root check failed for V")

                if not (K_den * (ru + rv) < K_num_D * Z0[aN + b]):
                    raise ValueError(f"c=0 strict inequality failed at state (a={a}, b={b})")
                if not (K_den * ru < K_num_D * Z1_half[pos1]):
                    raise ValueError(f"c=1 strict inequality failed at state (a={a}, b={b})")
                pos1 += 1
        checked_c0 += half
        checked_c1 += half

    return checked_c0, checked_c1


def check_combined_bound(M_hi: Fraction, K_hi: Fraction, U_cert: Fraction) -> None:
    if not (M_hi > 0 and K_hi > 0 and U_cert > 0):
        raise ValueError("M_hi, K_hi, U_cert must be positive")
    if not ((M_hi ** 14) * (K_hi ** 16) < (U_cert ** 15)):
        raise ValueError("Combined 15th-power inequality M_hi^14 * K_hi^16 < U_cert^15 failed")


def small_n_combinatorial_sanity(x: Fraction, y: Fraction) -> None:
    """
    Exhaustive exact check for n = 1..6:
      - |Av_n(1324)| = [1, 2, 6, 23, 103, 513]
      - Injectivity of (asc_top(sigma), asc_top(sigma^-1)) on Av_n(213)
      - Injectivity of (asc_bot(tau), asc_bot(tau^-1)) on Av_n(132)
      - Exact Holder inequality S_n(1324)^15 <= D_n(x, y)^14 * T_n(x, y, 8)^2
    """
    expected_S = {1: 1, 2: 2, 3: 6, 4: 23, 5: 103, 6: 513}

    def avoids_1324(p: tuple) -> bool:
        n = len(p)
        for i in range(n - 3):
            pi = p[i]
            for j in range(i + 1, n - 2):
                pj = p[j]
                if pj <= pi:
                    continue
                for k in range(j + 1, n - 1):
                    pk = p[k]
                    if pi < pk < pj:
                        for l in range(k + 1, n):
                            if p[l] > pj:
                                return False
        return True

    def avoids_213(p: tuple) -> bool:
        n = len(p)
        for i in range(n - 2):
            pi = p[i]
            for j in range(i + 1, n - 1):
                if p[j] < pi:
                    for k in range(j + 1, n):
                        if p[k] > pi:
                            return False
        return True

    def avoids_132(p: tuple) -> bool:
        n = len(p)
        for i in range(n - 2):
            pi = p[i]
            for j in range(i + 1, n - 1):
                if p[j] > pi:
                    for k in range(j + 1, n):
                        if pi < p[k] < p[j]:
                            return False
        return True

    def inv_perm(p: tuple) -> tuple:
        q = [0] * len(p)
        for idx, val in enumerate(p):
            q[val] = idx
        return tuple(q)

    def asc_top(p: tuple) -> tuple:
        return tuple([0] + [1 if p[k] > p[k - 1] else 0 for k in range(1, len(p))])

    def asc_bot(p: tuple) -> tuple:
        return tuple([1 if p[k] < p[k + 1] else 0 for k in range(len(p) - 1)] + [0])

    Nmax = 6
    R = [Fraction(0)] * (Nmax + 2)
    for k in range(1, Nmax + 2):
        m_idx = k - 1
        c = x * y if m_idx == 0 else Fraction(0)
        c += (2 + x) * R[m_idx]
        r2 = sum(R[i] * R[m_idx - i] for i in range(m_idx + 1))
        c += 3 * r2
        r3 = sum(
            R[i] * R[j] * R[m_idx - i - j]
            for i in range(m_idx + 1)
            for j in range(m_idx + 1 - i)
        )
        c += r3 / y
        R[k] = c

    RHS = [Fraction(0)] * (Nmax + 1)
    for n in range(Nmax + 1):
        m_idx = n + 1
        r3 = sum(
            R[i] * R[j] * R[m_idx - i - j]
            for i in range(m_idx + 1)
            for j in range(m_idx + 1 - i)
        )
        RHS[n] = (R[m_idx] - r3 / (x * y)) / (x * y)

    D = [Fraction(0)] * (Nmax + 1)
    for n in range(Nmax + 1):
        s_val = RHS[n]
        for k in range(1, n + 1):
            s_val -= (R[k] / y) * D[n - k]
        D[n] = s_val

    def shuffle_count(u: tuple, v: tuple) -> int:
        nu, nv = len(u), len(v)
        dp0 = [[0] * (nv + 1) for _ in range(nu + 1)]
        dp1 = [[0] * (nv + 1) for _ in range(nu + 1)]
        dp0[0][0] = 1
        for i in range(nu + 1):
            for j in range(nv + 1):
                c0, c1 = dp0[i][j], dp1[i][j]
                if c0 == 0 and c1 == 0:
                    continue
                if i < nu:
                    if u[i] == 1:
                        dp1[i + 1][j] += c0 + c1
                    else:
                        dp0[i + 1][j] += c0 + c1
                if j < nv:
                    if v[j] == 1:
                        dp0[i][j + 1] += c0
                    else:
                        dp0[i][j + 1] += c0 + c1
        return dp0[nu][nv] + dp1[nu][nv]

    t = x ** (-7)
    q = y ** (-7)

    def word_weight(w: tuple) -> Fraction:
        ones = sum(w)
        runs = sum(1 for k in range(len(w)) if w[k] == 1 and (k == 0 or w[k - 1] == 0))
        return (t ** ones) * (q ** runs)

    for n in range(1, Nmax + 1):
        s_cnt = 0
        seen_213 = set()
        seen_132 = set()
        for p in itertools.permutations(range(n)):
            if avoids_1324(p):
                s_cnt += 1
            if avoids_213(p):
                key = (asc_top(p), asc_top(inv_perm(p)))
                if key in seen_213:
                    raise RuntimeError(f"Injectivity failed for Av_{n}(213)")
                seen_213.add(key)
            if avoids_132(p):
                key = (asc_bot(p), asc_bot(inv_perm(p)))
                if key in seen_132:
                    raise RuntimeError(f"Injectivity failed for Av_{n}(132)")
                seen_132.add(key)
        if s_cnt != expected_S[n]:
            raise RuntimeError(f"Av_{n}(1324) count mismatch: {s_cnt} != {expected_S[n]}")

        Tn = Fraction(0)
        for lu in range(n + 1):
            lv = n - lu
            u_list = [tuple((bu >> k) & 1 for k in range(lu)) for bu in range(1 << lu)]
            v_list = [tuple((bv >> k) & 1 for k in range(lv)) for bv in range(1 << lv)]
            wu_list = [word_weight(u) for u in u_list]
            wv_list = [word_weight(v) for v in v_list]
            for ui, u in enumerate(u_list):
                wu = wu_list[ui]
                for vi, v in enumerate(v_list):
                    sc = shuffle_count(u, v)
                    Tn += wu * wv_list[vi] * (sc ** 8)

        if not (Fraction(s_cnt) ** 15 <= (D[n] ** 14) * (Tn ** 2)):
            raise RuntimeError(f"Holder inequality failed at n={n}")


def run_negative_controls(
    L: int,
    x: Fraction,
    y: Fraction,
    r0: Fraction,
    M_hi: Fraction,
    K_hi: Fraction,
    U_cert: Fraction,
    Z0: tuple,
    Z1_half: tuple,
) -> tuple:
    """Run 8 adversarial planted-error negative controls; all 8 MUST be rejected."""
    controls = []

    def t1():
        check_domino_bound(x, y, Fraction(9, 10), M_hi)
    controls.append(("T1_domino_r0_too_large", t1))

    def t2():
        check_domino_bound(x, y, r0, M_hi - Fraction(1, 1000000))
    controls.append(("T2_domino_M_too_small", t2))

    def t3():
        check_operator_certificate(L, x, y, Fraction(231673, 100000), Z0, Z1_half)
    controls.append(("T3_K_too_small", t3))

    def t4():
        check_combined_bound(M_hi, K_hi, Fraction(128711, 10000))
    controls.append(("T4_U_too_small", t4))

    def t5():
        bad_Z0 = list(Z0)
        bad_Z0[0] = 0
        check_operator_certificate(L, x, y, K_hi, tuple(bad_Z0), Z1_half)
    controls.append(("T5_nonpositive_Z0", t5))

    def t6():
        bad_Z0 = list(Z0)
        bad_Z0[17] = (bad_Z0[17] * 99) // 100
        check_operator_certificate(L, x, y, K_hi, tuple(bad_Z0), Z1_half)
    controls.append(("T6_tamper_Z0_entry", t6))

    def t7():
        bad_Z1 = list(Z1_half)
        bad_Z1[17] = (bad_Z1[17] * 99) // 100
        check_operator_certificate(L, x, y, K_hi, Z0, tuple(bad_Z1))
    controls.append(("T7_tamper_Z1_entry", t7))

    def t8():
        check_operator_certificate(L, Fraction(1, 2), Fraction(1, 2), Fraction(2, 1), Z0, Z1_half)
    controls.append(("T8_boundary_domination", t8))

    rejected = 0
    for name, fn in controls:
        try:
            fn()
        except ValueError:
            rejected += 1
            continue
        raise RuntimeError(f"Negative control {name} was NOT rejected!")
    return rejected, len(controls)


def main() -> int:
    t_start = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    check_ast_purity(Path(__file__).resolve())

    meta_path = here / "cert_c30a_v2_meta.json"
    meta = json.loads(meta_path.read_text(encoding="utf-8"))

    L = int(meta["L"])
    m = int(meta["m"])
    if m != 8:
        raise ValueError(f"Expected m=8, got {m}")

    x = Fraction(meta["x"][0], meta["x"][1])
    y = Fraction(meta["y"][0], meta["y"][1])
    r0 = Fraction(meta["r0"][0], meta["r0"][1])
    M_hi = Fraction(meta["M_hi"][0], meta["M_hi"][1])
    K_hi = Fraction(meta["K_hi"][0], meta["K_hi"][1])
    U_cert = Fraction(meta["U_cert"][0], meta["U_cert"][1])

    bin_path = here / meta["bin_file"]
    bin_bytes = bin_path.read_bytes()
    actual_sha = hashlib.sha256(bin_bytes).hexdigest()
    if actual_sha != meta["bin_sha256"]:
        raise ValueError(f"SHA-256 mismatch: {actual_sha} != {meta['bin_sha256']}")

    raw = gzip.decompress(bin_bytes)
    N = 1 << L
    half = N >> 1
    S = N * N
    total_entries = S + N * half
    if len(raw) != total_entries * 4:
        raise ValueError(f"Decompressed length mismatch: {len(raw)}")
    vals = struct.unpack(f"<{total_entries}I", raw)
    Z0 = vals[:S]
    Z1_half = vals[S:]

    # 1. Exhaustive small-n combinatorial sanity checks (n <= 6)
    small_n_combinatorial_sanity(x, y)

    # 2. Domino GF exact rational bound
    check_domino_bound(x, y, r0, M_hi)

    # 3. Full symmetric joint L^8 operator certification
    c0_cnt, c1_cnt = check_operator_certificate(L, x, y, K_hi, Z0, Z1_half)

    # 4. Combined 15th-power rational bound
    check_combined_bound(M_hi, K_hi, U_cert)

    # 5. Planted adversarial negative controls
    rej, tot = run_negative_controls(L, x, y, r0, M_hi, K_hi, U_cert, Z0, Z1_half)

    elapsed_ms = (time.monotonic_ns() - t_start) // 1_000_000
    print("C_30a_v2 EXACT ZERO-FLOAT VERIFICATION PASSED")
    print(f"  AST purity (0 floats, 0 asserts): PASS")
    print(f"  Small-n (n<=6) exact Av(1324)/Av(213)/Av(132)/Holder check: PASS")
    print(f"  Certificate SHA-256:  {actual_sha}")
    print(f"  Parameters:           m={m}, L={L}, x={x}, y={y}, r0={r0}")
    print(f"  Domino bound M_hi:    {M_hi}")
    print(f"  Operator bound K_hi:  {K_hi} ({c0_cnt} c=0 + {c1_cnt} c=1 = {c0_cnt + c1_cnt} strict inequalities)")
    print(f"  Certified UB C_30a <  {U_cert} (12.87114)")
    print(f"  Negative controls:    {rej}/{tot} rejected")
    print(f"  Runtime:              {elapsed_ms} ms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
