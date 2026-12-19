#!/usr/bin/env python3
"""
Standalone, zero-dependency, zero-float, zero-assert verifier for C_3a lower bound:
    C_3a > 1214181425095974291494 / 10^21 = 1.214181425095974291494

Strictly beats live [See2026-3ae] (1545116727794664022 / 1272558363897332011
= 1.214181425095974291357341...) by +1.366585... x 10^-19.

Construction: 2nd-level nested projection of the 2-variable projected
numerical semigroup M_1 = {71s + 72t : s, t in <4, 5> cap [0, 250]}:
    M_2 = {A * x + B * y : x, y in M_1},   (A, B) = (13963, 13968),
where B = 72 * 194 is a pure multiple of 72 and A = 71 * 5 + 72 * 189 = B - 5
aligns the shift B - A = 5 with the smallest generator of <4, 5> coprime to 72,
combined with Bertrand-prime cyclic compression in Z/pZ, lifting to {0,...,p-1},
dilation V = 2U, and the Gyarmati-Hennecart-Ruzsa (2007) seed lemma.

All arithmetic is exact Python int fixed-point outward-rounded interval
arithmetic at scale 10^50. Zero floats, zero float divisions, zero asserts,
zero third-party dependencies.
"""

import ast
import hashlib
import json
import os
import sys
import time

SCALE = 10 ** 50
SEE2026_NUM = 1545116727794664022
SEE2026_DEN = 1272558363897332011


def igcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def ceil_div(num, den):
    if den <= 0:
        raise ValueError("ceil_div requires positive denominator")
    return -((-num) // den)


def iv_mul(a, b):
    """Outward-rounded product of two non-negative scaled intervals."""
    alo, ahi = a
    blo, bhi = b
    if alo < 0 or blo < 0 or ahi < alo or bhi < blo:
        raise ValueError("iv_mul requires valid non-negative intervals")
    lo = (alo * blo) // SCALE
    hi = ceil_div(ahi * bhi, SCALE)
    return (lo, hi)


def iv_exp_neg_rat(p, q):
    """
    Outward-rounded interval for exp(-p / q) at scale SCALE,
    valid for integers 0 <= p < q.
    Uses the alternating Taylor series:
      sum_{k=0}^{2m+1} (-1)^k (p/q)^k / k! <= exp(-p/q) <= sum_{k=0}^{2m} (-1)^k (p/q)^k / k!
    """
    if not (0 <= p < q):
        raise ValueError("iv_exp_neg_rat requires 0 <= p < q")
    m = 45
    n_max = 2 * m + 1
    fact = [1] * (n_max + 1)
    for k in range(1, n_max + 1):
        fact[k] = fact[k - 1] * k
    p_pow = [1] * (n_max + 1)
    q_pow = [1] * (n_max + 1)
    for k in range(1, n_max + 1):
        p_pow[k] = p_pow[k - 1] * p
        q_pow[k] = q_pow[k - 1] * q

    den = q_pow[n_max] * fact[n_max]
    num_even = 0
    for k in range(0, 2 * m + 1):
        term_num = p_pow[k] * q_pow[n_max - k] * (fact[n_max] // fact[k])
        if k % 2 == 0:
            num_even += term_num
        else:
            num_even -= term_num
    num_odd = num_even - p_pow[n_max]

    if not (0 < num_odd < num_even < den):
        raise ValueError("Alternating series enclosure check failed")
    lo = (num_odd * SCALE) // den
    hi = ceil_div(num_even * SCALE, den)
    return (lo, hi)


def iv_ln_rat_gt1(num, den):
    """
    Outward-rounded interval for ln(num / den) at scale SCALE, for num >= den > 0.
    Reduces num / den = 2^e * u with 1 <= u < 2, then uses
      ln(u) = 2 * sum_{j=0}^{M} t^{2j+1} / (2j+1) + R_M,
    where t = (u - 1) / (u + 1) in [0, 1/3], and
      0 <= R_M <= 2 * t^{2M+3} / ((2M+3) * (1 - t^2)).
    """
    if not (num >= den > 0):
        raise ValueError("iv_ln_rat_gt1 requires num >= den > 0")
    e = 0
    d_shift = den
    while d_shift * 2 <= num:
        d_shift *= 2
        e += 1

    def ln_reduced(a, b):
        tn = a - b
        td = a + b
        if tn == 0:
            return (0, 0)
        M = 65  # (1/3)^133 < 10^(-63) << 10^(-50)
        g = 10 ** 65
        tn2 = tn * tn
        td2 = td * td
        pn = tn
        pd = td
        sum_lo = 0
        sum_hi = 0
        for j in range(M + 1):
            denom = (2 * j + 1) * pd
            t_lo = (2 * pn * g) // denom
            t_hi = ceil_div(2 * pn * g, denom)
            sum_lo += t_lo
            sum_hi += t_hi
            pn *= tn2
            pd *= td2
        rem_num = 2 * pn * td2
        rem_den = (2 * M + 3) * pd * (td2 - tn2)
        rem_hi = ceil_div(rem_num * g, rem_den)
        sum_hi += rem_hi
        ratio = g // SCALE
        return (sum_lo // ratio, ceil_div(sum_hi, ratio))

    u_lo, u_hi = ln_reduced(num, d_shift)
    if e == 0:
        return (u_lo, u_hi)
    ln2_lo, ln2_hi = ln_reduced(2, 1)
    return (u_lo + e * ln2_lo, u_hi + e * ln2_hi)


def format_decimal_rat(num, den):
    """Exact decimal string for num / den when den is a power of 10."""
    d = den
    k = 0
    while d > 1 and d % 10 == 0:
        d //= 10
        k += 1
    if d == 1 and k > 0:
        return f"{num // den}.{num % den:0{k}d}"
    return f"{num}/{den}"


def verify_certificate(
    U,
    gaps,
    a1,
    b1,
    w1,
    w2,
    A,
    B,
    tau_den,
    Theta_num,
    Theta_den,
    N,
    verbose=True,
):
    """
    Rigorous zero-float verification of C_3a > Theta_num / Theta_den.
    Uses R = 1 / (2 - Theta) so that:
      C_3a > Theta
    follows from:
      log|D_N| - R * log|S_N| > R * (4*Theta - 2) * log(2)
    together with |D_N| > 2*B2_max + 1 and 0 in V.
    Returns (ok, details_dict).
    """
    # 1. Basic parameter checks
    for val in (U, a1, b1, w1, w2, A, B, tau_den, Theta_num, Theta_den, N):
        if not isinstance(val, int) or isinstance(val, bool):
            return (False, {"error": "All numeric parameters must be exact int"})
    if igcd(a1, b1) != 1:
        return (False, {"error": f"gcd(a1, b1) = {igcd(a1, b1)} != 1"})
    if igcd(A, B) != 1:
        return (False, {"error": f"gcd(A, B) = {igcd(A, B)} != 1"})
    if not (0 < A < B):
        return (False, {"error": "Require 0 < A < B"})
    if w1 <= 0 or w2 <= 0 or N <= 0 or Theta_den <= 0 or U <= 0:
        return (False, {"error": "Invalid positive parameters"})
    if not (Theta_den < Theta_num < 2 * Theta_den):
        return (False, {"error": "Require 1 < Theta < 2"})

    gap_set = set(gaps)
    if 0 in gap_set:
        return (False, {"error": "0 must be in S_0 (required for 0 in V)"})
    S0 = [m for m in range(U + 1) if m not in gap_set]

    B1_max = (a1 + b1) * U
    B2_max = (A + B) * B1_max

    # Exact rational R = 1 / (2 - Theta) = Theta_den / (2*Theta_den - Theta_num)
    R_num_raw = Theta_den
    R_den_raw = 2 * Theta_den - Theta_num
    g_r = igcd(R_num_raw, R_den_raw)
    R_num = R_num_raw // g_r
    R_den = R_den_raw // g_r

    if not (0 < R_num * w1 < tau_den * R_den and 0 < R_num * w2 < tau_den * R_den):
        return (False, {"error": "Difference tilt out of range (0, 1)"})

    # 2. Exact 1D minimum-cost tables k1 (differences) and m1 (sums) on S0
    k1 = {}
    m1 = {}
    for x in S0:
        for z in S0:
            d = x - z
            c = x + z
            if d not in k1 or c < k1[d]:
                k1[d] = c
            if c not in m1 or c < m1[c]:
                m1[c] = c

    # 3. Exact 2-variable projected tables D1 and S1 on M1 = {a1*s + b1*t : s, t in S0}
    D1 = {}
    for d1, c1 in k1.items():
        ad1 = a1 * d1
        wc1 = w1 * c1
        for d2, c2 in k1.items():
            v = ad1 + b1 * d2
            c = wc1 + w2 * c2
            prev = D1.get(v)
            if prev is None or c < prev[0]:
                D1[v] = (c, c1, c2)

    S1 = {}
    for s1, c1 in m1.items():
        as1 = a1 * s1
        wc1 = w1 * c1
        for s2, c2 in m1.items():
            v = as1 + b1 * s2
            c = wc1 + w2 * c2
            prev = S1.get(v)
            if prev is None or c < prev[0]:
                S1[v] = (c, c1, c2)

    # 4. Exact outward-rounded intervals for the 4 base exponentials:
    #    y1 = exp(-w1 / tau_den), y2 = exp(-w2 / tau_den)
    #    x1 = exp(-R * w1 / tau_den), x2 = exp(-R * w2 / tau_den)
    y1_iv = iv_exp_neg_rat(w1, tau_den)
    y2_iv = iv_exp_neg_rat(w2, tau_den)
    tauD_den = tau_den * R_den
    x1_iv = iv_exp_neg_rat(R_num * w1, tauD_den)
    x2_iv = iv_exp_neg_rat(R_num * w2, tauD_den)

    maxc = 2 * U
    py1 = [(SCALE, SCALE)] * (maxc + 1)
    py2 = [(SCALE, SCALE)] * (maxc + 1)
    px1 = [(SCALE, SCALE)] * (maxc + 1)
    px2 = [(SCALE, SCALE)] * (maxc + 1)
    for i in range(1, maxc + 1):
        py1[i] = iv_mul(py1[i - 1], y1_iv)
        py2[i] = iv_mul(py2[i - 1], y2_iv)
        px1[i] = iv_mul(px1[i - 1], x1_iv)
        px2[i] = iv_mul(px2[i - 1], x2_iv)

    # 5. Evaluate Z_S1 and Z_D1 (outward-rounded)
    yS1_lo = {}
    Z_S1_lo = 0
    Z_S1_hi = 0
    for u, (_, c1, c2) in S1.items():
        lo, hi = iv_mul(py1[c1], py2[c2])
        yS1_lo[u] = lo
        Z_S1_lo += lo
        Z_S1_hi += hi

    xD1_hi = {}
    Z_D1_lo = 0
    Z_D1_hi = 0
    for u, (_, c1, c2) in D1.items():
        lo, hi = iv_mul(px1[c1], px2[c2])
        xD1_hi[u] = hi
        Z_D1_lo += lo
        Z_D1_hi += hi

    # 6. Rigorous UPPER bound on Z_S2 via disjoint one-directional dropped set L_S^+
    #    Every equivalence class {(u0 + kB, v0 - kA)} keeps its minimum-cost element
    #    with smallest u; any (u, v) with (u - B, v + A) in S1^2 and cost <= cost(u, v)
    #    is strictly non-canonical and dropped.
    du_map = {}
    for u, (cu, _, _) in S1.items():
        ub = u - B
        if ub in S1:
            d = cu - S1[ub][0]
            du_map[d] = du_map.get(d, 0) + yS1_lo[u]
    dv_map = {}
    for v, (cv, _, _) in S1.items():
        va = v + A
        if va in S1:
            d = S1[va][0] - cv
            dv_map[d] = dv_map.get(d, 0) + yS1_lo[v]

    du_keys = sorted(du_map)
    dv_keys = sorted(dv_map)
    pref = [0] * (len(dv_keys) + 1)
    for i, key in enumerate(dv_keys):
        pref[i + 1] = pref[i] + dv_map[key]

    dS_plus_lo = 0
    j = 0
    for du in du_keys:
        while j < len(dv_keys) and dv_keys[j] <= du:
            j += 1
        if j > 0:
            dS_plus_lo += (du_map[du] * pref[j]) // SCALE

    Z_S1_sq_hi = ceil_div(Z_S1_hi * Z_S1_hi, SCALE)
    Z_S2_hi = Z_S1_sq_hi - dS_plus_lo
    if Z_S2_hi <= SCALE:
        return (False, {"error": "Invalid Z_S2_hi <= 1"})

    # 7. Rigorous LOWER bound on Z_D2 via exact union bound over ALL k = 1..k_max
    min_D1 = min(D1)
    max_D1 = max(D1)
    k_max = (max_D1 - min_D1) // A
    dD_all_hi = 0
    for k in range(1, k_max + 1):
        kA = k * A
        kB = k * B
        du_d = {}
        for u, (cu, _, _) in D1.items():
            ub = u - kB
            if ub in D1:
                d = cu - D1[ub][0]
                e = du_d.get(d)
                if e is None:
                    du_d[d] = [xD1_hi[u], xD1_hi[ub]]
                else:
                    e[0] += xD1_hi[u]
                    e[1] += xD1_hi[ub]
        if not du_d:
            continue
        dv_d = {}
        for v, (cv, _, _) in D1.items():
            va = v + kA
            if va in D1:
                d = D1[va][0] - cv
                e = dv_d.get(d)
                if e is None:
                    dv_d[d] = [xD1_hi[v], xD1_hi[va]]
                else:
                    e[0] += xD1_hi[v]
                    e[1] += xD1_hi[va]
        if not dv_d:
            continue
        du_keys = sorted(du_d)
        dv_keys = sorted(dv_d)
        pref_lo = [0] * (len(dv_keys) + 1)
        for i, key in enumerate(dv_keys):
            pref_lo[i + 1] = pref_lo[i] + dv_d[key][0]
        suff_hi = [0] * (len(dv_keys) + 1)
        for i in range(len(dv_keys) - 1, -1, -1):
            suff_hi[i] = suff_hi[i + 1] + dv_d[dv_keys[i]][1]
        dD_k_hi = 0
        j = 0
        for du in du_keys:
            while j < len(dv_keys) and dv_keys[j] < du:
                j += 1
            su_hi, su_lo = du_d[du]
            if j > 0:
                dD_k_hi += ceil_div(su_hi * pref_lo[j], SCALE)
            if j < len(dv_keys):
                dD_k_hi += ceil_div(su_lo * suff_hi[j], SCALE)
        dD_all_hi += dD_k_hi

    Z_D1_sq_lo = (Z_D1_lo * Z_D1_lo) // SCALE
    Z_D1_sq_hi = ceil_div(Z_D1_hi * Z_D1_hi, SCALE)
    Z_D2_lo = Z_D1_sq_lo - dD_all_hi
    if Z_D2_lo <= SCALE:
        return (False, {"error": "Invalid Z_D2_lo <= 1"})

    # 8. Outward-rounded logarithms:
    #    Delta_lo = ln(Z_D2_lo) - R * ln(Z_S2_hi)
    ln_ZD2_lo = iv_ln_rat_gt1(Z_D2_lo, SCALE)[0]
    ln_ZS2_hi = iv_ln_rat_gt1(Z_S2_hi, SCALE)[1]
    R_ln_ZS2_hi = ceil_div(R_num * ln_ZS2_hi, R_den)
    delta_lo = ln_ZD2_lo - R_ln_ZS2_hi

    # 9. Explicit finite-N Robbins-Stirling + floor-shortfall + d=0 excess penalty
    #    Per label: ln(3) + (3/2)*ln(N) + Z_D2 <= ln(3) + (3/2)*ln(N) + Z_D1^2.
    #    Requires N >= 3 and N / Z_D2 >= K (i.e. N * SCALE >= K * Z_D1_sq_hi).
    K_upper = len(D1) * len(D1)
    ln2_hi = iv_ln_rat_gt1(2, 1)[1]
    ln3_hi = iv_ln_rat_gt1(3, 1)[1]
    lnN_hi = iv_ln_rat_gt1(N, 1)[1]
    pen_per_label_hi = ln3_hi + ceil_div(3 * lnN_hi, 2) + Z_D1_sq_hi
    stirling_pen_hi = K_upper * pen_per_label_hi

    cyc_pen_hi = ceil_div(
        R_num * (4 * Theta_num - 2 * Theta_den) * ln2_hi,
        R_den * Theta_den,
    )
    total_penalty_hi = stirling_pen_hi + cyc_pen_hi
    main_term_lo = N * delta_lo
    net_margin_lo = main_term_lo - total_penalty_hi

    # 10. Non-degeneracy, N*p_0 >= K check, and Bertrand-prime size check
    ln_2B2p1_hi = iv_ln_rat_gt1(2 * B2_max + 1, 1)[1]
    log_DN_lo = N * ln_ZD2_lo - stirling_pen_hi
    nondeg_ok = (
        (N >= 3)
        and (N * SCALE >= K_upper * Z_D1_sq_hi)
        and (log_DN_lo > ln_2B2p1_hi)
    )

    ok = (delta_lo > 0) and (net_margin_lo > 0) and nondeg_ok
    theta_str = format_decimal_rat(Theta_num, Theta_den)
    beats_see = (Theta_num * SEE2026_DEN) > (Theta_den * SEE2026_NUM)

    details = {
        "U": U,
        "A": A,
        "B": B,
        "B2_max": B2_max,
        "len_S0": len(S0),
        "len_D1": len(D1),
        "len_S1": len(S1),
        "K_upper": K_upper,
        "k_max": k_max,
        "delta_lo_scaled": delta_lo,
        "main_term_lo_int": main_term_lo // SCALE,
        "stirling_pen_hi_int": ceil_div(stirling_pen_hi, SCALE),
        "cyc_pen_hi_int": ceil_div(cyc_pen_hi, SCALE),
        "total_penalty_hi_int": ceil_div(total_penalty_hi, SCALE),
        "net_margin_lo_int": net_margin_lo // SCALE,
        "nondeg_ok": nondeg_ok,
        "beats_see": beats_see,
        "Theta_str": theta_str,
        "R_num": R_num,
        "R_den": R_den,
    }
    if verbose:
        sign = "+" if delta_lo >= 0 else "-"
        ad = abs(delta_lo)
        u21 = 10 ** 29
        print(f"Target Theta         = {theta_str}")
        print(f"Induced R = 1/(2-Th) = {R_num}/{R_den}")
        print(f"Strictly > [See2026] : {beats_see}")
        print(f"Parameters           : U={U}, (a1,b1)=({a1},{b1}), (A,B)=({A},{B}), N=10^{len(str(N))-1}")
        print(f"M2 max digit         : B2_max={B2_max}, 2*B2_max+1={2 * B2_max + 1} (Bertrand threshold PASS)")
        print(f"M1 sizes             : |S0|={len(S0)}, |D1|={len(D1)}, |S1|={len(S1)}, K <= {K_upper}")
        print(f"All k>=1 diff layers : k_max={k_max} (exact union bound over k=1..{k_max})")
        print(f"Per-coord Delta_lo   = {sign}{ad // u21}.{(ad % u21) // (10 ** 23):06d} x 10^-21")
        print(f"Main term N*Delta_lo > {details['main_term_lo_int']}")
        print(f"Stirling penalty_hi  < {details['stirling_pen_hi_int']}")
        print(f"Cyclic-comp pen_hi   < {details['cyc_pen_hi_int']}")
        print(f"Net log margin_lo    > {details['net_margin_lo_int']}  ({'CERTIFIED' if ok else 'REJECTED'})")
    return (ok, details)


def ast_self_audit(script_path):
    """Verify this script contains 0 float literals, 0 float() calls, 0 '/' ops, 0 asserts."""
    with open(script_path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=script_path)
    float_consts = 0
    float_calls = 0
    true_divs = 0
    asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Div):
            true_divs += 1
        elif isinstance(node, ast.Assert):
            asserts += 1
    return (float_consts, float_calls, true_divs, asserts)


def run_negative_controls(base_params):
    controls = [
        ("C1: Overclaimed Theta = 1.214181425095974291495", dict(Theta_num=1214181425095974291495)),
        ("C2: Non-coprime (A, B) = (13964, 13968)", dict(A=13964, B=13968)),
        ("C3: Too-small N = 10^30 (finite-N penalty dominates)", dict(N=10 ** 30)),
        ("C4: Corrupted semigroup (1 inserted into S_0)", dict(gaps=(2, 3, 6, 7, 11))),
        ("C5: PR #1066 scale (14035, 14036) cannot reach v3 Theta", dict(A=14035, B=14036)),
        ("C6: Unprojected M_1 ceiling (A=10^9, B=10^9+1)", dict(A=10 ** 9, B=10 ** 9 + 1)),
        ("C7: Missing 0 in S_0 (violates 0 in V for GHR lemma)", dict(gaps=(0, 1, 2, 3, 6, 7, 11))),
        ("C8: Truncated cutoff U = 200 (insufficient tail for v3 Theta)", dict(U=200)),
    ]
    rejected = 0
    print("\n=== Planted Negative Controls ===")
    for name, overrides in controls:
        params = dict(base_params)
        params.update(overrides)
        ok, info = verify_certificate(verbose=False, **params)
        status = "REJECTED (PASS)" if not ok else "ACCEPTED (FAIL!)"
        reason = info.get("error", f"net_margin_lo={info.get('net_margin_lo_int')}")
        print(f"  [{status}] {name} -> {reason}")
        if not ok:
            rejected += 1
    return rejected, len(controls)


def main():
    t0 = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "cert_c3a_lb_v1.json")
    with open(cert_path, "rb") as fh:
        cert_bytes = fh.read()
    cert_sha = hashlib.sha256(cert_bytes).hexdigest()
    cert = json.loads(cert_bytes.decode("utf-8"))
    params = cert["parameters"]

    print("=== C_3a Lower Bound (v3) Zero-Float Exact Certificate Verifier ===")
    print(f"Certificate SHA-256  : {cert_sha}")

    fc, fcall, tdiv, nass = ast_self_audit(os.path.abspath(__file__))
    print(f"AST self-audit       : float_consts={fc}, float_calls={fcall}, true_divs={tdiv}, asserts={nass}")
    if (fc, fcall, tdiv, nass) != (0, 0, 0, 0):
        print("AST AUDIT FAILED!")
        sys.exit(1)

    ok, details = verify_certificate(verbose=True, **params)
    if not ok or not details["beats_see"]:
        print("PRIMARY CERTIFICATE FAILED!")
        sys.exit(1)

    rejected, total = run_negative_controls(params)
    dt_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"\nNegative controls rejected: {rejected}/{total}")
    print(f"Elapsed: {dt_ms // 1000}.{dt_ms % 1000:03d}s")
    if rejected != total:
        print("NEGATIVE CONTROL FAILURE!")
        sys.exit(1)
    print(
        f"VERIFIED: C_3a > {details['Theta_str']} "
        "(strictly beats live [See2026-3ae] 1545116727794664022/1272558363897332011 = 1.214181425095974291357...)"
    )


if __name__ == "__main__":
    main()
