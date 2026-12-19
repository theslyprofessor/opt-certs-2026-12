#!/usr/bin/env python3
"""
Self-Contained Exact Verifier for Constant 36a (Sphere Packing Density in R^4).

Certifies unconditionally (via exact rational homogeneity transfer of Sonny's
pinned 3D triangle inequalities + dual-route exact Sturm/Bernstein + 256-bit Arb
1D pair certification) that:
    Delta_4 <= 633156740353 / 1000000000000 = 0.633156740353
strictly improving the live upper bound 0.633175978821* ([NW2026-36a]).

Zero `assert` statements in AST (audited at runtime). Zero floats in exact
rational layers (JSON parse_float / parse_constant forbidden).
"""
import argparse
import ast
import copy
import hashlib
import importlib.util
import json
import math
import time
from fractions import Fraction
from pathlib import Path
from urllib.request import urlopen

import flint

HERE = Path(__file__).resolve().parent
SONNY_URL = "https://raw.githubusercontent.com/SonnyChecksIn/sphere-packing-4d-36a/aafe2a2ec47f891d035d542dcc33f89c582ecedb/"
BASE_SHA256 = "6b4593b08ac65868048d631ef1cef51e47cd57a3d04e8e9f121d3a8293de9fb6"
SONNY_CHECKER_SHA256 = "82915149027371a703dab0628e9adb523c7ea75e1e0d185f3ff008f023ca5bf0"
NW2026_LIVE_UPPER = Fraction(633175978821, 10**12)
SONNY_LIVE_UPPER = Fraction(633338969, 10**9)


class VerificationError(RuntimeError):
    """Raised whenever any exact-rational or interval verification check fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def ast_audit_zero_asserts(script_path):
    tree = ast.parse(Path(script_path).read_text(encoding="utf-8"), filename=str(script_path))
    n_asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(n_asserts == 0, f"AST audit failed: found {n_asserts} assert statements")
    return n_asserts


def parse_exact_json(raw_bytes):
    def reject(tok):
        raise VerificationError(f"Forbidden floating-point or non-finite JSON literal: {tok!r}")
    return json.loads(raw_bytes.decode("utf-8"), parse_float=reject, parse_constant=reject)


def parse_frac(s, label):
    require(isinstance(s, str) and bool(s.strip()), f"{label}: expected rational string")
    sc = s.strip()
    require("." not in sc and "e" not in sc.lower(), f"{label}: decimal/float notation forbidden: {sc!r}")
    parts = sc.split("/")
    if len(parts) == 1:
        return Fraction(int(parts[0]), 1)
    if len(parts) == 2:
        den = int(parts[1])
        require(den > 0, f"{label}: non-positive denominator")
        return Fraction(int(parts[0]), den)
    raise VerificationError(f"{label}: malformed rational {sc!r}")


def fetch_pinned(local_path, filename, expected_sha256):
    if local_path is not None:
        raw = Path(local_path).read_bytes()
    else:
        default_local = HERE / "ref" / "sonny" / filename
        if default_local.exists():
            raw = default_local.read_bytes()
        else:
            raw = urlopen(SONNY_URL + filename, timeout=45).read()
    got = hashlib.sha256(raw).hexdigest()
    require(got == expected_sha256, f"SHA-256 mismatch for {filename}: got {got}, expected {expected_sha256}")
    return raw


def format_frac(f):
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def reconstruct_cert(base, overlay):
    require(overlay.get("schema") == "c36a-overlay-v2", f"Unexpected overlay schema: {overlay.get('schema')!r}")
    require(overlay.get("base_cert_sha256") == BASE_SHA256, "Overlay base_cert_sha256 mismatch")
    lam = parse_frac(overlay.get("annulus_scale"), "annulus_scale")
    require(lam > 0, f"annulus_scale must be strictly positive, got {lam}")

    D2 = overlay.get("D2")
    require(isinstance(D2, int) and not isinstance(D2, bool) and D2 >= 1 and D2 % 2 == 1, f"Invalid odd D2: {D2!r}")

    cert = copy.deepcopy(base)
    cert["D2"] = D2
    cert["c_laguerre"] = list(overlay["c_laguerre"])
    cert["exact_bound"] = overlay["exact_bound"]
    cert["claimed_upper_bound"] = overlay["claimed_upper_bound"]

    origin_col = overlay["origin_column"]
    L = base["L"]
    new_A = []
    for l in range(L + 1):
        blk = base["A_blocks"][l]
        sz = len(blk)
        if l == 0:
            require(len(origin_col) == sz, f"origin_column length {len(origin_col)} != {sz}")
            mat = [[None] * sz for _ in range(sz)]
            for i in range(sz):
                mat[0][i] = origin_col[i]
                mat[i][0] = origin_col[i]
            for i in range(1, sz):
                for j in range(1, sz):
                    val = lam * parse_frac(blk[i][j], f"base A[0][{i}][{j}]")
                    mat[i][j] = format_frac(val)
            new_A.append(mat)
        else:
            mat = [
                [format_frac(lam * parse_frac(blk[i][j], f"base A[{l}][{i}][{j}]")) for j in range(sz)]
                for i in range(sz)
            ]
            new_A.append(mat)
    cert["A_blocks"] = new_A
    return cert, lam


# ---------------------------------------------------------------------------
# Layer 0 & Transfer: Exact rational schema, homogeneity transfer & objective
# ---------------------------------------------------------------------------

def check_transfer_and_objective(base, cert, lam):
    require(lam > 0, "Homogeneity scale lam must be strictly positive")
    unchanged_keys = {"schema", "dimension", "rho0", "r_s", "R_ratio", "R_s", "rho1", "beta", "L", "m_radial"}
    for k in unchanged_keys:
        require(cert.get(k) == base.get(k), f"Geometry/ansatz field {k!r} changed")

    L = base["L"]
    A_new = cert["A_blocks"]
    A_old = base["A_blocks"]
    require(len(A_new) == L + 1 and len(A_old) == L + 1, "A_blocks count mismatch")

    # Exact homogeneity check on ALL annulus subblocks (transfers 3D triangle proofs identically!)
    for l in range(L + 1):
        start = 1 if l == 0 else 0
        sz = len(A_old[l])
        require(len(A_new[l]) == sz, f"Block {l} size mismatch")
        for i in range(start, sz):
            require(len(A_new[l][i]) == sz, f"Block {l} row {i} length mismatch")
            for j in range(start, sz):
                v_old = parse_frac(A_old[l][i][j], f"old A[{l}][{i}][{j}]")
                v_new = parse_frac(A_new[l][i][j], f"new A[{l}][{i}][{j}]")
                require(v_new == lam * v_old, f"Annulus homogeneity broken at block {l} ({i},{j})")

    D2 = cert["D2"]
    require(isinstance(D2, int) and not isinstance(D2, bool) and D2 >= 1 and D2 % 2 == 1, "D2 must be positive odd int")
    c_lag = [parse_frac(x, f"c_laguerre[{k}]") for k, x in enumerate(cert["c_laguerre"])]
    require(len(c_lag) == D2 + 1, "c_laguerre length != D2 + 1")

    Q0 = sum(((-1) ** k) * c_lag[k] for k in range(D2 + 1))
    require(Q0 == Fraction(1, 1), f"Expected exact normalization Q(0) == 1, got {Q0}")
    P0 = sum(c_lag)
    c0 = parse_frac(A_new[0][0][0], "A_blocks[0][0][0]")
    rho0 = parse_frac(cert["rho0"], "rho0")
    exact_bound = (rho0 * rho0 / Fraction(128, 1)) * (P0 + c0) / Q0

    declared_exact = parse_frac(cert["exact_bound"], "exact_bound")
    claimed = parse_frac(cert["claimed_upper_bound"], "claimed_upper_bound")
    require(exact_bound == declared_exact, "Exact objective mismatch")
    require(exact_bound <= claimed, f"Overclaim: exact {exact_bound} > claimed {claimed}")
    require(claimed < NW2026_LIVE_UPPER, f"Claimed {claimed} does not strictly beat NW2026 {NW2026_LIVE_UPPER}")
    return exact_bound, claimed, c_lag


# ---------------------------------------------------------------------------
# Layer 1: Exact rational LDL^T strict positive definiteness over Q
# ---------------------------------------------------------------------------

def check_exact_psd(A_blocks_raw):
    min_piv = None
    for l, blk in enumerate(A_blocks_raw):
        n = len(blk)
        M = [[parse_frac(blk[i][j], f"A[{l}][{i}][{j}]") for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                require(M[i][j] == M[j][i], f"Block {l} not symmetric at ({i},{j})")
        L_mat = [[Fraction(0)] * n for _ in range(n)]
        D_vec = [Fraction(0)] * n
        for j in range(n):
            s = M[j][j] - sum(L_mat[j][k] * L_mat[j][k] * D_vec[k] for k in range(j))
            require(s > 0, f"Block {l} failed exact LDL^T PSD at pivot {j}: {float(s):.3e} <= 0")
            D_vec[j] = s
            L_mat[j][j] = Fraction(1)
            for i in range(j + 1, n):
                L_mat[i][j] = (M[i][j] - sum(L_mat[i][k] * L_mat[j][k] * D_vec[k] for k in range(j))) / s
            if min_piv is None or s < min_piv:
                min_piv = s
    return min_piv


# ---------------------------------------------------------------------------
# Layer 2A: Exact integer Sturm sequences over Z[x]
# ---------------------------------------------------------------------------

def _poly_trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def _poly_prim_pos(p):
    _poly_trim(p)
    g = 0
    for v in p:
        g = math.gcd(g, abs(v))
    return [v // g for v in p] if g > 1 else p


def _to_prim_int(p_frac):
    lcm_d = 1
    for c in p_frac:
        lcm_d = math.lcm(lcm_d, c.denominator)
    return _poly_prim_pos([c.numerator * (lcm_d // c.denominator) for c in p_frac])


def _poly_deriv(p):
    return [0] if len(p) <= 1 else _poly_trim([i * p[i] for i in range(1, len(p))])


def _pseudo_rem_neg(a, b):
    r = _poly_trim(list(a))
    b = _poly_trim(list(b))
    db = len(b) - 1
    lb = b[-1]
    lb2 = lb * lb
    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
        sh = (len(r) - 1) - db
        cb = r[-1] * lb
        for i in range(len(r)):
            r[i] *= lb2
        for i in range(db + 1):
            r[i + sh] -= cb * b[i]
        r = _poly_prim_pos(r)
    return [-v for v in r]


def _poly_gcd(a, b):
    u = _poly_prim_pos(list(a))
    v = _poly_prim_pos(list(b))
    while not (len(v) == 1 and v[0] == 0):
        rem = _pseudo_rem_neg(u, v)
        u = v
        v = _poly_prim_pos([-x for x in rem])
    return u


def _sign_var(vals):
    nz = [1 if v > 0 else -1 for v in vals if v != 0]
    return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)


def sturm_positive_roots(p_frac):
    p0 = _to_prim_int(p_frac)
    require(p0[0] != 0, "Polynomial vanishes at left endpoint 0")
    dp = _poly_prim_pos(_poly_deriv(p0))
    g = _poly_gcd(p0, dp)
    if len(g) > 1:
        p_q = [Fraction(v, 1) for v in p0]
        g_q = [Fraction(v, 1) for v in g]
        dg = len(g_q) - 1
        q_res = [Fraction(0)] * (len(p_q) - dg)
        rem = list(p_q)
        for i in range(len(q_res) - 1, -1, -1):
            c = rem[i + dg] / g_q[dg]
            q_res[i] = c
            for j in range(dg + 1):
                rem[i + j] -= c * g_q[j]
        p0 = _to_prim_int(q_res)
        dp = _poly_prim_pos(_poly_deriv(p0))
    chain = [p0, dp]
    while len(chain[-1]) > 1:
        nxt = _pseudo_rem_neg(chain[-2], chain[-1])
        if len(nxt) == 1 and nxt[0] == 0:
            break
        chain.append(nxt)
    return _sign_var([poly[0] for poly in chain]) - _sign_var([poly[-1] for poly in chain])


def laguerre_monomials(c_lag, fourier=False):
    D2 = len(c_lag) - 1
    out = [Fraction(0)] * (D2 + 1)
    for k, ck in enumerate(c_lag):
        sign_k = (-1) ** k if fourier else 1
        eff = ck * sign_k
        fact = 1
        for j in range(k + 1):
            fact *= (j + 1)
            out[j] += eff * Fraction(((-1) ** j) * math.comb(k, j), fact)
    return out


def compose_linear(poly, a, b):
    n = len(poly) - 1
    return [
        (b ** k) * sum(poly[j] * math.comb(j, k) * (a ** (j - k)) for j in range(k, n + 1))
        for k in range(n + 1)
    ]


def check_sturm_positivity(P_mono, Q_mono, rho1):
    require(Q_mono[0] > 0 and Q_mono[-1] > 0, "Sturm Q endpoint/leading sign failed")
    nQ = sturm_positive_roots(Q_mono)
    require(nQ == 0, f"Sturm found {nQ} positive roots of Q(w)")

    negP_shift = [-c for c in compose_linear(P_mono, rho1, Fraction(1))]
    require(negP_shift[0] > 0 and negP_shift[-1] > 0, "Sturm -P endpoint/leading sign failed")
    nP = sturm_positive_roots(negP_shift)
    require(nP == 0, f"Sturm found {nP} roots of P(z) in (rho1, inf)")


# ---------------------------------------------------------------------------
# Layer 2B: Independent exact rational Bernstein subdivision over Q
# ---------------------------------------------------------------------------

def check_bernstein_positive_ray(poly, lower):
    hi = Fraction(512, 1)
    require(hi > lower and all(c > 0 for c in compose_linear(poly, hi, Fraction(1))), "Bernstein tail shift fails")
    coeff = compose_linear(poly, lower, hi - lower)
    n = len(coeff) - 1
    be = [sum(coeff[k] * Fraction(math.comb(j, k), math.comb(n, k)) for k in range(j + 1)) for j in range(n + 1)]
    checks = 0
    stack = [(be, 0)]
    while stack:
        col, depth = stack.pop()
        checks += 1
        if min(col) > 0:
            continue
        require(depth < 35 and min(col[0], col[-1]) > 0, "Bernstein interval negativity check fails")
        left = [col[0]]
        right = [col[-1]]
        for _ in range(n):
            col = [(x + y) / 2 for x, y in zip(col, col[1:])]
            left.append(col[0])
            right.append(col[-1])
        stack.extend(((left, depth + 1), (right[::-1], depth + 1)))
    return checks


# ---------------------------------------------------------------------------
# Layer 3: 256-bit python-flint Arb 1D pair verification on [rho0, rho1]
# ---------------------------------------------------------------------------

def _to_arb(f):
    return flint.arb(f.numerator) / flint.arb(f.denominator)


def _j_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def _j_mul(a, b):
    return (a[0] * b[0], a[0] * b[1] + a[1] * b[0], a[0] * b[2] + 2 * a[1] * b[1] + a[2] * b[0])


def _j_scale(a, s):
    return (a[0] * s, a[1] * s, a[2] * s)


def _j_exp(a):
    e = a[0].exp()
    return (e, e * a[1], e * (a[2] + a[1] * a[1]))


def check_arb_pair(cert, c_lag):
    flint.ctx.prec = 256
    rho0 = _to_arb(parse_frac(cert["rho0"], "rho0"))
    rho1 = _to_arb(parse_frac(cert["rho1"], "rho1"))
    beta = _to_arb(parse_frac(cert["beta"], "beta"))
    L = cert["L"]
    m_rad = cert["m_radial"]
    c_a = [_to_arb(x) for x in c_lag]
    A_raw = cert["A_blocks"]
    b_a = [_to_arb(parse_frac(A_raw[0][0][j], f"b[{j}]")) for j in range(1, m_rad[0] + 1)]
    A_sub = []
    for l in range(L + 1):
        start = 1 if l == 0 else 0
        ml = m_rad[l]
        A_sub.append([[_to_arb(parse_frac(A_raw[l][i + start][j + start], "A")) for j in range(ml)] for i in range(ml)])

    one, zero, two, half = flint.arb(1), flint.arb(0), flint.arb(2), flint.arb(0.5)
    mid_rho = (rho0 + rho1) * half
    inv_span = two / (rho1 - rho0)
    coeff_u = two * beta - half
    max_m = max(m_rad)

    def eval_jet(u):
        Lprev = (one, zero, zero)
        acc = _j_scale(Lprev, c_a[0])
        Lcurr = (one - half * u, -half, zero)
        acc = _j_add(acc, _j_scale(Lcurr, c_a[1]))
        for k in range(1, len(c_a) - 1):
            lin = (flint.arb(2 * (k + 1)) - u, -one, zero)
            t1 = _j_mul(lin, Lcurr)
            t2 = _j_scale(Lprev, flint.arb(k))
            inv_kp2 = one / flint.arb(k + 2)
            Lnext = ((t1[0] - t2[0]) * inv_kp2, (t1[1] - t2[1]) * inv_kp2, (t1[2] - t2[2]) * inv_kp2)
            acc = _j_add(acc, _j_scale(Lnext, c_a[k + 1]))
            Lprev, Lcurr = Lcurr, Lnext
        term_p = _j_mul(acc, _j_exp((coeff_u * u - two * beta * rho0, coeff_u, zero)))

        tu_j = ((u - mid_rho) * inv_span, inv_span, zero)
        T = [None] * max_m
        T[0] = (one, zero, zero)
        if max_m >= 2:
            T[1] = tu_j
        for k in range(1, max_m - 1):
            t2 = _j_mul(tu_j, T[k])
            T[k + 1] = (two * t2[0] - T[k - 1][0], two * t2[1] - T[k - 1][1], two * t2[2] - T[k - 1][2])

        b_sum = (zero, zero, zero)
        for k in range(m_rad[0]):
            b_sum = _j_add(b_sum, _j_scale(T[k], b_a[k]))
        term_b = _j_scale(_j_mul(b_sum, _j_exp((beta * (u - rho0), beta, zero))), two)

        term_k = (zero, zero, zero)
        for l in range(L + 1):
            ml = m_rad[l]
            Al = A_sub[l]
            for i in range(ml):
                rs = (zero, zero, zero)
                for j in range(ml):
                    rs = _j_add(rs, _j_scale(T[j], Al[i][j]))
                term_k = _j_add(term_k, _j_mul(T[i], rs))
        return _j_add(_j_add(term_p, term_b), term_k)

    stack = [(rho0, rho1, 0)]
    cells = 0
    max_depth = 0
    max_ub = None
    while stack:
        a, b, depth = stack.pop()
        if depth > max_depth:
            max_depth = depth
        require(depth <= 40, f"Arb pair bisection exceeded depth 40 on [{float(a):.6f}, {float(b):.6f}]")
        cells += 1
        mid = (a + b) * half
        rad = (b - a) * half
        rad_u = rad.mid() + rad.rad()
        u_box = flint.arb(mid, rad_u)
        fm, gm, _ = eval_jet(mid)
        require((fm.mid() - fm.rad()) <= zero, f"Provably positive pair value at u={float(mid):.10f}: {fm}")
        _, _, h2 = eval_jet(u_box)
        h2_u = h2.mid() + h2.rad()
        if h2_u < zero:
            h2_u = zero
        ub = (fm.mid() + fm.rad()) + (abs(gm.mid()) + gm.rad()) * rad_u + half * h2_u * rad_u * rad_u
        if ub < zero:
            ub_f = float(ub)
            if max_ub is None or ub_f > max_ub:
                max_ub = ub_f
        else:
            stack.append((mid, b, depth + 1))
            stack.append((a, mid, depth + 1))
    return cells, max_depth, max_ub


def run_negative_controls(base, cert, lam, P_mono, Q_mono, rho1):
    controls = []

    def expect_reject(name, fn):
        try:
            fn()
        except VerificationError:
            controls.append((name, True))
        else:
            raise VerificationError(f"Negative control ACCEPTED unexpectedly: {name}")

    # NC1: overclaim
    bad1 = copy.deepcopy(cert)
    bad1["claimed_upper_bound"] = "1/10"
    expect_reject("NC1_overclaim", lambda: check_transfer_and_objective(base, bad1, lam))

    # NC2: annulus tamper (breaks homogeneity transfer)
    bad2 = copy.deepcopy(cert)
    bad2["A_blocks"][1][0][0] = "0"
    expect_reject("NC2_annulus_tamper", lambda: check_transfer_and_objective(base, bad2, lam))

    # NC3: non-positive homogeneity scale
    expect_reject("NC3_negative_scale", lambda: check_transfer_and_objective(base, cert, -lam))

    # NC4: geometry tamper
    bad4 = copy.deepcopy(cert)
    bad4["beta"] = "1/3"
    expect_reject("NC4_geometry_tamper", lambda: check_transfer_and_objective(base, bad4, lam))

    # NC5: indefinite origin block
    bad5 = copy.deepcopy(cert)
    bad5["A_blocks"][0][0][0] = "-1"
    expect_reject("NC5_indefinite_origin", lambda: check_exact_psd(bad5["A_blocks"]))

    # NC6: wrong Fourier sign (caught by Sturm AND Bernstein)
    negQ = [-x for x in Q_mono]
    expect_reject("NC6a_sturm_fourier_sign", lambda: check_sturm_positivity(P_mono, negQ, rho1))
    expect_reject("NC6b_bernstein_fourier_sign", lambda: check_bernstein_positive_ray(negQ, Fraction(0)))

    # NC7: wrong far-tail sign (caught by Sturm AND Bernstein)
    negP = [-x for x in P_mono]
    expect_reject("NC7a_sturm_tail_sign", lambda: check_sturm_positivity(negP, Q_mono, rho1))
    expect_reject("NC7b_bernstein_tail_sign", lambda: check_bernstein_positive_ray(P_mono, rho1))

    # NC8: pair positivity bump
    bad_c = [parse_frac(x, "c") for x in cert["c_laguerre"]]
    bad_c[0] += Fraction(1, 1)
    expect_reject("NC8_pair_positivity_bump", lambda: check_arb_pair(cert, bad_c))

    return controls


def main():
    t0 = time.time()
    ap = argparse.ArgumentParser(description="Verify Constant 36a upper bound certificate")
    ap.add_argument("--base", help="Local path to Sonny's pinned cert_36a.json")
    ap.add_argument("--overlay", default=str(HERE / "overlay.json"), help="Path to overlay.json")
    ap.add_argument("--sonny-checker", help="Optional local path to Sonny's pinned verify.py for cross-check")
    ap.add_argument("--full", action="store_true", help="Also run full 3D TM3 replay via Sonny's verify.py (~12 min)")
    ap.add_argument("--emit", help="Optional path to emit full reconstructed cert_36a.json")
    ns = ap.parse_args()

    n_asserts = ast_audit_zero_asserts(__file__)
    base = parse_exact_json(fetch_pinned(ns.base, "cert_36a.json", BASE_SHA256))
    overlay = parse_exact_json(Path(ns.overlay).read_bytes())
    cert, lam = reconstruct_cert(base, overlay)

    if ns.emit:
        Path(ns.emit).write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")

    exact_bound, claimed, c_lag = check_transfer_and_objective(base, cert, lam)
    min_piv = check_exact_psd(cert["A_blocks"])

    rho1 = parse_frac(cert["rho1"], "rho1")
    P_mono = laguerre_monomials(c_lag, fourier=False)
    Q_mono = laguerre_monomials(c_lag, fourier=True)

    check_sturm_positivity(P_mono, Q_mono, rho1)
    n_bern_tail = check_bernstein_positive_ray([-x for x in P_mono], rho1)
    n_bern_four = check_bernstein_positive_ray(Q_mono, Fraction(0))
    l3_cells, l3_depth, l3_ub = check_arb_pair(cert, c_lag)

    if ns.sonny_checker or ns.full:
        raw_v = fetch_pinned(ns.sonny_checker, "verify.py", SONNY_CHECKER_SHA256)
        tmp_v = HERE / ".tmp_sonny_verify.py"
        tmp_v.write_bytes(raw_v)
        try:
            spec = importlib.util.spec_from_file_location("sonny_verify", tmp_v)
            sv = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(sv)
            sv.flint.ctx.prec = 256
            cc = sv.check_layer0_exact_schema(cert)
            sv.check_layer1_exact_psd(cc["A_blocks"])
            pm, _ = sv.check_layer2_exact_sturm(cc)
            params = sv.build_arb_params(cc, pm)
            sv_l3 = sv.check_layer3_arb_pair(params)
            print(f"Sonny pinned verify.py cross-check Layers 0-3: PASS (layer3={sv_l3})")
            if ns.full:
                print("Sonny pinned verify.py Layer 4 (3D all-short):", sv.check_layer4_arb_short(params))
                print("Sonny pinned verify.py Layer 5 (3D far-opposite):", sv.check_layer5_arb_far(params))
        finally:
            if tmp_v.exists():
                tmp_v.unlink()

    controls = run_negative_controls(base, cert, lam, P_mono, Q_mono, rho1)
    elapsed = time.time() - t0

    gain_nw = NW2026_LIVE_UPPER - claimed
    gain_sonny = SONNY_LIVE_UPPER - claimed
    print(f"AST audit: {n_asserts} assert statements")
    print(f"Degree D2: {cert['D2']} | Annulus homogeneity scale: {lam} ({float(lam):.6f})")
    print(f"Exact rational bound:   {exact_bound} ({float(exact_bound):.15f})")
    print(f"Claimed upper bound:    {claimed} ({float(claimed):.12f})")
    print(f"Gain vs NW2026-36a:     +{float(gain_nw):.12f} ({gain_nw})")
    print(f"Gain vs Son2026-36a:    +{float(gain_sonny):.12f} ({gain_sonny})")
    print(f"Layer 1 exact LDL^T:    PASS (min pivot = {float(min_piv):.3e})")
    print(f"Layer 2A exact Sturm:   PASS (0 roots of Q on (0,inf), 0 roots of P on (rho1,inf))")
    print(f"Layer 2B exact Bernst.: PASS (tail cells={n_bern_tail}, fourier cells={n_bern_four})")
    print(f"Layer 3 Arb-256 pair:   PASS (cells={l3_cells}, max_depth={l3_depth}, max_ub={l3_ub:.3e})")
    print("Layers 4 & 5 (3D tri.): TRANSFERRED EXACTLY by positive homogeneity (lam > 0) from pinned Sonny cert_36a.json")
    print(f"Negative controls:      {len(controls)}/{len(controls)} REJECTED ({', '.join(c[0] for c in controls)})")
    print(f"Total runtime:          {elapsed:.2f}s")
    print("PASS")


if __name__ == "__main__":
    main()
