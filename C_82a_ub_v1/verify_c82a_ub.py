#!/usr/bin/env python3
"""Independent zero-float, zero-assert python-flint Arb verifier for C_82a
Doche limit-point upper-bound certificates (schema: do-limit-point-v1).

Usage:
    python verify_c82a_ub.py <cert.json> <target_num/target_den> [--controls] [--audit]
"""
import ast
import copy
import json
import sys
import time
from fractions import Fraction
from flint import arb, acb, fmpz, fmpz_poly, ctx


def reject(reason):
    raise ValueError(reason)


def is_exact_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def check_hypotheses(cert):
    if not isinstance(cert, dict):
        reject("certificate root must be a JSON object")
    if cert.get("schema") != "do-limit-point-v1":
        reject("bad schema: expected do-limit-point-v1")
    if cert.get("T") != [1, -1, 0]:
        reject("bad T: expected [1, -1, 0]")
    D = cert.get("D")
    q_den = cert.get("q_den")
    if not is_exact_int(D) or D <= 0:
        reject("D must be a positive integer")
    if not is_exact_int(q_den) or q_den <= 0:
        reject("q_den must be a positive integer")

    denoms = cert.get("denominators")
    nums = cert.get("numerators")
    if not isinstance(denoms, list) or len(denoms) == 0:
        reject("denominators must be a non-empty list")
    if not isinstance(nums, list) or len(nums) == 0:
        reject("numerators must be a non-empty list")

    den_polys = []
    den_mults = []
    deg_sum = 0
    for idx, r in enumerate(denoms):
        if not isinstance(r, dict):
            reject(f"denominator {idx} must be an object")
        c = r.get("coeffs_desc")
        m = r.get("mult")
        if not isinstance(c, list) or len(c) < 2 or not all(is_exact_int(v) for v in c):
            reject(f"denominator {idx} coeffs_desc must be int list of len >= 2")
        if c[0] != 1:
            reject(f"denominator {idx} is not monic (lc={c[0]})")
        if not is_exact_int(m) or m <= 0:
            reject(f"denominator {idx} mult must be a positive integer")
        deg = len(c) - 1
        deg_sum += m * deg
        den_polys.append(fmpz_poly(list(reversed(c))))
        den_mults.append(m)

    if deg_sum != D:
        reject(f"degree sum mismatch: sum m_j deg(R_j) = {deg_sum} != D = {D}")

    num_polys = []
    num_qnums = []
    num_deg_sum = 0
    for idx, s in enumerate(nums):
        if not isinstance(s, dict):
            reject(f"numerator {idx} must be an object")
        c = s.get("coeffs_desc")
        qn = s.get("q_num")
        if not isinstance(c, list) or len(c) < 1 or not all(is_exact_int(v) for v in c):
            reject(f"numerator {idx} coeffs_desc must be non-empty int list")
        if c[0] == 0:
            reject(f"numerator {idx} has zero leading coefficient")
        if not is_exact_int(qn) or qn <= 0:
            reject(f"numerator {idx} q_num must be a positive integer")
        deg = len(c) - 1
        num_deg_sum += qn * deg
        num_polys.append(fmpz_poly(list(reversed(c))))
        num_qnums.append(qn)

    if num_deg_sum >= D * q_den:
        reject(f"deg(A)/D >= 1: sum q_num*deg = {num_deg_sum} >= D*q_den = {D * q_den}")

    # H3: exact integer coprimality over Q for every (S_i, R_j) pair
    for i, sp in enumerate(num_polys):
        for j, rp in enumerate(den_polys):
            if sp.gcd(rp).degree() != 0:
                reject(f"non-coprime pair: numerator {i}, denominator {j}")

    return D, q_den, den_polys, den_mults, num_polys, num_qnums


def arb_upper(x):
    return x.upper()


def arb_lower(x):
    return x.lower()


def acb_abs_interval(z):
    """Enclose |z| rigorously as an arb ball."""
    return abs(z)


def poly_roots_certified(p, prec):
    """Return list of (acb_ball, multiplicity) enclosing all complex roots of p."""
    ctx.prec = prec
    rts = p.complex_roots()
    total = sum(m for _, m in rts)
    if total != p.degree():
        reject(f"root count mismatch: got {total}, expected {p.degree()}")
    return rts


def mahler_upper_bound(D, den_polys, den_mults, prec=384):
    ctx.prec = prec
    T = fmpz_poly([0, 1, -1])
    one = arb(1)
    zero = arb(0)
    total_hi = arb(0)
    den_roots = []
    for j, (rp, mult) in enumerate(zip(den_polys, den_mults)):
        P = rp(T)
        rts = poly_roots_certified(P, prec)
        logM_hi = arb(0)
        for z, m in rts:
            az_hi = abs(z).upper()
            if az_hi > one:
                lm = arb(az_hi).log().upper()
                if lm > zero:
                    logM_hi = (logM_hi + arb(m) * lm).upper()
        w_j = (arb(mult) / arb(D)).upper()
        total_hi = (total_hi + w_j * logM_hi).upper()
        # Also enclose roots of R_j(w) itself for integral evaluation
        den_roots.append((rp, poly_roots_certified(rp, prec)))
    return total_hi, den_roots


def eval_log_abs_from_roots_ball(w_ball, rts, lc_log_ball, want_upper):
    """Enclose log|F(w_ball)| using certified roots.
    If want_upper is False and any |w_ball - rho| contains 0, returns None (need bisect)."""
    zero = arb(0)
    acc = lc_log_ball
    for rho, mult in rts:
        dist = abs(w_ball - rho)
        if not want_upper:
            d_lo = dist.lower()
            if d_lo <= zero:
                return None
            ld = arb(d_lo).log().lower()
            acc = (acc + arb(mult) * ld).lower()
        else:
            d_hi = dist.upper()
            ld = arb(d_hi).log().upper()
            acc = (acc + arb(mult) * ld).upper()
    return acc


def eval_g_interval(t_ball, num_data, den_data):
    """Return (g_lo, g_hi) on w(t_ball) = e^{it}(1 - e^{it}), or None if bisect needed."""
    it = acb(0, 1) * acb(t_ball)
    z = it.exp()
    w = z * (acb(1) - z)

    # Numerators: +w_i * log|S_i(w)|
    # Note: a numerator root on w(t) sends log|S_i| -> -inf, which only lowers g(t)!
    num_hi = arb(0)
    num_lo = arb(0)
    num_has_root = False
    for w_lo, w_hi, rts, lc_log_lo, lc_log_hi in num_data:
        hi_v = eval_log_abs_from_roots_ball(w, rts, lc_log_hi, True)
        if hi_v is None:
            return None
        if hi_v >= arb(0):
            num_hi = (num_hi + w_hi * hi_v).upper()
        else:
            num_hi = (num_hi + w_lo * hi_v).upper()
        lo_v = eval_log_abs_from_roots_ball(w, rts, lc_log_lo, False)
        if lo_v is None:
            num_has_root = True
        elif not num_has_root:
            if lo_v >= arb(0):
                num_lo = (num_lo + w_lo * lo_v).lower()
            else:
                num_lo = (num_lo + w_hi * lo_v).lower()

    # Denominators: -v_j * log|R_j(w)|
    den_hi = arb(0)
    den_lo = arb(0)
    for v_lo, v_hi, rts, lc_log_lo, lc_log_hi in den_data:
        hi_v = eval_log_abs_from_roots_ball(w, rts, lc_log_hi, True)
        lo_v = eval_log_abs_from_roots_ball(w, rts, lc_log_lo, False)
        if lo_v is None:
            return None
        if hi_v >= arb(0):
            den_hi = (den_hi + v_hi * hi_v).upper()
        else:
            den_hi = (den_hi + v_lo * hi_v).upper()
        if lo_v >= arb(0):
            den_lo = (den_lo + v_lo * lo_v).lower()
        else:
            den_lo = (den_lo + v_hi * lo_v).lower()

    g_hi = (num_hi - den_lo).upper()
    g_lo = None if num_has_root else (num_lo - den_hi).lower()
    return g_lo, g_hi


def interval_from_endpoints(a, b):
    mid = (a + b) / arb(2)
    rad = (b - a) / arb(2)
    return mid.union(a).union(b)


def integrate_positive_part(D, q_den, den_roots, den_mults, num_polys, num_qnums, prec=256, init_panels=1024, tol_num=1, tol_den=10**12, max_depth=24):
    ctx.prec = prec
    zero = arb(0)
    pi_val = arb.pi()
    pi_lo = pi_val.lower()
    pi_hi = pi_val.upper()
    tol = arb(tol_num) / arb(tol_den)

    num_data = []
    for sp, qn in zip(num_polys, num_qnums):
        w = arb(qn) / (arb(D) * arb(q_den))
        lc_abs = abs(int(sp[sp.degree()]))
        lc_log = arb(lc_abs).log()
        rts = poly_roots_certified(sp, prec)
        num_data.append((w.lower(), w.upper(), rts, lc_log.lower(), lc_log.upper()))

    den_data = []
    for (rp, rts_orig), mult in zip(den_roots, den_mults):
        v = arb(mult) / arb(D)
        lc_log = arb(0)  # monic
        rts = [(acb(z), m) for z, m in rts_orig]
        den_data.append((v.lower(), v.upper(), rts, lc_log.lower(), lc_log.upper()))

    # Start with init_panels dyadic-ish equal panels covering [0, pi]
    stack = []
    for k in range(init_panels - 1, -1, -1):
        a = (arb(k) * pi_val / arb(init_panels)).lower()
        b = (arb(k + 1) * pi_val / arb(init_panels)).upper()
        stack.append((a, b, 0))

    int_hi = arb(0)
    n_zero = 0
    n_pos = 0
    n_mix = 0
    n_max_depth = 0

    while stack:
        a, b, depth = stack.pop()
        if depth > n_max_depth:
            n_max_depth = depth
        t_ball = interval_from_endpoints(a, b)
        res = eval_g_interval(t_ball, num_data, den_data)
        if res is None:
            if depth >= max_depth:
                reject(f"singularity or insufficient precision at depth {depth}")
            mid = (a + b) / arb(2)
            stack.append((mid, b, depth + 1))
            stack.append((a, mid, depth + 1))
            continue

        g_lo, g_hi = res
        if g_hi <= zero:
            n_zero += 1
            continue

        width_hi = ((b - a) / pi_lo).upper()
        err_hi = (g_hi * width_hi).upper() if (g_lo is None or g_lo < zero) else ((g_hi - g_lo) * width_hi).upper()

        if err_hi <= tol or depth >= max_depth:
            if g_lo is not None and g_lo >= zero:
                n_pos += 1
            else:
                n_mix += 1
            int_hi = (int_hi + (g_hi * width_hi).upper()).upper()
        else:
            mid = (a + b) / arb(2)
            stack.append((mid, b, depth + 1))
            stack.append((a, mid, depth + 1))

    return int_hi, {
        "zero": n_zero,
        "pos": n_pos,
        "mix": n_mix,
        "total_panels": n_zero + n_pos + n_mix,
        "max_depth": n_max_depth,
    }


def verify_cert(cert, target_frac, mah_prec=384, int_prec=256, init_panels=1024, tol_den=10**12, verbose=True):
    t0 = time.time()
    D, q_den, den_polys, den_mults, num_polys, num_qnums = check_hypotheses(cert)
    ctx.prec = mah_prec
    mah_hi, den_roots = mahler_upper_bound(D, den_polys, den_mults, prec=mah_prec)
    int_hi, stats = integrate_positive_part(
        D,
        q_den,
        den_roots,
        den_mults,
        num_polys,
        num_qnums,
        prec=int_prec,
        init_panels=init_panels,
        tol_num=1,
        tol_den=tol_den,
    )
    ctx.prec = mah_prec
    total_hi = (mah_hi + int_hi).upper()
    target_arb = arb(target_frac.numerator) / arb(target_frac.denominator)
    ok = bool(total_hi < target_arb.lower())
    if verbose:
        dt = time.time() - t0
        print(f"mahler_hi = {mah_hi.str(20, radius=False)}")
        print(f"int_hi    = {int_hi.str(16, radius=False)} panels={stats}")
        print(f"total_hi  = {total_hi.str(20, radius=False)}")
        print(f"target    = {target_arb.str(20, radius=False)} ({target_frac})")
        print(f"verdict   = {'PASS' if ok else 'FAIL'} ({dt:.1f}s)")
    if not ok:
        reject(f"bound {total_hi.str(18, radius=False)} is NOT strictly below target {target_frac}")
    return total_hi, mah_hi, int_hi, stats


def audit_self():
    path = __file__
    src = open(path, "r", encoding="utf-8").read()
    tree = ast.parse(src, filename=path)
    n_assert = 0
    n_float_lit = 0
    n_float_call = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            n_assert += 1
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            n_float_lit += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            n_float_call += 1
    print(f"AST audit: asserts={n_assert}, float_literals={n_float_lit}, float_calls={n_float_call}")
    if n_assert or n_float_lit or n_float_call:
        reject("AST audit failed")
    return True


def run_controls(cert, target_frac):
    controls = []

    def make(name, fn):
        c = copy.deepcopy(cert)
        fn(c)
        controls.append((name, c, target_frac))

    make("non_monic_denom", lambda c: c["denominators"][0]["coeffs_desc"].__setitem__(0, 2))
    make("deg_sum_mismatch", lambda c: c.__setitem__("D", c["D"] + 1))
    make("degA_ge_D", lambda c: c["numerators"][0].__setitem__("q_num", c["D"] * c["q_den"]))
    def _non_coprime(c):
        # Multiply first numerator by first denominator and set q_num=1 so deg(A)<D still holds and H3 fires
        p1 = fmpz_poly(list(reversed(c["numerators"][0]["coeffs_desc"])))
        p2 = fmpz_poly(list(reversed(c["denominators"][0]["coeffs_desc"])))
        prod = p1 * p2
        c["numerators"][0]["coeffs_desc"] = list(reversed([int(v) for v in prod.coeffs()]))
        c["numerators"][0]["q_num"] = 1
    make("non_coprime_pair", _non_coprime)
    make("zero_weight_num", lambda c: c["numerators"][0].__setitem__("q_num", 0))
    make("zero_mult_denom", lambda c: c["denominators"][0].__setitem__("mult", 0))
    make("zero_numerator", lambda c: c["numerators"][0].__setitem__("coeffs_desc", [0]))
    controls.append(("over_claimed_target", copy.deepcopy(cert), target_frac - Fraction(1, 100000)))

    rejected = 0
    for name, c, tf in controls:
        try:
            verify_cert(c, tf, mah_prec=192, int_prec=160, init_panels=256, tol_den=10**8, verbose=False)
            print(f"CONTROL FAILED (accepted!): {name}")
        except Exception as e:
            rejected += 1
            print(f"CONTROL REJECTED [{rejected}/{len(controls)}] {name}: {e}")
    if rejected != len(controls):
        reject(f"only {rejected}/{len(controls)} negative controls rejected")
    print(f"CONTROLS ALL PASSED: {rejected}/{len(controls)} rejected")
    return rejected


def parse_frac(s):
    if "/" in s:
        a, b = s.split("/", 1)
        return Fraction(int(a), int(b))
    return Fraction(s)


def main():
    if len(sys.argv) < 3:
        print("usage: verify_c82a_ub.py <cert.json> <target_rat> [--controls] [--audit]")
        sys.exit(2)
    cert_path = sys.argv[1]
    target_frac = parse_frac(sys.argv[2])
    flags = set(sys.argv[3:])
    if "--audit" in flags:
        audit_self()
    cert = json.load(open(cert_path, "r", encoding="utf-8"))
    if "--controls" in flags:
        run_controls(cert, target_frac)
        return
    verify_cert(cert, target_frac, mah_prec=384, int_prec=256, init_panels=1024, tol_den=10**10, verbose=True)


if __name__ == "__main__":
    main()
