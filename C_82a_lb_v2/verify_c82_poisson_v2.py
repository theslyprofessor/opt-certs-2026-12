#!/usr/bin/env python3
"""
Zero-float rigorous Arb verifier for Tao Row 82a (essential minimum of the
Zhang-Zagier height C_82) using Poisson-kernel signed measures (C82P1 format).

Verification layers:
  Layer A: Strict exact-integer / Fraction JSON parsing (floats rejected),
           primitive/irreducible/distinct/irreducible polynomial checks,
           exact |zeta_k| < 1 check (p^2 + r^2 < q^2), exact mass L > 0 and
           degree budget B < 1 checks.
  Layer B: Rigorous 128-bit python-flint Arb ball arithmetic with arb_series
           Taylor models:
           - Exact closed-form direct self-energy sum I_direct.
           - Rigorous real 5th-order Taylor-model integration of cross
             self-energy I_cross on [0, pi/3] and [pi/3, pi].
           - Gap-free adaptive 5th-order Taylor-model panel certification of
             min_{c in [-1, 1]} F(c) > target using pure-real quadratic/polynomial
             representations in c = cos(t).
  Layer C: Planted-error negative controls (--controls).

Zero raw floats and zero ast.Assert statements are used in this verifier.
"""

import argparse
import json
import math
import os
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from flint import arb, arb_poly, arb_series, ctx, fmpq, fmpq_poly, fmpz_poly

PREC = 128
ctx.prec = PREC
ctx.threads = 1


class CertRejectError(ValueError):
    """Raised whenever a certificate fails any exact or rigorous check."""


def check(cond, reason):
    if not cond:
        raise CertRejectError(reason)


def reject_float(s):
    raise CertRejectError(f"raw float literal forbidden in certificate: {s!r}")


def reject_const(s):
    raise CertRejectError(f"non-finite JSON constant forbidden: {s!r}")


def check_exact_int(val, label):
    check(isinstance(val, int) and not isinstance(val, bool), f"{label} must be exact integer")
    return val


def parse_c82p1(path):
    """Layer A: exact integer/Fraction parsing and algebraic hypotheses."""
    text = Path(path).read_text(encoding="ascii")
    try:
        data = json.loads(text, parse_float=reject_float, parse_constant=reject_const)
    except json.JSONDecodeError as exc:
        raise CertRejectError(f"invalid JSON: {exc}") from exc

    check(isinstance(data, dict), "certificate root must be JSON object")
    check(data.get("format") == "C82P1", f"unexpected format: {data.get('format')!r}")

    target_num = check_exact_int(data.get("target_num"), "target_num")
    target_den = check_exact_int(data.get("target_den"), "target_den")
    weight_den = check_exact_int(data.get("weight_den"), "weight_den")
    check(target_num > 0 and target_den > 0, "target must be positive rational")
    check(weight_den > 0, "weight_den must be positive integer")

    raw_polys = data.get("polys")
    raw_poles = data.get("poles")
    check(isinstance(raw_polys, list) and 1 <= len(raw_polys) <= 64, "polys must be non-empty list")
    check(isinstance(raw_poles, list) and 1 <= len(raw_poles) <= 4096, "poles must be non-empty list")

    polys = []
    seen_polys = set()
    poly_budget_num = 0
    for idx, entry in enumerate(raw_polys):
        check(isinstance(entry, dict), f"polys[{idx}] must be object")
        c_num = check_exact_int(entry.get("c_num"), f"polys[{idx}].c_num")
        coeffs = entry.get("coeffs")
        check(c_num > 0, f"polys[{idx}].c_num must be positive")
        check(isinstance(coeffs, list) and 2 <= len(coeffs) <= 41, f"polys[{idx}].coeffs invalid length")
        ctup = tuple(check_exact_int(v, f"polys[{idx}].coeffs[{j}]") for j, v in enumerate(coeffs))
        check(ctup[-1] > 0, f"polys[{idx}] leading coefficient must be positive")
        check(math.gcd(*ctup) == 1, f"polys[{idx}] must be primitive")
        check(ctup not in seen_polys, f"polys[{idx}] duplicates earlier polynomial")
        seen_polys.add(ctup)

        cont, facs = fmpz_poly(list(ctup)).factor()
        check(abs(int(cont)) == 1 and len(facs) == 1 and facs[0][1] == 1, f"polys[{idx}] must be irreducible in Z[w]")
        deg = len(ctup) - 1
        poly_budget_num += c_num * deg
        polys.append((ctup, c_num))

    poles = []
    mass_num = 0
    for idx, entry in enumerate(raw_poles):
        check(isinstance(entry, dict), f"poles[{idx}] must be object")
        p = check_exact_int(entry.get("p"), f"poles[{idx}].p")
        r = check_exact_int(entry.get("r"), f"poles[{idx}].r")
        q = check_exact_int(entry.get("q"), f"poles[{idx}].q")
        w_num = check_exact_int(entry.get("w_num"), f"poles[{idx}].w_num")
        check(q > 0, f"poles[{idx}].q must be positive")
        check(p * p + r * r < q * q, f"poles[{idx}] not strictly inside unit disk (p^2+r^2 >= q^2)")
        mass_num += w_num
        poles.append((p, r, q, w_num))

    check(mass_num > 0, f"total measure mass L must be positive (got {mass_num}/{weight_den})")
    budget_num = mass_num + poly_budget_num
    check(budget_num < weight_den, f"degree budget B = {budget_num}/{weight_den} >= 1")

    return {
        "target_num": target_num,
        "target_den": target_den,
        "target_frac": Fraction(target_num, target_den),
        "weight_den": weight_den,
        "polys": polys,
        "poles": poles,
        "mass_num": mass_num,
        "mass_frac": Fraction(mass_num, weight_den),
        "budget_frac": Fraction(budget_num, weight_den),
    }


def build_norm_poly_c(q_asc):
    """Exact polynomial A(c) = |Q(e^{it}(1 - e^{it}))|^2 in c = cos(t)."""
    w_poly = fmpz_poly([0, 1, -1])
    r_poly = fmpz_poly(list(q_asc))(w_poly)
    rc = [int(v) for v in r_poly.coeffs()]
    d = len(rc) - 1

    c_var = fmpz_poly([0, 1])
    t_prev = fmpz_poly([1])
    t_curr = c_var

    out = fmpz_poly([sum(v * v for v in rc)])
    for h in range(1, d + 1):
        dot = sum(rc[i] * rc[i + h] for i in range(d + 1 - h))
        if dot != 0:
            out += t_curr * (2 * dot)
        t_prev, t_curr = t_curr, (c_var * 2) * t_curr - t_prev
    return fmpq_poly(out)


def _complete_square_fmpq(q2, q1, q0):
    """Exact fmpq completing-the-square: q2*(c - cs)^2 + delta == q2*c^2 + q1*c + q0."""
    if q2 != 0:
        cs = -q1 / (2 * q2)
        delta = q0 - (q1 * q1) / (4 * q2)
        return (True, arb(q2), arb(cs), arb(delta))
    return (False, arb(q2), arb(q1), arb(q0))


def _eval_quad(q_tuple, c):
    is_sq, a, b, d = q_tuple
    if is_sq:
        diff = c - b
        return a * (diff * diff) + d
    return (a * c + b) * c + d


def build_pole_quadratics(poles, weight_den):
    out = []
    for p, r, q, w_num in poles:
        a = fmpq(p, q)
        b = fmpq(r, q)
        r2 = a * a + b * b
        b2 = b * b
        w = fmpq(w_num, weight_den)

        one_p_r2 = 1 + r2
        d2 = 4 * r2
        d1 = -4 * a * one_p_r2
        d0 = one_p_r2 * one_p_r2 - 4 * b2

        k_out = 2 - 2 * a + r2
        oma = 1 - a
        co2 = 4 * (oma * oma + b2)
        co1 = -4 * oma * k_out
        co0 = k_out * k_out - 4 * b2

        rma = r2 - a
        k_in = 1 + 2 * rma
        ci2 = 4 * (rma * rma + b2)
        ci1 = -4 * rma * k_in
        ci0 = k_in * k_in - 4 * b2

        omr2 = 1 - r2
        rn0 = omr2 * one_p_r2
        rn1 = -2 * a * omr2

        out.append((
            arb(w), arb(a), arb(b),
            _complete_square_fmpq(d2, d1, d0),
            _complete_square_fmpq(co2, co1, co0),
            _complete_square_fmpq(ci2, ci1, ci0),
            arb(rn1), arb(rn0),
        ))
    return out


_W_STATE = None


def _init_worker(cert_data):
    global _W_STATE
    ctx.prec = PREC
    ctx.threads = 1
    poles_arb = build_pole_quadratics(cert_data["poles"], cert_data["weight_den"])
    polys_arb = []
    for ctup, c_num in cert_data["polys"]:
        p_c = build_norm_poly_c(ctup)
        polys_arb.append((arb(fmpq(c_num, cert_data["weight_den"])), p_c))
    target_arb = arb(fmpq(cert_data["target_num"], cert_data["target_den"]))
    _W_STATE = {
        "poles": poles_arb,
        "polys": polys_arb,
        "target": target_arb,
        "shifted_cache": {},
    }


def _get_shifted_poly(poly_idx, tile):
    """Exact fmpq_poly shift A_j(tile/64 + u), cached per (poly_idx, tile)."""
    cache = _W_STATE["shifted_cache"]
    key = (poly_idx, tile)
    res = cache.get(key)
    if res is None:
        _, p_c = _W_STATE["polys"][poly_idx]
        p_sh = p_c(fmpq_poly([fmpq(tile, 64), 1]))
        coeffs_arb = [arb(v) for v in p_sh.coeffs()]
        res = (arb_poly(p_sh), coeffs_arb)
        cache[key] = res
    return res


def _tile_for_c(c_arb):
    """Nearest integer tile in [-64, 64] for c_arb without using float()."""
    # Round 64 * mid(c) to nearest integer via exact integer floor of (128*c + 1)/2
    m = c_arb.mid()
    # Use arb.floor on 64*m + 1/2 (always exact integer)
    half = arb(1) / arb(2)
    t_arb = (m * arb(64) + half).floor()
    # Extract exact integer via string (integer arb has exact decimal representation)
    s = t_arb.str(20, radius=False)
    tile = int(s.split(".")[0]) if "." in s else int(s)
    if tile < -64:
        return -64
    if tile > 64:
        return 64
    return tile


def _worker_direct_energy(row_range):
    j0, j1 = row_range
    poles = _W_STATE["poles"]
    m = len(poles)
    acc = arb(0)
    quarter = arb(1) / arb(4)
    half = arb(1) / arb(2)
    one = arb(1)
    for j in range(j0, j1):
        wj, aj, bj = poles[j][0], poles[j][1], poles[j][2]
        r2j = aj * aj + bj * bj
        t1 = (one - r2j) ** 2
        re2 = one - (aj * aj - bj * bj)
        im2 = arb(2) * aj * bj
        t2 = re2 * re2 + im2 * im2
        acc += (wj * wj) * quarter * (t1 * t2).log()
        for k in range(j + 1, m):
            wk, ak, bk = poles[k][0], poles[k][1], poles[k][2]
            re_a = one - aj * ak - bj * bk
            im_a = bj * ak - aj * bk
            na = re_a * re_a + im_a * im_a
            re_b = one - aj * ak + bj * bk
            im_b = aj * bk + bj * ak
            nb = re_b * re_b + im_b * im_b
            acc += (wj * wk) * half * (na * nb).log()
    return acc.str(45, radius=True)


def _eval_cross_integrand_series(t_s, is_in, poles, cap):
    """Evaluate V_cross(cos t) * rho(cos t) as an arb_series of length cap."""
    ctx.cap = cap
    c = t_s.cos()
    vc = arb_series([arb(0)], cap)
    rh = arb_series([arb(0)], cap)
    for w, _a, _b, qD, qCout, qCin, rn1, rn0 in poles:
        Dval = _eval_quad(qD, c)
        Cval = _eval_quad(qCin if is_in else qCout, c)
        vc += w * Cval.log()
        rh += w * (rn1 * c + rn0) / Dval
    return (vc * (arb(1) / arb(4))) * rh


def _worker_cross_integral(task):
    """Adaptive 7th-order real Taylor-model integrator for (1/pi) int V_cross * rho dt."""
    a_num, a_den, b_num, b_den, is_in, tol_total_pow = task
    poles = _W_STATE["poles"]
    pi_arb = arb.pi()
    t_lo = pi_arb * fmpq(a_num, a_den)
    t_hi = pi_arb * fmpq(b_num, b_den)
    tol_per_rad = (arb(2) ** tol_total_pow)
    two = arb(2)
    three = arb(3)
    five = arb(5)
    seven = arb(7)

    acc = arb(0)
    stack = [(t_lo, t_hi, 0)]
    while stack:
        x0, x1, depth = stack.pop()
        xm = (x0 + x1) / two
        rad = (x1 - x0) / two
        x_iv = x0.union(x1)
        # Proportional tolerance: sum of radii over [0, pi] <= pi * tol_per_rad -> divided by pi <= tol_total
        local_tol = tol_per_rad * (x1 - x0)

        try:
            s_mid = _eval_cross_integrand_series(arb_series([xm, arb(1)], 6), is_in, poles, 6)
            s_iv = _eval_cross_integrand_series(arb_series([x_iv, arb(1)], 7), is_in, poles, 7)
            b0 = s_mid[0]
            b2 = s_mid[2]
            b4 = s_mid[4]
            b6_iv = s_iv[6]
            r2 = rad * rad
            r3 = r2 * rad
            r5 = r3 * r2
            r7 = r5 * r2
            est = two * b0 * rad + (two / three) * b2 * r3 + (two / five) * b4 * r5 + (two / seven) * b6_iv * r7
        except ValueError:
            est = arb("nan")
        if est.is_finite() and est.rad() <= local_tol:
            acc += est
        else:
            if depth >= 22:
                acc += est
            else:
                stack.append((xm, x1, depth + 1))
                stack.append((x0, xm, depth + 1))
    return (acc / pi_arb).str(45, radius=True)


def _eval_F_series(c_s, is_in, poles, polys, E_lb, cap):
    """Evaluate F(c) as an arb_series of length cap."""
    ctx.cap = cap
    half = arb(1) / arb(2)
    quarter = arb(1) / arb(4)
    two = arb(2)
    if is_in:
        f_s = arb_series([arb(0)], cap)
    else:
        f_s = half * (two - two * c_s).log()

    pot = arb_series([arb(0)], cap)
    for w, _a, _b, qD, qCout, qCin, _rn1, _rn0 in poles:
        Dval = _eval_quad(qD, c_s)
        Cval = _eval_quad(qCin if is_in else qCout, c_s)
        pot += w * (Dval * Cval).log()
    pot = pot * quarter

    tile = _tile_for_c(c_s[0])
    u_s = c_s - arb(fmpq(tile, 64))
    poly_s = arb_series([arb(0)], cap)
    for j, (cj, _p_c) in enumerate(polys):
        _p_arb, coeffs = _get_shifted_poly(j, tile)
        pv = arb_series([coeffs[-1]], cap)
        for cf in reversed(coeffs[:-1]):
            pv = pv * u_s + cf
        poly_s += cj * pv.log()
    poly_s = poly_s * half

    return f_s - pot - poly_s + E_lb


def _eval_F_direct_only(c_iv, is_in, poles, polys, E_lb):
    """Direct interval enclosure of F(c_iv), handling A_1(c) = 2 - 2c -> 0 at c = 1."""
    half = arb(1) / arb(2)
    quarter = arb(1) / arb(4)
    two = arb(2)
    f_val = arb(0) if is_in else half * (two - two * c_iv).log()

    pot = arb(0)
    for w, _a, _b, qD, qCout, qCin, _rn1, _rn0 in poles:
        Dval = _eval_quad(qD, c_iv)
        Cval = _eval_quad(qCin if is_in else qCout, c_iv)
        pot += w * (Dval * Cval).log()
    pot *= quarter

    tile = _tile_for_c(c_iv)
    u_iv = c_iv - arb(fmpq(tile, 64))
    poly_hi = arb(0)
    for j, (cj, _p_c) in enumerate(polys):
        p_arb, _coeffs = _get_shifted_poly(j, tile)
        Av = p_arb(u_iv)
        up = Av.upper()
        if not (up > 0):
            return arb("-inf")
        poly_hi += cj * up.log()
    poly_hi *= half
    return f_val - pot - poly_hi + E_lb


def _min_quad_on_sym_interval(a0, a1, a2, rad):
    """Rigorous lower bound on a0 + a1*x + a2*x^2 for x in [-rad, +rad]."""
    # Always valid at endpoints +/- rad
    v_lo = a0 - a1 * rad + a2 * (rad * rad)
    v_hi = a0 + a1 * rad + a2 * (rad * rad)
    best = v_lo.lower().min(v_hi.lower())
    # If a2 could be positive, check interior vertex x* = -a1 / (2*a2)
    if a2.upper() > 0:
        if a2.lower() > 0:
            # Vertex value is a0 - a1^2 / (4*a2), valid if |x*| <= rad (conservative: always include)
            v_vert = a0 - (a1 * a1) / (arb(4) * a2)
            # Only take vertex if vertex interval overlaps [-rad, rad]
            x_star = -a1 / (arb(2) * a2)
            if x_star.overlaps(arb(0, rad)):
                best = best.min(v_vert.lower())
        else:
            # a2 straddles 0: fall back to interval evaluation
            iv_val = a0 + a1 * arb(0, rad) + a2 * (arb(0, rad) ** 2)
            best = best.min(iv_val.lower())
    return best


def _worker_certify_panels(task):
    """Certify a list of rational intervals ((n0, d0), (n1, d1)) on one branch (is_in)."""
    intervals, is_in, E_lb_str = task
    poles = _W_STATE["poles"]
    polys = _W_STATE["polys"]
    target = _W_STATE["target"]
    E_lb = arb(E_lb_str)
    two = arb(2)

    leaves = 0
    max_depth = 0
    min_lb = None

    stack = [(arb(fmpq(n0, d0)), arb(fmpq(n1, d1)), 0) for ((n0, d0), (n1, d1)) in reversed(intervals)]
    while stack:
        c0, c1, depth = stack.pop()
        if depth > max_depth:
            max_depth = depth
        c_iv = c0.union(c1)

        if c1 == arb(1):
            lb_dir = _eval_F_direct_only(c_iv, is_in, poles, polys, E_lb)
            if lb_dir > target:
                leaves += 1
                l_lo = lb_dir.lower()
                if min_lb is None or l_lo < min_lb:
                    min_lb = l_lo
                continue
        else:
            cm = (c0 + c1) / two
            rad = (c1 - c0) / two
            try:
                s_mid = _eval_F_series(arb_series([cm, arb(1)], 5), is_in, poles, polys, E_lb, 5)
                s_iv = _eval_F_series(arb_series([c_iv, arb(1)], 6), is_in, poles, polys, E_lb, 6)
                a0, a1, a2, a3, a4 = s_mid[0], s_mid[1], s_mid[2], s_mid[3], s_mid[4]
                a5_iv = s_iv[5]
            except ValueError:
                a0 = arb("nan")
                a5_iv = arb("nan")
            if a0.is_finite() and a5_iv.is_finite():
                q_lb = _min_quad_on_sym_interval(a0, a1, a2, rad)
                tail = abs(a3) * (rad ** 3) + abs(a4) * (rad ** 4) + abs(a5_iv) * (rad ** 5)
                lb_val = q_lb - tail.upper()
                if lb_val > target:
                    leaves += 1
                    l_lo = lb_val.lower()
                    if min_lb is None or l_lo < min_lb:
                        min_lb = l_lo
                    continue
            else:
                lb_dir = _eval_F_direct_only(c_iv, is_in, poles, polys, E_lb)
                if lb_dir > target:
                    leaves += 1
                    l_lo = lb_dir.lower()
                    if min_lb is None or l_lo < min_lb:
                        min_lb = l_lo
                    continue

        if depth >= 36:
            return {"ok": False, "reason": f"panel unresolved at depth 36 near c={c_iv.str(8)}"}
        cm = (c0 + c1) / two
        stack.append((cm, c1, depth + 1))
        stack.append((c0, cm, depth + 1))

    return {"ok": True, "leaves": leaves, "max_depth": max_depth, "min_lb": min_lb.str(45, radius=True)}


def verify_certificate(path, verbose=True, workers=None):
    t0 = time.time()
    cert = parse_c82p1(path)
    m = len(cert["poles"])
    if workers is None:
        workers = min(8, max(1, os.cpu_count() or 1))

    with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker, initargs=(cert,)) as pool:
        # 1. Direct self-energy sum I_direct
        t_e0 = time.time()
        chunk = max(1, (m + workers - 1) // workers)
        row_ranges = [(i, min(m, i + chunk)) for i in range(0, m, chunk)]
        I_direct = sum((arb(s) for s in pool.map(_worker_direct_energy, row_ranges)), arb(0))

        # 2. Cross self-energy integral I_cross on [0, pi/3] and [pi/3, pi]
        # 48 subintervals: total radius guaranteed <= 2^-34 (~5.8e-11) -> E radius <= 3.5e-10
        cross_tasks = []
        for k in range(16):
            cross_tasks.append((k, 48, k + 1, 48, True, -34))
        for k in range(16, 48):
            cross_tasks.append((k, 48, k + 1, 48, False, -34))
        I_cross = sum((arb(s) for s in pool.map(_worker_cross_integral, cross_tasks)), arb(0))
        t_e1 = time.time()

        L_arb = arb(fmpq(cert["mass_num"], cert["weight_den"]))
        E_arb = (I_direct + I_cross) / (arb(2) * L_arb)
        check(E_arb.is_finite(), "self-energy enclosure is not finite")
        E_lb_str = arb(E_arb.lower()).str(45, radius=True)

        # 3. Global floor certification on c in [-1, 1/2] (out) and [1/2, 1] (in)
        t_p0 = time.time()
        out_ivs = [((-192 + 3 * k, 192), (-192 + 3 * (k + 1), 192)) for k in range(96)]
        in_ivs = [((64 + k, 128), (64 + k + 1, 128)) for k in range(64)]

        panel_tasks = []
        for i in range(0, len(out_ivs), 4):
            panel_tasks.append((out_ivs[i:i + 4], False, E_lb_str))
        for i in range(0, len(in_ivs), 4):
            panel_tasks.append((in_ivs[i:i + 4], True, E_lb_str))

        results = list(pool.map(_worker_certify_panels, panel_tasks))
        t_p1 = time.time()

    total_leaves = 0
    max_depth = 0
    min_lb = None
    for res in results:
        check(res["ok"], res.get("reason", "panel certification failed"))
        total_leaves += res["leaves"]
        if res["max_depth"] > max_depth:
            max_depth = res["max_depth"]
        res_lb = arb(res["min_lb"]).lower()
        if min_lb is None or res_lb < min_lb:
            min_lb = res_lb

    target_arb = arb(fmpq(cert["target_num"], cert["target_den"]))
    check(min_lb > target_arb, f"certified floor {min_lb.str(16)} <= target {target_arb.str(16)}")
    margin = min_lb - target_arb.upper()
    elapsed = time.time() - t0

    if verbose:
        print(f"ARB{PREC} PASS: {Path(path).name}")
        print(f"  Target exact       : {cert['target_frac']} = {target_arb.str(15)}")
        print(f"  Degree budget B    : {cert['budget_frac']} (< 1)")
        print(f"  Total mass L       : {cert['mass_frac']} (> 0)")
        print(f"  Dimensions         : M={m} poles, polys={len(cert['polys'])}")
        print(f"  Energy E           : {E_arb.str(14)} (computed in {t_e1 - t_e0:.2f}s)")
        print(f"  Certified floor lb : {min_lb.str(16)}")
        print(f"  Certified margin   : +{margin.str(6)}")
        print(f"  Panels verified    : {total_leaves} (max depth {max_depth}) in {t_p1 - t_p0:.2f}s")
        print(f"  Total elapsed      : {elapsed:.2f}s", flush=True)

    return {
        "target_frac": cert["target_frac"],
        "budget_frac": cert["budget_frac"],
        "mass_frac": cert["mass_frac"],
        "E_arb": E_arb,
        "min_lb": min_lb,
        "margin": margin,
        "leaves": total_leaves,
        "max_depth": max_depth,
        "elapsed": elapsed,
    }


def run_planted_controls(cert_path, workers=None):
    """Layer C: 9 planted-error negative controls confirming strict rejection."""
    base_data = json.loads(Path(cert_path).read_text(encoding="ascii"))

    cases = []

    def m_raise_target(d):
        d["target_num"] = d["target_num"] + max(1, d["target_den"] // 1000000)
    cases.append(("raised_target_+1e-6", m_raise_target))

    def m_budget_eq1(d):
        poly_b = sum(p["c_num"] * (len(p["coeffs"]) - 1) for p in d["polys"])
        mass = sum(p["w_num"] for p in d["poles"])
        slack = d["weight_den"] - (poly_b + mass)
        d["poles"][0]["w_num"] += slack
    cases.append(("budget_equal_1", m_budget_eq1))

    def m_budget_gt1(d):
        d["poles"][0]["w_num"] += d["weight_den"]
    cases.append(("budget_gt_1", m_budget_gt1))

    def m_pole_on_circle(d):
        q = d["poles"][0]["q"]
        d["poles"][0]["p"] = q
        d["poles"][0]["r"] = 0
    cases.append(("pole_on_unit_circle", m_pole_on_circle))

    def m_nonprim(d):
        d["polys"][0]["coeffs"] = [2 * x for x in d["polys"][0]["coeffs"]]
    cases.append(("non_primitive_poly", m_nonprim))

    def m_dup(d):
        d["polys"][1]["coeffs"] = list(d["polys"][0]["coeffs"])
    cases.append(("duplicate_poly", m_dup))

    def m_nonpos_mass(d):
        for p in d["poles"]:
            p["w_num"] = -abs(p["w_num"])
    cases.append(("nonpositive_mass", m_nonpos_mass))

    def m_tamper_weight(d):
        d["poles"][0]["w_num"] += d["weight_den"] // 10000
    cases.append(("tampered_pole_weight", m_tamper_weight))

    def m_raw_float(d):
        return "__RAW_FLOAT__"
    cases.append(("raw_float_in_json", m_raw_float))

    print(f"\n=== Running {len(cases)} planted negative controls ===")
    passed = 0
    with tempfile.TemporaryDirectory() as tmpdir:
        for name, mut in cases:
            p = Path(tmpdir) / f"{name}.json"
            d = json.loads(json.dumps(base_data))
            ret = mut(d)
            if ret == "__RAW_FLOAT__":
                txt = json.dumps(d).replace('"target_num":', '"target_num": 1.0, "x":')
            else:
                txt = json.dumps(d, separators=(",", ":"))
            p.write_text(txt, encoding="ascii")
            try:
                verify_certificate(p, verbose=False, workers=workers)
                print(f"  FAIL (unexpectedly accepted!): {name}", file=sys.stderr)
            except CertRejectError as exc:
                passed += 1
                print(f"  PASS (rejected): {name:24s} -> {exc}")
    check(passed == len(cases), f"only {passed}/{len(cases)} negative controls rejected")
    print(f"All {passed}/{len(cases)} planted negative controls strictly rejected.")


def main():
    parser = argparse.ArgumentParser(description="Zero-float Arb verifier for C82P1 Poisson-kernel certificates.")
    parser.add_argument("certificate", help="Path to C82P1 JSON certificate")
    parser.add_argument("--controls", action="store_true", help="Run planted negative controls")
    parser.add_argument("--workers", type=int, default=None, help="Parallel worker count")
    args = parser.parse_args()

    try:
        verify_certificate(args.certificate, verbose=True, workers=args.workers)
        if args.controls:
            run_planted_controls(args.certificate, workers=args.workers)
    except CertRejectError as exc:
        print(f"ARB{PREC} REJECT: {exc}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
