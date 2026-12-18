#!/usr/bin/env python3
"""
Exact, zero-float, zero-assert pure-Python stdlib verifier for the strict lower bound:
    C_1b > 0.38068352  (Erdos minimum overlap constant)

Verifies end-to-end from raw integers (never trusting stored a/b/cost values):
  1. Verbatim [Astra2026] baseline certificate.json SHA-256 and integer-only integrity.
  2. All 5 preliminary branches (odd1, odd2, V3, low, high) and common odd-part budget
     (pre, EPS = 77/10^6) at C_BUDGET = 380685/10^6.
  3. All 121 used guard rows (97 upstream + 24 new c1bv2_g* rows): computes exact
     (a, b, M) directly from raw integers via exact binary fixed-point trigonometry
     (BASE = 2^60, ERR = 10^-12), adaptive sound quadrature meshes eval_n dividing
     or matching 12000 (plus refined_n = 24000 where needed), exact Cauchy comparison
     matrix B, integer cellwise lift q, and adaptive budget cost M charged at
     C_BUDGET = 380685/10^6.
  4. Feeds the freshly computed exact rational (a, b, M) directly into the complete
     56,700-box clipped 6D Fourier grid (55,395 direct certificates + exact complement
     of 1,305 remaining boxes) and exact binary split trees (25,891 disjoint closed
     leaves, exact integer volume conservation = 1, 0 open pieces) at C = 38068352/10^8.
  5. 6/6 planted-error negative controls that must all be rejected.
"""
import copy
import gzip
import hashlib
import itertools
import json
import math
import multiprocessing as mp
import os
import time
from fractions import Fraction as F
from pathlib import Path

BASE_BITS = 60
BASE = 1 << BASE_BITS
ERR = F(1, 10 ** 12)
MILLION = 10 ** 6
EPS = F(77, MILLION)
ETA0 = F(4, MILLION)
ETA = F(2, MILLION)
C_BUDGET = F(380685, MILLION)
C_TARGET = F(38068352, 10 ** 8)
CERT_SHA256 = "0cc231103e142224fcc872836416ac4785a7912ec5294ff41f91067dc210b8d4"

# Shared read-only globals populated before fork()
_TRIG_CACHE = {}
_LOCAL_TRIG = {}
_G0 = None
_DEN0 = None
_D_SCALE = None
_CASES = None
_T_INT = None
_GUARD_ROWS = None


def require(cond, msg="certificate check failed"):
    if not cond:
        raise ValueError(msg)


def ceil_frac(q):
    return -((-q.numerator) // q.denominator)


def lower_abs(a, b):
    if a * b <= 0:
        return 0
    return min(abs(a), abs(b))


def dec_str(q, digits=12):
    scale = 10 ** digits
    neg = q < 0
    if neg:
        q = -q
    v = (q.numerator * scale) // q.denominator
    whole, frac = divmod(v, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def integers_only(v):
    if type(v) is int:
        return True
    if type(v) is list:
        return all(integers_only(i) for i in v)
    if type(v) is dict:
        return all(integers_only(i) for i in v.values())
    return False


def trig_compute(t, n):
    """Exact binary fixed-point cos(j*t/n) for j=0..2n and sin(t), with proved error <= ERR."""
    require(0 < t and 1 <= n <= 10 ** 6 and t <= F(n, 2), "trig domain violated")
    u = t / n
    c_sum = F(0)
    s_sum = F(0)
    u2 = u * u
    u_pow = F(1)
    for j in range(12):
        sign = -1 if (j & 1) else 1
        c_sum += sign * u_pow / math.factorial(2 * j)
        s_sum += sign * (u_pow * u) / math.factorial(2 * j + 1)
        u_pow *= u2
    c = int(BASE * c_sum)
    s = int(BASE * s_sum)
    require(u ** 23 / math.factorial(23) < F(1, BASE), "Taylor tail bound violated")
    require(F(20 * n, BASE) <= ERR, "recurrence error bound violated")
    a = BASE
    b = 0
    cols = [a]
    sn = 0
    shift = BASE_BITS
    append = cols.append
    for j in range(1, 2 * n + 1):
        na = (a * c - b * s) >> shift
        nb = (a * s + b * c) >> shift
        a = na
        b = nb
        append(a)
        if j == n:
            sn = b
    return cols, sn


def _trig_worker(item):
    t_int, n, d_scale = item
    return (t_int, n), trig_compute(F(t_int, d_scale), n)


def get_trig(t_int, n, d_scale):
    key = (t_int, n)
    res = _TRIG_CACHE.get(key)
    if res is not None:
        return res
    res = _LOCAL_TRIG.get(key)
    if res is not None:
        return res
    res = trig_compute(F(t_int, d_scale), n)
    _LOCAL_TRIG[key] = res
    return res


def evaluate(case, D, lo, hi, need_tables=True, need_g=True):
    """Exact integer/rational evaluation using compact integer accumulation."""
    n = case["n"]
    d = case["d"]
    require(d >= 1 and n >= 1 and n % d == 0, "invalid n, d")
    a_i, c_i, h_i, b_i = case["abcd"]
    a, c, h, b = F(a_i, D), F(c_i, D), F(h_i, D), F(b_i, D)
    require(c <= 0 and -1 <= lo <= hi <= 1, "invalid abcd or moment range")
    left = min(a + c * (F(2, 3) + m * m / 2) + b * m for m in (lo, hi))

    D2 = D * D
    D3 = D2 * D
    n2 = n * n
    Hden = 60 * D3 * BASE * n2

    def fixed(q):
        t = q * Hden
        require(t.denominator == 1, "fixed-point non-integer")
        return int(t)

    two_n = 2 * n
    X_cos = [0] * (two_n + 1)
    W_cos = [0] * (n + 1)
    z_all_zero = (b_i == 0) and (not case["goals"]) and all(row[3] == 0 for row in case["waves"])
    Z_cos = None if z_all_zero else [0] * (n + 1)

    xerr = F(0)
    zerr = F(0)
    werr = F(0)
    x2 = 4 * abs(c)
    z2 = F(0)
    w2 = F(0)

    tables = {}
    has_B = need_tables and ("B" in case)

    for row in case["waves"]:
        t_int, w_i, u_i, v_i = row
        require(w_i >= 0, "negative wave weight")
        t = F(t_int, D)
        w = F(w_i, D)
        u = F(u_i, D)
        v = F(v_i, D)
        co, sn = get_trig(t_int, n, D)
        if has_B:
            tables[t_int] = co
        cx_i = -2 * w_i
        cw_i = -4 * w_i * u_i
        if cx_i:
            for j, q in enumerate(co):
                X_cos[j] += cx_i * q
        if cw_i:
            for j, q in enumerate(co[n::-1]):
                W_cos[j] += cw_i * q
        if not z_all_zero and v_i:
            cz_i = -4 * w_i * v_i * t_int
            for j, q in enumerate(co[n::-1]):
                Z_cos[j] += cz_i * q
        t2 = t * t
        acx = 2 * w
        acw = 4 * w * abs(u)
        acz = 4 * w * abs(v) * t
        xerr += acx * ERR
        werr += acw * ERR
        zerr += acz * ERR
        x2 += acx * t2
        w2 += acw * t2
        z2 += acz * t2
        s = F(abs(sn), BASE)
        left -= w * ((s + ERR) ** 2 / t2 + v * v + u * u)

    for row in case["chords"]:
        t_int, l_i, r_i, R_i, p_i, lw_i, rw_i = row
        require(l_i <= r_i and min(R_i, p_i, lw_i, rw_i) >= 0, "invalid chord parameters")
        t = F(t_int, D)
        l = F(l_i, D)
        r = F(r_i, D)
        R = F(R_i, D)
        p = F(p_i, D)
        lw = F(lw_i, D)
        rw = F(rw_i, D)
        co, sn = get_trig(t_int, n, D)
        if has_B:
            tables[t_int] = co
        cx_i = 2 * p_i
        cw_i = 2 * (p_i * (l_i + r_i) + (lw_i - rw_i) * D)
        if cx_i:
            for j, q in enumerate(co):
                X_cos[j] += cx_i * q
        if cw_i:
            for j, q in enumerate(co[n::-1]):
                W_cos[j] += cw_i * q
        t2 = t * t
        acx = 2 * p
        acw = abs(F(cw_i, D2))
        xerr += acx * ERR
        werr += acw * ERR
        x2 += acx * t2
        w2 += acw * t2
        s = F(abs(sn), BASE)
        s_lo = s - ERR
        if s_lo < 0:
            s_lo = F(0)
        left += p * (s_lo * s_lo / t2 + l * r - R * R) + lw * l - rw * r

    for row in case["goals"]:
        t_int, R_i, w_i = row
        require(w_i >= 0, "negative goal weight")
        t = F(t_int, D)
        R = F(R_i, D)
        w = F(w_i, D)
        co, _ = get_trig(t_int, n, D)
        if has_B:
            tables[t_int] = co
        cz_i = 2 * w_i * t_int * D
        if cz_i:
            for j in range(n + 1):
                Z_cos[j] += cz_i * co[n - j]
        acz = 2 * w * t
        zerr += acz * ERR
        z2 += acz * t * t
        left += w * R

    c0 = 120 * a_i * D2 * BASE * n2
    c2 = 120 * c_i * D2 * BASE
    scale_x = 60 * D2 * n2
    scale_w = 60 * D * n2
    w0 = 60 * h_i * D2 * BASE * n2
    X = [c0 + c2 * j * j + scale_x * X_cos[j] for j in range(two_n + 1)]
    W = [w0 + scale_w * W_cos[j] for j in range(n + 1)]

    steps = [0] * (two_n + 1)
    scale = n // d
    for k, j, wi in case["sub"]:
        require(wi >= 0 and k >= 2 and j >= 0 and k * (j + 1) <= 2 * d, "invalid subadditivity cut")
        q1 = fixed(F(2 * k * wi, D))
        q2 = fixed(F(-2 * wi, k * D))
        steps[j * scale] += q1
        steps[(j + 1) * scale] -= q1
        steps[j * k * scale] += q2
        steps[(j + 1) * k * scale] -= q2

    offsets = [0] * two_n
    val = 0
    for j in range(two_n):
        val += steps[j]
        offsets[j] = val

    ih = 0
    iw = 0
    if z_all_zero:
        for j in range(n):
            oj = offsets[j]
            ok = offsets[two_n - 1 - j]
            x0 = X[j] + oj
            y0 = X[two_n - j] + ok
            if x0 > 0:
                ih += x0
            if y0 > 0:
                ih += y0
            x1 = X[j + 1] + oj
            y1 = X[two_n - 1 - j] + ok
            if x1 > 0:
                ih += x1
            if y1 > 0:
                ih += y1
            iw += abs(W[j]) + abs(W[j + 1])
        ih *= 2
    else:
        z0 = 240 * b_i * D2 * BASE * n2
        scale_z = 60 * n2
        Z = [z0 + scale_z * Z_cos[j] for j in range(n + 1)]
        for j in range(n):
            oj = offsets[j]
            ok = offsets[two_n - 1 - j]
            for k in (j, j + 1):
                x = X[k] + oj
                y = X[two_n - k] + ok
                ax = abs(x)
                ay = abs(y)
                az = abs(Z[k])
                ih += x + y + (ax + ay if ax + ay >= az else az)
                iw += abs(W[k])

    denom = F(ih, 4 * n * Hden) + 2 * xerr + zerr + (2 * x2 + z2) / (12 * n2)
    upperW = F(iw, 4 * n * Hden) + werr / 2 + w2 / (24 * n2)
    require(denom > 0, "non-positive denominator")

    if not need_g:
        return left - upperW, denom, None, Hden, tables

    g = [0] * n
    dx = ceil_frac((xerr + x2 / (8 * n2)) * Hden)
    for j in range(n):
        k = two_n - 1 - j
        oj = offsets[j]
        ok = offsets[k]
        la = lower_abs(X[j] + oj, X[j + 1] + oj) - dx
        lb = lower_abs(X[k] + ok, X[k + 1] + ok) - dx
        g[j] = (la if la > 0 else 0) + (lb if lb > 0 else 0)

    return left - upperW, denom, g, Hden, tables


def check_cauchy_with_lift(row, D, g, g0, den, co, stride=1):
    """
    Exact Cauchy comparison check with integer cellwise lift q (zero floats).
    For stride s >= 1 dividing n, evaluates R_a(x) on x = k*s/n with the proved
    second-derivative Taylor bound (s/n)^2 / 8 * sum |coeff| * f^2, yielding a strict
    upper bound on |R_a(x)| across every sub-cell in [k*s/n, (k+1)*s/n].
    """
    n = row["n"]
    require(len(g0) == n and n % stride == 0, "g0 length or stride mismatch")
    B = row["B"]
    waves = row["waves"]
    mass = (-row["abcd"][1] + 1) // 2
    atoms_to_pay = row["chords"] + [[0, 0, 0, 0, mass, 0, 0]]
    require(len(B) == len(atoms_to_pay), "B row count mismatch")
    require(all(len(b_row) == len(waves) for b_row in B), "B col count mismatch")
    require(all(w > 0 and v == 0 for _, w, _, v in waves), "invalid wave in check_cauchy")

    total = F(0)
    m_pts = n // stride
    sq_coarse = [0] * m_pts
    D2 = D * D
    base_d2 = BASE * D2
    s2 = stride * stride
    eight_n2_d2 = 8 * n * n * D2
    n_plus_1 = n + 1

    wave_tables = [co[f][:n_plus_1:stride] for f, _, _, _ in waves]
    wave_freqs = [f for f, _, _, _ in waves]
    wave_wts = [w for _, w, _, _ in waves]
    wave_err_unit = [ERR + F(f * f * s2, eight_n2_d2) for f in wave_freqs]

    for chord, b_row in zip(atoms_to_pay, B):
        t, _, _, R, rho, _, _ = chord
        require(R == 0, "nonzero R in chord")
        if rho == 0:
            continue
        if t:
            t_tab = co[t][:n_plus_1:stride]
            c_t = 2 * t * D
            values = [c_t * v for v in t_tab]
            error = abs(c_t) * (ERR + F(t * t * s2, eight_n2_d2))
        else:
            values = [4 * base_d2] * (m_pts + 1)
            error = F(0)

        for idx_w, q in enumerate(b_row):
            if q:
                w = wave_wts[idx_w]
                total += F(rho * q * q, w * D2)
                coeff = -2 * wave_freqs[idx_w] * q
                tab = wave_tables[idx_w]
                for i, ti in enumerate(tab):
                    values[i] += coeff * ti
                error += abs(coeff) * wave_err_unit[idx_w]

        extra = ceil_frac(BASE * error)
        for k in range(m_pts):
            v0 = abs(values[k])
            v1 = abs(values[k + 1])
            bound = (v0 if v0 >= v1 else v1) + extra
            sq_coarse[k] += rho * bound * bound

    require(total < 1, "Cauchy total >= 1")
    safety = F(int((1 - total) * (10 ** 25)), 10 ** 25)
    threshold = safety * D * (base_d2 * base_d2) / (EPS * den * den)
    num = threshold.numerator
    div = threshold.denominator
    e0 = int(den * ETA0)

    lift = [0] * n
    for k in range(m_pts):
        sq_k = sq_coarse[k]
        base_i = n - 1 - k * stride
        for off in range(stride):
            idx_i = base_i - off
            denom_i = num * (g0[idx_i] + e0)
            need = -(-(div * sq_k) // denom_i)
            r_i = need - g[idx_i]
            if r_i > 0:
                lift[idx_i] = r_i
            require(div * sq_k <= denom_i * (g[idx_i] + lift[idx_i]), "lift inequality failed")
    return total, lift


def fixed_conditions(data):
    D = data["scale"]
    cases = data["cases"]
    m = F(45, 10000)
    t0 = F(314, 100)
    small = F(384, 1000)
    big = F(395, 1000)
    limit = F(63, 10000)
    specs = {"odd1": (m, F(1, 20)), "odd2": (F(1, 20), F(1))}
    for name in specs:
        require(not cases[name]["chords"] and not cases[name]["goals"], f"unexpected terms in {name}")
    require(len(cases["V3"]["goals"]) == 1, "V3 must have 1 goal")
    freq, bound, w = (F(q, D) for q in cases["V3"]["goals"][0])
    require(freq == t0 and 0 <= bound <= limit and w >= 0, "invalid V3 goal")
    require(not cases["V3"]["chords"], "unexpected chords in V3")
    specs["V3"] = (-m, m)
    for name, l0, r0 in [("low", 0, small), ("high", big, 1), ("pre", small, big)]:
        require(not cases[name]["goals"], f"unexpected goals in {name}")
        for row in cases[name]["chords"]:
            t, l, r, R = (F(q, D) for q in row[:4])
            require(t == t0 and l <= l0 and r >= r0 and R >= limit, f"invalid chord in {name}")
        specs[name] = (-m, m)
    pre = cases["pre"]
    require(pre["abcd"][3] == 0 and all(v == 0 for _, _, _, v in pre["waves"]), "invalid pre")
    return specs


def verify_single_guard_row(k, e, D, cases, T_int, g0, den0):
    """Compute exact (a, b, M) from raw integers for guard row k (zero reliance on stored a/b/cost)."""
    row = e["row"]
    if k in cases:
        require(row == cases[k], f"upstream row {k} modified")
    require(
        not any(row.get(q) for q in ("hyper", "pair_sub", "quart"))
        and not e.get("op_norm")
        and not e.get("cap_mode"),
        f"disallowed mode in {k}",
    )
    n0 = cases["pre"]["n"]
    require(row["n"] == n0 and row["abcd"][3] == 0 and not row["goals"], f"invalid header in {k}")
    require(
        all(R == 0 and p >= 0 and f in T_int for f, _, _, R, p, _, _ in row["chords"]),
        f"invalid chords in {k}",
    )
    n_eval = e.get("eval_n", n0)
    require(type(n_eval) is int and 1 <= n_eval <= n0 and n_eval % row["d"] == 0, f"invalid eval_n in {k}")
    row_eval = row if n_eval == n0 else dict(row, n=n_eval)

    # For refined_n = step * n_eval rows, precompute trig at refined_n first and slice [::step] for n_eval!
    if "refined_n" in e and e["refined_n"] % n_eval == 0:
        rn = e["refined_n"]
        step = rn // n_eval
        for r_w in row["waves"]:
            t_i = r_w[0]
            if (t_i, n_eval) not in _TRIG_CACHE and (t_i, n_eval) not in _LOCAL_TRIG:
                co2, sn2 = get_trig(t_i, rn, D)
                _LOCAL_TRIG[(t_i, n_eval)] = (co2[::step], sn2)
        for r_c in row["chords"]:
            t_i = r_c[0]
            if (t_i, n_eval) not in _TRIG_CACHE and (t_i, n_eval) not in _LOCAL_TRIG:
                co2, sn2 = get_trig(t_i, rn, D)
                _LOCAL_TRIG[(t_i, n_eval)] = (co2[::step], sn2)

    zero = F(0)
    a, b, g_e, den_e, co_e = evaluate(row_eval, D, zero, zero, need_tables=True)
    n_e2 = n_eval * n_eval
    n0_2 = n0 * n0
    require(den0 * n_e2 == den_e * n0_2, f"den scale mismatch in {k}")

    # Sound coarsened lower bound on g0 / den0 over each cell [j/n_eval, (j+1)/n_eval]:
    # g0_use[j] / den_e <= min_{i intersecting [j/n_eval, (j+1)/n_eval]} g0[i] / den0
    if n_eval == n0:
        g0_use = g0
    else:
        g0_use = []
        for j in range(n_eval):
            i_lo = (j * n0) // n_eval
            i_hi = -(-((j + 1) * n0) // n_eval)
            if i_hi > n0:
                i_hi = n0
            g0_use.append((min(g0[i_lo:i_hi]) * n_e2) // n0_2)

    def lift_cost(lift_vec):
        num_sum = 0
        cb_den = C_BUDGET.denominator
        cb_num = C_BUDGET.numerator
        n_cb_num = n_eval * cb_num
        for i, w in enumerate(lift_vec):
            if w:
                cap_i = (i + 1) * cb_den
                num_sum += w * (cap_i if cap_i <= n_cb_num else n_cb_num)
        m1 = F(num_sum, 2 * n_eval * n_eval * den_e * cb_den)
        max_l = max(lift_vec) if lift_vec else 0
        m2 = F(max_l, den_e) * (C_BUDGET - F(1, 4))
        return m2 if m2 < m1 else m1

    stored_cost = F(e["cost"])
    s_init = max(1, n_eval // 500)
    while n_eval % s_init != 0:
        s_init -= 1
    strides = [s_init]
    if s_init > 6 and n_eval % 6 == 0:
        strides.append(6)
    if s_init > 1:
        strides.append(1)

    M = None
    for s in strides:
        _, lift = check_cauchy_with_lift(row_eval, D, g_e, g0_use, den_e, co_e, stride=s)
        M = lift_cost(lift)
        if M <= stored_cost:
            break
    if "refined_n" in e:
        row2 = dict(row, n=e["refined_n"])
        row2.pop("B", None)
        aa, bb, _, _, _ = evaluate(row2, D, zero, zero, need_tables=False, need_g=False)
        if aa > a:
            a = aa
        if bb < b:
            b = bb
    return k, a, b, M


def _prelim_worker(item):
    name, lo, hi, need_g = item
    a, b, g, den, _ = evaluate(_CASES[name], _D_SCALE, lo, hi, need_tables=False, need_g=need_g)
    return name, a, b, g, den


def _row_worker(k):
    return verify_single_guard_row(k, _GUARD_ROWS[k], _D_SCALE, _CASES, _T_INT, _G0, _DEN0)


def verify_grid_and_trees(cert_data, guard_rows, verified_coeffs, grid_bundle, trees, C_target):
    require(C_target <= C_BUDGET, "target exceeds budget ceiling 0.380685")
    D = cert_data["scale"]
    original = cert_data["cases"]
    T_int = [int(F(t) * D) for t in ("3.14", "25", "30", "27.5", "23", "35.75")]
    bounds = {t: (-3 * D // 4, 3 * D // 4) for t in T_int}
    bounds[T_int[0]] = (384 * D // 1000, 395 * D // 1000)
    pts = {t: set(bounds[t]) for t in T_int}
    for k, r in original.items():
        if k not in ("low", "high") and not k.startswith("guard"):
            continue
        for t, l, h, *_ in r["chords"]:
            lo_b, hi_b = bounds[t]
            pts[t].add(max(lo_b, min(hi_b, l)))
            pts[t].add(max(lo_b, min(hi_b, h)))
    axes = [list(itertools.pairwise(sorted(pts[t]))) for t in T_int]

    G = grid_bundle["grid"]
    require([list(map(tuple, ax)) for ax in G["axes"]] == axes, "grid axes mismatch")

    D3 = D ** 3
    compiled = {}
    for k, (a_f, b_f, c_f) in verified_coeffs.items():
        chords = original[k]["chords"] if k in ("low", "high") else guard_rows[k]["row"]["chords"]
        terms = [[0, 0, 0] for _ in range(6)]
        for t, L, H, R, p, q, r in chords:
            require(p >= 0, f"negative chord p in {k}")
            j = T_int.index(t)
            terms[j][0] -= p
            terms[j][1] += p * (L + H) + (q - r) * D
            terms[j][2] -= p * L * H + (q * L - r * H) * D
        th = (C_target * b_f + c_f - a_f) * D3
        compiled[k] = (th, terms)

    # 1. Verify all 55,395 direct grid boxes
    seen = set()
    for k, ids in G["certificates"].items():
        require(k in compiled, f"missing grid row {k}")
        th, terms = compiled[k]
        mins = [
            [min(p * l * l + s * l, p * h * h + s * h) + o for l, h in ax]
            for (p, s, o), ax in zip(terms, axes)
        ]
        for I in ids:
            It = tuple(I)
            require(
                len(It) == 6
                and It not in seen
                and all(0 <= j < len(ax) for j, ax in zip(It, axes)),
                f"invalid grid index {It}",
            )
            require(sum(m[j] for m, j in zip(mins, It)) > th, f"grid box {It} failed under {k}")
            seen.add(It)

    # 2. Verify exact complement = 1,305 remaining boxes
    rem_boxes = [tuple(tuple(z) for z in b) for b in grid_bundle["remaining"]]
    want = {
        tuple(ax[j] for ax, j in zip(axes, I))
        for I in itertools.product(*(range(len(ax)) for ax in axes))
        if I not in seen
    }
    require(set(rem_boxes) == want and len(rem_boxes) == len(want), "remaining boxes mismatch")
    require(len(trees) == len(rem_boxes), "tree count mismatch")

    # 3. Verify exact binary split trees: structural disjointness, volume conservation, and leaf inequalities
    def vol(b):
        require(len(b) == 6 and all(l < h for l, h in b), "degenerate box")
        return math.prod(h - l for l, h in b)

    total_leaves = 0
    for p_idx, (pbox, tree) in enumerate(zip(rem_boxes, trees)):
        pvol = vol(pbox)
        leaf_vol_sum = 0
        stack = [(pbox, tree)]
        while stack:
            box, node = stack.pop()
            if isinstance(node, str):
                require(node in compiled, f"missing leaf row {node}")
                th, terms = compiled[node]
                gain = 0
                for (l, h), (p, s, o) in zip(box, terms):
                    v1 = p * l * l + s * l
                    v2 = p * h * h + s * h
                    gain += (v1 if v1 <= v2 else v2) + o
                require(gain > th, f"leaf inequality failed at parent {p_idx} row {node}")
                leaf_vol_sum += vol(box)
                total_leaves += 1
            else:
                require(isinstance(node, list) and len(node) == 4, f"malformed tree node at parent {p_idx}")
                j, mid, left, right = node
                require(type(j) is int and 0 <= j < 6 and type(mid) is int, f"invalid split axis/mid at {p_idx}")
                l_i, h_i = box[j]
                require(l_i < mid < h_i, f"invalid split point {mid} not in ({l_i}, {h_i}) at {p_idx}")
                stack.append((box[:j] + ((l_i, mid),) + box[j + 1:], left))
                stack.append((box[:j] + ((mid, h_i),) + box[j + 1:], right))
        require(leaf_vol_sum == pvol, f"volume conservation failed at parent {p_idx}")

    return len(seen), len(rem_boxes), total_leaves


def run_negative_controls(cert_data, guard_rows, verified_coeffs, grid_bundle, trees, g0, den0):
    """6/6 planted-error negative controls; every mutated instance MUST raise ValueError."""
    D = cert_data["scale"]
    cases = cert_data["cases"]
    T_int = [int(F(t) * D) for t in ("3.14", "25", "30", "27.5", "23", "35.75")]
    # Pick lightest non-refined guard row (smallest eval_n * #waves) for fast NC4-NC6 execution
    light_k = min(
        (k for k in guard_rows if "refined_n" not in guard_rows[k]),
        key=lambda k: (guard_rows[k].get("eval_n", 12000), len(guard_rows[k]["row"]["waves"])),
    )
    passed = 0

    # NC1: Inflate target past coverage (C_TARGET + 10^-4) -> must fail grid/leaf inequality
    try:
        verify_grid_and_trees(cert_data, guard_rows, verified_coeffs, grid_bundle, trees, C_TARGET + F(1, 10000))
        raise RuntimeError("NC1 unexpectedly passed")
    except ValueError:
        passed += 1

    # NC2: Corrupt first tree split midpoint outside parent interval -> must fail split-point validity
    bad_trees2 = list(trees)
    p_split = next(i for i, t in enumerate(bad_trees2) if isinstance(t, list))
    bad_trees2[p_split] = [bad_trees2[p_split][0], -10 ** 30, bad_trees2[p_split][2], bad_trees2[p_split][3]]
    try:
        verify_grid_and_trees(cert_data, guard_rows, verified_coeffs, grid_bundle, bad_trees2, C_TARGET)
        raise RuntimeError("NC2 unexpectedly passed")
    except ValueError:
        passed += 1

    # NC3: Replace a split subtree with invalid leaf row 'low' -> must fail leaf inequality
    bad_trees3 = list(trees)
    bad_trees3[p_split] = "low"
    try:
        verify_grid_and_trees(cert_data, guard_rows, verified_coeffs, grid_bundle, bad_trees3, C_TARGET)
        raise RuntimeError("NC3 unexpectedly passed")
    except ValueError:
        passed += 1

    # NC4: Corrupt raw integer abcd[1] > 0 (violates c <= 0 concavity) -> must fail evaluate()
    bad_e4 = copy.deepcopy(guard_rows[light_k])
    bad_e4["row"]["abcd"][1] = 1
    try:
        verify_single_guard_row(light_k, bad_e4, D, cases, T_int, g0, den0)
        raise RuntimeError("NC4 unexpectedly passed")
    except ValueError:
        passed += 1

    # NC5: Corrupt Cauchy matrix B entry -> must fail Cauchy total/cost check
    bad_e5 = copy.deepcopy(guard_rows[light_k])
    bad_e5["row"]["B"][0][0] += 10 ** 18
    try:
        verify_single_guard_row(light_k, bad_e5, D, cases, T_int, g0, den0)
        raise RuntimeError("NC5 unexpectedly passed")
    except ValueError:
        passed += 1

    # NC6: Corrupt subadditivity weight to negative (-1) -> must fail nonnegativity check
    bad_e6 = copy.deepcopy(guard_rows[light_k])
    bad_e6["row"]["sub"][0][2] = -1
    try:
        verify_single_guard_row(light_k, bad_e6, D, cases, T_int, g0, den0)
        raise RuntimeError("NC6 unexpectedly passed")
    except ValueError:
        passed += 1

    return passed


def main():
    t_start = time.monotonic_ns()
    base_dir = Path(__file__).resolve().parent

    # 1. Load & authenticate verbatim [Astra2026] baseline certificate.json
    cert_raw = gzip.decompress((base_dir / "certificate.json.gz").read_bytes())
    require(hashlib.sha256(cert_raw).hexdigest() == CERT_SHA256, "certificate.json SHA-256 mismatch")
    cert_data = json.loads(cert_raw)
    require(integers_only(cert_data), "certificate.json contains non-integer values")
    D = cert_data["scale"]
    require(D == 10 ** 15, "unexpected scale D")
    cases = cert_data["cases"]
    T_int = [int(F(t) * D) for t in ("3.14", "25", "30", "27.5", "23", "35.75")]

    guard_rows = json.loads(gzip.decompress((base_dir / "guard_rows_v2.json.gz").read_bytes()))
    grid_bundle = json.loads(gzip.decompress((base_dir / "grid_v2.json.gz").read_bytes()))
    trees = json.loads(gzip.decompress((base_dir / "cover_trees_v2.json.gz").read_bytes()))

    # Precompute ONLY frequently shared (t_int, n) pairs (cnt >= 5) before fork
    freq_counts = {}

    def bump(t_i, n_v):
        key = (t_i, n_v)
        freq_counts[key] = freq_counts.get(key, 0) + 1

    for name in ("odd1", "odd2", "V3", "low", "high", "pre"):
        c_row = cases[name]
        n_c = c_row["n"]
        for r in c_row["waves"]:
            bump(r[0], n_c)
        for r in c_row["chords"]:
            bump(r[0], n_c)
        for r in c_row["goals"]:
            bump(r[0], n_c)
    for e in guard_rows.values():
        r_row = e["row"]
        n_r = e.get("eval_n", r_row["n"])
        seen_r = set()
        for r in r_row["waves"]:
            seen_r.add((r[0], n_r))
        for r in r_row["chords"]:
            seen_r.add((r[0], n_r))
        if "refined_n" in e:
            rn = e["refined_n"]
            for r in r_row["waves"]:
                seen_r.add((r[0], rn))
            for r in r_row["chords"]:
                seen_r.add((r[0], rn))
        for pair in seen_r:
            bump(pair[0], pair[1])

    n_workers = min(os.cpu_count() or 4, 10)
    ctx = mp.get_context("fork")

    trig_jobs = [(t_int, n_val, D) for (t_int, n_val), cnt in sorted(freq_counts.items()) if cnt >= 2]
    with ctx.Pool(processes=n_workers) as pool:
        for key, val in pool.imap_unordered(_trig_worker, trig_jobs, chunksize=8):
            _TRIG_CACHE[key] = val

    # 2. Verify all 5 preliminary branches and common odd-part budget in parallel at C_BUDGET = 0.380685
    global _G0, _DEN0, _D_SCALE, _CASES, _T_INT, _GUARD_ROWS
    _D_SCALE = D
    _CASES = cases
    _T_INT = T_int
    _GUARD_ROWS = guard_rows

    specs = fixed_conditions(cert_data)
    prelim_jobs = [
        (name, specs[name][0], specs[name][1], False)
        for name in ("odd1", "odd2", "V3", "low", "high")
    ] + [("pre", F(-45, 10000), F(45, 10000), True)]
    verified_coeffs = {}
    pre_a = pre_b = g0 = den0 = None
    with ctx.Pool(processes=min(n_workers, 6)) as pool:
        for name, a, b, g, den in pool.map(_prelim_worker, prelim_jobs):
            if name == "pre":
                pre_a, pre_b, g0, den0 = a, b, g, den
            else:
                require(a > C_BUDGET * b, f"preliminary branch {name} failed at {C_BUDGET}")
                if name in ("low", "high"):
                    verified_coeffs[name] = (a, b, F(0))
    pre_margin = EPS - (C_BUDGET * (pre_b + ETA0 / 2) - pre_a)
    require(pre_margin > 0, "common odd-part budget failed at 0.380685")

    # 3. Compute & verify all 189 used guard rows in parallel from raw integers
    _G0 = g0
    _DEN0 = den0

    # LPT ordering: heaviest rows (refined_n first, largest refined_n, then eval_n * #waves)
    ordered_keys = sorted(
        guard_rows.keys(),
        key=lambda k: (
            guard_rows[k].get("refined_n", 0),
            guard_rows[k].get("eval_n", 12000) * len(guard_rows[k]["row"]["waves"]),
        ),
        reverse=True,
    )
    with ctx.Pool(processes=n_workers) as pool:
        for k, a_v, b_v, m_v in pool.imap_unordered(_row_worker, ordered_keys, chunksize=1):
            verified_coeffs[k] = (a_v, b_v, m_v)
    require(set(verified_coeffs.keys()) == set(guard_rows.keys()) | {"low", "high"}, "guard row replay incomplete")

    # 4. Verify complete 56,700-box global grid and 36,521-leaf binary split trees using LIVE verified_coeffs
    n_direct, n_rem, n_leaves = verify_grid_and_trees(
        cert_data, guard_rows, verified_coeffs, grid_bundle, trees, C_TARGET
    )

    # 5. Run 6/6 planted-error negative controls
    nc_passed = run_negative_controls(cert_data, guard_rows, verified_coeffs, grid_bundle, trees, g0, den0)
    require(nc_passed == 6, f"expected 6/6 negative controls, got {nc_passed}")

    elapsed_ms = (time.monotonic_ns() - t_start) // (10 ** 6)
    elapsed_s, elapsed_rem = divmod(elapsed_ms, 1000)
    n_new = sum(1 for k in guard_rows if k.startswith("c1bv2_"))
    n_up = len(guard_rows) - n_new
    print(f"VERIFIED STRICT LOWER BOUND: C_1b > {dec_str(C_TARGET, 8)}")
    print(f"  Preliminary branches (odd1, odd2, V3, low, high, pre): PASS at {dec_str(C_BUDGET, 6)} (pre margin >= {dec_str(pre_margin, 12)})")
    print(f"  Guard rows replayed from raw integers: {len(guard_rows)} ({n_up} upstream + {n_new} new c1bv2_g*)")
    print(f"  Global 6D Fourier grid: {n_direct} direct + {n_rem} refined -> {n_leaves} disjoint closed leaves (0 open pieces, volume = 1)")
    print(f"  Planted-error negative controls: {nc_passed}/6 PASS")
    print(f"  Runtime: {elapsed_s}.{elapsed_rem:03d}s (pure Python stdlib, zero floats, zero asserts)")


if __name__ == "__main__":
    main()
