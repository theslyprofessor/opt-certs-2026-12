"""Zero-float exact rational/integer verifier proving C_90 <= 12996.

Extends Zhou's certified K=13000 comparison ([Zhou2026-90a], commit 0b278c19dd86)
using Sonny's frozen distortion schedule ([Son2026-90a-ub], commit 1114c5b) by
excluding all three non-P0-smooth moduli in [12997, 12999]:
  - 12999 = 3 * 7 * 619   (largest prime 619)
  - 12998 = 2 * 67 * 97   (largest prime 97)
  - 12997 = 41 * 317      (largest prime 317)

Mathematical bridge (directional-convexity preservation of mod-4 correction):
  Because none of {12997, 12998, 12999} is P0-smooth (P0 = {2..31}), adding them
  to the K=13000 system leaves all P0-smooth classes, Shearer weights Q_U, W(T),
  uncovered probabilities s_U, and binary marginals D_{T,b} identically unchanged.
  At p = 37, the added input vector Delta A(n) satisfies Delta A(2^e N) >= Delta A(N) >= 0
  for every odd N and e >= 1 (since m_0 | N implies m_0 | 2^e N). Since Phi_37 is
  monotone increasing and directionally convex ([Zhou2026-90a, Sec. 1]),
    F_new(2^e N) - F_new(N) >= F(2^e N) - F(N)
  pointwise, so every mod-4 marginal coefficient f_T^new >= f_T, alpha_*^new >= alpha_*,
  and the entire mod-4 deduction Gamma of [Zhou2026-90a] holds unchanged.

Pure Python 3.11+ standard library. Zero floating-point arithmetic. Zero assert.
"""

from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import ast
import json
import re

ROOT = Path(__file__).resolve().parent
CERT_PATH = ROOT / "cert_90a_ub.json"
MAIN_LOG_PATH = ROOT / "zhou_main.log"
ALT_LOG_PATH = ROOT / "zhou_alternate.log"
CROSS_LOG_PATH = ROOT / "zhou_cross.log"

CERT_SHA256 = "5d5b71771a6b115f152cc7798a1fefd3faf9951d9c733213e4e5c11049bfe707"
MAIN_LOG_SHA256 = "33cbf2e04f42680547c235bc053b8547cc5f3b9651e72e44cb84174e1e85bd44"
ALT_LOG_SHA256 = "a46d39d70ceb0f49340475f3dfdcd71014b9cd29ccd8fb8186f55ed4c01d0338"
CROSS_LOG_SHA256 = "dad46af6b2df5e0c69d9d288409d86ca363ee552e8e9712ce85f7bdf0b532eb8"

TARGET_MIN_MOD = 12997  # Exclude all minimum moduli >= 12997 => C_90 <= 12996
K_PARENT = 13000
PERTURB_UNIT = 1 << 96
FUTURE_UNIT = 10**35
B_QCUT = 1500
LOG_DEC_PAD = F(1, 10**16)  # Outward rounding buffer on 16-digit printed log endpoints


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def ceil_div(num, den):
    require(den > 0, "ceil_div denominator must be positive")
    return -((-num) // den)


def ast_audit(path):
    """Verify zero assert statements and zero float literals/calls in source."""
    tree = ast.parse(Path(path).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError("AST audit failed: ast.Assert found")
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise ValueError(f"AST audit failed: float constant {node.value}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise ValueError("AST audit failed: float name referenced")


def parse_decimal_exact(s):
    """Parse decimal string 'a.b' into exact Fraction with zero float usage."""
    m = re.fullmatch(r"(\d+)\.(\d+)", s.strip())
    require(m is not None, f"invalid decimal token: {s}")
    whole, frac = m.groups()
    return F(int(whole) * (10 ** len(frac)) + int(frac), 10 ** len(frac))


def load_cert(cert_path=CERT_PATH, expected_sha=CERT_SHA256):
    raw = Path(cert_path).read_bytes()
    if expected_sha is not None:
        require(sha256(raw).hexdigest() == expected_sha, "certificate SHA-256 mismatch")
    c = json.loads(raw)
    require(c["P0"] == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31], "unexpected P0")
    require(c["pi_P1"] == 664579 and c["P_1"] == 10**7, "unexpected P_1 or pi_P1")
    return c


def parse_zhou_log(log_path, expected_sha, q_exact, route_name):
    raw = Path(log_path).read_bytes()
    if expected_sha is not None:
        require(sha256(raw).hexdigest() == expected_sha, f"{route_name} log SHA-256 mismatch")
    text = raw.decode("utf-8")
    m_final = re.search(r"Final upper\s+(\d+\.\d+)", text)
    require(m_final is not None, f"missing Final upper in {route_name} log")
    u_printed = parse_decimal_exact(m_final.group(1))
    u_upper = u_printed + LOG_DEC_PAD

    # Cross-check Q and 1-Q against exact K=13000 Shearer weight when present
    m_q = re.search(r"Q and Q_odd lower\s+(\d+\.\d+)", text)
    if m_q is not None:
        q_printed = parse_decimal_exact(m_q.group(1))
        require(abs(q_exact - q_printed) <= LOG_DEC_PAD, f"{route_name} Q_P mismatch vs exact K=13000")
    m_1mq = re.search(r"1-Q upper\s+(\d+\.\d+)", text)
    if m_1mq is not None:
        omq_printed = parse_decimal_exact(m_1mq.group(1))
        require(abs((F(1) - q_exact) - omq_printed) <= LOG_DEC_PAD, f"{route_name} 1-Q mismatch vs exact K=13000")

    return u_upper


def exp_upper(x, k):
    """Rigorous rational upper bound on exp(x) for 0 < x < k + 2."""
    require(F(0) < x < F(k + 2), "exp_upper domain")
    term = F(1)
    total = F(1)
    for j in range(1, k + 1):
        term = term * x / F(j)
        total += term
    rem = term * x / F(k + 1) / (F(1) - x / F(k + 2))
    return total + rem


def check_dusart_tail(c):
    """Verify exact rational Dusart inequalities for p_j > 15j + 1 (j > pi(10^7))."""
    d = F(c["delta_tail_num"], c["delta_tail_den"])
    n = c["pi_P1"]
    require(F(0) < d < F(1) and n == 664579, "tail domain")
    require(exp_upper(F(519, 200), 24) < F(6703, 500), "log log N bound failed")
    require(exp_upper(F(6703, 500), 64) < F(n), "log N bound failed")
    require(F(6703, 500) + F(519, 200) - F(1) > F(15) + F(1, n), "prime lower bound failed")
    alpha2 = F(3001, 15000) / (F(1) - d)
    require(alpha2 < F(1), "quadratic moment divergence")
    u2_tail = F(1) / (F(4) * d * (F(1) - d) * F(225 * n) * (F(1) - alpha2))
    require(u2_tail < F(1, 50000000), "quadratic tail budget exceeded")


def build_schedule(c):
    """Build exact rational distortion schedule delta_p = a/b for 37 <= p <= 10^7."""
    limit = c["P_1"]
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for r in range(2, isqrt(limit) + 1):
        if sieve[r]:
            sieve[r * r :: r] = bytes((limit - r * r) // r + 1)
    rows = {}
    band = 0
    idx = 0
    pr = c["P_R"]
    d_scale = c["delta_scale"]
    deltas = c["deltas_num"]
    m_breaks = c["mid_breaks"]
    m_num = c["mid_deltas_num"]
    m_den = c["mid_deltas_den"]
    for p in range(37, limit + 1):
        if not sieve[p]:
            continue
        if p <= pr:
            a, b = deltas[idx], d_scale
            idx += 1
        else:
            while m_breaks[band] < p:
                band += 1
            a, b = m_num[band], m_den
        require(0 < a < b and (b - a) * p > b, f"invalid distortion at p={p}")
        rows[p] = (a, b)
    require(len(rows) + len(c["P0"]) == c["pi_P1"], "prime count mismatch")
    return rows


def compute_shearer_weights(k, base):
    """Exact rational Shearer probabilities Q_U and Theorem 1++ weights W(T) at cutoff k."""
    size = 1 << len(base)
    w = [F(0)] + [
        F(1, prod(q - 1 for i, q in enumerate(base) if b >> i & 1))
        for b in range(1, size)
    ]
    for n in range(2, k):
        mask = 0
        m = n
        for i, q in enumerate(base):
            if m % q == 0:
                mask |= 1 << i
                while m % q == 0:
                    m //= q
        if m == 1:
            w[mask] -= F(1, n)
    require(min(w) >= F(0), "negative Shearer activity")

    q_arr = [F(1)]
    for b in range(1, size):
        rest = b ^ (1 << (b.bit_length() - 1))
        v = q_arr[rest]
        r = rest
        while True:
            v -= w[b ^ r] * q_arr[r]
            if r == 0:
                break
            r = (r - 1) & rest
        q_arr.append(v)
    require(min(q_arr) > F(0), "Shearer positivity failed")

    density = prod(F(q - 1, q) for q in base)
    weights = []
    mass = F(0)
    for t in range(size):
        b = size - 1 - t
        v = q_arr[b]
        prefix = F(1)
        for i, q in enumerate(base):
            if t >> i & 1:
                break
            prefix *= F(q - 1, q)
            v -= (q_arr[b ^ (1 << i)] - q_arr[b]) / (prefix * F(q))
        require(v > F(0), "nonpositive Theorem 1++ weight")
        weights.append(v)
        w_supp = F(1, prod(q - 1 for i, q in enumerate(base) if t >> i & 1))
        mass += v * w_supp * density
    require(mass == q_arr[-1], "Theorem 1++ total-mass identity failed")
    return weights, q_arr[-1]


def compute_future_u2(rows, max_p=K_PARENT):
    """Backward quadratic recurrence U_p^(2) rounded UP once per prime."""
    bound = FUTURE_UNIT // 50000000
    budgets = {}
    for q in reversed(rows):
        if q <= max_p:
            budgets[q] = F(bound, FUTURE_UNIT)
        a, b = rows[q]
        den = 4 * a * (b - a) * (q - 1) ** 2
        extra = b * b * FUTURE_UNIT + 4 * a * b * (3 * q - 1) * bound
        bound += ceil_div(extra, den)
    return budgets


def exact_B_upper(primes, rows, u2_budgets, p, h_max, q_cut=B_QCUT):
    """Rigorous outward-rounded upper bound B_up[h] >= B(h) for 1 <= h <= h_max."""
    bp = F(3 * p - 1, (p - 1) ** 2) + F(1, p)
    u2_p = u2_budgets[p]
    if p >= q_cut or h_max <= 0:
        return [F(h * h) * bp * u2_p for h in range(h_max + 1)]

    unit = PERTURB_UNIT
    k_max = min(h_max * 4, 800)
    ey_hi = unit
    ey2_hi = unit
    pmf_hi = {1: unit}
    v_up = [0] * (k_max + 1)

    y_max = max((rows[q][0] * (q - 1)) // rows[q][1] for q in primes if p < q <= q_cut)
    prev_q = p
    for q in primes:
        if q <= p:
            continue
        if q > q_cut:
            tail_u = u2_budgets[prev_q]
            t_num, t_den = tail_u.numerator, tail_u.denominator
            for k in range(1, k_max + 1):
                v_up[k] += ceil_div(k * k * ey2_hi * t_num, t_den)
            break
        prev_q = q
        aq, bq = rows[q]
        ba = bq - aq
        qm1 = q - 1
        xq_num = aq * qm1
        lim_1 = xq_num // bq
        require(lim_1 <= y_max, "y_max too small for exact_B_upper")
        small_y = [(y, pr) for y, pr in pmf_hi.items() if y <= lim_1]
        den_ex = ba * qm1
        den_quad = 4 * aq * ba * qm1 * qm1
        bq2 = bq * bq
        for k in range(1, k_max + 1):
            lim_k = xq_num // (bq * k)
            s_num = k * ey_hi * bq - xq_num * unit
            for y, pr in small_y:
                if y <= lim_k:
                    s_num += pr * (xq_num - bq * k * y)
            term_ex = 0 if s_num <= 0 else ceil_div(s_num, den_ex)
            term_quad = ceil_div(k * k * ey2_hi * bq2, den_quad)
            v_up[k] += term_ex if term_ex < term_quad else term_quad

        ey_hi = ceil_div(ey_hi * (ba * qm1 + bq), ba * qm1)
        ey2_hi = ceil_div(ey2_hi * (ba * qm1 * qm1 + bq * (3 * q - 1)), ba * qm1 * qm1)

        p1_hi = ceil_div(unit * (q * ba - bq), q * ba)
        pd_list = []
        d = 2
        q_pow = q * q
        while d <= y_max:
            pd_hi = ceil_div(unit * bq * qm1, ba * q_pow)
            pd_list.append((d, pd_hi))
            if pd_hi == 1:
                for d2 in range(d + 1, y_max + 1):
                    pd_list.append((d2, 1))
                break
            d += 1
            q_pow *= q
        nxt = defaultdict(int)
        for y, pr in pmf_hi.items():
            nxt[y] += ceil_div(pr * p1_hi, unit)
            for d_val, pd_hi in pd_list:
                yd = y * d_val
                if yd > y_max:
                    break
                nxt[yd] += ceil_div(pr * pd_hi, unit)
        pmf_hi = nxt

    b_up = [F(0)] * (h_max + 1)
    for h in range(1, h_max + 1):
        val = F(0)
        rem_d2 = bp
        d = 2
        p_pow = p * p
        while h * d <= k_max and d <= 6:
            w = F(p - 1, p_pow)
            val += w * F(v_up[h * d], unit)
            rem_d2 -= w * F(d * d)
            d += 1
            p_pow *= p
        require(rem_d2 >= F(0), "negative remaining d^2 weight")
        val += F(h * h) * rem_d2 * u2_p
        quad_h = F(h * h) * bp * u2_p
        if quad_h < val:
            val = quad_h
        if val < b_up[h - 1]:
            val = b_up[h - 1]
        b_up[h] = val
    return b_up


def factorize(n):
    facs = {}
    d = 2
    t = n
    while d * d <= t:
        while t % d == 0:
            facs[d] = facs.get(d, 0) + 1
            t //= d
        d += 1
    if t > 1:
        facs[t] = facs.get(t, 0) + 1
    return facs


def compute_perturbation_costs(c, rows, weights, min_mod=TARGET_MIN_MOD):
    """Rigorous outward-rounded perturbation costs for all n in [min_mod, K_PARENT - 1]."""
    base = c["P0"]
    size = 1 << len(base)
    primes = sorted(rows.keys())
    u2_budgets = compute_future_u2(rows, max_p=K_PARENT)

    costs = {}
    stage_primes = {}
    for n in range(min_mod, K_PARENT):
        facs = factorize(n)
        mp = max(facs)
        require(mp >= 37, f"modulus {n} is P0-smooth (breaks unchanged-P0 mod-4 hypothesis)")
        require(facs[mp] == 1, f"largest prime {mp} not simple in {n}")
        if mp in stage_primes:
            raise ValueError(f"duplicate largest prime {mp} in {n} and {stage_primes[mp]}")
        stage_primes[mp] = n

    unit = PERTURB_UNIT
    for mp, n in sorted(stage_primes.items()):
        facs = factorize(n)
        m = n // mp
        a, b = rows[mp]
        dp = F(a, b)
        cp = F(b, b - a)

        full = cp / F(n)
        for r in facs:
            if r >= 37 and r < mp:
                xr, yr = rows[r]
                full *= F(yr, yr - xr)

        proper = sum(1 for d in range(1, m) if m % d == 0)
        require((m // 2) * mp < min_mod or m == 1, "proper divisor not excluded")
        h_cut_frac = (dp + F(proper, mp)) * F(mp - 1)
        h_max = (h_cut_frac.numerator - 1) // h_cut_frac.denominator

        b_up = exact_B_upper(primes, rows, u2_budgets, mp, h_max, q_cut=B_QCUT if mp < 250 else 1)

        f_up = [F(1)] * (h_max + 1)
        for h in range(1, h_max + 1):
            amax = F(h, mp - 1) - F(proper, mp)
            if amax < F(0):
                amax = F(0)
            if amax < dp and b_up[h] <= F(1) - amax:
                one_m_a = F(1) - amax
                val = b_up[h] / (cp * one_m_a * one_m_a)
                f_up[h] = val if val < F(1) else F(1)
            require(f_up[h] >= f_up[h - 1] if h > 1 else True, "f_up not monotone")

        while h_max > 0 and f_up[h_max] >= F(1):
            h_max -= 1

        m0_mask = 0
        shifts = [0] * len(base)
        for i, q in enumerate(base):
            if q in facs:
                m0_mask |= 1 << i
                shifts[i] = facs[q]

        ew_tot = F(0)
        cur = {}
        for t in range(size):
            if (t & m0_mask) != m0_mask:
                continue
            pr = F(1)
            for i, q in enumerate(base):
                if m0_mask >> i & 1:
                    continue
                pr *= F(1, q) if (t >> i & 1) else F(q - 1, q)
            wpr = pr * weights[t]
            ew_tot += wpr
            wpr_int = (wpr.numerator * unit) // wpr.denominator
            if wpr_int > 0:
                cur[t] = {1: wpr_int}

        for i in range(len(base) - 1, -1, -1):
            q = base[i]
            bit = 1 << i
            sh = shifts[i]
            d0 = (sh + 1) if sh > 0 else 2
            g_masses = []
            d = d0
            q_pow = q
            while d <= h_max:
                gm = (unit * (q - 1)) // q_pow
                if gm == 0:
                    break
                g_masses.append((d, gm))
                d += 1
                q_pow *= q
            nxt = defaultdict(lambda: defaultdict(int))
            for mask, hd in cur.items():
                low = mask & ~bit
                if not (mask & bit):
                    dst = nxt[low]
                    for h, val in hd.items():
                        dst[h] += val
                else:
                    dst = nxt[low]
                    for d_val, gm in g_masses:
                        for h, val in hd.items():
                            nh = h * d_val
                            if nh <= h_max:
                                dst[nh] += (val * gm) // unit
            cur = nxt

        pmf = cur.get(0, {})
        for r in primes:
            if r >= mp:
                break
            sh = facs.get(r, 0)
            if sh == 0:
                xr, yr = rows[r]
            else:
                xr, yr = 0, 1
            p1_lo = (unit * (r * (yr - xr) - yr)) // (r * (yr - xr))
            r_masses = [(sh + 1, p1_lo)]
            d = 2
            r_pow = r * r
            while sh + d <= h_max:
                rm = (unit * yr * (r - 1)) // ((yr - xr) * r_pow)
                if rm == 0:
                    break
                r_masses.append((sh + d, rm))
                d += 1
                r_pow *= r
            nxt = defaultdict(int)
            for h, val in pmf.items():
                for d_val, rm in r_masses:
                    nh = h * d_val
                    if nh <= h_max:
                        add = (val * rm) // unit
                        if add:
                            nxt[nh] += add
            pmf = nxt

        sav_w = F(0)
        for h, val in pmf.items():
            if f_up[h] < F(1):
                sav_w += F(val, unit) * (F(1) - f_up[h])
        require(sav_w <= ew_tot, "saving exceeded EW_tot")
        costs[n] = full * (ew_tot - sav_w)

    return costs


def verify_all(
    cert_path=CERT_PATH,
    main_log_path=MAIN_LOG_PATH,
    alt_log_path=ALT_LOG_PATH,
    cross_log_path=CROSS_LOG_PATH,
    min_mod=TARGET_MIN_MOD,
    check_hashes=True,
    verbose=True,
):
    ast_audit(__file__)
    c = load_cert(cert_path, CERT_SHA256 if check_hashes else None)
    check_dusart_tail(c)
    rows = build_schedule(c)
    weights, q_exact = compute_shearer_weights(K_PARENT, c["P0"])

    u_main = parse_zhou_log(main_log_path, MAIN_LOG_SHA256 if check_hashes else None, q_exact, "main")
    u_alt = parse_zhou_log(alt_log_path, ALT_LOG_SHA256 if check_hashes else None, q_exact, "alternate")
    u_cross = parse_zhou_log(cross_log_path, CROSS_LOG_SHA256 if check_hashes else None, q_exact, "cross")

    costs = compute_perturbation_costs(c, rows, weights, min_mod=min_mod)
    total_cost = sum(costs.values(), F(0))

    tot_main = u_main + total_cost
    tot_alt = u_alt + total_cost
    tot_cross = u_cross + total_cost

    for name, tot in (("main", tot_main), ("alternate", tot_alt), ("cross", tot_cross)):
        if not (tot < F(1)):
            raise ValueError(
                f"Zhou {name} route failed: U_tot >= 1 (ceil_1e15={ceil_div(tot.numerator * 10**15, tot.denominator)})"
            )

    if verbose:
        print("AST audit PASSED (zero assert, zero float)")
        print(f"Target claim: C_90 <= {min_mod - 1} (excluding all d_1 >= {min_mod})")
        print(f"Exact K=13000 Q_P floor_1e16                = {(q_exact.numerator * 10**16) // q_exact.denominator} / 10^16")
        for n in sorted(costs):
            v = costs[n]
            print(f"  n={n}: cost ceil_1e15 = {ceil_div(v.numerator * 10**15, v.denominator)}")
        print(f"Total 3-modulus cost ceil_1e15              = {ceil_div(total_cost.numerator * 10**15, total_cost.denominator)} / 10^15")
        for name, tot in (("main     ", tot_main), ("cross    ", tot_cross), ("alternate", tot_alt)):
            m = F(1) - tot
            print(
                f"FINAL U_tot ({name}) ceil_1e15          = {ceil_div(tot.numerator * 10**15, tot.denominator)} / 10^15  "
                f"(margin floor_1e15 = {(m.numerator * 10**15) // m.denominator})"
            )
        print(f"VERIFICATION PASSED [ZERO-FLOAT EXACT RATIONAL/INT]: PROVED C_90 <= {min_mod - 1}!")

    return {
        "min_mod": min_mod,
        "q_exact": q_exact,
        "costs": costs,
        "total_cost": total_cost,
        "tot_main": tot_main,
        "tot_cross": tot_cross,
        "tot_alt": tot_alt,
    }


if __name__ == "__main__":
    verify_all()
