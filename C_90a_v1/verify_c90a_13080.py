"""Zero-float exact rational/integer verifier proving C_90 <= 13080.

Extends Sonny's certified K=13100 estimates ([Son2026-90a-ub], commit 1114c5b)
and Arifuddin's K=13082 extension ([Ari2026-90a], commit 294c8ff) via:
  1. Two-block cubic-tilt averaging over all primes 37 <= p <= 10^7:
     D_p in {1, 2, 3, 4} for 37 <= p <= 2000 and D_p in {1, 2} for p > 2000,
     giving cubic tail multiplier < 0.1756 (vs 0.2187 in [Ari2026-90a]).
  2. Additional excluded divisors E on 10^10 < n <= 10^13 (3,745,563 P0-smooth
     integers), giving E > 0.000088465440.
  3. Exact-W(supp R_0) weighted, exact-scalar-continuation B_up(h), and
     exact reciprocal-branch slope perturbation bounds across all 19 moduli
     in [13081, 13099] (13090 charged directly to initial measure; the other
     18 have pairwise distinct simple largest prime factors >= 53).

Pure Python 3.11+ standard library. Zero floating-point arithmetic.
"""

from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import ast
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
CERT_PATH = ROOT / "cert_90a_ub.json"
MPFR_PATH = ROOT / "mpfr.txt"
ARB_PATH = ROOT / "arb.txt"

CERT_SHA256 = "5d5b71771a6b115f152cc7798a1fefd3faf9951d9c733213e4e5c11049bfe707"
MPFR_SHA256 = "45d294745d4eaaec9e7daa24a2542cac66573480acd71cc24b0b8183f1e0a10b"
ARB_SHA256 = "51612a932a56242fee78623806a587b605c61ad6c3cbc624c6449a9f58562433"

TARGET_MIN_MOD = 13081  # Exclude all minimum moduli >= 13081 => C_90 <= 13080
K_PARENT = 13100
SMOOTH_LO = 10**10
SMOOTH_HI = 10**13
SMOOTH_SCALE = 10**32
TILT_SPLIT_P = 2000
TILT_UNIT = 1 << 96
PERTURB_UNIT = 1 << 96
FUTURE_UNIT = 10**35
B_QCUT = 1500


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


def load_cert(cert_path=CERT_PATH, expected_sha=CERT_SHA256):
    raw = Path(cert_path).read_bytes()
    if expected_sha is not None:
        require(sha256(raw).hexdigest() == expected_sha, "certificate SHA-256 mismatch")
    c = json.loads(raw)
    require(c["K"] == K_PARENT and c["N_lim"] == SMOOTH_LO, "unexpected parent cert K or N_lim")
    require(c["P0"] == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31], "unexpected P0")
    return c


def parse_mpfr_log(mpfr_path=MPFR_PATH, expected_sha=MPFR_SHA256):
    raw = Path(mpfr_path).read_bytes()
    if expected_sha is not None:
        require(sha256(raw).hexdigest() == expected_sha, "MPFR log SHA-256 mismatch")
    vals = {
        key: F(int(num), 1 << 256)
        for key, num in re.findall(
            r"  (\w+)\s+= .*?dyadic_256 = (\d+) / 2\^256", raw.decode("utf-8")
        )
    }
    needed = ("I0_hi", "L_fin_hi", "L_mid_hi", "L_tail_hi", "G_p_lo", "Lambda_lo", "R_thm3_lo", "U_tot_hi")
    for key in needed:
        require(key in vals, f"missing MPFR field {key}")
    u = (
        vals["I0_hi"]
        + vals["L_fin_hi"]
        + vals["L_mid_hi"]
        + vals["L_tail_hi"]
        - vals["G_p_lo"]
        - vals["Lambda_lo"]
        - vals["R_thm3_lo"]
    )
    require(u <= vals["U_tot_hi"], "MPFR parent sum exceeds U_tot_hi")
    return u, vals["L_tail_hi"]


def parse_arb_log(arb_path, q_exact, expected_sha=ARB_SHA256):
    raw = Path(arb_path).read_bytes()
    if expected_sha is not None:
        require(sha256(raw).hexdigest() == expected_sha, "Arb log SHA-256 mismatch")
    vals = {
        key: F(int(num), 1 << 256)
        for key, num in re.findall(
            r"  (\w+)\s+= .*?dyadic_256 = (\d+) / 2\^256", raw.decode("utf-8")
        )
    }
    needed = ("L_fin_hi", "L_mid_hi", "L_tail_hi", "G_p_lo", "Lambda_lo", "R_thm3_lo")
    for key in needed:
        require(key in vals, f"missing Arb field {key}")
    u = (
        (F(1) - q_exact)
        + vals["L_fin_hi"]
        + vals["L_mid_hi"]
        + vals["L_tail_hi"]
        - vals["G_p_lo"]
        - vals["Lambda_lo"]
        - vals["R_thm3_lo"]
    )
    return u, vals["L_tail_hi"]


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
    require(F(7001, 1000) / (F(1) - d) < F(30), "cubic moment divergence")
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
    """Exact rational Shearer probabilities Q_U and Theorem 1++ weights W(T)."""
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
    law = []
    scaled = []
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
        law_t = v * w_supp * density
        law.append(law_t)
        mass += law_t
        scaled.append((v * density * F(SMOOTH_SCALE)).numerator // (v * density * F(SMOOTH_SCALE)).denominator)
    require(mass == q_arr[-1], "Theorem 1++ total-mass identity failed")
    return weights, q_arr[-1], law, scaled


def cubic_majorant_upper(c, rows, law):
    """Rigorous rational upper bound on the parent cubic tail majorant T_3."""
    base = c["P0"]
    m_p0 = F(0)
    for t, w_t in enumerate(law):
        prod_q = w_t
        for i, q in enumerate(base):
            if t >> i & 1:
                prod_q *= F(8 * q**3 - 5 * q * q + 4 * q - 1, (q - 1) ** 3)
        m_p0 += prod_q
    scale = 1 << 512
    x = ceil_div(m_p0.numerator * scale, m_p0.denominator)
    for p, (a, b) in rows.items():
        cube = (b - a) * (p - 1) ** 3
        x = ceil_div(x * (cube + b * (7 * p * p - 2 * p + 1)), cube)
    d = F(c["delta_tail_num"], c["delta_tail_den"])
    k = F(1) / (F(1) - d)
    return (
        F(4) * k * F(x, scale)
        / (F(27) * d * d * F(225) * (F(30) - F(7001, 1000) * k) * F(c["pi_P1"] ** 2))
    )


def compute_tilt_factor(rows, split_p=TILT_SPLIT_P):
    """Two-block exact-integer cubic-tilt bound on E_tilt[phi(Y/x)].

    Small block (37 <= p <= split_p): tracks D_p in {1, 2, 3, 4} (2^i * 3^j).
    Large block (split_p < p <= 10^7): tracks D_p in {1, 2} (2^i).
    All PMF entries are rounded DOWN; missing mass is charged 1.0 per unit.
    """
    unit = TILT_UNIT
    j_max = 8
    i_s_max = 24
    i_l_max = 36

    pmf_s = [[0] * i_s_max for _ in range(j_max)]
    pmf_s[0][0] = unit
    pmf_l = [0] * i_l_max
    pmf_l[0] = unit

    n_small = 0
    n_large = 0
    for p, (a, b) in rows.items():
        cube = (p - 1) ** 3
        if p <= split_p:
            n_small += 1
            p2 = p * p
            p3 = p2 * p
            p4 = p2 * p2
            normal = p4 * ((b - a) * cube + b * (7 * p2 - 2 * p + 1))
            w1 = p3 * (p * (b - a) - b) * cube
            w2 = 8 * b * p2 * (p - 1) * cube
            w3 = 27 * b * p * (p - 1) * cube
            w4 = 64 * b * (p - 1) * cube
            require(w1 > 0 and w1 + w2 + w3 + w4 < normal, f"invalid small tilt at p={p}")
            nxt = [[0] * i_s_max for _ in range(j_max)]
            for j in range(j_max):
                row = pmf_s[j]
                nrow = nxt[j]
                nrow_j1 = nxt[j + 1] if j + 1 < j_max else None
                for i in range(i_s_max):
                    v = row[i]
                    if not v:
                        continue
                    nrow[i] += (v * w1) // normal
                    if i + 1 < i_s_max:
                        nrow[i + 1] += (v * w2) // normal
                    if nrow_j1 is not None:
                        nrow_j1[i] += (v * w3) // normal
                    if i + 2 < i_s_max:
                        nrow[i + 2] += (v * w4) // normal
            pmf_s = nxt
        else:
            n_large += 1
            normal = p * p * ((b - a) * cube + b * (7 * p * p - 2 * p + 1))
            w1 = p * (p * (b - a) - b) * cube
            w2 = 8 * b * (p - 1) * cube
            require(w1 > 0 and w1 + w2 < normal, f"invalid large tilt at p={p}")
            for i in range(i_l_max - 1, 0, -1):
                pmf_l[i] = (pmf_l[i] * w1 + pmf_l[i - 1] * w2) // normal
            pmf_l[0] = (pmf_l[0] * w1) // normal

    require(n_small + n_large == len(rows), "tilt prime count mismatch")

    i_tot_max = i_s_max + i_l_max
    pmf_tot = [[0] * i_tot_max for _ in range(j_max)]
    for j in range(j_max):
        s_row = pmf_s[j]
        t_row = pmf_tot[j]
        for i1 in range(i_s_max):
            v = s_row[i1]
            if not v:
                continue
            for i2 in range(i_l_max):
                w = pmf_l[i2]
                if w:
                    t_row[i1 + i2] += (v * w) // unit

    tot_mass = sum(sum(r) for r in pmf_tot)
    missing = unit - tot_mass
    require(missing >= 0, "tilt mass exceeded 1")
    sum_max = sum(max(r) for r in pmf_tot)
    return F(49 * sum_max + 27 * missing, 27 * unit)


def compute_smooth_credit(c, scaled_prices):
    """Exact integer lower bound on additional excluded-divisor credit E on (10^10, 10^13]."""
    k = c["K"]
    base = c["P0"]
    primes = [p for p in range(37, k // 16 + 1) if all(p % j for j in range(2, isqrt(p) + 1))]
    scale = c["delta_scale"]
    order = []
    for p, a in zip(primes, c["deltas_num"], strict=False):
        require(0 < a < scale and p * (scale - a) > scale, "invalid smooth distortion")
        order.append(((2 * (p - 1) * a + scale - 1) // scale, p, scale - a))
    require(len(order) == len(primes), "missing smooth primes")

    cap = (k - 1) // 37
    require(cap * cap < SMOOTH_LO, "pairing threshold violated")
    tab = [[0] * (cap + 1)]
    for threshold, p, den in sorted(order):
        while len(tab) <= threshold:
            tab.append(tab[-1].copy())
        row = tab[-1]
        for d in range(1, (k - 1) // p + 1):
            row[d] += (p + (1 if d * p * p < k else 0)) * scale * SMOOTH_SCALE // (den * p * p)
    end = len(tab) - 1

    def descend(upper, n, support, tau, divisors):
        count = 0
        gain = 0
        if n > SMOOTH_LO:
            row = tab[tau if tau < end else end]
            gain = (scaled_prices[support] // n) * sum(map(row.__getitem__, divisors))
            count = 1
        for i in range(upper):
            p = base[i]
            if p * n > SMOOTH_HI:
                break
            x = p
            e = 1
            ds = divisors
            while x * n <= SMOOTH_HI:
                if x <= cap:
                    ds = ds + [x * d for d in divisors if x * d <= cap]
                c_sub, g_sub = descend(i, n * x, support | (1 << i), tau * (e + 1), ds)
                count += c_sub
                gain += g_sub
                e += 1
                x *= p
        return count, gain

    rows_cnt, gain = descend(len(base), 1, 0, 1, [1])
    require(rows_cnt == 3745563, f"unexpected smooth integer count {rows_cnt}")
    return F(gain, SMOOTH_SCALE * SMOOTH_SCALE)


def compute_future_u2(rows, max_p=13100):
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
        xq_num = aq * qm1  # x_q = xq_num / bq
        # Collect small y <= floor(x_q)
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
            if s_num <= 0:
                term_ex = 0
            else:
                term_ex = ceil_div(s_num, den_ex)
            term_quad = ceil_div(k * k * ey2_hi * bq2, den_quad)
            v_up[k] += term_ex if term_ex < term_quad else term_quad

        # Propagate EY_hi, EY2_hi, pmf_hi with UPWARD rounding
        ey_hi = ceil_div(ey_hi * (ba * qm1 + bq), ba * qm1)
        ey2_hi = ceil_div(ey2_hi * (ba * qm1 * qm1 + bq * (3 * q - 1)), ba * qm1 * qm1)

        p1_hi = ceil_div(unit * (q * ba - bq), q * ba)
        # Precompute pd_hi for d >= 2 until d > y_max
        pd_list = []
        d = 2
        q_pow = q * q
        while d <= y_max:
            pd_hi = ceil_div(unit * bq * qm1, ba * q_pow)
            pd_list.append((d, pd_hi))
            if pd_hi == 1:
                # For all larger d <= y_max, pd_hi <= 1 (still >= true prob * unit)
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

    # Build B_up[h] as exact Fraction, monotone nondecreasing in h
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
    """Rigorous outward-rounded perturbation costs for all n in [min_mod, 13099]."""
    base = c["P0"]
    size = 1 << len(base)
    primes = sorted(rows.keys())
    u2_budgets = compute_future_u2(rows, max_p=K_PARENT)

    costs = {}
    stage_primes = {}
    for n in range(min_mod, K_PARENT):
        facs = factorize(n)
        mp = max(facs)
        if mp <= 31:
            costs[n] = F(1, n)
        else:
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

        # Proper divisors of m all satisfy d*mp <= n/2 < min_mod, so remain excluded
        proper = sum(1 for d in range(1, m) if m % d == 0)
        require((m // 2) * mp < min_mod or m == 1, "proper divisor not excluded")
        h_cut_frac = (dp + F(proper, mp)) * F(mp - 1)
        h_max = (h_cut_frac.numerator - 1) // h_cut_frac.denominator

        b_up = exact_B_upper(primes, rows, u2_budgets, mp, h_max, q_cut=B_QCUT if mp < 250 else 1)

        # Monotone upper bound f_up[h] on slope / c_p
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

        # Only h with f_up[h] < 1 contribute to sav_w; trim h_max accordingly (zero loss!)
        while h_max > 0 and f_up[h_max] >= F(1):
            h_max -= 1

        # Exact E[W(supp R_0) | m0 | R_0] and lower-bounded PMF of h_0 weighted by W(supp R_0)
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
            # Floor to integer at scale unit
            wpr_int = (wpr.numerator * unit) // wpr.denominator
            if wpr_int > 0:
                cur[t] = {1: wpr_int}

        # Collapsing-bit DP over P0 (all rounded DOWN)
        for i in range(len(base) - 1, -1, -1):
            q = base[i]
            bit = 1 << i
            sh = shifts[i]
            d0 = (sh + 1) if sh > 0 else 2
            # Precompute conditional geometric masses (q-1)/q^{t+1} rounded DOWN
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
        # Convolve primes 37 <= r < mp (all rounded DOWN)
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

        # Lower bound on E[W * (1 - f_p(h)) | m | R_{<p}]
        sav_w = F(0)
        for h, val in pmf.items():
            if f_up[h] < F(1):
                sav_w += F(val, unit) * (F(1) - f_up[h])
        require(sav_w <= ew_tot, "saving exceeded EW_tot")
        costs[n] = full * (ew_tot - sav_w)

    return costs


def verify_all(
    cert_path=CERT_PATH,
    mpfr_path=MPFR_PATH,
    arb_path=ARB_PATH,
    min_mod=TARGET_MIN_MOD,
    check_hashes=True,
    verbose=True,
):
    ast_audit(__file__)
    c = load_cert(cert_path, CERT_SHA256 if check_hashes else None)
    check_dusart_tail(c)
    rows = build_schedule(c)
    weights, q_exact, law, scaled_prices = compute_shearer_weights(K_PARENT, c["P0"])

    u_mpfr, tail_mpfr = parse_mpfr_log(mpfr_path, MPFR_SHA256 if check_hashes else None)
    u_arb, tail_arb = parse_arb_log(arb_path, q_exact, ARB_SHA256 if check_hashes else None)

    cubic_ub = cubic_majorant_upper(c, rows, law)
    require(cubic_ub <= tail_mpfr, "MPFR L_tail_hi below cubic majorant")
    require(cubic_ub <= tail_arb, "Arb L_tail_hi below cubic majorant")

    tilt_factor = compute_tilt_factor(rows)
    require(F(0) < tilt_factor < F(1756, 10000), "tilt factor above 0.1756")

    smooth_gain = compute_smooth_credit(c, scaled_prices)
    require(smooth_gain > F(88465440, 10**12), "smooth credit below 0.000088465440")

    costs = compute_perturbation_costs(c, rows, weights, min_mod=min_mod)
    total_cost = sum(costs.values(), F(0))

    total_mpfr = u_mpfr - tail_mpfr * (F(1) - tilt_factor) - smooth_gain + total_cost
    total_arb = u_arb - tail_arb * (F(1) - tilt_factor) - smooth_gain + total_cost

    if not (total_mpfr < F(1)):
        raise ValueError(f"MPFR route failed: U_tot >= 1 (ceil_1e15={ceil_div(total_mpfr.numerator * 10**15, total_mpfr.denominator)})")
    if not (total_arb < F(1)):
        raise ValueError(f"Arb route failed: U_tot >= 1 (ceil_1e15={ceil_div(total_arb.numerator * 10**15, total_arb.denominator)})")

    if verbose:
        print(f"AST audit PASSED (zero assert, zero float)")
        print(f"Target claim: C_90 <= {min_mod - 1} (excluding all d_1 >= {min_mod})")
        print(f"MPFR L_tail_hi - cubic_majorant floor_2^256 = {((tail_mpfr - cubic_ub) * (1 << 256)).numerator // ((tail_mpfr - cubic_ub) * (1 << 256)).denominator}")
        print(f"Arb  L_tail_hi - cubic_majorant floor_2^256 = {((tail_arb - cubic_ub) * (1 << 256)).numerator // ((tail_arb - cubic_ub) * (1 << 256)).denominator}")
        print(f"Two-block cubic tilt factor ceil_1e12       = {ceil_div(tilt_factor.numerator * 10**12, tilt_factor.denominator)} / 10^12")
        print(f"Smooth excluded-divisor credit floor_1e15   = {(smooth_gain.numerator * 10**15) // smooth_gain.denominator} / 10^15")
        for n in sorted(costs):
            v = costs[n]
            print(f"  n={n}: cost ceil_1e15 = {ceil_div(v.numerator * 10**15, v.denominator)}")
        print(f"Total 19-modulus cost ceil_1e15             = {ceil_div(total_cost.numerator * 10**15, total_cost.denominator)} / 10^15")
        print(f"FINAL U_tot (MPFR route) ceil_1e15          = {ceil_div(total_mpfr.numerator * 10**15, total_mpfr.denominator)} / 10^15")
        print(f"FINAL U_tot (Arb  route) ceil_1e15          = {ceil_div(total_arb.numerator * 10**15, total_arb.denominator)} / 10^15")
        m_mpfr = F(1) - total_mpfr
        m_arb = F(1) - total_arb
        print(f"STRICT MARGIN (MPFR) floor_1e15             = {(m_mpfr.numerator * 10**15) // m_mpfr.denominator} / 10^15")
        print(f"STRICT MARGIN (Arb ) floor_1e15             = {(m_arb.numerator * 10**15) // m_arb.denominator} / 10^15")
        print(f"VERIFICATION PASSED [ZERO-FLOAT EXACT RATIONAL/INT]: PROVED C_90 <= {min_mod - 1}!")

    return {
        "min_mod": min_mod,
        "tilt_factor": tilt_factor,
        "smooth_gain": smooth_gain,
        "total_cost": total_cost,
        "total_mpfr": total_mpfr,
        "total_arb": total_arb,
        "costs": costs,
    }


if __name__ == "__main__":
    verify_all()
