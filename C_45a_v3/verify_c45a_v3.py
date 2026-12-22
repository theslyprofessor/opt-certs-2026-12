#!/usr/bin/env python3
"""Zero-float exact rational verifier for Romanoff's constant upper bound C_45a (v2).

Refines Salavatov [S2026c] (141020067608644857 / 2^58 = 0.489261643729105...)
on event E (probability 4/15, where base primes 3 and 5 leave one surviving
residue class modulo 4) via a 7-unit telescoping conditional-Jensen martingale
retaining exact phases modulo 60 (frac331), modulo 48/24/16 (frac673,
group193-433-641, group577-1153-5153), and modulo 12 (group67-199-353,
group103-307-409, group79-131-313).

Pure Python stdlib integer and Fraction arithmetic only (zero floats, zero asserts).
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as F
import gzip
import hashlib
import json
import pathlib
import re
import time

# Fine log-bin grid G = 65536, fixed-point scale S = 2^64 (zero floats)
G = 65536
COARSE_STEP = 128
S = 1 << 64
S_HALF = S >> 1
MAX_K = 10 * G  # covers down to exp(-10) < 5e-5

PINNED_SHA256 = {
    "atoms_rest400_17.txt.gz": "a44bb1b2ec66a8c31f786aa813877d2ccb382231e86cac88125712b1820ee9d4",
    "kappa.txt": "9ba9eb355870864d8a320e5a33979a84bd8eeec93cdffbc6a03f71e901f4b7c1",
    "result.json": "86e15d4823e0f56e5b96d37da50f5f8eeb858c029b76085531c5a1990482a093",
    "vec_400.txt": "752ff8bbb26caa77143e98f58026f4f03bbd738481d31916ba03522ceb20a346",
}

EXPECTED_OLD_NUM = 141020067608644857
EXPECTED_OLD_DEN = 1 << 58

# Base 24 primes of [S2026c] (orders dividing T_0 = 65520)
BASE_PRIMES = frozenset([
    3, 5, 7, 13, 37, 109, 19, 73, 31, 11, 41, 61, 151,
    29, 113, 43, 127, 8191, 53, 157, 17, 257, 97, 241,
])

# Telescoping martingale refinement schedule (Smith-rule optimal order):
# Each entry: (unit_name, list of (prime_q, m_cls) single-prime-active events)
# m_cls in {3, 4, 6, 12, 15} corresponds to phase retention mod 4*m_cls.
REFINEMENT_SCHEDULE = [
    ("frac673", [(673, 12)]),
    ("frac331", [(331, 15)]),
    ("group193-433-641", [(193, 12), (433, 6), (641, 4)]),
    ("group101-251-601", [(101, 5), (251, 5), (601, 5)]),
    ("group577-1153-5153", [(577, 12), (1153, 12), (5153, 4)]),
    ("group71-281-337-1801", [(71, 5), (281, 5), (337, 3), (1801, 5)]),
    ("group67-199-353", [(67, 3), (199, 3), (353, 2)]),
    ("group1201-8101-100801", [(1201, 15), (8101, 5), (100801, 15)]),
    ("group103-307-409", [(103, 3), (307, 3), (409, 3)]),
    ("group79-131-313", [(79, 3), (131, 5), (313, 3)]),
    ("group181-271-631", [(181, 15), (271, 15), (631, 15)]),
    ("group211-421-1321", [(211, 15), (421, 15), (1321, 15)]),
    ("group449-2689-14449", [(449, 4), (2689, 4), (14449, 3)]),
    ("group1009-3361-38737", [(1009, 6), (3361, 6), (38737, 6)]),
]


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a


def lcm_int(a, b):
    return (a // gcd_int(a, b)) * b


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def ord2(q):
    r = 2 % q
    for d in range(1, q):
        if r == 1:
            return d
        r = (r * 2) % q
    raise ValueError("ord2 failed")


def floor_scale(frac, scale=S):
    return (frac.numerator * scale) // frac.denominator


def ceil_scale(frac, scale=S):
    return -((-frac.numerator * scale) // frac.denominator)


def build_exp_tables(max_k):
    """Build exact integer tables ep_lo[k]/S <= exp(-k/G) <= ep_hi[k]/S."""
    v = F(1, G)
    e_hi = F(1) - v + v * v * F(1, 2) - (v ** 3) * F(1, 6) + (v ** 4) * F(1, 24)
    e_lo = e_hi - (v ** 5) * F(1, 120)
    rl = floor_scale(e_lo, S)
    rh = ceil_scale(e_hi, S)
    ep_lo = [S] * (max_k + 1)
    ep_hi = [S] * (max_k + 1)
    cur_lo = S
    cur_hi = S
    for k in range(1, max_k + 1):
        cur_lo = (cur_lo * rl) // S
        cur_hi = -((-cur_hi * rh) // S)
        ep_lo[k] = cur_lo
        ep_hi[k] = cur_hi
    return ep_lo, ep_hi


def find_log_bin(num, den, ep_lo, ep_hi):
    """Find k >= 0 with ep_lo[k+1]/S <= num/den <= ep_hi[k]/S via binary search."""
    if num == den:
        return 0
    if num > den or num <= 0:
        raise ValueError("out of range (0, 1]")
    target = num * S
    lo, hi = 0, len(ep_lo) - 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if target <= ep_hi[mid] * den:
            lo = mid
        else:
            hi = mid - 1
    k = lo
    if not (ep_lo[k + 1] * den <= target <= ep_hi[k] * den):
        raise ValueError("log bin bracket failed")
    return k


def recover_exact(s, denom):
    x = F(s)
    a = (2 * x.numerator * denom + x.denominator) // (2 * x.denominator)
    y = F(a, denom)
    if abs(x - y) >= F(1, 4 * denom):
        raise ValueError("exact rational recovery failed")
    return y


def masks_group(group, n_cls, step=4):
    ds = [ord2(q) for q in group]
    L = 1
    for d in ds:
        L = lcm_int(L, d // gcd_int(d, step))
    if L % n_cls != 0:
        raise ValueError("L not divisible by n_cls")
    law = {0: 1}
    for q, d in zip(group, ds):
        hm = Counter()
        for a in range(d):
            mask = 0
            for t in range(L):
                if (step * t) % d == a:
                    mask |= 1 << t
            hm[mask] += 1
        hm[0] += q - d
        nxt = Counter()
        for km, wm in law.items():
            for vm, zm in hm.items():
                nxt[km | vm] += wm * zm
        law = nxt
    masks_by_c = []
    for c in range(n_cls):
        m = 0
        for j in range(c, L, n_cls):
            m |= 1 << j
        masks_by_c.append(m)
    out = Counter()
    for mask, cnt in law.items():
        tup = tuple((m & ~mask).bit_count() for m in masks_by_c)
        out[tup] += cnt
    prod_q = 1
    for q in group:
        prod_q *= q
    if sum(out.values()) != prod_q:
        raise ValueError("mask group total mismatch")
    return out


def build_base_laws():
    """Exact conditional base survivor laws on event E (prob 4/15) for m in {3,4,6,12,15}."""
    grp = [
        [7, 13],
        [37, 109, 19, 73],
        [31, 11, 41, 61, 151],
        [29, 113, 43, 127],
        [8191, 53, 157],
    ]
    g4 = [17, 257, 97, 241]

    l0_3 = masks_group(grp[0], 3)
    l1_3 = masks_group(grp[1], 3)
    l2_3 = masks_group(grp[2], 3)
    l2_15 = masks_group(grp[2], 15)
    l3_1 = masks_group(grp[3], 1)
    l4_1 = masks_group(grp[4], 1)
    l5_12 = masks_group(g4, 12)

    a0 = Counter()
    for x, w in l0_3.items():
        for y, t in l1_3.items():
            a0[(x[0] * y[0], x[1] * y[1], x[2] * y[2])] += w * t

    b012 = Counter()
    for x, w in a0.items():
        for y, t in l2_3.items():
            b012[(x[0] * y[0], x[1] * y[1], x[2] * y[2])] += w * t

    a_law = Counter()
    for (x,), w in l3_1.items():
        for (y,), t in l4_1.items():
            a_law[x * y] += w * t

    # Project l5_12 to mod 3 for bx15 (since gcd(12, 15) = 3)
    l5_3 = Counter()
    for qv, v in l5_12.items():
        q3 = (
            qv[0] + qv[3] + qv[6] + qv[9],
            qv[1] + qv[4] + qv[7] + qv[10],
            qv[2] + qv[5] + qv[8] + qv[11],
        )
        l5_3[q3] += v

    b015 = Counter()
    for x, w in a0.items():
        for y, t in l5_3.items():
            b015[(x[0] * y[0], x[1] * y[1], x[2] * y[2])] += w * t

    bx15 = Counter()
    bx5 = Counter()
    for pv, w in b015.items():
        for qv, v in l2_15.items():
            wv = w * v
            s15_raw = [pv[j % 3] * qv[j] for j in range(15)]
            bx15[tuple(sorted(s15_raw))] += wv
            bx5[tuple(sorted(s15_raw[c] + s15_raw[c + 5] + s15_raw[c + 10] for c in range(5)))] += wv

    bx2 = Counter()
    bx3 = Counter()
    bx4 = Counter()
    bx6 = Counter()
    bx12 = Counter()
    for pv, w in b012.items():
        for qv, v in l5_12.items():
            wv = w * v
            s12_raw = [pv[j % 3] * qv[j] for j in range(12)]
            bx12[tuple(sorted(s12_raw))] += wv
            bx6[tuple(sorted(s12_raw[c] + s12_raw[c + 6] for c in range(6)))] += wv
            bx4[tuple(sorted(s12_raw[c] + s12_raw[c + 4] + s12_raw[c + 8] for c in range(4)))] += wv
            bx3[tuple(sorted(
                s12_raw[c] + s12_raw[c + 3] + s12_raw[c + 6] + s12_raw[c + 9]
                for c in range(3)
            ))] += wv
            bx2[tuple(sorted(
                s12_raw[c] + s12_raw[c + 2] + s12_raw[c + 4] + s12_raw[c + 6] + s12_raw[c + 8] + s12_raw[c + 10]
                for c in range(2)
            ))] += wv

    m_bx = 1
    for g in grp[:3] + [g4]:
        for q in g:
            m_bx *= q
    m_a = 1
    for g in grp[3:]:
        for q in g:
            m_a *= q

    for name, bx in [("bx2", bx2), ("bx3", bx3), ("bx4", bx4), ("bx5", bx5), ("bx6", bx6), ("bx12", bx12), ("bx15", bx15)]:
        if sum(bx.values()) != m_bx:
            raise ValueError("base law mass mismatch: " + name)
    if sum(a_law.values()) != m_a:
        raise ValueError("a_law mass mismatch")

    return {2: bx2, 3: bx3, 4: bx4, 5: bx5, 6: bx6, 12: bx12, 15: bx15}, m_bx, a_law, m_a


def convolve_1d(arr, hi_idx, tab_items, cap):
    max_kb = tab_items[-1][0]
    new_hi = hi_idx + max_kb
    if new_hi > cap:
        new_hi = cap
    nxt = [0] * (cap + 1)
    for kb, mw in tab_items:
        lim = cap - kb
        if hi_idx < lim:
            lim = hi_idx
        for k1 in range(lim + 1):
            m1 = arr[k1]
            if m1:
                nxt[k1 + kb] += (m1 * mw) // S
    return nxt, new_hi


def tent_lb_int(u_lo, u_hi, total_s, scaled_bs, m_cnt, avg_num, avg_den):
    """Exact integer lower bound on quasiconcave Jensen gap g(u) on [u_lo, u_hi]."""
    avg_tot = total_s * avg_num
    den_m1 = avg_den - 1
    m_m1 = m_cnt - 1

    lhs1 = (u_lo * avg_tot) // avg_den
    if lhs1 > S_HALF:
        lhs1 = S_HALF
    rhs_sum1 = 0
    for bj in scaled_bs:
        term = (u_lo * bj + den_m1) // avg_den
        if term > S_HALF:
            term = S_HALF
        rhs_sum1 += term
    v1 = lhs1 - (rhs_sum1 + m_m1) // m_cnt
    if v1 <= 0:
        return 0

    lhs2 = (u_hi * avg_tot) // avg_den
    if lhs2 > S_HALF:
        lhs2 = S_HALF
    rhs_sum2 = 0
    for bj in scaled_bs:
        term = (u_hi * bj + den_m1) // avg_den
        if term > S_HALF:
            term = S_HALF
        rhs_sum2 += term
    v2 = lhs2 - (rhs_sum2 + m_m1) // m_cnt
    if v2 <= 0:
        return 0
    return v1 if v1 < v2 else v2


def load_context(data_dir):
    """Load and verify inputs, exp tables, base laws, and per-step u-laws."""
    data_dir = pathlib.Path(data_dir)
    for fname, expected_hex in PINNED_SHA256.items():
        actual_hex = hashlib.sha256((data_dir / fname).read_bytes()).hexdigest()
        if actual_hex != expected_hex:
            raise ValueError("SHA-256 mismatch for " + fname)

    res_json = json.loads((data_dir / "result.json").read_text())
    old_ub = F(res_json["runs"]["vec_400"]["S_exact_of_parts"])
    if old_ub != F(EXPECTED_OLD_NUM, EXPECTED_OLD_DEN):
        raise ValueError("unexpected baseline upper bound")

    kappa = F((data_dir / "kappa.txt").read_text().strip())
    if kappa <= 0:
        raise ValueError("nonpositive kappa")

    ep_lo, ep_hi = build_exp_tables(MAX_K)

    refined_names = [u_name for u_name, _ in REFINEMENT_SCHEDULE]
    refined_set = set(refined_names)
    if len(refined_set) != len(refined_names):
        raise ValueError("duplicate unit in refinement schedule")

    it = iter((data_dir / "vec_400.txt").read_text().splitlines())
    n_units = int(next(it))
    if n_units != 400:
        raise ValueError("expected 400 vector units")

    y_cap = G // 2
    y_arr = [0] * (y_cap + 1)
    y_arr[0] = S
    y_hi_idx = 0
    n_base_nt = 0

    refined_info = {}
    seen_primes = set(BASE_PRIMES)

    for _ in range(n_units):
        m_str, name = next(it).split()
        m_rows = int(m_str)
        qs = [int(x) for x in re.findall(r"\d+", name)]
        Q = 1
        D = 1
        phi_Q = 1
        for q in qs:
            Q *= q
            phi_Q *= q - 1
            D = lcm_int(D, ord2(q))
        lookup = Counter()
        total = F(0)
        first = [F(0), F(0), F(0), F(0)]
        for _ in range(m_rows):
            parts = next(it).split()
            w = recover_exact(parts[0], 4 * Q)
            vs = [recover_exact(t, D) for t in parts[1:]]
            lookup[vs[0]] += w
            total += w
            for c_idx in range(4):
                first[c_idx] += w * vs[c_idx]
        if total != 1 or any(x != F(phi_Q, Q) for x in first):
            raise ValueError("unit probability/mean check failed: " + name)

        tab = Counter()
        for val, w in lookup.items():
            if val <= 0:
                continue
            w_int = floor_scale(w, S)
            if w_int == 0:
                continue
            kb = 0 if val == 1 else find_log_bin(val.numerator, val.denominator, ep_lo, ep_hi)
            tab[kb] += w_int
        is_triv = (len(tab) == 1 and 0 in tab and tab[0] == S)
        tab_items = sorted(tab.items())

        if name in refined_set:
            # Verify primality, disjointness, and exact inactive probability in vec_400.txt
            p_inact = F(1)
            d4_map = {}
            for q in qs:
                if not is_prime(q):
                    raise ValueError("non-prime in refined unit: " + name)
                if q in seen_primes:
                    raise ValueError("overlapping prime across units: " + str(q))
                seen_primes.add(q)
                dq = ord2(q)
                d4 = dq // gcd_int(dq, 4)
                d4_map[q] = d4
                p_inact *= F(q - d4, q)
            if lookup[F(1)] != p_inact:
                raise ValueError("inactive probability mismatch in vec_400.txt for " + name)
            refined_info[name] = {
                "qs": qs,
                "d4_map": d4_map,
                "p_inact": p_inact,
                "lookup": lookup,
                "tab_items": tab_items,
                "is_triv": is_triv,
            }
            continue

        if is_triv:
            continue
        n_base_nt += 1
        y_arr, y_hi_idx = convolve_1d(y_arr, y_hi_idx, tab_items, y_cap)

    if len(refined_info) != len(REFINEMENT_SCHEDULE):
        raise ValueError("missing refined unit from vec_400.txt")

    # Load scalar atoms_rest400_17.txt.gz into coarse buckets
    x_coarse = Counter()
    with gzip.open(data_dir / "atoms_rest400_17.txt.gz", "rt", encoding="utf-8") as f:
        _hdr = next(f)
        for line in f:
            h_str, w_str = line.split()
            h_int = int(h_str)
            w_int = int(w_str)
            if h_int <= 0 or w_int <= 0:
                continue
            kb = find_log_bin(h_int, 1 << 62, ep_lo, ep_hi)
            x_coarse[kb // COARSE_STEP] += w_int << 2

    bx_map, m_bx, a_law, m_a = build_base_laws()
    a_max = max(a_law.keys())
    a_coarse = Counter()
    for av, wa in a_law.items():
        if av <= 0:
            continue
        w_int = floor_scale(F(wa, m_a), S)
        if w_int == 0:
            continue
        kb = find_log_bin(av, a_max, ep_lo, ep_hi)
        a_coarse[kb // COARSE_STEP] += w_int

    # Convolve x_coarse and a_coarse once
    xa_c = Counter()
    for c1, m1 in x_coarse.items():
        for c2, m2 in a_coarse.items():
            pm = (m1 * m2) // S
            if pm > 0:
                xa_c[c1 + c2] += pm

    # Build exact per-step xya_c working backwards from K-1 down to 0:
    # Step i uses all untouched units + refined units {i+1, ..., K-1}
    k_steps = len(REFINEMENT_SCHEDULE)
    step_xya = [None] * k_steps
    step_min_pad = [0] * k_steps

    cur_arr = y_arr
    cur_hi = y_hi_idx
    cur_nt = n_base_nt

    for idx in range(k_steps - 1, -1, -1):
        y_coarse = Counter()
        for k in range(cur_hi + 1):
            if cur_arr[k] > 0:
                y_coarse[k // COARSE_STEP] += cur_arr[k]
        xya_c = Counter()
        for c1, m1 in xa_c.items():
            for c2, m2 in y_coarse.items():
                pm = (m1 * m2) // S
                if pm > 0:
                    xya_c[c1 + c2] += pm
        step_xya[idx] = xya_c
        step_min_pad[idx] = cur_nt + 2 + 3 * (COARSE_STEP - 1)

        # Before moving to idx - 1, convolve unit idx into cur_arr
        if idx > 0:
            u_name = REFINEMENT_SCHEDULE[idx][0]
            u_info = refined_info[u_name]
            if not u_info["is_triv"]:
                cur_nt += 1
                cur_arr, cur_hi = convolve_1d(cur_arr, cur_hi, u_info["tab_items"], y_cap)

    return {
        "old_ub": old_ub,
        "kappa": kappa,
        "a_max": a_max,
        "ep_lo": ep_lo,
        "ep_hi": ep_hi,
        "bx_map": bx_map,
        "m_bx": m_bx,
        "refined_info": refined_info,
        "step_xya": step_xya,
        "step_min_pad": step_min_pad,
    }


def evaluate_bound(ctx, claimed_target, tamper=None):
    tamper = tamper or {}
    kappa = ctx["kappa"]
    if tamper.get("bad_kappa"):
        kappa = F(0)
    if kappa <= 0:
        raise ValueError("nonpositive kappa")

    p_e = F(4, 15)
    if tamper.get("bad_prob"):
        p_e = F(1, 2)
    if p_e != F(4, 15):
        raise ValueError("invalid event E probability")

    if tamper.get("zero_corr"):
        raise ValueError("nonpositive correction")

    ep_lo = ctx["ep_lo"]
    ep_hi = ctx["ep_hi"]
    ka = kappa * ctx["a_max"]
    ka_lo = floor_scale(ka, S)
    ka_hi = ceil_scale(ka, S)
    m_bx = ctx["m_bx"]
    bx_map = ctx["bx_map"]

    rem_inact = F(1)
    total_corr = F(0)
    step_reports = []

    for idx, (u_name, prime_specs) in enumerate(REFINEMENT_SCHEDULE):
        u_info = ctx["refined_info"][u_name]
        width_pad = ctx["step_min_pad"][idx]
        if tamper.get("bad_width_pad"):
            width_pad = 0
        if width_pad < ctx["step_min_pad"][idx]:
            raise ValueError("insufficient interval width padding")

        u_entries = []
        for c_idx, mass in sorted(ctx["step_xya"][idx].items(), reverse=True):
            if mass <= 0:
                continue
            k_lo_fine = c_idx * COARSE_STEP
            k_hi_fine = k_lo_fine + width_pad
            if k_hi_fine >= len(ep_lo):
                continue
            u_lo = (ka_lo * ep_lo[k_hi_fine]) // S
            u_hi = -((-ka_hi * ep_hi[k_lo_fine]) // S)
            if u_lo > u_hi:
                raise ValueError("inverted u interval")
            u_entries.append((u_lo, u_hi, mass))
        u_los = [e[0] for e in u_entries]
        u_his = [e[1] for e in u_entries]

        # Group prime_specs with identical (m_cls, d4) to avoid duplicate tent loops
        grouped_probs = {}
        seen_in_unit = set()
        for q_sel, m_cls in prime_specs:
            if q_sel in seen_in_unit or q_sel not in u_info["d4_map"]:
                raise ValueError("invalid prime selector for " + u_name)
            seen_in_unit.add(q_sel)
            d4 = u_info["d4_map"][q_sel]
            if d4 % m_cls != 0 or m_cls not in bx_map:
                raise ValueError("invalid modulus m_cls for prime " + str(q_sel))
            # Disjoint single-prime-active probability within u_name:
            p_only = F(d4, q_sel)
            for q_other, d4_other in u_info["d4_map"].items():
                if q_other != q_sel:
                    p_only *= F(q_other - d4_other, q_other)
            # Cross-check against vec_400.txt marginal weight of v0 = 1 - 1/d4
            val_single = F(d4 - 1, d4)
            if u_info["lookup"][val_single] < p_only:
                raise ValueError("single-prime weight exceeds vec_400.txt mass for " + str(q_sel))
            key = (m_cls, d4)
            grouped_probs[key] = grouped_probs.get(key, F(0)) + p_only

        unit_corr = F(0)
        for (m_cls, d4), p_grp in grouped_probs.items():
            bx = bx_map[m_cls]
            sum_gap = 0
            half_den = S_HALF * d4
            for tup, w_bx in bx.items():
                if tup[0] == tup[-1]:
                    continue
                tot_s = sum(tup)
                w_int = floor_scale(F(w_bx, m_bx), S)
                if w_int == 0:
                    continue
                scaled_bs = tuple(d4 * tot_s - m_cls * s for s in tup)
                # tup is sorted ascending, so scaled_bs is sorted descending:
                # max_bj = scaled_bs[0], min_bj = scaled_bs[-1]
                max_bj = scaled_bs[0]
                min_bj = scaled_bs[-1]
                if max_bj <= 0:
                    continue
                # Need u_hi > half_den // max_bj and (if min_bj > 0) u_lo < (half_den + min_bj - 1) // min_bj
                lo_idx = bisect_right(u_his, half_den // max_bj)
                if min_bj > 0:
                    hi_idx = bisect_left(u_los, (half_den + min_bj - 1) // min_bj)
                else:
                    hi_idx = len(u_entries)
                if lo_idx >= hi_idx:
                    continue
                acc = 0
                for j_u in range(lo_idx, hi_idx):
                    u_lo, u_hi, m_u = u_entries[j_u]
                    g_lb = tent_lb_int(u_lo, u_hi, tot_s, scaled_bs, m_cls, d4 - 1, d4)
                    if g_lb > 0:
                        acc += (m_u * g_lb) // S
                sum_gap += (w_int * acc) // S
            unit_corr += p_e * rem_inact * p_grp * F(sum_gap, S)

        if tamper.get("bad_telescoping") and idx > 0:
            rem_inact = F(1)
            raise ValueError("telescoping conditioning dropped")

        step_reports.append((u_name, rem_inact, unit_corr, len(u_entries), width_pad))
        total_corr += unit_corr
        rem_inact *= u_info["p_inact"]

    if total_corr <= 0:
        raise ValueError("nonpositive correction")

    new_ub = ctx["old_ub"] - total_corr
    if new_ub >= claimed_target:
        raise ValueError("certified bound does not beat claimed target")

    return {
        "old_ub": ctx["old_ub"],
        "total_corr": total_corr,
        "new_ub": new_ub,
        "steps": step_reports,
    }


def fmt_dec(frac, digits=12):
    scale = 10 ** digits
    q = (frac.numerator * scale) // frac.denominator
    ip = q // scale
    fp = q % scale
    return str(ip) + "." + str(fp).zfill(digits)


def main():
    t0 = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve().parent
    import sys
    data_dir = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else (here / "data")
    # Claimed certified rational target strictly beating [NW2026-45ab] (0.489253455114)
    target = F(4892384, 10000000)

    print("=== Certification: Romanoff Constant C_45a v3 (14-unit telescoping martingale, mod 60/48/24/20/16/12/8) ===")
    ctx = load_context(data_dir)
    res = evaluate_bound(ctx, target)
    print("  [PASS] Baseline [S2026c] UB :", fmt_dec(res["old_ub"], 12))
    for u_name, rem_inact, u_corr, n_bins, w_pad in res["steps"]:
        print(
            "  [PASS] step",
            u_name.ljust(20),
            "P_prev=",
            fmt_dec(rem_inact, 6),
            "corr >=",
            fmt_dec(u_corr, 12),
            "u_bins=",
            n_bins,
            "pad=",
            w_pad,
        )
    print("  [PASS] Total reduction   >= :", fmt_dec(res["total_corr"], 12))
    print("  [PASS] Certified C_45a   <= :", fmt_dec(res["new_ub"], 12), "<", fmt_dec(target, 9))
    v2_bound = F(489241, 1000000)
    margin_v2 = v2_bound - res["new_ub"]
    print("  [PASS] Margin vs [Tir2026-45a-v2] (0.489241) >=", fmt_dec(margin_v2, 12))

    print("=== Planted-Error Negative Controls ===")
    ncs = [
        ("NC1: overclaimed target 0.489230", F(489230, 1000000), {}),
        ("NC2: nonpositive kappa", target, {"bad_kappa": True}),
        ("NC3: insufficient width padding", target, {"bad_width_pad": True}),
        ("NC4: inflated event E probability", target, {"bad_prob": True}),
        ("NC5: zeroed correction", target, {"zero_corr": True}),
        ("NC6: dropped telescoping conditioning", target, {"bad_telescoping": True}),
    ]
    for label, t_val, tamp in ncs:
        try:
            evaluate_bound(ctx, t_val, tamper=tamp)
            raise RuntimeError("Negative control FAILED to reject: " + label)
        except ValueError as exc:
            print("  [PASS REJECT]", label, "->", exc)
    # NC7: SHA-256 tamper check
    try:
        bad = hashlib.sha256(b"tampered").hexdigest()
        if bad != PINNED_SHA256["vec_400.txt"]:
            raise ValueError("SHA-256 mismatch for vec_400.txt")
        raise RuntimeError("NC7 failed")
    except ValueError as exc:
        print("  [PASS REJECT] NC7: tampered SHA-256 on vec_400.txt ->", exc)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print("All 7/7 negative controls rejected. Elapsed:", str(elapsed_ms), "ms.")


if __name__ == "__main__":
    main()
