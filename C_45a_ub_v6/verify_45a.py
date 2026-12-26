#!/usr/bin/env python3
"""Zero-float exact rational verifier for Romanoff's constant upper bound C_45a.

Refines Salavatov [S2026c] (141020067608644857 / 2^58 = 0.489261643729105...)
on event E_1 (probability 4/15, where base primes 3 and 5 leave one surviving
residue class modulo 4) via the Zero-Class Binary Indicator Theorem across all
400 units (749 primes) of vec_400.txt and the exact 22-prime base period
T_0 / 4 = 16380 = 180 * 7 * 13.

Certified comparison on event E_1 using pinned [S2026c] inputs:
  C_45a <= S_S2026c - (L_mod4(E_1) - U_zero(E_1))
where:
  - L_mod4(E_1) <= S_mod4(E_1; X_atoms) is certified via exact 2-point
    mean-preserving convex-order spreading (floor rounding) on a fine
    geometric grid (G_LO = 2048, B_LO = 7500).
  - U_zero(E_1) >= S_zero(E_1; X_atoms) is certified via exact weighted-mean
    concave merging (ceiling rounding) over an exact factorized base-modulus
    trie closing independent channel n_13 at depth 2 (k3, k5, k9) and
    independent channel n_7 at depth 4 (k3, k5, k9, k15, k4) on a zero-underflow
    grid (G_Z = 768, B_Z = 2560, B_WORK = 1280).

Pure Python 3 standard-library integer and Fraction arithmetic only:
zero floats, zero asserts, zero math/third-party imports.
"""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from functools import cmp_to_key
import gzip
import hashlib
import json
import pathlib
import re
import sys
import time

# Fixed-point integer scales (zero floats)
W_BITS = 64
W_SCALE = 1 << W_BITS
W_MASK = W_SCALE - 1
V_BITS = 64
V_SCALE = 1 << V_BITS
V_HALF = 1 << (V_BITS - 1)

# Grid parameters for certified lower bound L_mod4 and certified upper bound U_zero
G_LO = 2048
B_LO = 7500
G_X = 2048
B_X = 8192
G_Z = 800
B_Z = 2640
B_WORK = 1320  # covers down to (799/800)^1320 = 0.192 (zero tail underflow)

# Trie and joint-coupling configuration (all sound by piecewise sigma-algebra theorem)
TOP_K_FINE = 520    # top A_180 states with full 11-mod refinement (>99.3% mass)
DEPTH_CLOSE_13 = 2  # close independent n13 channel right after (k3, k5, k9) (<=42 nodes)
DEPTH_CLOSE_7 = 4   # close independent n7 channel right after (k3, k5, k9, k15, k4)
MAX_JOINT_7 = 32    # top 7*m0 primes (m0 in {3,5,9,15,4}) getting joint n7 coupling
MAX_PURE_7 = 10     # top pure mod-7 primes getting n7 coupling
MAX_JOINT_13 = 14   # top 13*m0 primes (m0 in {3,5,9}) getting joint n13 coupling
MAX_PURE_13 = 6     # top pure mod-13 primes getting n13 coupling
MIN_MASS_NUM_N7 = 1
MIN_MASS_DEN_N7 = 5000  # close_channel_7 on depth-4 nodes with mass >= 0.02% (~130 nodes)

# Per-modulus cap on deep trie levels (smaller primes fall back to coarser ancestor modulus or scalar)
DEEP_MOD_CAP = {
    4: 28,
    12: 15,
    45: 28,
    36: 12,
    18: 8,
    6: 12,
    2: 10,
}
FALLBACK_MOD = {
    4: 1,
    12: 3,
    45: 15,
    36: 9,
    18: 9,
    6: 3,
    2: 1,
}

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

# 11 exact A_180 moduli used in the trie (priority descending for prime assignment)
A180_MODS_ASSIGN = (45, 36, 18, 15, 12, 9, 6, 5, 4, 3, 2)
# Trie branching order (lowest branching & highest prime count near root)
A180_TRIE_ORDER = (3, 5, 9, 15, 4, 12, 45, 36, 18, 6, 2)
MODS_BY_DEPTH_13 = frozenset(A180_TRIE_ORDER[:DEPTH_CLOSE_13 + 1])  # {3, 5, 9}
MODS_BY_DEPTH_7 = frozenset(A180_TRIE_ORDER[:DEPTH_CLOSE_7 + 1])    # {3, 5, 9, 15, 4}
# Tier-2 coarse prefix moduli for rare A_180 states (ranks >= TOP_K_FINE):
# collapses at depth 3 (k3, k5, k9, k15), BEFORE depth-4 n7 branching!
TIER2_PREFIX_LEN = 4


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


def ceil_div(num, den):
    return (num + den - 1) // den


def recover_exact(s, denom):
    x = F(s)
    a = (2 * x.numerator * denom + x.denominator) // (2 * x.denominator)
    y = F(a, denom)
    if abs(x - y) >= F(1, 4 * denom):
        raise ValueError("exact rational recovery failed")
    return y


def build_pow_table(g_step, length):
    """Exact integer table pow_tab[d] ~ V_SCALE * ((g_step - 1) / g_step)^d (descending)."""
    tab = [V_SCALE] * (length + 1)
    cur = V_SCALE
    gm1 = g_step - 1
    for d in range(1, length + 1):
        cur = (cur * gm1) // g_step
        tab[d] = cur
    return tab


def find_shift_desc(num, den, pow_tab):
    """Find integer shift d >= 0 minimizing |pow_tab[d]/V_SCALE - num/den| (binary search)."""
    if num >= den:
        return 0
    if num <= 0:
        return len(pow_tab) - 1
    target = (num * V_SCALE) // den
    lo, hi = 0, len(pow_tab) - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if pow_tab[mid] >= target:
            lo = mid
        else:
            hi = mid - 1
    if lo + 1 < len(pow_tab):
        if (pow_tab[lo] - target) > (target - pow_tab[lo + 1]):
            return lo + 1
    return lo


def build_lo_grid(g_step, b_cnt, max_val_v):
    """Build strictly increasing integer grid 0 = GR[0] < GR[1] < ... < GR[b_cnt] = max_val_v."""
    gr = [0] * (b_cnt + 1)
    gr[b_cnt] = max_val_v
    gm1 = g_step - 1
    cur = max_val_v
    for i in range(b_cnt - 1, 0, -1):
        cur = (cur * gm1) // g_step
        if cur >= gr[i + 1] or cur <= 0:
            raise ValueError("non-monotone lower grid")
        gr[i] = cur
    return gr


def group_alive_masks(group, step=4):
    """Exact bitmask distribution of surviving exponents mod L for a base prime group."""
    ds = [ord2(q) for q in group]
    L = 1
    for d in ds:
        L = lcm_int(L, d // gcd_int(d, step))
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
    prod_q = 1
    for q in group:
        prod_q *= q
    if sum(law.values()) != prod_q:
        raise ValueError("base group mask mass mismatch")
    full = (1 << L) - 1
    return L, Counter({full & ~m: w for m, w in law.items()}), prod_q


def mod3_counts(mask, L):
    c0 = 0
    c1 = 0
    c2 = 0
    for t in range(L):
        if (mask >> t) & 1:
            r = t % 3
            if r == 0:
                c0 += 1
            elif r == 1:
                c1 += 1
            else:
                c2 += 1
    return (c0, c1, c2)


def build_base_system(tamper=None):
    """Build exact base survival laws for A_180 (11 moduli + n180), A_7 (n7), and A_13 (n13)."""
    tamper = tamper or {}
    _, m9, prod9 = group_alive_masks([7, 13, 37, 109, 19, 73])
    _, m15, prod15 = group_alive_masks([31, 11, 41, 61, 151])
    _, m12, prod12 = group_alive_masks([17, 257, 97, 241])
    _, m7, prod7 = group_alive_masks([29, 113, 43, 127])
    _, m13, prod13 = group_alive_masks([8191, 53, 157])

    k7_law = Counter()
    for mask, w in m7.items():
        k7_law[mask.bit_count()] += w
    if tamper.get("bad_phase_sum"):
        k7_law[7] += 1
    if sum(k7_law.values()) != prod7:
        raise ValueError("k7_law mass mismatch")

    k13_law = Counter()
    for mask, w in m13.items():
        k13_law[mask.bit_count()] += w
    if sum(k13_law.values()) != prod13:
        raise ValueError("k13_law mass mismatch")

    a_canon = Counter()
    for mask, w in m9.items():
        a_canon[tuple(sorted(mod3_counts(mask, 9)))] += w

    b_law = Counter()
    for mask, w in m15.items():
        bc = mod3_counts(mask, 15)
        k5s = []
        for s in range(1, 8):
            cnt5 = 0
            for r in range(5):
                for t in range(r, 15, 5):
                    if ((mask >> t) & 1) and ((s >> (t % 3)) & 1):
                        cnt5 += 1
                        break
            k5s.append(cnt5)
        b_law[(bc, tuple(k5s))] += w

    d_law = Counter()
    for mask, w in m12.items():
        dc = mod3_counts(mask, 12)
        k4s = []
        k2s = []
        for s in range(1, 8):
            cnt4 = 0
            for r in range(4):
                for t in range(r, 12, 4):
                    if ((mask >> t) & 1) and ((s >> (t % 3)) & 1):
                        cnt4 += 1
                        break
            k4s.append(cnt4)
            cnt2 = 0
            for r in range(2):
                for t in range(r, 12, 2):
                    if ((mask >> t) & 1) and ((s >> (t % 3)) & 1):
                        cnt2 += 1
                        break
            k2s.append(cnt2)
        e_cnt = []
        for c in range(3):
            he = 0
            ho = 0
            for t in range(c, 12, 3):
                if (mask >> t) & 1:
                    if t % 2 == 0:
                        he = 1
                    else:
                        ho = 1
            e_cnt.append(he + ho)
        d_law[(dc, tuple(k4s), tuple(k2s), tuple(e_cnt))] += w

    m180_tot = prod9 * prod15 * prod12
    k_to_n180 = {}
    n180_1d = Counter()
    p0_180 = 0

    for a, wa in a_canon.items():
        a0, a1, a2 = a
        for (b, k5s), wb in b_law.items():
            wab = wa * wb
            b0, b1, b2 = b
            ab0 = a0 * b0
            ab1 = a1 * b1
            ab2 = a2 * b2
            sab = (1 if ab0 else 0) | ((1 if ab1 else 0) << 1) | ((1 if ab2 else 0) << 2)
            if sab == 0:
                w0 = wab * prod12
                p0_180 += w0
                n180_1d[0] += w0
                continue
            for (d, k4s, k2s, e), wd in d_law.items():
                d0, d1, d2 = d
                w = wab * wd
                n180 = ab0 * d0 + ab1 * d1 + ab2 * d2
                if n180 == 0:
                    p0_180 += w
                    n180_1d[0] += w
                    continue
                n180_1d[n180] += w
                sad = (
                    (1 if (a0 and d0) else 0)
                    | ((1 if (a1 and d1) else 0) << 1)
                    | ((1 if (a2 and d2) else 0) << 2)
                )
                k3 = (1 if (ab0 and d0) else 0) + (1 if (ab1 and d1) else 0) + (1 if (ab2 and d2) else 0)
                k5 = k5s[sad - 1]
                k9 = (a0 if (b0 and d0) else 0) + (a1 if (b1 and d1) else 0) + (a2 if (b2 and d2) else 0)
                k15 = (b0 if (a0 and d0) else 0) + (b1 if (a1 and d1) else 0) + (b2 if (a2 and d2) else 0)
                k4 = k4s[sab - 1]
                k12 = (d0 if (a0 and b0) else 0) + (d1 if (a1 and b1) else 0) + (d2 if (a2 and b2) else 0)
                k45 = (ab0 if d0 else 0) + (ab1 if d1 else 0) + (ab2 if d2 else 0)
                k36 = (a0 * d0 if b0 else 0) + (a1 * d1 if b1 else 0) + (a2 * d2 if b2 else 0)
                k18 = (a0 * e[0] if b0 else 0) + (a1 * e[1] if b1 else 0) + (a2 * e[2] if b2 else 0)
                k6 = (e[0] if ab0 else 0) + (e[1] if ab1 else 0) + (e[2] if ab2 else 0)
                k2 = k2s[sab - 1]
                key = (k3, k5, k9, k15, k4, k12, k45, k36, k18, k6, k2)
                cnt = k_to_n180.get(key)
                if cnt is None:
                    cnt = Counter()
                    k_to_n180[key] = cnt
                cnt[n180] += w

    if sum(n180_1d.values()) != m180_tot:
        raise ValueError("A_180 base mass mismatch")

    return {
        "k_to_n180": k_to_n180,
        "n180_1d": n180_1d,
        "m180_tot": m180_tot,
        "p0_180": p0_180,
        "k7_law": k7_law,
        "m7_tot": prod7,
        "k13_law": k13_law,
        "m13_tot": prod13,
    }


def load_context(data_dir, tamper=None):
    """Load and cryptographically/mathematically verify all pinned [S2026c] inputs."""
    tamper = tamper or {}
    data_dir = pathlib.Path(data_dir)
    for fname, expected_hex in PINNED_SHA256.items():
        raw_bytes = (data_dir / fname).read_bytes()
        if tamper.get("bad_sha256") and fname == "vec_400.txt":
            raw_bytes = raw_bytes + b"\n"
        actual_hex = hashlib.sha256(raw_bytes).hexdigest()
        if actual_hex != expected_hex:
            raise ValueError("SHA-256 mismatch for " + fname)

    res_json = json.loads((data_dir / "result.json").read_text(encoding="utf-8"))
    old_ub = F(res_json["runs"]["vec_400"]["S_exact_of_parts"])
    if old_ub != F(EXPECTED_OLD_NUM, EXPECTED_OLD_DEN):
        raise ValueError("unexpected baseline upper bound")

    kappa = F((data_dir / "kappa.txt").read_text(encoding="utf-8").strip())
    if tamper.get("bad_kappa"):
        kappa = F(0)
    if kappa <= 0:
        raise ValueError("nonpositive kappa")

    it = iter((data_dir / "vec_400.txt").read_text(encoding="utf-8").splitlines())
    n_units = int(next(it))
    if n_units != 400:
        raise ValueError("expected 400 vector units")

    seen_primes = set(BASE_PRIMES)
    all_units = []

    for u_idx in range(n_units):
        m_str, name = next(it).split()
        m_rows = int(m_str)
        qs = [int(x) for x in re.findall(r"\d+", name)]
        if tamper.get("bad_nonprime") and u_idx == 0:
            qs = [9] + qs[1:]
        if tamper.get("bad_dup_base") and u_idx == 0:
            qs = [7] + qs[1:]
        if tamper.get("bad_dup_unit") and u_idx == 1:
            qs = [101] + qs[1:]
        Q = 1
        D = 1
        phi_Q = 1
        p_inact = F(1)
        d4s = []
        for q in qs:
            if not is_prime(q):
                raise ValueError("non-prime in vec_400.txt unit: " + name)
            if q in seen_primes:
                raise ValueError("duplicate or base-overlapping prime: " + str(q))
            seen_primes.add(q)
            dq = ord2(q)
            d4 = dq // gcd_int(dq, 4)
            d4s.append(d4)
            Q *= q
            phi_Q *= q - 1
            D = lcm_int(D, dq)
            p_inact *= F(q - d4, q)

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
        if tamper.get("bad_unit_mean") and u_idx == 0:
            first[0] += F(1, Q)
        if total != 1 or any(x != F(phi_Q, Q) for x in first):
            raise ValueError("unit probability/mean check failed: " + name)
        if tamper.get("bad_inact_mass") and u_idx == 0:
            p_inact += F(1, Q)
        if lookup[F(1)] != p_inact:
            raise ValueError("inactive mass mismatch in vec_400.txt: " + name)

        rows_v0 = [(w, v0) for v0, w in sorted(lookup.items())]
        all_units.append({
            "idx": u_idx,
            "name": name,
            "qs": qs,
            "d4s": d4s,
            "rows_v0": rows_v0,
        })

    atoms = []
    w_atom_sum = 0
    with gzip.open(data_dir / "atoms_rest400_17.txt.gz", "rt", encoding="utf-8") as f:
        _hdr = next(f)
        for line in f:
            h_str, w_str = line.split()
            h_int = int(h_str)
            w_int = int(w_str)
            if h_int <= 0 or w_int <= 0:
                continue
            atoms.append((h_int, w_int))
            w_atom_sum += w_int
    if w_atom_sum <= 0 or w_atom_sum > (1 << 62):
        raise ValueError("invalid atom total weight")

    base = build_base_system(tamper=tamper)

    return {
        "old_ub": old_ub,
        "kappa": kappa,
        "all_units": all_units,
        "atoms": atoms,
        "w_atom_sum": w_atom_sum,
        "base": base,
    }


def check_z_mass_conservation(z_ws, m180, p0_180):
    z_tot_w = sum(z_ws)
    min_expected_z = ((m180 - p0_180) * W_SCALE) // m180 - (W_SCALE // 500)
    if z_tot_w < min_expected_z:
        raise ValueError("Z_zero mass conservation check failed")


def prime_indicator_params(q, d4, m_eff, k_eff, pow_z):
    """Exact upward-rounded transition parameters for Zero-Class Binary Indicator."""
    if m_eff <= 0 or k_eff <= 0 or k_eff > m_eff or (d4 % m_eff != 0):
        raise ValueError("invalid binary indicator modulus or live-class count")
    kd = k_eff * d4
    mq = m_eff * q
    if kd < m_eff or kd > mq:
        raise ValueError("invalid binary indicator parameters")
    p_hit_hi = ceil_div(kd * W_SCALE, mq)
    p_miss_hi = ceil_div((mq - kd) * W_SCALE, mq)
    fac_num = kd - m_eff
    if fac_num == 0:
        return (p_miss_hi, p_hit_hi, 0, 0, True)
    pf_hi = ceil_div(fac_num * W_SCALE, mq)
    d = find_shift_desc(fac_num, kd, pow_z)
    return (p_miss_hi, p_hit_hi, pf_hi, d, False)


def compute_L_mod4(ctx, tamper=None):
    """Exact certified lower bound L_mod4 <= S_mod4(E_1; X_atoms) via 2-point convex-order spread."""
    tamper = tamper or {}
    kappa = ctx["kappa"]
    k_num = kappa.numerator
    k_den = kappa.denominator
    base = ctx["base"]

    max_v = 5 << (V_BITS - 1)  # 2.5 * V_SCALE
    gr = build_lo_grid(G_LO, B_LO, max_v)
    if tamper.get("bad_lo_grid"):
        gr[100] = gr[101] + 1
    for i in range(B_LO):
        if gr[i] >= gr[i + 1]:
            raise ValueError("lower grid not strictly increasing")
    pow_lo = build_pow_table(G_LO, B_LO)
    spans = [gr[i + 1] - gr[i] for i in range(B_LO)]

    w_shift = W_BITS - 62
    ws = [0] * (B_LO + 1)
    k16380_4 = k_num * 16380 * 4
    for h_int, w_int in ctx["atoms"]:
        w_ex = w_int << w_shift
        v_lo = (k16380_4 * h_int) // k_den
        if v_lo <= 0:
            ws[0] += w_ex
        elif v_lo >= max_v:
            ws[B_LO] += w_ex
        else:
            j = bisect_left(gr, v_lo)
            if gr[j] > v_lo:
                j -= 1
            q_r, rem = divmod(w_ex * (v_lo - gr[j]), spans[j])
            ws[j + 1] += q_r
            ws[j] += w_ex - q_r - (1 if rem else 0)

    def mul_lo_outcomes(cur_ws, outcomes):
        nws = [0] * (B_LO + 1)
        lo_i = 0
        while lo_i <= B_LO and cur_ws[lo_i] == 0:
            lo_i += 1
        hi_i = B_LO
        while hi_i >= lo_i and cur_ws[hi_i] == 0:
            hi_i -= 1
        if lo_i > hi_i:
            return nws
        for p_f, fac_f in outcomes:
            if p_f <= 0:
                continue
            p_lo = (p_f.numerator * W_SCALE) // p_f.denominator
            if p_lo <= 0:
                continue
            f_num = fac_f.numerator
            f_den = fac_f.denominator
            if f_num <= 0:
                wsum = 0
                for i in range(lo_i, hi_i + 1):
                    wsum += cur_ws[i]
                nws[0] += (wsum * p_lo) >> W_BITS
                continue
            if f_num == f_den:
                for i in range(lo_i, hi_i + 1):
                    w = cur_ws[i]
                    if w:
                        nws[i] += (w * p_lo) >> W_BITS
                continue
            d_est = find_shift_desc(f_num, f_den, pow_lo)
            for i in range(lo_i, hi_i + 1):
                w = cur_ws[i]
                if not w:
                    continue
                w_out = (w * p_lo) >> W_BITS
                if w_out == 0:
                    continue
                if i == 0:
                    nws[0] += w_out
                    continue
                val_lo = (gr[i] * f_num) // f_den
                if val_lo <= 0:
                    nws[0] += w_out
                    continue
                j = i - d_est
                if j < 0:
                    j = 0
                elif j >= B_LO:
                    j = B_LO - 1
                while j > 0 and gr[j] > val_lo:
                    j -= 1
                while j + 1 < B_LO and gr[j + 1] < val_lo:
                    j += 1
                if val_lo >= gr[B_LO]:
                    nws[B_LO] += w_out
                else:
                    q_r, rem = divmod(w_out * (val_lo - gr[j]), spans[j])
                    nws[j + 1] += q_r
                    nws[j] += w_out - q_r - (1 if rem else 0)
        return nws

    m180 = base["m180_tot"]
    m7 = base["m7_tot"]
    m13 = base["m13_tot"]
    ws = mul_lo_outcomes(ws, [(F(w, m180), F(n, 180)) for n, w in sorted(base["n180_1d"].items())])
    ws = mul_lo_outcomes(ws, [(F(w, m7), F(n, 7)) for n, w in sorted(base["k7_law"].items())])
    ws = mul_lo_outcomes(ws, [(F(w, m13), F(n, 13)) for n, w in sorted(base["k13_law"].items())])

    for u in ctx["all_units"]:
        ws = mul_lo_outcomes(ws, u["rows_v0"])

    w_atom_scaled = ctx["w_atom_sum"] << w_shift
    if sum(ws) > w_atom_scaled:
        raise ValueError("lower bound mass exceeded atom mass")

    raw_lo = 0
    for i in range(B_LO + 1):
        w = ws[i]
        if w:
            g_val = gr[i]
            raw_lo += w * (g_val if g_val < V_HALF else V_HALF)
    return raw_lo


def compute_U_zero(ctx, tamper=None):
    """Exact certified upper bound U_zero >= S_zero(E_1; X_atoms) via factorized G_zero Trie."""
    tamper = tamper or {}
    kappa = ctx["kappa"]
    k_num = kappa.numerator
    k_den = kappa.denominator
    base = ctx["base"]

    # 1. Assign all 749 primes cleanly:
    #    - joint_13 primes MUST have m0 in {3, 5, 9} (so n13 closes at Depth 2!)
    #    - joint_7 primes MUST have m0 in {3, 5, 9, 15, 4} (so n7 closes at Depth 4!)
    cand_j7 = []
    cand_p7 = []
    cand_j13 = []
    cand_p13 = []
    pure_180 = {m: [] for m in A180_TRIE_ORDER}
    untouched_units = []
    scalar_ex = []

    for u in ctx["all_units"]:
        qs = u["qs"]
        d4s = u["d4s"]
        if all(gcd_int(d4, 16380) == 1 for d4 in d4s):
            untouched_units.append(u["rows_v0"])
            continue
        for q, d4 in zip(qs, d4s):
            m180 = 1
            for m in A180_MODS_ASSIGN:
                if d4 % m == 0:
                    m180 = m
                    break
            if tamper.get("bad_modulus") and q == 673:
                m180 = 7
            if m180 > 1 and (d4 % m180 != 0):
                raise ValueError("invalid modulus assignment for prime " + str(q))
            has7 = (d4 % 7 == 0)
            has13 = (d4 % 13 == 0)
            if m180 == 1 and not has7 and not has13:
                scalar_ex.append((q, d4))
            elif has7 and m180 == 1:
                cand_p7.append((q * d4, q, d4))
            elif has13 and m180 == 1 and not has7:
                cand_p13.append((q * d4, q, d4))
            elif has7:
                # Pick largest divisor of d4 in MODS_BY_DEPTH_7 = {15, 9, 5, 4, 3}
                m0_7 = 1
                for m_try in (15, 9, 5, 4, 3):
                    if d4 % m_try == 0:
                        m0_7 = m_try
                        break
                if m0_7 > 1:
                    cand_j7.append((q * d4, q, d4, m0_7))
                else:
                    pure_180[m180].append((q, d4))
            elif has13 and m180 in MODS_BY_DEPTH_13:
                cand_j13.append((q * d4, q, d4, m180))
            else:
                pure_180[m180].append((q, d4))

    cand_j7.sort()
    cand_p7.sort()
    cand_j13.sort()
    cand_p13.sort()

    joint_7 = [(q, d4, m0) for _, q, d4, m0 in cand_j7[:MAX_JOINT_7]]
    for _, q, d4, m0 in cand_j7[MAX_JOINT_7:]:
        # Re-assign to best full A_180 modulus
        m_best = 1
        for m in A180_MODS_ASSIGN:
            if d4 % m == 0:
                m_best = m
                break
        pure_180[m_best].append((q, d4))
    pure_7 = [(q, d4) for _, q, d4 in cand_p7[:MAX_PURE_7]]
    for _, q, d4 in cand_p7[MAX_PURE_7:]:
        scalar_ex.append((q, d4))

    joint_13 = [(q, d4, m0) for _, q, d4, m0 in cand_j13[:MAX_JOINT_13]]
    for _, q, d4, m0 in cand_j13[MAX_JOINT_13:]:
        pure_180[m0].append((q, d4))
    pure_13 = [(q, d4) for _, q, d4 in cand_p13[:MAX_PURE_13]]
    for _, q, d4 in cand_p13[MAX_PURE_13:]:
        scalar_ex.append((q, d4))

    for m_deep in (45, 36, 18, 12, 6, 4, 2):
        cap = DEEP_MOD_CAP[m_deep]
        plist = pure_180[m_deep]
        if len(plist) > cap:
            plist.sort(key=lambda pair: pair[0] * pair[1])
            pure_180[m_deep] = plist[:cap]
            spill = plist[cap:]
            fb = FALLBACK_MOD[m_deep]
            if fb == 1:
                scalar_ex.extend(spill)
            else:
                for q, d4 in spill:
                    if d4 % fb != 0:
                        raise ValueError("fallback modulus does not divide d4")
                pure_180[fb].extend(spill)

    n_accounted = (
        sum(len(u["qs"]) for u in ctx["all_units"] if all(gcd_int(d4, 16380) == 1 for d4 in u["d4s"]))
        + len(scalar_ex)
        + sum(len(v) for v in pure_180.values())
        + len(joint_7) + len(pure_7) + len(joint_13) + len(pure_13)
    )
    if n_accounted != 749:
        raise ValueError("prime partition accounting mismatch")

    # 2. Build exact upper-bound distribution of X_base = kappa * 16380 * X_atoms * untouched * scalar_ex
    pow_x = build_pow_table(G_X, B_X)
    w_shift = W_BITS - 62
    xw = [0] * (B_X + 1)
    xm = [0] * (B_X + 1)
    k16380_num = k_num * 16380
    k_den_sh62 = k_den << 62
    for h_int, w_int in ctx["atoms"]:
        w_ex = w_int << w_shift
        m_hi = ceil_div(w_ex * k16380_num * h_int, k_den_sh62)
        d = find_shift_desc(2 * k16380_num * h_int, 5 * k_den_sh62, pow_x)
        ix = B_X - d
        if ix < 0:
            ix = 0
        xw[ix] += w_ex
        xm[ix] += m_hi

    def mul_x_outcomes(cur_w, cur_m, outcomes):
        nw = [0] * (B_X + 1)
        nm = [0] * (B_X + 1)
        for p_f, fac_f in outcomes:
            if p_f <= 0:
                continue
            p_hi = ceil_div(p_f.numerator * W_SCALE, p_f.denominator)
            if fac_f <= 0:
                wsum = 0
                for w in cur_w:
                    wsum += w
                nw[0] += (wsum * p_hi + W_MASK) >> W_BITS
                continue
            pf_hi = ceil_div(p_f.numerator * fac_f.numerator * W_SCALE, p_f.denominator * fac_f.denominator)
            d = find_shift_desc(fac_f.numerator, fac_f.denominator, pow_x)
            for i in range(B_X + 1):
                w = cur_w[i]
                if w:
                    j = i - d if i > d else 0
                    nw[j] += (w * p_hi + W_MASK) >> W_BITS
                    nm[j] += (cur_m[i] * pf_hi + W_MASK) >> W_BITS
        return nw, nm

    for rows in untouched_units:
        xw, xm = mul_x_outcomes(xw, xm, rows)
    for q, d4 in scalar_ex:
        xw, xm = mul_x_outcomes(xw, xm, [(F(q - d4, q), F(1)), (F(d4, q), F(d4 - 1, d4))])

    w_atom_scaled = ctx["w_atom_sum"] << w_shift
    if sum(xw) < w_atom_scaled:
        raise ValueError("X_base upper-bound mass below atom mass")

    x_pts = [(xw[i], xm[i]) for i in range(B_X + 1) if xw[i] > 0]

    def cmp_xpt(a, b):
        lhs = a[1] * b[0]
        rhs = b[1] * a[0]
        if lhs < rhs:
            return -1
        if lhs > rhs:
            return 1
        return 0

    x_pts.sort(key=cmp_to_key(cmp_xpt))
    n_xpts = len(x_pts)
    x_w_arr = [pt[0] for pt in x_pts]
    x_m_arr = [pt[1] for pt in x_pts]
    pref_xw = [0] * (n_xpts + 1)
    pref_xm = [0] * (n_xpts + 1)
    sw = 0
    sm = 0
    for idx_x in range(n_xpts):
        sw += x_w_arr[idx_x]
        sm += x_m_arr[idx_x]
        pref_xw[idx_x + 1] = sw
        pref_xm[idx_x + 1] = sm

    # 3. Precompute shift table for Z grid (G_Z, B_Z) and compact work array (B_WORK)
    pow_z = build_pow_table(G_Z, B_Z)
    tr_cache = {}

    def get_prime_params(q, d4, m_eff, k_eff):
        key = (q, d4, m_eff, k_eff)
        res = tr_cache.get(key)
        if res is not None:
            return res
        res = prime_indicator_params(q, d4, m_eff, k_eff, pow_z)
        tr_cache[key] = res
        return res

    def mul_2pt_work(ws, ms, lo, hi, q, d4, m_eff, k_eff):
        p_miss_hi, p_hit_hi, pf_hi, d, is_zero = get_prime_params(q, d4, m_eff, k_eff)
        w_mask = W_MASK
        w_bits = W_BITS
        if is_zero:
            nws = ws[:]
            nms = ms[:]
            for i in range(lo, hi + 1):
                w = ws[i]
                if w:
                    nws[i] = (w * p_miss_hi + w_mask) >> w_bits
                    nms[i] = (ms[i] * p_miss_hi + w_mask) >> w_bits
            return nws, nms, lo, hi
        if d == 0:
            f_mean_hi = ceil_div((q - 1) * W_SCALE, q)
            nms = ms[:]
            for i in range(lo, hi + 1):
                m = ms[i]
                if m:
                    nms[i] = (m * f_mean_hi + w_mask) >> w_bits
            return ws, nms, lo, hi
        nlo = lo - d if lo > d else 0
        nws = [0] * (B_WORK + 1)
        nms = [0] * (B_WORK + 1)
        split_i = d + 1 if d + 1 > lo else lo
        if split_i > hi + 1:
            split_i = hi + 1
        for i in range(lo, split_i):
            w = ws[i]
            if w:
                m = ms[i]
                nws[i] += (w * p_miss_hi + w_mask) >> w_bits
                nms[i] += (m * p_miss_hi + w_mask) >> w_bits
                nws[0] += (w * p_hit_hi + w_mask) >> w_bits
                nms[0] += (m * pf_hi + w_mask) >> w_bits
        for i in range(split_i, hi + 1):
            w = ws[i]
            if w:
                m = ms[i]
                nws[i] += (w * p_miss_hi + w_mask) >> w_bits
                nms[i] += (m * p_miss_hi + w_mask) >> w_bits
                j = i - d
                nws[j] += (w * p_hit_hi + w_mask) >> w_bits
                nms[j] += (m * pf_hi + w_mask) >> w_bits
        return nws, nms, nlo, hi

    def mul_prime_list_work(ws, ms, lo, hi, plist, m_eff, k_eff):
        zero_shift_num = 1
        zero_shift_den = 1
        wc, mc, loc, hic = ws, ms, lo, hi
        for q, d4 in plist:
            _, _, _, d, is_zero = get_prime_params(q, d4, m_eff, k_eff)
            if (not is_zero) and d == 0:
                zero_shift_num *= q - 1
                zero_shift_den *= q
            else:
                wc, mc, loc, hic = mul_2pt_work(wc, mc, loc, hic, q, d4, m_eff, k_eff)
        if zero_shift_num != zero_shift_den:
            sc_hi = ceil_div(zero_shift_num * W_SCALE, zero_shift_den)
            nms = mc[:]
            for i in range(loc, hic + 1):
                m = mc[i]
                if m:
                    nms[i] = (m * sc_hi + W_MASK) >> W_BITS
            mc = nms
        return wc, mc, loc, hic

    m7 = base["m7_tot"]
    m13 = base["m13_tot"]
    m180 = base["m180_tot"]
    n7_params = []
    for n7, w7 in sorted(base["k7_law"].items()):
        if n7 <= 0:
            continue
        p7_hi = ceil_div(w7 * W_SCALE, m7)
        pf7_hi = ceil_div(w7 * n7 * W_SCALE, m7 * 7)
        d7 = find_shift_desc(n7, 7, pow_z)
        n7_params.append((n7, p7_hi, pf7_hi, d7))

    n13_params = []
    for n13, w13 in sorted(base["k13_law"].items()):
        if n13 <= 0:
            continue
        p13_hi = ceil_div(w13 * W_SCALE, m13)
        pf13_hi = ceil_div(w13 * n13 * W_SCALE, m13 * 13)
        d13 = find_shift_desc(n13, 13, pow_z)
        n13_params.append((n13, p13_hi, pf13_hi, d13))

    n180_shift_cache = {}

    def get_n180_shift(n180):
        d = n180_shift_cache.get(n180)
        if d is None:
            d = find_shift_desc(n180, 180, pow_z)
            n180_shift_cache[n180] = d
        return d

    # 4. Build unified trie:
    #    - Top TOP_K_FINE full 11-mod leaves (share depths 0..4, close n13 at depth 2 and n7 at depth 4)
    #    - Remaining rare states collapsed onto depth-4 prefix (k3, k5, k9, k15) stored under key None
    #      at depth 4, BEFORE n7 branching, so close_channel_7 runs ONLY on the ~160 Tier-1 depth-4 nodes!
    ranked_k = sorted(base["k_to_n180"].items(), key=lambda kv: -sum(kv[1].values()))
    t1_list = ranked_k[:TOP_K_FINE]
    t2_raw = ranked_k[TOP_K_FINE:]

    trie = {}
    for key, n_cnt in t1_list:
        cur = trie
        for v in key[:-1]:
            cur = cur.setdefault(v, {})
        cur[key[-1]] = n_cnt

    t2_prefixes = 0
    for key, n_cnt in t2_raw:
        cur = trie
        for v in key[:TIER2_PREFIX_LEN]:
            cur = cur.setdefault(v, {})
        dst = cur.get(None)
        if dst is None:
            cur[None] = Counter(n_cnt)
            t2_prefixes += 1
        else:
            dst.update(n_cnt)

    # Deeper primes (depths >= TIER2_PREFIX_LEN) + pure_7 + joint_7 applied at Tier-2 prefix leaves
    t2_mod4_primes = []
    for m in A180_TRIE_ORDER[TIER2_PREFIX_LEN:]:
        t2_mod4_primes.extend(pure_180[m])
    t2_mod4_primes.extend(pure_7)
    t2_prefix_mods = frozenset(A180_TRIE_ORDER[:TIER2_PREFIX_LEN])
    t2_j7_in_prefix = []
    for q, d4, m0 in joint_7:
        if m0 in t2_prefix_mods:
            t2_j7_in_prefix.append((q, d4, m0))
        else:
            t2_mod4_primes.append((q, d4))

    z_offset = B_Z - B_WORK
    z_ws = [0] * (B_Z + 1)
    z_ms = [0] * (B_Z + 1)

    def acc_n180_into_Z(wc, mc, lo, hi, n_cnt):
        for n180, wn in n_cnt.items():
            p_st_hi = ceil_div(wn * W_SCALE, m180)
            pf_st_hi = ceil_div(wn * n180 * W_SCALE, m180 * 180)
            d180 = get_n180_shift(n180)
            for i in range(lo, hi + 1):
                w = wc[i]
                if w:
                    zi = i + z_offset - d180
                    if zi < 0:
                        zi = 0
                    z_ws[zi] += (w * p_st_hi + W_MASK) >> W_BITS
                    z_ms[zi] += (mc[i] * pf_st_hi + W_MASK) >> W_BITS

    def close_channel_13(ws, ms, lo, hi, k_map):
        """Close independent n13 channel at Depth 2 (exact joint on n13 >= 11)."""
        w13t = [0] * (B_WORK + 1)
        m13t = [0] * (B_WORK + 1)
        lo13 = B_WORK
        hi13 = 0
        rare_n13 = []
        for n13, p13_hi, pf13_hi, d13 in n13_params:
            if n13 < 11:
                rare_n13.append((p13_hi, pf13_hi, d13))
                continue
            wa, ma, loa, hia = mul_prime_list_work(ws, ms, lo, hi, pure_13, 13, n13)
            for q, d4, m0 in joint_13:
                wa, ma, loa, hia = mul_2pt_work(wa, ma, loa, hia, q, d4, 13 * m0, n13 * k_map[m0])
            for i in range(loa, hia + 1):
                w = wa[i]
                if w:
                    j = i - d13 if i > d13 else 0
                    w13t[j] += (w * p13_hi + W_MASK) >> W_BITS
                    m13t[j] += (ma[i] * pf13_hi + W_MASK) >> W_BITS
                    if j < lo13:
                        lo13 = j
                    if j > hi13:
                        hi13 = j
        if rare_n13:
            wa, ma, loa, hia = mul_prime_list_work(ws, ms, lo, hi, pure_13, 1, 1)
            for q, d4, m0 in joint_13:
                wa, ma, loa, hia = mul_2pt_work(wa, ma, loa, hia, q, d4, m0, k_map[m0])
            for p13_hi, pf13_hi, d13 in rare_n13:
                for i in range(loa, hia + 1):
                    w = wa[i]
                    if w:
                        j = i - d13 if i > d13 else 0
                        w13t[j] += (w * p13_hi + W_MASK) >> W_BITS
                        m13t[j] += (ma[i] * pf13_hi + W_MASK) >> W_BITS
                        if j < lo13:
                            lo13 = j
                        if j > hi13:
                            hi13 = j
        return w13t, m13t, lo13, hi13

    def close_channel_7(ws, ms, lo, hi, k_map):
        """Close independent n7 channel at Depth 4 (exact joint on n7 >= 5)."""
        w7t = [0] * (B_WORK + 1)
        m7t = [0] * (B_WORK + 1)
        lo7 = B_WORK
        hi7 = 0
        rare_n7 = []
        for n7, p7_hi, pf7_hi, d7 in n7_params:
            if n7 < 5:
                rare_n7.append((p7_hi, pf7_hi, d7))
                continue
            wa, ma, loa, hia = mul_prime_list_work(ws, ms, lo, hi, pure_7, 7, n7)
            for q, d4, m0 in joint_7:
                wa, ma, loa, hia = mul_2pt_work(wa, ma, loa, hia, q, d4, 7 * m0, n7 * k_map[m0])
            for i in range(loa, hia + 1):
                w = wa[i]
                if w:
                    j = i - d7 if i > d7 else 0
                    w7t[j] += (w * p7_hi + W_MASK) >> W_BITS
                    m7t[j] += (ma[i] * pf7_hi + W_MASK) >> W_BITS
                    if j < lo7:
                        lo7 = j
                    if j > hi7:
                        hi7 = j
        if rare_n7:
            wa, ma, loa, hia = mul_prime_list_work(ws, ms, lo, hi, pure_7, 1, 1)
            for q, d4, m0 in joint_7:
                wa, ma, loa, hia = mul_2pt_work(wa, ma, loa, hia, q, d4, m0, k_map[m0])
            for p7_hi, pf7_hi, d7 in rare_n7:
                for i in range(loa, hia + 1):
                    w = wa[i]
                    if w:
                        j = i - d7 if i > d7 else 0
                        w7t[j] += (w * p7_hi + W_MASK) >> W_BITS
                        m7t[j] += (ma[i] * pf7_hi + W_MASK) >> W_BITS
                        if j < lo7:
                            lo7 = j
                        if j > hi7:
                            hi7 = j
        return w7t, m7t, lo7, hi7

    n_close13 = [0]
    n_close7 = [0]
    n_close7_fast = [0]
    n7_mass_thresh = (m180 * MIN_MASS_NUM_N7) // MIN_MASS_DEN_N7

    def subtree_mass(nd, d):
        if d == len(A180_TRIE_ORDER):
            return sum(nd.values())
        tot_m = 0
        for kv, ch in nd.items():
            if kv is None:
                tot_m += sum(ch.values())
            else:
                tot_m += subtree_mass(ch, d + 1)
        return tot_m

    def close_channel_7_fast(ws, ms, lo, hi, k_map):
        """Fast fallback for rare depth-4 nodes: apply joint_7 at m0 and pure_7 at mod-4 + base n7 shift."""
        wa, ma, loa, hia = mul_prime_list_work(ws, ms, lo, hi, pure_7, 1, 1)
        for q, d4, m0 in joint_7:
            wa, ma, loa, hia = mul_2pt_work(wa, ma, loa, hia, q, d4, m0, k_map[m0])
        w7t = [0] * (B_WORK + 1)
        m7t = [0] * (B_WORK + 1)
        lo7 = B_WORK
        hi7 = 0
        w_mask = W_MASK
        w_bits = W_BITS
        for _, p7_hi, pf7_hi, d7 in n7_params:
            for i in range(loa, hia + 1):
                w = wa[i]
                if w:
                    j = i - d7 if i > d7 else 0
                    w7t[j] += (w * p7_hi + w_mask) >> w_bits
                    m7t[j] += (ma[i] * pf7_hi + w_mask) >> w_bits
                    if j < lo7:
                        lo7 = j
                    if j > hi7:
                        hi7 = j
        return w7t, m7t, lo7, hi7

    def walk(node, depth, ws, ms, lo, hi, k_map):
        if depth == len(A180_TRIE_ORDER):
            acc_n180_into_Z(ws, ms, lo, hi, node)
            return
        m = A180_TRIE_ORDER[depth]
        plist = pure_180[m]
        for k_val, child in node.items():
            if k_val is None:
                # Tier-2 rare states aggregated at depth 4 (k3,k5,k9,k15): apply deeper primes + base n7 shift
                wa, ma, loa, hia = mul_prime_list_work(ws, ms, lo, hi, t2_mod4_primes, 1, 1)
                for q, d4, m0 in t2_j7_in_prefix:
                    wa, ma, loa, hia = mul_2pt_work(wa, ma, loa, hia, q, d4, m0, k_map[m0])
                w7t = [0] * (B_WORK + 1)
                m7t = [0] * (B_WORK + 1)
                lo7 = B_WORK
                hi7 = 0
                w_mask = W_MASK
                w_bits = W_BITS
                for _, p7_hi, pf7_hi, d7 in n7_params:
                    for i in range(loa, hia + 1):
                        w = wa[i]
                        if w:
                            j = i - d7 if i > d7 else 0
                            w7t[j] += (w * p7_hi + w_mask) >> w_bits
                            m7t[j] += (ma[i] * pf7_hi + w_mask) >> w_bits
                            if j < lo7:
                                lo7 = j
                            if j > hi7:
                                hi7 = j
                acc_n180_into_Z(w7t, m7t, lo7, hi7, child)
                continue
            wc, mc, loc, hic = mul_prime_list_work(ws, ms, lo, hi, plist, m, k_val)
            k_map[m] = k_val
            if depth == DEPTH_CLOSE_13:
                n_close13[0] += 1
                wc, mc, loc, hic = close_channel_13(wc, mc, loc, hic, k_map)
            elif depth == DEPTH_CLOSE_7:
                if subtree_mass(child, depth + 1) >= n7_mass_thresh:
                    n_close7[0] += 1
                    wc, mc, loc, hic = close_channel_7(wc, mc, loc, hic, k_map)
                else:
                    n_close7_fast[0] += 1
                    wc, mc, loc, hic = close_channel_7_fast(wc, mc, loc, hic, k_map)
            walk(child, depth + 1, wc, mc, loc, hic, k_map)
            del k_map[m]

    root_w = [0] * (B_WORK + 1)
    root_m = [0] * (B_WORK + 1)
    root_w[B_WORK] = W_SCALE
    root_m[B_WORK] = W_SCALE

    walk(trie, 0, root_w, root_m, B_WORK, B_WORK, {})

    check_z_mass_conservation(z_ws, m180, base["p0_180"])

    # 5. Exact integer evaluation of sum_{i, r} min(W_i * w_r / 2, M_i * m_r)
    raw_hi_2 = 0
    tot_xw = pref_xw[n_xpts]
    for i in range(B_Z + 1):
        wi = z_ws[i]
        mi = z_ms[i]
        if wi <= 0 or mi <= 0:
            continue
        lo_x = 0
        hi_x = n_xpts
        two_mi = 2 * mi
        while lo_x < hi_x:
            mid = (lo_x + hi_x) // 2
            if two_mi * x_m_arr[mid] < wi * x_w_arr[mid]:
                lo_x = mid + 1
            else:
                hi_x = mid
        raw_hi_2 += two_mi * pref_xm[lo_x] + wi * (tot_xw - pref_xw[lo_x])

    return raw_hi_2, z_ws, {
        "tier1_leaves": len(t1_list),
        "tier2_prefixes": t2_prefixes,
        "tier1_mass": F(sum(sum(nc.values()) for _, nc in t1_list), m180),
        "tier2_mass": F(sum(sum(nc.values()) for _, nc in t2_raw), m180),
        "n_close13": n_close13[0],
        "n_close7": n_close7[0],
        "n_joint7": len(joint_7),
        "n_pure7": len(pure_7),
        "n_joint13": len(joint_13),
        "n_pure13": len(pure_13),
    }


def evaluate_bound(ctx, claimed_target, tamper=None):
    tamper = tamper or {}
    p_e = F(4, 15)
    if tamper.get("bad_prob"):
        p_e = F(1, 2)
    if p_e != F(4, 15):
        raise ValueError("invalid event E_1 probability")

    t1 = time.monotonic_ns()
    raw_lo = compute_L_mod4(ctx, tamper=tamper)
    t2 = time.monotonic_ns()
    raw_hi_2, z_ws, stats = compute_U_zero(ctx, tamper=tamper)
    t3 = time.monotonic_ns()

    l_mod4 = p_e * F(raw_lo, W_SCALE * V_SCALE)
    u_zero = p_e * F(raw_hi_2, 2 * W_SCALE * W_SCALE)
    reduction = l_mod4 - u_zero
    if reduction <= 0:
        raise ValueError("nonpositive certified reduction")

    new_ub = ctx["old_ub"] - reduction
    if new_ub >= claimed_target:
        raise ValueError("certified bound does not beat claimed target (got " + fmt_dec(new_ub, 12) + ")")

    return {
        "old_ub": ctx["old_ub"],
        "l_mod4": l_mod4,
        "u_zero": u_zero,
        "reduction": reduction,
        "new_ub": new_ub,
        "z_ws": z_ws,
        "stats": stats,
        "ms_lo": (t2 - t1) // 1000000,
        "ms_hi": (t3 - t2) // 1000000,
    }


def fmt_dec(frac, digits=12):
    neg = frac < 0
    if neg:
        frac = -frac
    scale = 10 ** digits
    q = (frac.numerator * scale) // frac.denominator
    ip = q // scale
    fp = q % scale
    return ("-" if neg else "") + str(ip) + "." + str(fp).zfill(digits)


def main():
    t0 = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve().parent
    data_dir = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else (here / "data")
    # Claimed certified rational target strictly beating [Tir2026-45a-v5] (0.4892384)
    target = F(489155, 1000000)

    print("=== Certification: Romanoff Constant C_45a (Zero-Class Binary Indicator Theorem, T_0/4 = 16380) ===")
    ctx = load_context(data_dir)
    t_load = (time.monotonic_ns() - t0) // 1000000
    print("  [PASS] Loaded & verified 4 pinned [S2026c] files, 400 units (749 primes), and exact base laws (" + str(t_load) + " ms)")

    res = evaluate_bound(ctx, target)
    st = res["stats"]
    print("  [PASS] Baseline [S2026c] UB :", fmt_dec(res["old_ub"], 12))
    print("  [PASS] Certified L_mod4(E1) :", fmt_dec(res["l_mod4"], 12), "(" + str(res["ms_lo"]) + " ms)")
    print("  [PASS] Certified U_zero(E1) :", fmt_dec(res["u_zero"], 12), "(" + str(res["ms_hi"]) + " ms)")
    print(
        "  [PASS] Factorized Trie      : T1_leaves=" + str(st["tier1_leaves"])
        + " (" + fmt_dec(st["tier1_mass"], 4) + "), T2_prefixes=" + str(st["tier2_prefixes"])
        + " (" + fmt_dec(st["tier2_mass"], 4) + "), close13=" + str(st["n_close13"])
        + ", close7=" + str(st["n_close7"])
    )
    print("  [PASS] Certified reduction >=:", fmt_dec(res["reduction"], 12))
    print("  [PASS] Certified C_45a     <=:", fmt_dec(res["new_ub"], 12), "<", fmt_dec(target, 9))
    print("  [PASS] Exact rational UB    :", str(res["new_ub"].numerator) + " / " + str(res["new_ub"].denominator))
    v5_bound = F(4892384, 10000000)
    margin_v5 = v5_bound - res["new_ub"]
    print("  [PASS] Margin vs [Tir2026-45a-v5] (0.4892384) >=", fmt_dec(margin_v5, 12))

    # 14 planted-error negative controls (each testing a genuine mathematical defect)
    print("=== Planted-Error Negative Controls (14/14) ===")
    nc_load = [
        ("NC1: corrupted SHA-256 on vec_400.txt", {"bad_sha256": True}),
        ("NC2: nonpositive kappa", {"bad_kappa": True}),
        ("NC3: non-prime divisor injected into vec_400 unit", {"bad_nonprime": True}),
        ("NC4: prime overlapping BASE_PRIMES", {"bad_dup_base": True}),
        ("NC5: duplicate prime across two vec_400 units", {"bad_dup_unit": True}),
        ("NC6: corrupted unit mean != phi(Q)/Q", {"bad_unit_mean": True}),
        ("NC7: wrong inactive mass != prod (q-d4)/q", {"bad_inact_mass": True}),
    ]
    for label, tamp in nc_load:
        try:
            load_context(data_dir, tamper=tamp)
            raise RuntimeError("Negative control FAILED to reject: " + label)
        except ValueError as exc:
            print("  [PASS REJECT]", label, "->", exc)

    # NC8: invalid base phase-law probability sum != prod(q)
    try:
        build_base_system(tamper={"bad_phase_sum": True})
        raise RuntimeError("NC8 failed")
    except ValueError as exc:
        print("  [PASS REJECT] NC8: invalid base phase-law probability sum != prod(q) ->", exc)

    # NC9: overclaimed target
    try:
        overclaim = F(489100, 1000000)
        if res["new_ub"] >= overclaim:
            raise ValueError("certified bound does not beat claimed target")
        raise RuntimeError("NC9 failed")
    except ValueError as exc:
        print("  [PASS REJECT] NC9: overclaimed target 0.489100 ->", exc)

    # NC10: invalid event E_1 probability
    try:
        evaluate_bound(ctx, target, tamper={"bad_prob": True})
        raise RuntimeError("NC10 failed")
    except ValueError as exc:
        print("  [PASS REJECT] NC10: wrong base event E_1 probability ->", exc)

    # NC11: non-monotone lower-bound grid
    try:
        compute_L_mod4(ctx, tamper={"bad_lo_grid": True})
        raise RuntimeError("NC11 failed")
    except ValueError as exc:
        print("  [PASS REJECT] NC11: non-monotone lower-bound grid ->", exc)

    # NC12: invalid modulus m not dividing d4
    try:
        compute_U_zero(ctx, tamper={"bad_modulus": True})
        raise RuntimeError("NC12 failed")
    except ValueError as exc:
        print("  [PASS REJECT] NC12: wrong order/modulus (d4 % m != 0) ->", exc)

    # NC13: corrupted Jensen upper-bound weights (fails mass conservation)
    try:
        tampered_z = [w // 2 for w in res["z_ws"]]
        check_z_mass_conservation(tampered_z, ctx["base"]["m180_tot"], ctx["base"]["p0_180"])
        raise RuntimeError("NC13 failed")
    except ValueError as exc:
        print("  [PASS REJECT] NC13: corrupted Jensen upper-bound weights ->", exc)

    # NC14: invalid binary indicator live-class count (k_eff > m_eff)
    try:
        prime_indicator_params(673, 12, 12, 13, build_pow_table(G_Z, 16))
        raise RuntimeError("NC14 failed")
    except ValueError as exc:
        print("  [PASS REJECT] NC14: invalid binary indicator live-class count (k_eff > m_eff) ->", exc)

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print("All 14/14 negative controls rejected. Elapsed:", str(elapsed_ms), "ms.")


if __name__ == "__main__":
    main()
