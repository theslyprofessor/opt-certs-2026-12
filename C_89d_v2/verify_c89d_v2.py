#!/usr/bin/env python3
"""
Independent zero-float, pure-stdlib verifier for the C_89d (K_7 Ramsey multiplicity)
lower bound certificate:

    C_89d >= 93959 / 12500000000000 = 7.51672e-9

100% self-contained on N = 7 (zero external assumptions).
Checks:
  1. AST self-audit: zero float literals, zero float() calls, zero assert statements.
  2. Independent generation of all 1,044 unlabeled graphs on 7 vertices and all 39 types
     (t in {1, 3, 5}), verified via Burnside/Orbit-Stabilizer completeness:
         sum_{G in G_7} 7! / |Aut(G)| == 2^21 == 2,097,152.
  3. Exact integer verification of two N = 7 sum-of-squares flag algebra certificates
     with lower-triangular integer Cholesky factors L_s (Q_s = L_s L_s^T / D^2 >= 0 by construction):
         F_{5,7}(1)     = inf(R_5 + B_7)   >= L57
         F_{6,6}^{(7)}  = inf(7 R_6 + B_6) >= L667
  4. Exact rational Bernstein-basis verification of the edge-neighborhood + Goodman equality
     + beta-interpolation cascade over [0, 1/2] (and by red/blue symmetry, all of [0, 1]).
  5. 7/7 planted-error negative controls.
"""

import ast
import copy
import gzip
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction


class VerificationError(Exception):
    """Raised whenever any mathematical or structural check fails."""


# ---------------------------------------------------------------------------
# Pure-integer formatting helpers (zero floats anywhere!)
# ---------------------------------------------------------------------------

def format_ns_as_sec(ns):
    ms = ns // 1000000
    return f"{ms // 1000}.{ms % 1000:03d}s"


def format_fraction_decimal(frac, digits=14):
    """Exact truncated decimal string for a Fraction, using integer arithmetic only."""
    sign = "-" if frac < 0 else ""
    f = -frac if frac < 0 else frac
    num = f.numerator
    den = f.denominator
    if num == 0:
        return "0"
    # Find scientific exponent e such that 1 <= f * 10^(-e) < 10
    e = 0
    if num >= den:
        while num >= den * (10 ** (e + 1)):
            e += 1
        scaled = (num * (10 ** (digits - 1))) // (den * (10 ** e))
    else:
        while num * (10 ** (-e)) < den:
            e -= 1
        scaled = (num * (10 ** (-e + digits - 1))) // den
    s = str(scaled).zfill(digits)
    return f"{sign}{s[0]}.{s[1:]}e{e:+d}"


# ---------------------------------------------------------------------------
# Bitmask graph & flag utilities (exact edge indexing: u < v => v*(v-1)//2 + u)
# ---------------------------------------------------------------------------

EIDX = [[0] * 7 for _ in range(7)]
for _u in range(7):
    for _v in range(7):
        if _u < _v:
            EIDX[_u][_v] = (_v * (_v - 1)) // 2 + _u
            EIDX[_v][_u] = EIDX[_u][_v]

EBIT = [[1 << EIDX[u][v] if u != v else 0 for v in range(7)] for u in range(7)]


def canon_graph_and_aut(n, g, count_aut=True):
    """
    Returns (canonical_bitmask, aut_size) for a graph g on n vertices.
    Uses exact degree-block backtracking (all permutations preserving sorted degree order
    are explored; aut_size counts all permutations mapping g to canonical_bitmask).
    """
    deg = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if (g >> EIDX[u][v]) & 1:
                deg[u] += 1
                deg[v] += 1
    ord_v = list(range(n))
    ord_v.sort(key=lambda x: deg[x])
    blocks = []
    i = 0
    while i < n:
        j = i
        while j < n and deg[ord_v[j]] == deg[ord_v[i]]:
            j += 1
        blocks.append(ord_v[i:j])
        i = j

    pos_block = []
    for blk in blocks:
        for _ in blk:
            pos_block.append(blk)

    best = (1 << 30) - 1
    aut_cnt = 0
    cur = [0] * n
    used = [False] * n

    def dfs(pos, cur_g):
        nonlocal best, aut_cnt
        if count_aut:
            if cur_g > best:
                return
        else:
            if cur_g >= best:
                return
        if pos == n:
            if cur_g < best:
                best = cur_g
                aut_cnt = 1
            elif cur_g == best:
                aut_cnt += 1
            return
        for v in pos_block[pos]:
            if used[v]:
                continue
            used[v] = True
            cur[pos] = v
            ng = cur_g
            eb_v = EBIT[v]
            for p in range(pos):
                if g & eb_v[cur[p]]:
                    ng |= EBIT[p][pos]
            if (ng <= best) if count_aut else (ng < best):
                dfs(pos + 1, ng)
            used[v] = False

    dfs(0, 0)
    return best, aut_cnt


def gen_unlabeled_graphs(n):
    """Independently generates sorted canonical unlabeled graphs on n vertices."""
    if n == 1:
        return [0]
    prev = gen_unlabeled_graphs(n - 1)
    shift = ((n - 1) * (n - 2)) // 2
    seen = set()
    limit = 1 << (n - 1)
    for g0 in prev:
        for adj in range(limit):
            g = g0 | (adj << shift)
            cg, _ = canon_graph_and_aut(n, g, count_aut=False)
            seen.add(cg)
    return sorted(seen)


def verify_n7_completeness(G7):
    """
    Verifies G7 is the COMPLETE, duplicate-free set of all unlabeled graphs on 7 vertices
    via exact Orbit-Stabilizer / Burnside counting:
        sum_{G in G7} 7! / |Aut(G)| == 2^21 == 2,097,152.
    """
    if len(G7) != len(set(G7)):
        raise VerificationError("Duplicate graph in G7 catalog")
    fact7 = math.factorial(7)
    total_labeled = 0
    for g in G7:
        cg, aut = canon_graph_and_aut(7, g)
        if cg != g:
            raise VerificationError(f"Graph {g} is not canonical (canon={cg})")
        if aut <= 0 or fact7 % aut != 0:
            raise VerificationError(f"Invalid automorphism count {aut} for graph {g}")
        total_labeled += fact7 // aut
    expected = 1 << 21
    if total_labeled != expected:
        raise VerificationError(
            f"Burnside completeness failed: sum 7!/|Aut(G)| = {total_labeled} != {expected}"
        )
    return total_labeled


def canon_flag(m, t, g):
    """Canonicalizes an m-vertex flag with fixed labeled root 0..t-1."""
    k = m - t
    if k <= 1:
        return g
    best = (1 << 30) - 1
    for p in itertools.permutations(range(k)):
        mp = list(range(t)) + [t + x for x in p]
        ng = 0
        for u in range(m):
            mu = mp[u]
            for v in range(u + 1, m):
                if (g >> EIDX[mu][mp[v]]) & 1:
                    ng |= EBIT[u][v]
        if ng < best:
            best = ng
    return best


def gen_types_and_flags():
    """Independently generates all 39 types (t in {1,3,5}) and their canonical flags."""
    specs = [(1, 4, 140), (3, 5, 1260), (5, 6, 5040)]
    types = []
    for t, m, denom in specs:
        sigmas = gen_unlabeled_graphs(t)
        t_edges = (t * (t - 1)) // 2
        m_edges = (m * (m - 1)) // 2
        extra_edges = m_edges - t_edges
        n_ext = 1 << extra_edges
        for sigma in sigmas:
            fset = set()
            for ex in range(n_ext):
                fset.add(canon_flag(m, t, sigma | (ex << t_edges)))
            flags = sorted(fset)
            types.append({
                "t": t,
                "m": m,
                "sigma": sigma,
                "nf": len(flags),
                "denom": denom,
                "flags": flags,
            })
    return types


def build_fast_lookup_tables(types):
    """
    Builds exact O(1) lookup tables for flag algebra evaluation on N = 7 directly
    from the independently generated types & flags (zero trust in certificate tables!).
    """
    # Partition types by t
    t1_idx = [i for i, tp in enumerate(types) if tp["t"] == 1]
    t3_idx = [i for i, tp in enumerate(types) if tp["t"] == 3]
    t5_idx = [i for i, tp in enumerate(types) if tp["t"] == 5]

    # t=1, m=4: 1 type (sigma=0), 6 extra bits (0..63) -> flag id
    tp1 = types[t1_idx[0]]
    fmap1 = {f: idx for idx, f in enumerate(tp1["flags"])}
    flag4_lut = [fmap1[canon_flag(4, 1, ex)] for ex in range(1 << 6)]

    # t=3, m=5: 4 types. For each 3-bit labeled graph mask (0..7), find (type_idx, list of perms)
    sigma3_to_tid = {types[i]["sigma"]: i for i in t3_idx}
    canon3_lut = []
    perms3 = list(itertools.permutations(range(3)))
    for mask3 in range(8):
        matched_tid = None
        matched_perms = []
        for p in perms3:
            ng = 0
            for a in range(3):
                for b in range(a + 1, 3):
                    if (mask3 >> EIDX[p[a]][p[b]]) & 1:
                        ng |= EBIT[a][b]
            if ng in sigma3_to_tid:
                matched_tid = sigma3_to_tid[ng]
                matched_perms.append(p)
        canon3_lut.append((matched_tid, matched_perms))

    # For each t=3 type, map 7 extra bits (0..127) -> flag id
    flag5_lut = {}
    for tid in t3_idx:
        tp = types[tid]
        sigma = tp["sigma"]
        fmap = {f: idx for idx, f in enumerate(tp["flags"])}
        flag5_lut[tid] = [fmap[canon_flag(5, 3, sigma | (ex << 3))] for ex in range(1 << 7)]

    # t=5, m=6: 34 types. For each 10-bit labeled 5-graph mask (0..1023), find (type_idx, perms)
    sigma5_to_tid = {types[i]["sigma"]: i for i in t5_idx}
    canon5_lut = []
    perms5 = list(itertools.permutations(range(5)))
    for mask5 in range(1 << 10):
        matched_tid = None
        matched_perms = []
        for p in perms5:
            ng = 0
            p0, p1, p2, p3, p4 = p
            if (mask5 >> EIDX[p0][p1]) & 1: ng |= 1
            if (mask5 >> EIDX[p0][p2]) & 1: ng |= 2
            if (mask5 >> EIDX[p1][p2]) & 1: ng |= 4
            if (mask5 >> EIDX[p0][p3]) & 1: ng |= 8
            if (mask5 >> EIDX[p1][p3]) & 1: ng |= 16
            if (mask5 >> EIDX[p2][p3]) & 1: ng |= 32
            if (mask5 >> EIDX[p0][p4]) & 1: ng |= 64
            if (mask5 >> EIDX[p1][p4]) & 1: ng |= 128
            if (mask5 >> EIDX[p2][p4]) & 1: ng |= 256
            if (mask5 >> EIDX[p3][p4]) & 1: ng |= 512
            if ng in sigma5_to_tid:
                matched_tid = sigma5_to_tid[ng]
                matched_perms.append(p)
        canon5_lut.append((matched_tid, matched_perms))

    # For t=5, m=6, verify flag id == 5-bit extra mask (since k=1 has no unlabeled permutations!)
    flag6_lut = {}
    for tid in t5_idx:
        tp = types[tid]
        sigma = tp["sigma"]
        fmap = {f: idx for idx, f in enumerate(tp["flags"])}
        flag6_lut[tid] = [fmap[sigma | (ex << 10)] for ex in range(32)]

    return t1_idx[0], flag4_lut, canon3_lut, flag5_lut, canon5_lut, flag6_lut


def unpack_cholesky_to_gram(packed_list, types):
    """
    Given packed lower-triangular integer Cholesky factors L_s, builds exact integer
    Gram matrices Q_s = L_s L_s^T (automatically PSD by construction!).
    """
    if len(packed_list) != len(types):
        raise VerificationError(f"Expected {len(types)} Cholesky blocks, got {len(packed_list)}")
    grams = []
    for idx, (flat_L, tp) in enumerate(zip(packed_list, types)):
        nf = tp["nf"]
        expected_len = (nf * (nf + 1)) // 2
        if len(flat_L) != expected_len:
            raise VerificationError(
                f"Block {idx} expected {expected_len} lower-tri entries, got {len(flat_L)}"
            )
        L = []
        pos = 0
        for r in range(nf):
            row = []
            for _ in range(r + 1):
                val = flat_L[pos]
                if not isinstance(val, int) or isinstance(val, bool):
                    raise VerificationError(f"Non-integer entry in Cholesky block {idx}")
                row.append(val)
                pos += 1
            L.append(row)
        # Q = L @ L^T in exact integer arithmetic
        Q = [[0] * nf for _ in range(nf)]
        for r in range(nf):
            Lr = L[r]
            Qr = Q[r]
            for c in range(r + 1):
                Lc = L[c]
                s = 0
                for k in range(c + 1):
                    s += Lr[k] * Lc[k]
                Qr[c] = s
                Q[c][r] = s
        grams.append(Q)
    return grams


def count_cliques_7(g):
    """Exact counts of red/blue K_5, K_6, K_7 in 7-vertex graph g."""
    # Precompute adjacency bitmasks for 7 vertices
    adj_r = [0] * 7
    adj_b = [0] * 7
    for u in range(7):
        mr = 0
        mb = 0
        for v in range(7):
            if u == v:
                continue
            if (g >> EIDX[u][v]) & 1:
                mr |= (1 << v)
            else:
                mb |= (1 << v)
        adj_r[u] = mr
        adj_b[u] = mb

    r5 = 0
    for c in itertools.combinations(range(7), 5):
        a0, a1, a2, a3, a4 = c
        m = (1 << a0) | (1 << a1) | (1 << a2) | (1 << a3) | (1 << a4)
        if (adj_r[a0] & m) == (m ^ (1 << a0)) and \
           (adj_r[a1] & m) == (m ^ (1 << a1)) and \
           (adj_r[a2] & m) == (m ^ (1 << a2)) and \
           (adj_r[a3] & m) == (m ^ (1 << a3)) and \
           (adj_r[a4] & m) == (m ^ (1 << a4)):
            r5 += 1

    r6 = 0
    b6 = 0
    for drop in range(7):
        m = 127 ^ (1 << drop)
        all_r = True
        all_b = True
        for u in range(7):
            if u == drop:
                continue
            need = m ^ (1 << u)
            if (adj_r[u] & need) != need:
                all_r = False
            if (adj_b[u] & need) != need:
                all_b = False
        if all_r:
            r6 += 1
        if all_b:
            b6 += 1

    b7 = 1 if g == 0 else 0
    return r5, r6, b6, b7


def verify_both_n7_certificates(
    G7, types, luts, Q57, Q667, D, L57_claimed, L667_claimed, fail_fast=False
):
    """
    Independently evaluates sum_sigma (5040 // denom_sigma) * <A_{sigma, G}, Q_sigma>
    directly from the 1,044 graphs G in G7 for BOTH certificates simultaneously,
    in 100% exact integer arithmetic!
    """
    if not isinstance(D, int) or isinstance(D, bool) or D <= 0:
        raise VerificationError("Denominator D must be a positive integer")

    t1_tid, flag4_lut, canon3_lut, flag5_lut, canon5_lut, flag6_lut = luts
    Q57_t1 = Q57[t1_tid]
    Q667_t1 = Q667[t1_tid]

    # Precompute static index structures for N = 7 splits:
    # 1) t=1: for each v in 0..6, 10 complementary pairs of 3-subsets of remaining 6 vertices
    t1_splits = []
    for v in range(7):
        rem = [x for x in range(7) if x != v]
        pairs = []
        # 20 3-subsets; pick the 10 containing rem[0] and pair with complement
        for comb_a in itertools.combinations(rem[1:], 2):
            a = (rem[0], comb_a[0], comb_a[1])
            b = tuple(x for x in rem if x not in a)
            pairs.append((a, b))
        t1_splits.append((v, pairs))

    # 2) t=3: 35 unordered triples, each with 3 complementary pairs of 2-subsets of rem 4
    t3_triples = []
    for trip in itertools.combinations(range(7), 3):
        rem = [x for x in range(7) if x not in trip]
        r0, r1, r2, r3 = rem
        pairs = [((r0, r1), (r2, r3)), ((r0, r2), (r1, r3)), ((r0, r3), (r1, r2))]
        t3_triples.append((trip, pairs))

    # 3) t=5: 21 unordered pairs (u, v), each with the remaining 5 vertices S
    t5_pairs = []
    for u, v in itertools.combinations(range(7), 2):
        rem = tuple(x for x in range(7) if x != u and x != v)
        t5_pairs.append((u, v, rem))

    D2 = D * D
    min_slack_57_num = None
    min_slack_667_num = None
    den_57 = 21 * 5040 * D2
    den_667 = 7 * 5040 * D2

    # Check claimed bounds against exact rational slacks
    # L57_claimed = p57 / q57; check num / den_57 >= p57 / q57 <=> num * q57 >= p57 * den_57
    for g in G7:
        # Build fast 7x7 0/1 adjacency table for this graph
        adj = [[(g >> EIDX[i][j]) & 1 if i != j else 0 for j in range(7)] for i in range(7)]

        acc57 = 0
        acc667 = 0

        # --- t = 1 (denom = 140, mult = 5040 // 140 = 36) ---
        s57_1 = 0
        s667_1 = 0
        for v, pairs in t1_splits:
            av = adj[v]
            for (a0, a1, a2), (b0, b1, b2) in pairs:
                aa0 = adj[a0]; aa1 = adj[a1]
                exa = (av[a0]
                       | (av[a1] << 1) | (aa0[a1] << 2)
                       | (av[a2] << 3) | (aa0[a2] << 4) | (aa1[a2] << 5))
                # Wait: check exact bit ordering of canon_flag(4, 1, ex)!
                # In edge indexing eidx(u,v) = v*(v-1)//2 + u on vertices (0=v, 1=a0, 2=a1, 3=a2):
                #   (0,1)=0, (0,2)=1, (1,2)=2, (0,3)=3, (1,3)=4, (2,3)=5 -> 6 bits!
                #   (6 bits total for 4 vertices, NOT 9!)
                # Let's verify: (4*3)//2 = 6 edges!
                ab0 = adj[b0]; ab1 = adj[b1]
                exb = (av[b0]
                       | (av[b1] << 1) | (ab0[b1] << 2)
                       | (av[b2] << 3) | (ab0[b2] << 4) | (ab1[b2] << 5))
                fa = flag4_lut[exa]
                fb = flag4_lut[exb]
                # Each unordered pair {A, B} corresponds to 2 ordered splits (A, B) and (B, A)
                s57_1 += Q57_t1[fa][fb]
                s667_1 += Q667_t1[fa][fb]
        acc57 += 72 * s57_1     # 36 * 2
        acc667 += 72 * s667_1   # 36 * 2

        # --- t = 3 (denom = 1260, mult = 5040 // 1260 = 4) ---
        s57_3 = 0
        s667_3 = 0
        for (t0, t1, t2), pairs in t3_triples:
            mask3 = adj[t0][t1] | (adj[t0][t2] << 1) | (adj[t1][t2] << 2)
            tid, perms = canon3_lut[mask3]
            Q57_b = Q57[tid]
            Q667_b = Q667[tid]
            f5_lut = flag5_lut[tid]
            trip = (t0, t1, t2)
            for p0, p1, p2 in perms:
                r0 = trip[p0]; r1 = trip[p1]; r2 = trip[p2]
                ar0 = adj[r0]; ar1 = adj[r1]; ar2 = adj[r2]
                for (a0, a1), (b0, b1) in pairs:
                    # 5 vertices (0=r0, 1=r1, 2=r2, 3=a0, 4=a1):
                    # extra edges beyond 0..2 (bits 3..9, shifted down by 3 -> 0..6):
                    #   (0,3)=0, (1,3)=1, (2,3)=2, (0,4)=3, (1,4)=4, (2,4)=5, (3,4)=6
                    exa = (ar0[a0] | (ar1[a0] << 1) | (ar2[a0] << 2)
                           | (ar0[a1] << 3) | (ar1[a1] << 4) | (ar2[a1] << 5)
                           | (adj[a0][a1] << 6))
                    exb = (ar0[b0] | (ar1[b0] << 1) | (ar2[b0] << 2)
                           | (ar0[b1] << 3) | (ar1[b1] << 4) | (ar2[b1] << 5)
                           | (adj[b0][b1] << 6))
                    fa = f5_lut[exa]
                    fb = f5_lut[exb]
                    s57_3 += Q57_b[fa][fb]
                    s667_3 += Q667_b[fa][fb]
        acc57 += 8 * s57_3      # 4 * 2
        acc667 += 8 * s667_3    # 4 * 2

        # --- t = 5 (denom = 5040, mult = 1) ---
        s57_5 = 0
        s667_5 = 0
        for u, v, rem in t5_pairs:
            x0, x1, x2, x3, x4 = rem
            ax0 = adj[x0]; ax1 = adj[x1]; ax2 = adj[x2]; ax3 = adj[x3]
            mask5 = (ax0[x1]
                     | (ax0[x2] << 1) | (ax1[x2] << 2)
                     | (ax0[x3] << 3) | (ax1[x3] << 4) | (ax2[x3] << 5)
                     | (ax0[x4] << 6) | (ax1[x4] << 7) | (ax2[x4] << 8) | (ax3[x4] << 9))
            tid, perms = canon5_lut[mask5]
            Q57_b = Q57[tid]
            Q667_b = Q667[tid]
            f6_lut = flag6_lut[tid]
            au = adj[u]
            av = adj[v]
            for p0, p1, p2, p3, p4 in perms:
                r0 = rem[p0]; r1 = rem[p1]; r2 = rem[p2]; r3 = rem[p3]; r4 = rem[p4]
                exu = au[r0] | (au[r1] << 1) | (au[r2] << 2) | (au[r3] << 3) | (au[r4] << 4)
                exv = av[r0] | (av[r1] << 1) | (av[r2] << 2) | (av[r3] << 3) | (av[r4] << 4)
                fu = f6_lut[exu]
                fv = f6_lut[exv]
                s57_5 += Q57_b[fu][fv]
                s667_5 += Q667_b[fv][fu]  # Q is symmetric
        acc57 += 2 * s57_5      # 1 * 2 (ordered splits (u,v) and (v,u))
        acc667 += 2 * s667_5

        r5, r6, b6, b7 = count_cliques_7(g)
        # Obj57 = (r5 + 21*b7) / 21; Obj667 = (7*r6 + b6) / 7
        num57 = (r5 + 21 * b7) * 5040 * D2 - acc57 * 21
        num667 = (7 * r6 + b6) * 5040 * D2 - acc667 * 7

        if fail_fast:
            if num57 * L57_claimed.denominator < L57_claimed.numerator * den_57:
                raise VerificationError(
                    f"F_57(1) certificate FAILED on graph {g}: "
                    f"{format_fraction_decimal(Fraction(num57, den_57))} "
                    f"< claimed {format_fraction_decimal(L57_claimed)}"
                )
            if num667 * L667_claimed.denominator < L667_claimed.numerator * den_667:
                raise VerificationError(
                    f"F_66^(7)(1) certificate FAILED on graph {g}: "
                    f"{format_fraction_decimal(Fraction(num667, den_667))} "
                    f"< claimed {format_fraction_decimal(L667_claimed)}"
                )

        if min_slack_57_num is None or num57 < min_slack_57_num:
            min_slack_57_num = num57
        if min_slack_667_num is None or num667 < min_slack_667_num:
            min_slack_667_num = num667

    exact_57 = Fraction(min_slack_57_num, den_57)
    exact_667 = Fraction(min_slack_667_num, den_667)

    if exact_57 < L57_claimed:
        raise VerificationError(
            f"F_57(1) certificate FAILED: certified {format_fraction_decimal(exact_57)} "
            f"< claimed {format_fraction_decimal(L57_claimed)}"
        )
    if exact_667 < L667_claimed:
        raise VerificationError(
            f"F_66^(7)(1) certificate FAILED: certified {format_fraction_decimal(exact_667)} "
            f"< claimed {format_fraction_decimal(L667_claimed)}"
        )
    return exact_57, exact_667


# ---------------------------------------------------------------------------
# Exact rational polynomial & Bernstein-basis cascade verification
# ---------------------------------------------------------------------------

def parse_frac(pair, name):
    if not isinstance(pair, list) or len(pair) != 2:
        raise VerificationError(f"Invalid rational encoding for {name}")
    num, den = pair
    if not isinstance(num, int) or isinstance(num, bool) or not isinstance(den, int) or isinstance(den, bool):
        raise VerificationError(f"Non-integer rational components for {name}")
    if den <= 0:
        raise VerificationError(f"Non-positive denominator for {name}")
    return Fraction(num, den)


def poly_add(p, q):
    n = max(len(p), len(q))
    z = Fraction(0)
    return [(p[i] if i < len(p) else z) + (q[i] if i < len(q) else z) for i in range(n)]


def poly_mul(p, q):
    z = Fraction(0)
    out = [z] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_scale(p, s):
    return [a * s for a in p]


def poly_eval_deriv(p, x):
    v = Fraction(0)
    d = Fraction(0)
    xp = Fraction(1)
    for k, c in enumerate(p):
        v += c * xp
        if k > 0:
            d += c * k * (x ** (k - 1))
        xp *= x
    return v, d


def poly_bernstein_min(coeffs, a, b):
    """
    Exact minimum Bernstein coefficient of sum_k coeffs[k] t^k on [a, b].
    Since Bernstein basis polynomials are nonnegative on [a, b] and sum to 1,
    this is a 100% rigorous exact rational lower bound on min_{t in [a, b]} P(t).
    """
    deg = len(coeffs) - 1
    d = b - a
    q = [Fraction(0)] * (deg + 1)
    for k, ck in enumerate(coeffs):
        if ck == 0:
            continue
        for j in range(k + 1):
            q[j] += ck * math.comb(k, j) * (a ** (k - j)) * (d ** j)
    mn = None
    for r in range(deg + 1):
        br = Fraction(0)
        for k in range(r + 1):
            br += q[k] * Fraction(math.comb(r, k), math.comb(deg, k))
        if mn is None or br < mn:
            mn = br
    return mn


def build_g_poly(beta, L57, L667):
    """
    g_beta(s) = (1 - beta) L57 s^7 + L667 (1 - s)^6 (beta + (1 - beta)(1 - s)).
    Valid for any beta in [0, 1] and s in [0, 1].
    """
    if beta < 0 or beta > 1:
        raise VerificationError(f"beta = {beta} out of valid range [0, 1]")
    p = [Fraction(0)] * 8
    p[7] += (Fraction(1) - beta) * L57
    for k in range(7):
        sgn = 1 if (k % 2 == 0) else -1
        p[k] += beta * L667 * sgn * math.comb(6, k)
    for k in range(8):
        sgn = 1 if (k % 2 == 0) else -1
        p[k] += (Fraction(1) - beta) * L667 * sgn * math.comb(7, k)
    return p


def cert_quad_lower_bound(beta, s0, L57, L667):
    """
    Certifies exact rational (v, d, C) with C > 0 such that for ALL s in [0, 1]:
        g_beta(s) >= v + d (s - s0) + C (s - s0)^2.
    """
    if s0 < 0 or s0 > 1:
        raise VerificationError(f"s0 = {s0} out of valid range [0, 1]")
    p = build_g_poly(beta, L57, L667)
    v, d = poly_eval_deriv(p, s0)
    r = list(p)
    r[0] -= (v - d * s0)
    r[1] -= d

    def exact_div_linear(poly, root):
        deg = len(poly) - 1
        q = [Fraction(0)] * deg
        rem = poly[deg]
        for k in range(deg - 1, -1, -1):
            q[k] = rem
            rem = poly[k] + rem * root
        if rem != 0:
            raise VerificationError("Exact linear factor division had non-zero remainder")
        return q

    q1 = exact_div_linear(r, s0)
    q2 = exact_div_linear(q1, s0)
    # Double-check reconstruction: (s - s0)^2 * q2 + d*(s - s0) + v == p
    lin = [-s0, Fraction(1)]
    recon = poly_add(poly_mul(poly_mul(lin, lin), q2), [v - d * s0, d])
    while len(recon) < len(p):
        recon.append(Fraction(0))
    if recon != p:
        raise VerificationError("Quadratic Taylor remainder reconstruction mismatch")

    C = poly_bernstein_min(q2, Fraction(0), Fraction(1))
    if C <= 0:
        raise VerificationError(f"Quadratic curvature C = {C} is not strictly positive")
    return v, d, C


def verify_cascade(pieces, L57, L667, eta, claimed_lb):
    """
    Verifies that the piecewise exact rational lower bound covers ALL of [0, 1/2]
    contiguously and certifies h(t) >= claimed_lb for every t in [0, 1/2]
    (and by symmetry h(1 - t) == h(t), for every t in [0, 1]).
    """
    if L57 <= 0 or L667 <= 0:
        raise VerificationError("Flag algebra input bounds must be strictly positive")
    if eta <= 0:
        raise VerificationError("Goodman multiplier eta must be strictly positive")
    if not isinstance(pieces, list) or len(pieces) == 0:
        raise VerificationError("Cascade pieces list is empty")

    om7 = [Fraction((1 if k % 2 == 0 else -1) * math.comb(7, k)) for k in range(8)]
    om2 = [Fraction(1), Fraction(-2), Fraction(1)]
    t7 = [Fraction(0)] * 7 + [Fraction(1)]
    t2 = [Fraction(0), Fraction(0), Fraction(1)]
    good = [-eta, 3 * eta, -3 * eta]

    prev_b = Fraction(0)
    worst = None

    for idx, pc in enumerate(pieces):
        mode = pc.get("mode")
        a = parse_frac(pc.get("a"), f"piece[{idx}].a")
        b = parse_frac(pc.get("b"), f"piece[{idx}].b")
        if a != prev_b:
            raise VerificationError(
                f"Interval gap/overlap at piece {idx}: expected a={prev_b}, got a={a}"
            )
        if not (a < b):
            raise VerificationError(f"Invalid interval [{a}, {b}] at piece {idx}")
        if b > Fraction(1, 2):
            raise VerificationError(f"Piece {idx} exceeds 1/2: b={b}")
        prev_b = b

        beta2 = parse_frac(pc.get("beta2"), f"piece[{idx}].beta2")
        s2 = parse_frac(pc.get("s2"), f"piece[{idx}].s2")
        v2, d2, C2 = cert_quad_lower_bound(beta2, s2, L57, L667)

        del2 = poly_add(poly_scale(om7, d2), poly_scale(om2, eta))
        # On [a, b], 1 - t >= 1 - b >= 1/2 > 0
        denom2 = 4 * C2 * ((Fraction(1) - b) ** 7)
        term2 = poly_add(
            poly_add(poly_scale(om7, v2), poly_scale(om2, eta * s2)),
            poly_scale(poly_mul(del2, del2), Fraction(-1) / denom2),
        )

        if mode == "drop1":
            # Term 1 = t^7 * F(N_R) + eta * t^2 * R_2(N_R) >= 0 since F >= 0, eta > 0, R_2 >= 0
            tot = poly_add(term2, good)
        elif mode == "quad":
            if a <= 0:
                raise VerificationError(f"Quadratic mode requires a > 0 at piece {idx}")
            beta1 = parse_frac(pc.get("beta1"), f"piece[{idx}].beta1")
            s1 = parse_frac(pc.get("s1"), f"piece[{idx}].s1")
            v1, d1, C1 = cert_quad_lower_bound(beta1, s1, L57, L667)
            del1 = poly_add(poly_scale(t7, d1), poly_scale(t2, eta))
            denom1 = 4 * C1 * (a ** 7)
            term1 = poly_add(
                poly_add(poly_scale(t7, v1), poly_scale(t2, eta * s1)),
                poly_scale(poly_mul(del1, del1), Fraction(-1) / denom1),
            )
            tot = poly_add(poly_add(term1, term2), good)
        else:
            raise VerificationError(f"Unknown cascade mode {mode!r} at piece {idx}")

        bmin = poly_bernstein_min(tot, a, b)
        if worst is None or bmin < worst:
            worst = bmin
        if bmin < claimed_lb:
            raise VerificationError(
                f"Cascade piece {idx} [{a}, {b}] failed: bernstein_min "
                f"{format_fraction_decimal(bmin)} < claimed {format_fraction_decimal(claimed_lb)}"
            )

    if prev_b != Fraction(1, 2):
        raise VerificationError(f"Cascade does not reach 1/2: ended at {prev_b}")

    return worst


# ---------------------------------------------------------------------------
# AST Self-Audit (zero floats, zero float(), zero assert)
# ---------------------------------------------------------------------------

def run_ast_self_audit(script_path):
    with open(script_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=script_path)
    float_lits = 0
    float_calls = 0
    assert_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            float_lits += 1
        elif isinstance(node, ast.Name) and node.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Assert):
            assert_nodes += 1
    if float_lits != 0 or float_calls != 0 or assert_nodes != 0:
        raise VerificationError(
            f"AST audit FAILED: float_lits={float_lits}, float_calls={float_calls}, "
            f"assert_nodes={assert_nodes}"
        )


# ---------------------------------------------------------------------------
# Planted-error negative controls (7/7)
# ---------------------------------------------------------------------------

def run_negative_controls(G7, types, luts, cert, Q57, Q667, D, L57, L667, eta, claimed_lb):
    controls = []

    def expect_reject(name, fn):
        try:
            fn()
        except VerificationError as exc:
            controls.append((name, True, str(exc)))
            return
        controls.append((name, False, "ERROR: corrupted input was ACCEPTED!"))

    # NC1: Corrupt a single integer entry in Q57 (F_{5,7}(1) certificate)
    def nc1():
        L_bad = copy.deepcopy(cert["L57_cholesky"])
        L_bad[0][0] += 100000000
        Q57_bad = unpack_cholesky_to_gram(L_bad, types)
        verify_both_n7_certificates(G7, types, luts, Q57_bad, Q667, D, L57, L667, fail_fast=True)

    # NC2: Corrupt a single integer entry in Q667 (F_{6,6}^{(7)}(1) certificate)
    def nc2():
        L_bad = copy.deepcopy(cert["L667_cholesky"])
        L_bad[0][0] += 100000000
        Q667_bad = unpack_cholesky_to_gram(L_bad, types)
        verify_both_n7_certificates(G7, types, luts, Q57, Q667_bad, D, L57, L667, fail_fast=True)

    # NC3: Bump C_89d claimed bound slightly above certified minimum
    def nc3():
        bumped = claimed_lb + Fraction(1, 10 ** 12)
        verify_cascade(cert["cascade_pieces"], L57, L667, eta, bumped)

    # NC4: Drop one graph from G7 catalog (1043 instead of 1044)
    def nc4():
        verify_n7_completeness(G7[:-1])

    # NC5: Introduce a tiny gap in cascade interval coverage
    def nc5():
        pcs_bad = copy.deepcopy(cert["cascade_pieces"])
        pcs_bad[3]["a"] = [3101, 10000]
        verify_cascade(pcs_bad, L57, L667, eta, claimed_lb)

    # NC6: Invalid convex combination weight beta2 > 1
    def nc6():
        pcs_bad = copy.deepcopy(cert["cascade_pieces"])
        pcs_bad[0]["beta2"] = [101, 100]
        verify_cascade(pcs_bad, L57, L667, eta, claimed_lb)

    # NC7: Negative Goodman multiplier eta < 0 (invalidates dropping Term 1 >= 0)
    def nc7():
        verify_cascade(cert["cascade_pieces"], L57, L667, Fraction(-1, 10 ** 9), claimed_lb)

    expect_reject("NC1_corrupt_L57_cholesky", nc1)
    expect_reject("NC2_corrupt_L667_cholesky", nc2)
    expect_reject("NC3_bumped_C89d_claim", nc3)
    expect_reject("NC4_dropped_G7_graph", nc4)
    expect_reject("NC5_cascade_interval_gap", nc5)
    expect_reject("NC6_invalid_beta_gt_1", nc6)
    expect_reject("NC7_negative_eta", nc7)

    passed = sum(1 for _, ok, _ in controls if ok)
    for name, ok, msg in controls:
        status = "PASS (rejected)" if ok else "FAIL"
        print(f"  [{status}] {name}: {msg}")
    if passed != len(controls):
        raise VerificationError(f"Negative controls failed: {passed}/{len(controls)}")
    return passed, len(controls)


# ---------------------------------------------------------------------------
# Main entrypoint
# ---------------------------------------------------------------------------

def main():
    t_start = time.monotonic_ns()
    script_dir = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(script_dir, "c89d_v2_cert.json.gz")

    print("=== C_89d (K_7 Ramsey Multiplicity) Exact Zero-Float Verifier ===")

    # 1. AST self-audit
    run_ast_self_audit(os.path.abspath(__file__))
    print("[1/5] AST self-audit PASSED (0 float literals, 0 float() calls, 0 asserts).")

    # 2. Load certificate
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = json.load(f)
    if cert.get("format") != "c89d_v2_pure_n7_edge_goodman_cert":
        raise VerificationError("Unexpected certificate format tag")

    D = cert["D"]
    L57_claimed = parse_frac(cert["L57_claimed"], "L57_claimed")
    L667_claimed = parse_frac(cert["L667_claimed"], "L667_claimed")
    eta = parse_frac(cert["eta"], "eta")
    C89d_claimed = parse_frac(cert["C89d_claimed"], "C89d_claimed")

    # 3. Independently generate G7 and all 39 types & flags, verify completeness
    t1 = time.monotonic_ns()
    G7 = gen_unlabeled_graphs(7)
    total_labeled = verify_n7_completeness(G7)
    types = gen_types_and_flags()

    # Check certificate metadata matches our independently generated types/flags
    cert_meta = cert["types_meta"]
    if len(cert_meta) != len(types):
        raise VerificationError(f"Type count mismatch: {len(cert_meta)} != {len(types)}")
    for idx, (cm, tp) in enumerate(zip(cert_meta, types)):
        if (cm["t"], cm["m"], cm["sigma"], cm["nf"], cm["denom"], cm["flags"]) != (
            tp["t"], tp["m"], tp["sigma"], tp["nf"], tp["denom"], tp["flags"]
        ):
            raise VerificationError(f"Type metadata mismatch at type {idx}")

    luts = build_fast_lookup_tables(types)
    t2 = time.monotonic_ns()
    print(
        f"[2/5] Independently generated {len(G7)} graphs on N=7 "
        f"(Burnside sum = {total_labeled} == 2^21) and {len(types)} types in {format_ns_as_sec(t2 - t1)}."
    )

    # 4. Exact integer verification of both N=7 SOS flag algebra certificates
    Q57 = unpack_cholesky_to_gram(cert["L57_cholesky"], types)
    Q667 = unpack_cholesky_to_gram(cert["L667_cholesky"], types)
    exact_57, exact_667 = verify_both_n7_certificates(
        G7, types, luts, Q57, Q667, D, L57_claimed, L667_claimed
    )
    t3 = time.monotonic_ns()
    print(f"[3/5] Exact integer N=7 SOS verification PASSED in {format_ns_as_sec(t3 - t2)}:")
    print(f"      F_{{5,7}}(1)    >= {format_fraction_decimal(exact_57)}  (claimed {L57_claimed})")
    print(f"      F_{{6,6}}^(7)   >= {format_fraction_decimal(exact_667)}  (claimed {L667_claimed})")

    # 5. Exact rational Bernstein cascade verification over [0, 1/2] (and [0, 1] by symmetry)
    exact_c89d = verify_cascade(
        cert["cascade_pieces"], L57_claimed, L667_claimed, eta, C89d_claimed
    )
    t4 = time.monotonic_ns()
    print(
        f"[4/5] Exact rational Bernstein cascade ({len(cert['cascade_pieces'])} pieces covering [0, 1/2]) "
        f"PASSED in {format_ns_as_sec(t4 - t3)}:"
    )
    print(f"      Exact certified LB = {format_fraction_decimal(exact_c89d)}")
    print(f"      Claimed rational   = {C89d_claimed.numerator}/{C89d_claimed.denominator} "
          f"= {format_fraction_decimal(C89d_claimed)}")

    # 6. Planted-error negative controls
    print("[5/5] Running planted-error negative controls:")
    nc_pass, nc_total = run_negative_controls(
        G7, types, luts, cert, Q57, Q667, D, L57_claimed, L667_claimed, eta, C89d_claimed
    )
    t_end = time.monotonic_ns()
    print(f"\nALL CHECKS PASSED ({nc_pass}/{nc_total} negative controls rejected) in {format_ns_as_sec(t_end - t_start)}.")
    print(f"CERTIFIED WORLD-RECORD LOWER BOUND: C_89d >= {C89d_claimed.numerator}/{C89d_claimed.denominator} "
          f"= {format_fraction_decimal(C89d_claimed)}")


if __name__ == "__main__":
    main()
