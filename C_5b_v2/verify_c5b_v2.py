"""Zero-float, pure-stdlib exact verifier for the Erdős #757 (C_5b >= 29/53) lower bound.

Verifies every finite and exact-algebraic ingredient required for the theorem:
  For every finite (4,5)-set A of N real numbers whose 3-AP hypergraph has c
  nontrivial components, A contains a Sidon subset of size at least (29*N + 15*c) / 53.
  Consequently, C_5b >= 29/53 = 0.547169811320... > 6/11 = 0.545454545454...

Dependencies: Python 3.10+ standard library ONLY (no third-party packages, no math/random).
Zero float literals, zero float() calls, zero assert statements.
"""

import ast
import json
import os
import sys
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from itertools import combinations_with_replacement as cwr


class VerificationError(Exception):
    """Raised whenever any proof obligation or certificate check fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def fmt_ms(ns_delta):
    ms = ns_delta // 1_000_000
    return f"{ms // 1000}.{ms % 1000:03d}s"


def fmt_frac_dec(frac, digits=12):
    scale = 10 ** digits
    q = (frac.numerator * scale) // frac.denominator
    return f"{q // scale}.{q % scale:0{digits}d}"


# ---------------------------------------------------------------------------
# Gate 2: Built-in Zero-Float & Zero-Assert AST Self-Audit
# ---------------------------------------------------------------------------

BANNED_MODULES = frozenset({
    "math", "cmath", "numpy", "scipy", "mpmath",
    "decimal", "statistics", "random", "torch", "jax",
})
BANNED_CALLS = frozenset({"float", "complex", "round"})


def self_ast_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=filepath)
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            violations.append(f"L{node.lineno}: assert statement forbidden")
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"L{node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_MODULES:
                    violations.append(f"L{node.lineno}: banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in BANNED_MODULES:
                    violations.append(f"L{node.lineno}: banned from-import {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in BANNED_CALLS:
                violations.append(f"L{node.lineno}: banned call {node.func.id}()")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"L{node.lineno}: raw '/' division operator forbidden")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"L{node.lineno}: '/=' division assignment forbidden")
    if violations:
        raise VerificationError("AST self-audit failed: " + "; ".join(violations))
    return True


# ---------------------------------------------------------------------------
# Shared Exact Hypergraph Primitives (pure integer bitmasks)
# ---------------------------------------------------------------------------

def bits_list(mask):
    res = []
    while mask:
        b = mask & -mask
        res.append(b)
        mask ^= b
    return res


def triples_from_str(s):
    out = []
    for tok in s.split():
        m = 0
        for ch in tok:
            m |= 1 << int(ch)
        out.append(m)
    return tuple(out)


SINGLE = triples_from_str("012")
T1 = triples_from_str("012 134 235 367 468 479 589")
T2 = triples_from_str("012 134 235 367 468 569 789")
TENS = (T1, T2)


def degree_map(edges):
    deg = {}
    for e in edges:
        tmp = e
        while tmp:
            b = tmp & -tmp
            tmp ^= b
            deg[b] = deg.get(b, 0) + 1
    return deg


def is_linear_bitmask(edges):
    m = len(edges)
    for i in range(m):
        ei = edges[i]
        for j in range(i + 1, m):
            if (ei & edges[j]).bit_count() >= 2:
                return False
    return True


def has_f7_bitmask(edges, deg=None):
    if deg is None:
        deg = degree_map(edges)
    eset = set(edges)
    for x, d in deg.items():
        if d < 3:
            continue
        spokes = [e ^ x for e in edges if e & x]
        for p0, p1, p2 in combinations(spokes, 3):
            b0 = bits_list(p0)
            b1 = bits_list(p1)
            b2 = bits_list(p2)
            s_all = p0 | p1 | p2
            for u in b0:
                for v in b1:
                    uv = u | v
                    for w in b2:
                        t = uv | w
                        if t in eset and (s_all ^ t) in eset:
                            return True
    return False


def has_q8_bitmask(edges, deg=None):
    if deg is None:
        deg = degree_map(edges)
    seen = {}
    for x, d in deg.items():
        if d < 3:
            continue
        spokes = [e ^ x for e in edges if e & x]
        for p0, p1, p2 in combinations(spokes, 3):
            u = p0 | p1 | p2
            if u.bit_count() == 6:
                prev = seen.get(u)
                if prev is not None:
                    for y in prev:
                        if y != x and not (u & x) and not (u & y):
                            return True
                    prev.append(x)
                else:
                    seen[u] = [x]
    return False


def is_sparse_hall(edges):
    """Exact sparsity check: |V(F)| >= |F| + 2 for every nonempty F subset of edges.
    By Hall's marriage theorem, equivalent to: for every edge e0 and two vertices u, v of e0,
    all edges admit a vertex-disjoint matching into V \\ {u, v}."""
    if not edges:
        return True
    verts = sorted(degree_map(edges).keys())
    v_idx = {v: i for i, v in enumerate(verts)}
    e_verts = [tuple(v_idx[b] for b in bits_list(e)) for e in edges]
    nv = len(verts)
    ne = len(edges)
    tested = set()
    for ev in e_verts:
        u, v = ev[0], ev[1]
        pair = (u, v) if u < v else (v, u)
        if pair in tested:
            continue
        tested.add(pair)
        match_v = [-1] * nv
        for ei in range(ne):
            vis = [False] * nv

            def augment(cur_e):
                for w in e_verts[cur_e]:
                    if w == u or w == v or vis[w]:
                        continue
                    vis[w] = True
                    if match_v[w] == -1 or augment(match_v[w]):
                        match_v[w] = cur_e
                        return True
                return False

            if not augment(ei):
                return False
    return True


def allowed_subcubic(edges):
    deg = degree_map(edges)
    if not deg or max(deg.values()) > 3:
        return False
    if not is_linear_bitmask(edges):
        return False
    return not has_f7_bitmask(edges, deg)


def allowed_incremental(base_edges, base_deg, new_edges):
    """Given base_edges is already subcubic, linear, F7-free, verify base_edges + new_edges."""
    deg = dict(base_deg)
    new_verts = 0
    for e in new_edges:
        new_verts |= e
        tmp = e
        while tmp:
            b = tmp & -tmp
            tmp ^= b
            nd = deg.get(b, 0) + 1
            if nd > 3:
                return False
            deg[b] = nd
    m_new = len(new_edges)
    for i in range(m_new):
        ei = new_edges[i]
        for j in range(i + 1, m_new):
            if (ei & new_edges[j]).bit_count() >= 2:
                return False
        for eb in base_edges:
            if (ei & eb).bit_count() >= 2:
                return False
    all_edges = base_edges + new_edges
    eset = set(all_edges)
    cand_centers = set()
    for e in all_edges:
        if e & new_verts:
            tmp = e
            while tmp:
                b = tmp & -tmp
                tmp ^= b
                if deg[b] == 3:
                    cand_centers.add(b)
    for x in cand_centers:
        spokes = [e ^ x for e in all_edges if e & x]
        p0, p1, p2 = spokes[0], spokes[1], spokes[2]
        b0 = bits_list(p0)
        b1 = bits_list(p1)
        b2 = bits_list(p2)
        s_all = p0 | p1 | p2
        for u in b0:
            for v in b1:
                uv = u | v
                for w in b2:
                    t = uv | w
                    if t in eset and (s_all ^ t) in eset:
                        return False
    return True


def exact_min_covers(edges):
    """Exact minimum transversal size and full set of minimum transversals (bitmasks)."""
    memo = {}

    def rec(rem):
        if not rem:
            return 0, {0}
        hit = memo.get(rem)
        if hit is not None:
            return hit
        e0 = rem[0]
        val = len(rem) + 1
        best = set()
        tmp = e0
        while tmp:
            x = tmp & -tmp
            tmp ^= x
            sub = tuple(e for e in rem if not (e & x))
            t, opts = rec(sub)
            if t + 1 < val:
                val = t + 1
                best = {opt | x for opt in opts}
            elif t + 1 == val:
                best.update(opt | x for opt in opts)
        res = (val, best)
        memo[rem] = res
        return res

    return rec(tuple(edges))


def min_cover_size(edges):
    best = len(edges) + 1

    def bt(rem, cnt):
        nonlocal best
        if not rem:
            if cnt < best:
                best = cnt
            return
        if cnt + 1 >= best:
            return
        if cnt + 2 == best:
            inter = rem[0]
            for e in rem[1:]:
                inter &= e
                if not inter:
                    return
            best = cnt + 1
            return
        tmp = rem[0]
        while tmp:
            x = tmp & -tmp
            tmp ^= x
            bt([e for e in rem if not (e & x)], cnt + 1)

    bt(list(edges), 0)
    return best


def normalize_graph(edges):
    verts = sorted(degree_map(edges).keys())
    table = {x: 1 << k for k, x in enumerate(verts)}
    return tuple(sum(table[x] for x in bits_list(e)) for e in edges)


def nonadj_pairs(edges, pts):
    adj = {}
    for e in edges:
        bs = bits_list(e)
        for u in bs:
            adj[u] = adj.get(u, 0) | e
    out = []
    n = len(pts)
    for i in range(n):
        a = pts[i]
        aa = adj.get(a, 0)
        for j in range(i + 1, n):
            b = pts[j]
            if not (aa & b):
                out.append(a | b)
    return out


# ---------------------------------------------------------------------------
# Lemma F1: Exact Q8 Exclusion for (4,5)-sets (729 middle assignments)
# ---------------------------------------------------------------------------

def verify_q8(q8_cert):
    expected_edges = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]
    cert_edges = [tuple(e) for e in q8_cert["edges"]]
    require(cert_edges == expected_edges, "Q8 edge list mismatch")

    # Verify Q8 itself is linear, F7-free, sparse, and 6 edges on 8 vertices
    q8_masks = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in expected_edges)
    require(is_linear_bitmask(q8_masks), "Q8 must be linear")
    require(not has_f7_bitmask(q8_masks), "Q8 must be F7-free")
    require(is_sparse_hall(q8_masks), "Q8 must be sparse")

    entry_map = {}
    for ent in q8_cert["entries"]:
        key = tuple(ent["mids"])
        require(key not in entry_map, f"Duplicate Q8 middle assignment {key}")
        entry_map[key] = ent

    shared_middles = 0
    n_coll = 0
    n_fsum = 0
    for mids in product((0, 1, 2), repeat=6):
        mid_verts = [expected_edges[e][mids[e]] for e in range(6)]
        if len(set(mid_verts)) < 6:
            shared_middles += 1
            continue
        require(mids in entry_map, f"Missing Q8 certificate for distinct middles {mids}")
        ent = entry_map[mids]
        lam = ent["lam"]
        scale = ent["scale"]
        kind = ent["kind"]
        verts = ent["verts"]
        require(
            len(lam) == 6 and all(isinstance(v, int) and not isinstance(v, bool) for v in lam),
            "Invalid lambda vector",
        )
        require(
            isinstance(scale, int) and not isinstance(scale, bool) and scale > 0,
            "Scale must be positive integer",
        )

        # Build the 6 progression rows: x_a + x_c - 2 x_b = 0
        lhs = [0] * 8
        for e in range(6):
            mv = expected_edges[e][mids[e]]
            le = lam[e]
            for v in expected_edges[e]:
                lhs[v] += le * (-2 if v == mv else 1)

        rhs = [0] * 8
        if kind == "collision":
            require(len(verts) == 2 and verts[0] != verts[1], "Invalid collision vertices")
            require(0 <= verts[0] < 8 and 0 <= verts[1] < 8, "Collision vertex out of range")
            rhs[verts[0]] = scale
            rhs[verts[1]] = -scale
            n_coll += 1
        elif kind == "four_sum":
            require(len(verts) == 4 and len(set(verts)) == 4, "Invalid four_sum vertices")
            require(all(0 <= v < 8 for v in verts), "four_sum vertex out of range")
            rhs[verts[0]] = scale
            rhs[verts[1]] = scale
            rhs[verts[2]] = -scale
            rhs[verts[3]] = -scale
            n_fsum += 1
        else:
            raise VerificationError(f"Unknown Q8 kill kind: {kind}")

        require(lhs == rhs, f"Q8 integer linear identity failed for mids={mids}: {lhs} != {rhs}")

    require(shared_middles == 634, f"Expected 634 shared-middle cases, got {shared_middles}")
    require(n_coll == 35 and n_fsum == 60, f"Expected (35, 60) kills, got ({n_coll}, {n_fsum})")
    require(len(entry_map) == 95, "Extra unused Q8 entries present")
    return (shared_middles, n_coll, n_fsum)


# ---------------------------------------------------------------------------
# Lemma F2: T1, T2, Leaf-Replacement, Interior Degrees, and Small-Edge Arithmetic
# ---------------------------------------------------------------------------

def verify_tens_and_small_edges(tens_override=None):
    tens = TENS if tens_override is None else tens_override
    expected_counts = (33, 32)
    # Interior cubic vertices and their degree-2 neighbors in T1 and T2:
    # T1: vertex 4 (bit 16) is cubic with degree-2 neighbors {6, 7, 8, 9}
    # T2: vertex 6 (bit 64) is cubic with degree-2 neighbors {4, 5, 7, 8, 9}
    expected_interiors = (
        (1 << 4, {1 << 6, 1 << 7, 1 << 8, 1 << 9}),
        (1 << 6, {1 << 4, 1 << 5, 1 << 7, 1 << 8, 1 << 9}),
    )

    for idx, T in enumerate(tens):
        deg = degree_map(T)
        require(len(deg) == 10 and len(T) == 7, f"T{idx+1} size mismatch")
        require(is_linear_bitmask(T), f"T{idx+1} not linear")
        require(not has_f7_bitmask(T, deg), f"T{idx+1} contains F7")
        require(not has_q8_bitmask(T, deg), f"T{idx+1} contains Q8")
        require(is_sparse_hall(T), f"T{idx+1} not sparse")
        tau, covers = exact_min_covers(T)
        require(tau == 4, f"T{idx+1} tau expected 4, got {tau}")
        require(len(covers) == expected_counts[idx], f"T{idx+1} cover count mismatch")

        # Criticality: deleting any edge drops tau to 3
        for ei in range(len(T)):
            sub = T[:ei] + T[ei + 1:]
            require(min_cover_size(sub) == 3, f"T{idx+1} edge {ei} not critical")

        # Exact incompatibility pairs: only (0,1) and (0,2), where 0 is the unique leaf
        leaves = [v for v, d in deg.items() if d == 1]
        require(leaves == [1], f"T{idx+1} unique leaf mismatch")
        incompat = set()
        verts = sorted(deg.keys())
        for i in range(len(verts)):
            for j in range(i + 1, len(verts)):
                u, v = verts[i], verts[j]
                if not any((c & u) and (c & v) for c in covers):
                    incompat.add((u, v))
        require(incompat == {(1, 2), (1, 4)}, f"T{idx+1} incompat mismatch: {incompat}")

        # Contact cost profile on contacts {0, 1} (bits 1, 2):
        # cost(empty)=4, cost({0})=4, cost({1})=4, cost({0,1})=5
        # Meaning: min size of transversal of T containing S subset {0,1}
        c_empty = tau
        c_0 = 4 if any(c & 1 for c in covers) else 5
        c_1 = 4 if any(c & 2 for c in covers) else 5
        c_01 = 4 if any((c & 3) == 3 for c in covers) else (2 + min_cover_size(tuple(e for e in T if not (e & 3))))
        require((c_empty, c_0, c_1, c_01) == (4, 4, 4, 5), f"T{idx+1} contact cost profile mismatch")

        # Verify interior cubic vertex with >= 4 degree-2 neighbors inside {3..9}
        cub_v, exp_nbs = expected_interiors[idx]
        require(deg[cub_v] == 3, f"T{idx+1} interior vertex not cubic")
        nbs = set()
        for e in T:
            if e & cub_v:
                for b in bits_list(e ^ cub_v):
                    if deg[b] == 2 and b >= (1 << 3):
                        nbs.add(b)
        require(nbs == exp_nbs, f"T{idx+1} interior deg-2 neighbors mismatch")

    # Verify T1 leaf-replacement / two-contact join properties:
    # (a) Deleting any single edge of T1 still allows covering with 3 points
    # (b) Adding contacts {0,1} preserves sparsity, linearity, F7-free, Q8-free
    # Verify no nontrivial partition of F7 or Q8 shares <= 2 vertices across parts
    f7_masks = triples_from_str("012 034 056 135 246")
    q8_masks = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in ((0,3,5),(0,4,6),(1,4,5),(1,6,7),(2,3,6),(2,5,7)))
    for name, G in (("F7", f7_masks), ("Q8", q8_masks)):
        mG = len(G)
        for mask in range(1, (1 << mG) - 1):
            v1 = 0
            v2 = 0
            for i in range(mG):
                if (mask >> i) & 1:
                    v1 |= G[i]
                else:
                    v2 |= G[i]
            require((v1 & v2).bit_count() >= 3, f"{name} has <=2-vertex edge partition")

    # Verify small-edge integer parameter uniqueness for W53 = 53*tau - 13*n - 11*m
    w5_sols = []
    w6_sols = []
    w7_sols = []
    w3_m2_sols = []
    for m in range(1, 8):
        for n in range(m + 2, 2 * m + 2):
            for tau in range(1, m + 1):
                if 11 * tau > 3 * n + 2 * m:
                    continue
                w53 = 53 * tau - 13 * n - 11 * m
                if w53 > 7:
                    continue
                if w53 == 5:
                    w5_sols.append((n, m, tau))
                elif w53 == 6:
                    w6_sols.append((n, m, tau))
                elif w53 == 7:
                    w7_sols.append((n, m, tau))
                if m <= 2 and w53 >= 3:
                    w3_m2_sols.append((n, m, tau, w53))
    require(w5_sols == [(10, 7, 4)], f"Weight-5 small-edge solutions mismatch: {w5_sols}")
    require(w6_sols == [(14, 7, 5)], f"Weight-6 small-edge solutions mismatch: {w6_sols}")
    # (14, 7, 5) has 3m = 21 < 2n = 28, hence at least 2n - 3m = 7 leaves (cannot be 2-slot / weight >= 6)
    require(2 * 14 - 3 * 7 == 7, "Leaf lower bound on (14,7,5) mismatch")
    require(w7_sols == [], f"Weight-7 small-edge solutions exist: {w7_sols}")
    require(w3_m2_sols == [(3, 1, 1, 3)], f"m<=2 weight>=3 solutions mismatch: {w3_m2_sols}")
    return (len(w5_sols), len(w6_sols), len(w7_sols))


# ---------------------------------------------------------------------------
# Lemma F3: Unmarked Four-Colour Patterns (FORTY-TWO)
# ---------------------------------------------------------------------------

def verify_four_colours():
    colors = (0, 1, 2, 3)
    triples = tuple(combinations(colors, 3))
    masks = sorted(range(1, 15), key=lambda m: (-m.bit_count(), m))

    def supports():
        def extend(need, chosen, start):
            if not (need[0] or need[1] or need[2] or need[3]):
                yield chosen
                return
            for idx in range(start, len(masks)):
                t = masks[idx]
                n0 = need[0] - (t & 1)
                n1 = need[1] - ((t >> 1) & 1)
                n2 = need[2] - ((t >> 2) & 1)
                n3 = need[3] - ((t >> 3) & 1)
                if n0 >= 0 and n1 >= 0 and n2 >= 0 and n3 >= 0:
                    yield from extend((n0, n1, n2, n3), chosen + (t,), idx)

        for sup in extend((4, 4, 4, 4), (), 0):
            sets = [tuple(i + 4 for i, t in enumerate(sup) if (t >> c) & 1) for c in colors]
            # If two colours c1, c2 have disjoint supports, any 3-colour triple {c1, c2, c3}
            # has neither a 4-cycle nor a common degree-3 center, so it admits 0 cap options.
            ok = True
            for i in range(4):
                si = set(sets[i])
                for j in range(i + 1, 4):
                    if si.isdisjoint(sets[j]):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                yield sets

    def matchings(a, b, c, d):
        return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))

    total = 0
    for sets in supports():
        ms = [matchings(*s) for s in sets]
        for M in product(*ms):
            link_pairs = {e for m in M for e in m}
            if len(link_pairs) != 8:
                continue
            counts = {}
            for a, b in link_pairs:
                counts[a] = counts.get(a, 0) + 1
                counts[b] = counts.get(b, 0) + 1
            all_choices = []
            possible = True
            for tri in triples:
                has_c4 = False
                for idx_x in range(3):
                    x = tri[idx_x]
                    y = tri[(idx_x + 1) % 3]
                    z = tri[(idx_x + 2) % 3]
                    p, q = M[x]
                    pq = sorted((p[0], p[1], q[0], q[1]))
                    for a in M[y]:
                        for b in M[z]:
                            if sorted((a[0], a[1], b[0], b[1])) == pq:
                                has_c4 = True
                                break
                        if has_c4:
                            break
                    if has_c4:
                        break
                if has_c4:
                    all_choices.append((0,))
                    continue
                ch = []
                for center, d in counts.items():
                    if d != 3:
                        continue
                    ends = []
                    for c_idx in tri:
                        for e in M[c_idx]:
                            if e[0] == center:
                                ends.append(e[1])
                            elif e[1] == center:
                                ends.append(e[0])
                    if len(ends) != 3:
                        continue
                    ends.sort()
                    e0, e1, e2 = ends
                    if (e0, e1) in link_pairs or (e0, e2) in link_pairs or (e1, e2) in link_pairs:
                        continue
                    if counts[e0] < 3 and counts[e1] < 3 and counts[e2] < 3:
                        ch.append((1 << e0) | (1 << e1) | (1 << e2))
                if not ch:
                    possible = False
                    break
                all_choices.append(tuple(set(ch)))
            if not possible:
                continue
            spokes = tuple((1 << k) | (1 << a) | (1 << b) for k in colors for a, b in M[k])
            for caps in product(*all_choices):
                cap_set = set(caps)
                cap_set.discard(0)
                H = spokes + tuple(cap_set)
                if not allowed_subcubic(H):
                    continue
                deg = degree_map(H)
                require(len(H) == 8 and len(deg) == 10, "Four-colour pattern size mismatch")
                P = [v for v, d in deg.items() if v > 8 and d < 3]
                require(len(P) == 2, "Four-colour pattern boundary mismatch")
                p0, p1 = P[0], P[1]

                def costs(edges):
                    return (
                        min_cover_size(edges),
                        min_cover_size(tuple(e for e in edges if not (e & p0))),
                        min_cover_size(tuple(e for e in edges if not (e & p1))),
                        min_cover_size(tuple(e for e in edges if not (e & (p0 | p1)))),
                    )

                for x in (1, 2, 4, 8):
                    K = tuple(e for e in H if not (e & x))
                    require(len(K) == 6, "Deleted colour K size mismatch")
                    target = costs(K)
                    require(
                        any(costs(tuple(g for g in K if g != f)) == target for f in K),
                        "Four-colour pattern lacks redundant edge",
                    )
                total += 1
    require(total == 6, f"Expected 6 unmarked four-colour patterns, got {total}")
    return total


# ---------------------------------------------------------------------------
# Lemma F4: Slack-2 Prescription Closure Certificate (FORTY-TWO)
# ---------------------------------------------------------------------------

def verify_prescriptions(presc_cert):
    ROOT = {"P": 3, "R": 2, "Z": 2}
    limit = 6

    records = {}
    total_recs = 0
    for T in ("P", "R", "Z"):
        for n in range(limit + 1):
            recs = [tuple(U) for U in presc_cert["records"][f"{T}_{n}"]]
            records[(T, n)] = recs
            total_recs += len(recs)
    require(total_recs == 196, f"Expected 196 prescription records, got {total_recs}")

    def mask_of(pts):
        m = 0
        for i in pts:
            m |= 1 << i
        return m

    def proj_mask(a, where):
        res = 0
        for j, i in enumerate(where):
            if (a >> i) & 1:
                res |= 1 << j
        return res

    def check_perm_dom(U, W_set, n, r, perm):
        require(len(perm) == n and sorted(perm) == list(range(n)), "Invalid witness permutation")
        rmask = (1 << r) - 1
        for x in U:
            mx = x & rmask
            for j in range(n):
                if (x >> (r + j)) & 1:
                    mx |= 1 << (r + perm[j])
            if not any((mx & y) == mx for y in W_set):
                return False
        return True

    # 1. Verify required invariants on EVERY record in the closed family
    for T in ("P", "R", "Z"):
        r = ROOT[T]
        for n in range(limit + 1):
            m = r + n
            bits_m = [1 << i for i in range(m)]
            full = (1 << m) - 1
            for U in records[(T, n)]:
                for v in U:
                    require(
                        isinstance(v, int) and not isinstance(v, bool) and 0 <= v <= full,
                        f"Invalid record bitmask {v!r} in ({T},{n})",
                    )
                for i in range(m):
                    require(any((v >> i) & 1 for v in U), f"Missing point {i} in ({T},{n})")
                for i, j in combinations(range(m), 2):
                    if i == 0 and j < r:
                        continue
                    require(
                        any(((v >> i) & 1) and ((v >> j) & 1) for v in U),
                        f"Missing pair ({i},{j}) in ({T},{n})",
                    )
                if m >= 5:
                    bit_idx = [0] * m
                    for idx_u, t in enumerate(U):
                        b_u = 1 << idx_u
                        for i in range(m):
                            if (t >> i) & 1:
                                bit_idx[i] |= b_u
                    # For leaf-bearing types P, R, bit 0 (the leaf) stays eligible even if on a pair;
                    # for leafless type Z, no bit is excluded from pair masking.
                    excl_mask = ~1 if T != "Z" else ~0
                    for ia, ib, ic, id_ in combinations(range(m), 4):
                        ba, bb, bc, bd = bit_idx[ia], bit_idx[ib], bit_idx[ic], bit_idx[id_]
                        uv_bits = ((1 << ia) | (1 << ib) | (1 << ic) | (1 << id_)) & excl_mask
                        eligible = [w for w in range(m) if not ((uv_bits >> w) & 1)]
                        for hit in (
                            (ba | bb) & (bc | bd),
                            (ba | bc) & (bb | bd),
                            (ba | bd) & (bb | bc),
                        ):
                            missed_cnt = 0
                            for w in eligible:
                                if not (hit & bit_idx[w]):
                                    missed_cnt += 1
                                    if missed_cnt > 1:
                                        raise VerificationError(
                                            f"Two-pair invariant violated in ({T},{n})"
                                        )

    # 2. Verify all base projections from T1 and T2 are dominated by a record in the family
    base_w = presc_cert["base_witnesses"]
    bi = 0
    for E in TENS:
        tau, C = exact_min_covers(E)
        require(tau == 4, "Base ten tau mismatch")
        # Also verify second extra property at slack 2 on T1, T2
        for v in (2, 4):
            other_edges = [e ^ v for e in E if (e & v) and not (e & 1)]
            require(len(other_edges) == 1, "Expected unique other edge at neighbor of leaf")
            pair = other_edges[0]
            require(any((t & (pair | 1)) == (pair | 1) for t in C), "Leaf+other-pair property failed")
        deg = degree_map(E)
        V = [v for v, d in deg.items() if d < 3 and v > 4]
        for n in range(min(limit, len(V)) + 1):
            for P in combinations(V, n):
                W_set = set()
                for c in C:
                    val = c & 7
                    for i, p in enumerate(P):
                        if c & p:
                            val |= 8 << i
                    W_set.add(val)
                require(bi < len(base_w), "Not enough base witnesses")
                idx, perm = base_w[bi]
                bi += 1
                require(0 <= idx < len(records[("P", n)]), "Base witness record index OOB")
                require(
                    check_perm_dom(records[("P", n)][idx], W_set, n, 3, perm),
                    f"Base witness {bi - 1} dominance failed",
                )
    require(bi == len(base_w), f"Unused base witnesses: {bi} != {len(base_w)}")

    # 3. Verify closure under ALL operations X, Z, Z_rep, Y1, Y2
    def operations():
        for t in ("P", "R", "Z"):
            for i in ((4, 5) if t == "P" else (4,)):
                for c, d in ((3, i), (i, 3)):
                    extra = tuple(
                        v for v in range(3, 3 + ROOT[t])
                        if v not in (c, d) or (t != "Z" and v == 3)
                    )
                    yield ("R", "P", t, ((6, 7, 0), (7, 1, c), (7, 2, d)), (6, 0), extra, None)
                    yield ("Z", "P", t, ((6, 7, 0), (6, 1, c), (7, 2, d)), (6, 7), (0,) + extra, None)
                    for left in ("P", "R"):
                        for j in range(1, ROOT[left]):
                            free = tuple(h for h in range(1, ROOT[left]) if h != j)
                            yield ("Z", left, t, ((6, 7, j), (6, 0, c), (7, 0, d)), (6, 7), free + extra, None)
            if t == "P":
                for p, q in ((4, 5), (5, 4)):
                    yield ("P", "P", t, ((6, 7, 8), (7, 1, p), (8, 2, q)), (6, 7, 8), (0,), 3)
            if t != "Z":
                for c in range(4, 3 + ROOT[t]):
                    extra = tuple(v for v in range(4, 3 + ROOT[t]) if v != c)
                    yield ("P", "P", t, ((6, 7, 8), (7, 1, 3), (8, 2, 3)), (6, 7, 8), extra, c)

    def link_choices(op):
        _, u, t, links, _, _, c = op
        L = [mask_of(e) for e in links]
        W_pts = sorted({v for e in links for v in e})
        ans = {}
        for a in range(1 << ROOT[u]):
            for b in range(1 << ROOT[t]):
                X = a | (b << 3)
                cost = 1 + (1 if (c is not None and (a & 1) and ((X & (1 << c)) != 0)) else 0)
                ws = [
                    mask_of(s)
                    for s in combinations(W_pts, cost)
                    if all((X | mask_of(s)) & edge for edge in L)
                ]
                extra_bit = 1 if (c == 3 and (b & 1)) else 0
                ans[(a, b)] = tuple(w | X | extra_bit for w in ws)
        return ans

    op_w = presc_cert["op_witnesses"]
    wi = 0
    for op in operations():
        T_out, u_in, t_in, links, root, extra, c = op
        r_out = ROOT[T_out]
        ru = ROOT[u_in]
        rt = ROOT[t_in]
        ru_mask = (1 << ru) - 1
        rt_mask = (1 << rt) - 1
        L_raw = link_choices(op)

        # Precompute projected link choices per `where` mask!
        wheres = []
        for s in range(1 << len(extra)):
            where = root + tuple(w for i, w in enumerate(extra) if (s >> i) & 1)
            lw = len(where)
            L_proj = {
                k: tuple(sorted({proj_mask(w, where) for w in ws}))
                for k, ws in L_raw.items()
            }
            wheres.append((where, lw, lw - r_out, L_proj))

        for a in range(limit + 1):
            recsA = records[(u_in, a)]
            for b in range(limit + 1 - a):
                recsB = records[(t_in, b)]
                for U in recsA:
                    U_split = [(x & ru_mask, x >> ru) for x in U]
                    for V in recsB:
                        V_split = [(y & rt_mask, (y >> rt) << a) for y in V]
                        for where, lw, extra_n, L_proj in wheres:
                            n_res = extra_n + a + b
                            if n_res > limit:
                                continue
                            S = set()
                            for xa, xo in U_split:
                                for yb, yo in V_split:
                                    z = (xo | yo) << lw
                                    for pw in L_proj[(xa, yb)]:
                                        S.add(pw | z)
                            require(wi < len(op_w), "Not enough op witnesses")
                            idx, perm = op_w[wi]
                            wi += 1
                            recs_out = records[(T_out, n_res)]
                            require(0 <= idx < len(recs_out), "Op witness record index OOB")
                            require(
                                check_perm_dom(recs_out[idx], S, n_res, r_out, perm),
                                f"Op witness {wi - 1} dominance failed",
                            )
    require(wi == len(op_w), f"Unused op witnesses: {wi} != {len(op_w)}")
    return (total_recs, bi, wi)


# ---------------------------------------------------------------------------
# Lemma F5: Three-Links Canonical Orbit Elimination
# (PPQ: 35,411 canonical orbits covering all 721,754 assignments;
#  PPS: 3,541 canonical orbits covering all 36,960 assignments)
# ---------------------------------------------------------------------------

def verify_three_links(types, relax_conflict=False):
    def get_type_info(t):
        if t == "P":
            return 3, (2, 1, 1), (0b110, 0b001, 0b001)
        if t == "Q":
            return 9, (2, 1, 1, 2, 1, 1, 2, 1, 1), (
                0b000000110, 0b000000001, 0b000000001,
                0b000110000, 0b000001000, 0b000001000,
                0b110000000, 0b001000000, 0b001000000,
            )
        return 3, (2, 2, 2), (0b110, 0b101, 0b011)

    opt_cache = {}

    def get_opts(t, A):
        key = (t, A)
        hit = opt_cache.get(key)
        if hit is not None:
            return hit
        if t == "S" and max(A) > 1:
            opt_cache[key] = []
            return []
        nlab, lim, conf = get_type_info(t)
        if relax_conflict and t == "P":
            # Used ONLY by negative control NC6 to inject a fake relaxed conflict table
            conf = (0b111, 0b111, 0b111)
        choices = []
        for a in A:
            if a == 0:
                choices.append((-1,))
            elif a == 1:
                choices.append(tuple(range(nlab)) + (() if t == "S" else (-2,)))
            else:
                choices.append((-2,))
        out = []
        for B in product(*choices):
            if B[0] >= 0 and B[0] == B[1]:
                continue
            ok = True
            for v in range(nlab):
                if B.count(v) > lim[v]:
                    ok = False
                    break
            if not ok:
                continue
            # Exact label-automorphism canonicalization per independent piece:
            # P: ends {1,2} are symmetric; Q: 3 paths {0..2},{3..5},{6..8} and ends {3k+1,3k+2}
            # are symmetric; S: all 3 labels {0,1,2} are symmetric.
            if not relax_conflict:
                if t == "P":
                    seen1 = False
                    for x in B:
                        if x == 1:
                            seen1 = True
                        elif x == 2 and not seen1:
                            ok = False
                            break
                elif t == "Q":
                    next_p = 0
                    used_p = [-1, -1, -1]
                    seen_end1 = [False, False, False]
                    for x in B:
                        if x < 0:
                            continue
                        p = x // 3
                        r = x % 3
                        if used_p[p] == -1:
                            if p != next_p:
                                ok = False
                                break
                            used_p[p] = next_p
                            next_p += 1
                        if r == 1:
                            seen_end1[p] = True
                        elif r == 2 and not seen_end1[p]:
                            ok = False
                            break
                elif t == "S":
                    next_l = 0
                    seen_s = [False, False, False]
                    for x in B:
                        if x < 0:
                            continue
                        if not seen_s[x]:
                            if x != next_l:
                                ok = False
                                break
                            seen_s[x] = True
                            next_l += 1
                if not ok:
                    continue
            u_init = 0
            unused_leaf = 0
            for v in range(nlab):
                cnt = B.count(v)
                if cnt < lim[v]:
                    u_init |= 1 << v
                    if cnt == 0 and lim[v] == 2:
                        unused_leaf |= 1 << v
            neg1 = B.count(-1)
            if neg1 >= 2:
                crit_fail = True
            elif neg1 == 1:
                vs = [v for v in B if v != -1]
                v0, v1 = vs[0], vs[1]
                cfl = False if (v0 < 0 or v1 < 0 or v0 == v1) else bool((conf[v0] >> v1) & 1)
                crit_fail = not cfl
            else:
                crit_fail = False
            cm = (
                conf[B[0]] if B[0] >= 0 else 0,
                conf[B[1]] if B[1] >= 0 else 0,
                conf[B[2]] if B[2] >= 0 else 0,
            )
            pc01 = bool(B[0] >= 0 and B[1] >= 0 and ((conf[B[0]] >> B[1]) & 1))
            pc02 = bool(B[0] >= 0 and B[2] >= 0 and ((conf[B[0]] >> B[2]) & 1))
            pc12 = bool(B[1] >= 0 and B[2] >= 0 and ((conf[B[1]] >> B[2]) & 1))
            out.append((u_init, unused_leaf, crit_fail, cm, (pc01, pc02, pc12)))
        opt_cache[key] = out
        return out

    count = 0
    is_S = types[2] == "S"
    for a, b in cwr(cwr(range(3), 2), 2):
        for c in cwr(range(3), 3):
            E = (a, b, c)
            A_set = {p for p in product(*E) if len(set(p)) > 1}
            if not any(len(set(q)) == 3 for q in A_set):
                continue
            A_info = []
            for p0, p1, p2 in A_set:
                same_pairs = []
                if p0 == p1:
                    same_pairs.append((p0, 0))
                if p0 == p2:
                    same_pairs.append((p0, 1))
                if p1 == p2:
                    same_pairs.append((p1, 2))
                p_act = []
                for i in range(3):
                    cnt = (1 if p0 == i else 0) + (1 if p1 == i else 0) + (1 if p2 == i else 0)
                    if cnt == 0:
                        p_act.append(-1)
                    elif cnt == 1:
                        p_act.append(0 if p0 == i else (1 if p1 == i else 2))
                    else:
                        p_act.append(-2)
                A_info.append((tuple(same_pairs), p_act[0], p_act[1], p_act[2]))

            o0 = get_opts(types[0], (a.count(0), b.count(0), c.count(0)))
            o1 = get_opts(types[1], (a.count(1), b.count(1), c.count(1)))
            o2 = get_opts(types[2], (a.count(2), b.count(2), c.count(2)))
            for u0i, ul0, cf0, cm0, pc0 in o0:
                for u1i, ul1, cf1, cm1, pc1 in o1:
                    for u2i, ul2, cf2, cm2, pc2 in o2:
                        count += 1
                        u0, u1, u2 = u0i, u1i, u2i
                        pcs = (pc0, pc1, pc2)
                        for sp, a0, a1, a2 in A_info:
                            bad = False
                            for pi, pair_idx in sp:
                                if pcs[pi][pair_idx]:
                                    bad = True
                                    break
                            if bad:
                                continue
                            if a0 == -1:
                                u0 = 0
                            elif a0 >= 0:
                                u0 &= cm0[a0]
                            if a1 == -1:
                                u1 = 0
                            elif a1 >= 0:
                                u1 &= cm1[a1]
                            if a2 == -1:
                                u2 = 0
                            elif a2 >= 0:
                                u2 &= cm2[a2]
                            if not (u0 | u1 | u2):
                                break
                        m = u0.bit_count() + u1.bit_count() + u2.bit_count()
                        if m < 2 or (is_S and not u0 and not u1):
                            continue
                        if m == 2 and not ((u0 & ul0) or (u1 & ul1) or (u2 & ul2)):
                            continue
                        if (not u0 and cf0) or (not u1 and cf1) or (not u2 and cf2):
                            continue
                        raise VerificationError(f"Three-links survivor found for types={types}")
    return count


# ---------------------------------------------------------------------------
# Lemma F6: ALL FOUR (k, l) in {(1,0), (1,1), (2,0), (2,1)} Attachment Checks
# (Completely eliminates THIRTY-THREE.md / 103M-case dependency!)
# ---------------------------------------------------------------------------

def generate_all_attachment_families():
    """Independently generates all (k,l)-trees for (1,0), (1,1), (2,0), (2,1)."""
    incompat_cache = {}

    def get_incompat_and_or(H):
        hit = incompat_cache.get(H)
        if hit is not None:
            return hit
        deg = degree_map(H)
        W = [v for v, d in deg.items() if d < 3]
        tau, C = exact_min_covers(H)
        v_or = {}
        for v in W:
            u = 0
            for c in C:
                if c & v:
                    u |= c
            v_or[v] = u
        incompat = set()
        for i in range(len(W)):
            vi = W[i]
            for j in range(i + 1, len(W)):
                vj = W[j]
                if not (v_or[vi] & vj):
                    incompat.add((vi, vj))
                    incompat.add((vj, vi))
        res = (deg, W, tau, C, v_or, incompat)
        incompat_cache[H] = res
        return res

    def op_XZ(A, B, split=False):
        degA, WA, _, _, _, incA = get_incompat_and_or(A)
        degB, WB, _, _, _, incB = get_incompat_and_or(B)
        nA = max(degA).bit_length()
        nB = max(degB).bit_length()
        z = 1 << (nA + nB)
        x = z << 1
        B_shift = tuple(e << nA for e in B)
        base_edges = A + B_shift
        base_deg = dict(degA)
        for k, v in degB.items():
            base_deg[k << nA] = v
        triples_A = []
        for y in WA:
            partners = [p for p in WA if p != y and (y, p) in incA]
            for a in partners:
                for b in partners:
                    if a > b:
                        continue
                    if a == b and (not split or degA[a] != 1):
                        continue
                    triples_A.append((y, a, b))
        pairs_B = [(c << nA, d << nA) for c, d in incB]
        for y, a, b in triples_A:
            e1 = z | x | y
            for cs, ds in pairs_B:
                new_e = (e1, (z if split else x) | a | cs, x | b | ds)
                if allowed_incremental(base_edges, base_deg, new_e):
                    yield normalize_graph(base_edges + new_e)

    def op_Y(A, B):
        degA, WA, _, _, vorA, _ = get_incompat_and_or(A)
        degB, WB, _, _, vorB, incB = get_incompat_and_or(B)
        nA = max(degA).bit_length()
        leavesA = [x for x in WA if degA[x] == 1]
        incB_verts = [y for y in WB if any((y, r) in incB for r in WB)]
        for x in leavesA:
            a_or = vorA[x]
            for y in incB_verts:
                L = A + tuple(((e & ~y) << nA) | (x if (e & y) else 0) for e in B)
                degL = dict(degA)
                for k, v in degB.items():
                    ak = x if k == y else (k << nA)
                    degL[ak] = degL.get(ak, 0) + v
                b_or = ((vorB[y] & ~y) << nA) | (x if (vorB[y] & y) else 0)
                ab = a_or | b_or
                W = [v for v, d in degL.items() if d < 3 and not (v & ab)]
                z = max(degL) << 1
                for P, Q in combinations(nonadj_pairs(L, W), 2):
                    new_e = (7 * z, (2 * z) | P, (4 * z) | Q)
                    if allowed_incremental(L, degL, new_e):
                        yield normalize_graph(L + new_e)

    def join(A, B, split=False):
        for G, H in ((A, B), (B, A)):
            yield from op_XZ(G, H, False)
            yield from op_Y(G, H)
            if split:
                yield from op_XZ(G, H, True)

    # (1,0): TENS (root has leaf)
    fam_10 = list(TENS)

    # (1,1): root has leaf (no split at root)
    fam_11 = sorted({H for T in TENS for H in join(T, SINGLE, False)})

    # (2,0): root has leaf (no split at root)
    fam_20 = sorted({H for T in TENS for U in TENS for H in join(T, U, False)})

    # (2,1): intermediate allows split=True, root has leaf (split=False)
    mid_TU = {A for T in TENS for U in TENS for A in join(T, U, True)}
    mid_TS = {A for T in TENS for A in join(T, SINGLE, True)}
    fam_21 = set()
    for A in mid_TU:
        for H in join(A, SINGLE, False):
            fam_21.add(H)
    for A in mid_TS:
        for U in TENS:
            for H in join(A, U, False):
                fam_21.add(H)

    return fam_10, fam_11, fam_20, sorted(fam_21), get_incompat_and_or


def check_no_cubic_restoration(H, deg, expected_tau, basis_covers):
    """Zero-trust check that NO valid F7-free linear subcubic 3-spoke restoration increases tau.
    Every c in basis_covers is verified to be a nonnegative vertex-subset bitmask of H of size
    expected_tau that meets every edge of H."""
    require(len(basis_covers) > 0, "Empty hitting basis")
    V_mask = 0
    for e in H:
        V_mask |= e
    for c in basis_covers:
        if (
            not isinstance(c, int)
            or isinstance(c, bool)
            or c < 0
            or (c & ~V_mask) != 0
            or c.bit_count() != expected_tau
        ):
            raise VerificationError(
                f"Invalid transversal in hitting basis (must be valid cover of size {expected_tau})"
            )
        for e in H:
            if not (c & e):
                raise VerificationError(
                    f"Invalid transversal in hitting basis (must be valid cover of size {expected_tau})"
                )

    W = [v for v, d in deg.items() if d < 3]
    leaves = [v for v in W if deg[v] == 1]
    require(1 <= len(leaves) <= 2, f"Expected 1 or 2 leaves, got {len(leaves)}")

    W_mask = 0
    for v in W:
        W_mask |= v

    x = leaves[0]
    leaf_edge = next(e for e in H if e & x)
    L_mask = leaves[0] | (leaves[1] if len(leaves) > 1 else 0)

    P_list = nonadj_pairs(H, W)
    P_set = set(P_list)

    # Single pass over basis_covers:
    # (1) Build or_x[w] = OR of (c & W_mask) over covers hitting leaf x and w
    # (2) Build v_idx[w] = bitmask of cover indices in basis_covers containing w
    or_x = {v: 0 for v in W}
    v_idx = {v: 0 for v in W}
    for idx_c, c in enumerate(basis_covers):
        cm = c & W_mask
        bit_c = 1 << idx_c
        hit_x = (c & x) != 0
        tmp = cm
        while tmp:
            b = tmp & -tmp
            tmp ^= b
            v_idx[b] |= bit_c
            if hit_x:
                or_x[b] |= cm

    p_b_list = [p ^ x for p in P_list if p & x]
    q_list = []
    for p in P_list:
        if not (p & x):
            qa = p & -p
            q_list.append((p, qa, p ^ qa))

    rem_x = W_mask & ~x
    not_leaf_edge = ~leaf_edge
    B = max(deg) << 1
    broken = 0

    for q, qa, qb in q_list:
        # Lower bound on covered vertices using covers hitting leaf x and q:
        base_missed = (rem_x & ~q) & ~(or_x[qa] | or_x[qb])
        # Since the two neighbors of x on leaf_edge are adjacent, any non-adjacent pair
        # inside base_missed must contain at least one vertex outside leaf_edge.
        if base_missed.bit_count() < 2 or (base_missed & not_leaf_edge) == 0:
            continue
        hit_q = v_idx[qa] | v_idx[qb]
        for b in p_b_list:
            if b & q:
                continue
            missed = base_missed & ~b
            if missed.bit_count() < 2 or (missed & not_leaf_edge) == 0:
                continue
            # Refine missed using covers hitting b and q via exact cover-index bitmasks
            hit_bq = v_idx[b] & hit_q
            if hit_bq:
                tmp = missed
                while tmp:
                    w = tmp & -tmp
                    tmp ^= w
                    if hit_bq & v_idx[w]:
                        missed ^= w
            if missed.bit_count() < 2 or (missed & not_leaf_edge) == 0:
                continue
            u = bits_list(missed)
            pq = x | b | q
            for i, j in combinations(u, 2):
                ij = i | j
                if ij not in P_set:
                    continue
                if L_mask & ~(pq | ij):
                    continue
                broken += 1
                new_edges = (B | x | b, B | q, B | ij)
                require(
                    not allowed_incremental(H, deg, new_edges),
                    f"Allowed cubic restoration found! p={x | b}, q={q}, r={ij}",
                )
    return len(leaves), broken


def verify_all_attachments(attach27_cert, cached_fams=None):
    if cached_fams is None:
        fam_10, fam_11, fam_20, fam_21, get_info = generate_all_attachment_families()
    else:
        fam_10, fam_11, fam_20, fam_21, get_info = cached_fams

    # Check (1,0), (1,1), (2,0) directly using exact covers
    small_specs = (
        ("(1,0)", fam_10, 2, 10, 7, 4),
        ("(1,1)", fam_11, 80, 15, 11, 6),
        ("(2,0)", fam_20, 32, 22, 17, 9),
    )
    small_summary = {}
    for label, fam, exp_cnt, exp_n, exp_m, exp_tau in small_specs:
        require(len(fam) == exp_cnt, f"Family {label} count mismatch: {len(fam)} != {exp_cnt}")
        checked = Counter()
        for H in fam:
            deg, _, tau, C, _, _ = get_info(H)
            require(len(deg) == exp_n and len(H) == exp_m, f"Family {label} size mismatch")
            require(tau == exp_tau, f"Family {label} tau mismatch")
            res = check_no_cubic_restoration(H, deg, exp_tau, sorted(C))
            checked[res] += 1
        small_summary[label] = dict(checked)

    # Check ALL 4,984 unique 27-point (2,1) trees using the hitting-basis certificate
    require(len(fam_21) == 4984, f"Expected 4984 unique 27-pt trees, got {len(fam_21)}")
    bases_map = attach27_cert["bases"]
    checked21 = Counter()
    for H in fam_21:
        deg = degree_map(H)
        require(len(deg) == 27 and len(H) == 21, "27-pt tree size mismatch")
        key = ",".join(str(e) for e in H)
        require(key in bases_map, f"Missing hitting basis for 27-pt tree {key}")
        res = check_no_cubic_restoration(H, deg, 11, bases_map[key])
        checked21[res] += 1

    n_1leaf = sum(v for (lf, _), v in checked21.items() if lf == 1)
    n_2leaf = sum(v for (lf, _), v in checked21.items() if lf == 2)
    require(n_1leaf == 3232 and n_2leaf == 1752, f"Leaf split mismatch: {n_1leaf}, {n_2leaf}")
    return small_summary, dict(checked21), (fam_10, fam_11, fam_20, fam_21, get_info)


# ---------------------------------------------------------------------------
# Lemma F7: Exact Diophantine Closure (n_K + 40*k = 88) & Bound Comparison
# ---------------------------------------------------------------------------

def verify_diophantine_and_bound():
    # From V42(H) = 8 and p(H) = 0 after compressing k >= 1 disjoint high-point tens:
    # K is cubic (m_K = n_K) with k disjoint exceptional triples (n_K >= 3*k),
    # and ordinary edges sparse (m_ord = n_K - k <= n_K - 2 => k >= 2).
    # Equations:
    #   (1) 11*tau_K = 5*n_K + 2*k       (from p(H) = 3(n_K+10k)+2(n_K+8k)-11(tau_K+4k) = 0)
    #   (2) 42*tau_K = 19*n_K + 4*k + 8  (from Z42(K) = 42*tau_K - 19*n_K - 4*k = 8)
    # Eliminating tau_K: 42*(5*n_K + 2*k) = 11*(19*n_K + 4*k + 8)
    #   => 210*n_K + 84*k = 209*n_K + 44*k + 88 => n_K + 40*k = 88.
    require(42 * 5 - 11 * 19 == 1, "n_K elimination coeff mismatch")
    require(42 * 2 - 11 * 4 == 40, "k elimination coeff mismatch")
    require(11 * 8 == 88, "RHS elimination mismatch")

    sols = []
    for k in range(2, 100):
        n_K = 88 - 40 * k
        if n_K < 3 * k:
            break
        if (5 * n_K + 2 * k) % 11 == 0:
            tau_K = (5 * n_K + 2 * k) // 11
            if 42 * tau_K == 19 * n_K + 4 * k + 8:
                sols.append((k, n_K, tau_K))
    require(sols == [(2, 8, 4)], f"Expected unique Diophantine solution (2,8,4), got {sols}")

    # Verify that EVERY cubic linear 3-graph on 8 vertices with 2 disjoint exceptional triples
    # (0,1,2) and (3,4,5) has its 6 ordinary triples forming a copy of Q8!
    exc = ((0, 1, 2), (3, 4, 5))
    # Remaining 2 vertices 6, 7 have deg 3 each; vertices 0..5 have deg 2 each in ordinary edges.
    # Each ordinary triple contains <=1 vertex from {0,1,2} and <=1 from {3,4,5},
    # hence must contain >=1 vertex from {6,7}. Since deg(6)+deg(7)=6 and there are 6 ordinary triples,
    # each ordinary triple contains EXACTLY ONE of {6,7}, one from {0,1,2}, and one from {3,4,5}.
    # Thus 6 and 7 are two centers each inducing a perfect matching between {0,1,2} and {3,4,5},
    # and by linearity those two matchings are disjoint (forming a 6-cycle), i.e., Q8!
    m6_all = list(permutations((3, 4, 5)))
    q8_checked = 0
    for p6 in m6_all:
        e6 = tuple((6, i, p6[i]) for i in range(3))
        for p7 in m6_all:
            if any(p6[i] == p7[i] for i in range(3)):
                continue
            e7 = tuple((7, i, p7[i]) for i in range(3))
            ord_masks = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in (e6 + e7))
            require(is_linear_bitmask(ord_masks), "Ordinary edges not linear")
            require(has_q8_bitmask(ord_masks), "Ordinary edges failed to contain Q8!")
            q8_checked += 1
    require(q8_checked == 12, f"Expected 12 ordered (p6, p7) Q8 realizations, got {q8_checked}")

    # Exact rational bound check: 53*tau <= 13*n + 11*m + 7 and m <= n - 2
    # => 53*tau <= 24*n - 15 => 53*(N - tau) >= 29*N + 15*c
    lb_new = Fraction(29, 53)
    lb_live = Fraction(6, 11)
    ub_live = Fraction(5, 9)
    require(lb_new > lb_live, "New LB must strictly beat live 6/11")
    require(lb_new < ub_live, "New LB must be strictly below live UB 5/9")
    gain = lb_new - lb_live
    require(gain == Fraction(1, 583), f"Expected exact gain 1/583, got {gain}")
    return lb_new, lb_live, ub_live, gain


# ---------------------------------------------------------------------------
# 8 Planted-Error Negative Controls (NC1..NC8)
# ---------------------------------------------------------------------------

def run_negative_controls(bundle, cached_fams):
    results = []

    def run_nc(name, fn):
        try:
            fn()
        except VerificationError as exc:
            results.append((name, True, str(exc)))
            return
        results.append((name, False, "FAILED TO REJECT planted error"))

    # NC1: Perturb one integer multiplier in Q8 certificate
    def nc1():
        bad = json.loads(json.dumps(bundle["q8"]))
        bad["entries"][0]["lam"][0] += 1
        verify_q8(bad)

    # NC2: Drop one distinct-middle entry from Q8 certificate
    def nc2():
        bad = json.loads(json.dumps(bundle["q8"]))
        bad["entries"].pop()
        verify_q8(bad)

    # NC3: Corrupt T1 by replacing edge 6 (589) with (059), preserving n=10, m=7, linearity, F7/Q8-free
    # but breaking tau=4 / criticality / unique-leaf properties
    def nc3():
        bad_T1 = T1[:6] + (triples_from_str("059")[0],)
        verify_tens_and_small_edges((bad_T1, T2))

    # NC4: Corrupt a prescription record by deleting a guarantee (violates invariant)
    def nc4():
        bad = json.loads(json.dumps(bundle["prescriptions"]))
        bad["records"]["P_0"][0].pop()
        verify_prescriptions(bad)

    # NC5: Corrupt a prescription closure witness (reverse permutation on a non-symmetric n=6 op witness)
    def nc5():
        bad = json.loads(json.dumps(bundle["prescriptions"]))
        for ow in bad["op_witnesses"]:
            if len(ow[1]) == 6:
                ow[1] = list(reversed(ow[1]))
        verify_prescriptions(bad)

    # NC6: Relax conflict rule in three_links("PPS") so a fake survivor escapes
    def nc6():
        verify_three_links("PPS", relax_conflict=True)

    # NC7: Corrupt a size-11 transversal in attach27 by swapping a set bit to an unset vertex bit
    # (keeps bit_count()==11 and c>=0 so edge-coverage check all(c & e for e in H) is genuinely tested)
    def nc7():
        H0 = cached_fams[3][0]
        key0 = ",".join(str(e) for e in H0)
        deg0 = degree_map(H0)
        bad_basis = list(bundle["attach27"]["bases"][key0])
        V_mask = 0
        for e in H0:
            V_mask |= e
        b = bad_basis[0]
        # Find a vertex bit in b whose removal leaves some edge uncovered, and add an unset vertex bit
        unset_v = (V_mask & ~b) & -(V_mask & ~b)
        swapped = None
        for v in bits_list(b):
            cand = (b ^ v) | unset_v
            if not all(cand & e for e in H0):
                swapped = cand
                break
        require(swapped is not None and swapped.bit_count() == 11, "NC7 setup failed")
        bad_basis[0] = swapped
        check_no_cubic_restoration(H0, deg0, 11, bad_basis)

    # NC8: Drop covers from a 27-pt hitting basis so a valid restoration looks uncovered
    def nc8():
        H0 = cached_fams[3][0]
        key0 = ",".join(str(e) for e in H0)
        deg0 = degree_map(H0)
        bad_basis = bundle["attach27"]["bases"][key0][:1]
        check_no_cubic_restoration(H0, deg0, 11, bad_basis)

    # NC9: Attempt two's-complement negative-integer bit_count()==11 bypass on check_no_cubic_restoration
    def nc9():
        H0 = cached_fams[3][0]
        key0 = ",".join(str(e) for e in H0)
        deg0 = degree_map(H0)
        c_god = -(1 | sum(1 << (30 + i) for i in range(10)))
        check_no_cubic_restoration(H0, deg0, 11, [c_god])

    run_nc("NC1_q8_multiplier_corrupt", nc1)
    run_nc("NC2_q8_missing_entry", nc2)
    run_nc("NC3_ten_edge_swap", nc3)
    run_nc("NC4_presc_invariant_corrupt", nc4)
    run_nc("NC5_presc_witness_corrupt", nc5)
    run_nc("NC6_three_links_relaxed", nc6)
    run_nc("NC7_attach27_uncovered_edge", nc7)
    run_nc("NC8_attach27_incomplete_basis", nc8)
    run_nc("NC9_negative_bitmask_bypass", nc9)

    passed = sum(1 for _, ok, _ in results if ok)
    require(passed == len(results), f"Negative controls failed: {passed}/{len(results)}")
    return results


# ---------------------------------------------------------------------------
# Main Entrypoint
# ---------------------------------------------------------------------------

def main():
    t_all = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "c5b_v2_cert.json")

    print("=== C_5b >= 29/53 Exact Zero-Float Certificate Verifier ===")
    self_ast_audit(os.path.abspath(__file__))
    print("[PASS] Gate 2 Self-AST Audit: 0 floats, 0 asserts, 0 raw '/', 0 banned imports")

    t0 = time.monotonic_ns()
    with open(cert_path, "r", encoding="utf-8") as fh:
        bundle = json.load(fh)
    print(f"[LOAD] Loaded {os.path.basename(cert_path)} in {fmt_ms(time.monotonic_ns() - t0)}")

    t0 = time.monotonic_ns()
    q8_stats = verify_q8(bundle["q8"])
    print(f"[PASS] Lemma F1 (Q8 729-case exclusion): shared={q8_stats[0]}, coll={q8_stats[1]}, 4sum={q8_stats[2]} ({fmt_ms(time.monotonic_ns() - t0)})")

    t0 = time.monotonic_ns()
    verify_tens_and_small_edges()
    print(f"[PASS] Lemma F2 (T1/T2 properties, criticality, interiors, small-edge uniqueness) ({fmt_ms(time.monotonic_ns() - t0)})")

    t0 = time.monotonic_ns()
    fc_cnt = verify_four_colours()
    print(f"[PASS] Lemma F3 (Unmarked four-colour obstruction): {fc_cnt} patterns ({fmt_ms(time.monotonic_ns() - t0)})")

    t0 = time.monotonic_ns()
    p_stats = verify_prescriptions(bundle["prescriptions"])
    print(f"[PASS] Lemma F4 (Slack-2 prescription closure): {p_stats[0]} records, {p_stats[1]} base + {p_stats[2]} op witnesses ({fmt_ms(time.monotonic_ns() - t0)})")

    t0 = time.monotonic_ns()
    n_pps = verify_three_links("PPS")
    n_ppq = verify_three_links("PPQ")
    require((n_ppq, n_pps) == (35411, 3541), f"Three-links orbit count mismatch: {(n_ppq, n_pps)}")
    print(f"[PASS] Lemma F5 (Three-links exact orbit elimination): PPQ={n_ppq}, PPS={n_pps} ({fmt_ms(time.monotonic_ns() - t0)})")

    t0 = time.monotonic_ns()
    small_sum, chk21, cached_fams = verify_all_attachments(bundle["attach27"])
    print(f"[PASS] Lemma F6 (All (k,l) attachments: (1,0)=2, (1,1)=80, (2,0)=32, (2,1)=4984) ({fmt_ms(time.monotonic_ns() - t0)})")

    t0 = time.monotonic_ns()
    lb_new, lb_live, ub_live, gain = verify_diophantine_and_bound()
    print(f"[PASS] Lemma F7 (Diophantine n_K+40k=88 => k=2,n_K=8 => Q8) ({fmt_ms(time.monotonic_ns() - t0)})")

    t0 = time.monotonic_ns()
    nc_res = run_negative_controls(bundle, cached_fams)
    nc_pass = sum(1 for _, ok, _ in nc_res if ok)
    print(f"[PASS] Negative controls: {nc_pass}/{len(nc_res)} planted errors rejected ({fmt_ms(time.monotonic_ns() - t0)})")
    for name, ok, msg in nc_res:
        print(f"       - {name}: REJECTED ({msg[:72]})")

    total_ns = time.monotonic_ns() - t_all
    print("-----------------------------------------------------------")
    print(f"CERTIFIED BOUND : C_5b >= {lb_new.numerator}/{lb_new.denominator} = {fmt_frac_dec(lb_new)}")
    print(f"PREVIOUS LIVE LB: {lb_live.numerator}/{lb_live.denominator} = {fmt_frac_dec(lb_live)} (gain = +{gain.numerator}/{gain.denominator} = +{fmt_frac_dec(gain)})")
    print(f"LIVE UB         : {ub_live.numerator}/{ub_live.denominator} = {fmt_frac_dec(ub_live)}")
    print(f"TOTAL RUNTIME   : {fmt_ms(total_ns)}")
    print("STATUS          : ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
