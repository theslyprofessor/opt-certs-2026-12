#!/usr/bin/env python3
"""
Standalone zero-float pure-stdlib verifier for C_33a v2 (Binary Ihara constant A(2) lower bound).

Certifies:
    A(2) >= 8578285004515230 / 24005244262097521 (0.357350456877446431...)

Mathematical upgrades over SDP2026-33a (16382/45843) and PRs #1075, #1102:
1. 40-slot degree-8 Double PBW frame for ideal(z_0) + ideal(z_1) at terminal companions
   (replacing the 5-slot degree-2 frame in Eight/Double.lean), certified by 40 explicit
   {0,1}-supported probes passing Eight/Coordinate/Test.lean cancel on all 35 translates
   folded(s, j) and exact 40x40 identity pairing over F_2.
2. 28-slot degree-8 Side PBW frame extending side(v) from m <= min(v, 3) (22 slots) to
   m <= min(v, 6) (28 slots, already valid in Eight/Kernel.lean and Eight/Back.lean),
   certified by 28 explicit probes passing cancel on all 35 translates and exact 28x28
   identity pairing over F_2.
3. Period-54 periodic binary cut (p0 = 9, gaps = [3,1,5,3,2,3,2,2,5,4,3,1,4,2,2,3,9],
   t = 503/1166) unlocking bit 18 while keeping max(gaps) = 9 <= 9 and z >= 191/64.
"""

import ast
import copy
import json
import os
import sys
import time
from fractions import Fraction


def ast_audit_self(path: str) -> None:
    """Verify zero float literals, zero float() calls, and zero assert statements in AST."""
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError(f"Float literal found at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise ValueError(f"float() call found at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                raise ValueError(f".float() call found at line {node.lineno}")
        if isinstance(node, ast.Assert):
            raise ValueError(f"assert statement found at line {node.lineno}")


def fmt_decimal(frac: Fraction, digits: int = 18) -> str:
    sign = "-" if frac < 0 else ""
    f = abs(frac)
    scale = 10 ** digits
    scaled = (f.numerator * scale) // f.denominator
    int_part, dec_part = divmod(scaled, scale)
    return f"{sign}{int_part}.{dec_part:0{digits}d}"


def ones(n: int) -> int:
    if n < 0:
        raise ValueError("ones requires nonnegative integer")
    return n.bit_count()


def high_weight(j: int, m: int) -> int:
    return (m >> j) + ones(m & ((1 << j) - 1))


def poly_mul(p: set[tuple[int, ...]], q: set[tuple[int, ...]]) -> set[tuple[int, ...]]:
    out: set[tuple[int, ...]] = set()
    for w1 in p:
        for w2 in q:
            w = w1 + w2
            if w in out:
                out.remove(w)
            else:
                out.add(w)
    return out


def poly_sq(p: set[tuple[int, ...]]) -> set[tuple[int, ...]]:
    return poly_mul(p, p)


def poly_br(p: set[tuple[int, ...]], q: set[tuple[int, ...]]) -> set[tuple[int, ...]]:
    return poly_mul(p, q) ^ poly_mul(q, p)


def build_folded(raw_templates: list[list[list[int]]]) -> dict[tuple[int, int], set[tuple[int, ...]]]:
    expected_lens = (302, 316, 182, 92, 32)
    if len(raw_templates) != 5:
        raise ValueError(f"Expected 5 raw templates, got {len(raw_templates)}")
    for j, ws in enumerate(raw_templates):
        if len(ws) != expected_lens[j]:
            raise ValueError(f"Template words{j} length {len(ws)} != {expected_lens[j]}")
        for w in ws:
            if not (4 <= len(w) <= 8):
                raise ValueError(f"Template word length {len(w)} out of [4, 8]")
            for c in w:
                if not (isinstance(c, int) and 0 <= c < 7):
                    raise ValueError(f"Invalid template letter {c}")

    folded: dict[tuple[int, int], set[tuple[int, ...]]] = {}
    for s in range(7):
        for j in range(5):
            st: set[tuple[int, ...]] = set()
            for w in raw_templates[j]:
                tw = tuple((s + t) % 7 for t in w)
                if tw in st:
                    st.remove(tw)
                else:
                    st.add(tw)
            folded[(s, j)] = st
    return folded


def check_cancel(
    probe: list[tuple[int, ...]],
    deg: int,
    folded: dict[tuple[int, int], set[tuple[int, ...]]],
) -> bool:
    """Exact match to Eight/Coordinate/Test.lean cancel predicate."""
    if not probe or len(probe) != len(set(probe)):
        return False
    if not (1 <= deg <= 8):
        return False
    for w in probe:
        if len(w) != deg:
            return False
        for c in w:
            if not (0 <= c < 7):
                return False
    if deg < 4:
        return True
    for s in range(7):
        for j in range(5):
            fset = folded[(s, j)]
            seen: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
            for w in probe:
                for i in range(deg + 1 - 4):
                    a = w[:i]
                    for k in range(deg - i + 1 - 4):
                        b = w[deg - k :]
                        key = (a, b)
                        if key in seen:
                            continue
                        seen.add(key)
                        cnt = 0
                        for w2 in probe:
                            if w2[:i] == a and w2[deg - k :] == b:
                                if w2[i : deg - k] in fset:
                                    cnt += 1
                        if cnt % 2 != 0:
                            return False
    return True


def verify_double_frame(
    double_frame: dict,
    folded: dict[tuple[int, int], set[tuple[int, ...]]],
) -> tuple[int, ...]:
    """Verify 40-slot degree-8 Double PBW frame in ideal(a) + ideal(b)."""
    slots = double_frame["slots"]
    n_slots = len(slots)
    if n_slots == 0:
        raise ValueError("Empty double frame")

    polys: list[set[tuple[int, ...]]] = []
    degs: list[int] = []
    probes: list[list[tuple[int, ...]]] = []

    for idx, sl in enumerate(slots):
        deg = sl["deg"]
        expr = sl["expr"]
        op = expr[0]
        if op == "gen":
            if len(expr) != 2 or expr[1] not in (0, 1):
                raise ValueError(f"Double slot {idx} uses non-ideal generator {expr}")
            poly = {(expr[1],)}
            exp_deg = 1
        elif op == "sq":
            ref = expr[1]
            if not (isinstance(ref, int) and 0 <= ref < idx):
                raise ValueError(f"Double slot {idx} invalid sq ref {ref}")
            poly = poly_sq(polys[ref])
            exp_deg = 2 * degs[ref]
        elif op == "br":
            r1, r2 = expr[1], expr[2]
            if not (isinstance(r1, int) and isinstance(r2, int) and 0 <= r1 < idx and 0 <= r2 < idx):
                raise ValueError(f"Double slot {idx} invalid br refs {r1}, {r2}")
            poly = poly_br(polys[r1], polys[r2])
            exp_deg = degs[r1] + degs[r2]
        else:
            raise ValueError(f"Unknown Double op {op}")

        if deg != exp_deg or not (1 <= deg <= 8):
            raise ValueError(f"Double slot {idx} degree mismatch {deg} vs {exp_deg}")
        if not poly or any(len(w) != deg for w in poly):
            raise ValueError(f"Double slot {idx} empty or non-homogeneous poly")

        pr = [tuple(w) for w in sl["probe"]]
        if not check_cancel(pr, deg, folded):
            raise ValueError(f"Double probe {idx} failed cancel test")

        polys.append(poly)
        degs.append(deg)
        probes.append(pr)

    # Verify exact n_slots x n_slots identity pairing over F_2
    for i in range(n_slots):
        pr_i = probes[i]
        for k in range(n_slots):
            val = sum(1 for w in pr_i if w in polys[k]) % 2
            expected = 1 if i == k else 0
            if val != expected:
                raise ValueError(f"Double pairing mismatch at ({i}, {k}): got {val}, expected {expected}")

    return tuple(degs)


def build_iter_poly(m: int) -> set[tuple[int, ...]]:
    """Build iter(z, v, m) in local residues a=0, b=1, c=6, d=5, e=4, f=3, g=2."""
    # z_{v - k} has residue (-k) % 7: k=0->0, 1->6, 2->5, 3->4, 4->3, 5->2, 6->1
    if not (0 <= m <= 6):
        raise ValueError(f"iter m={m} out of [0, 6]")
    cur = poly_sq({((-m) % 7,)})
    for k in range(m - 1, -1, -1):
        cur = poly_br({((-k) % 7,)}, cur)
    return cur


def verify_side_frame(
    side_frame: dict,
    folded: dict[tuple[int, int], set[tuple[int, ...]]],
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Verify 28-slot degree-8 Side PBW frame in side(v) + ideal(b) for m <= min(v, 6)."""
    counts = tuple(side_frame["counts"])
    slots = side_frame["slots"]
    n_slots = len(slots)
    if len(counts) != 7 or counts[-1] != n_slots:
        raise ValueError("Invalid side_frame counts")
    for v in range(6):
        if not (0 < counts[v] <= counts[v + 1]):
            raise ValueError("Non-monotonic side_frame counts")

    polys: list[set[tuple[int, ...]]] = []
    degs: list[int] = []
    min_vs: list[int] = []
    probes: list[list[tuple[int, ...]]] = []

    for idx, sl in enumerate(slots):
        deg = sl["deg"]
        min_v = sl["min_v"]
        expr = sl["expr"]
        op = expr[0]
        if op == "b":
            poly = {(1,)}
            exp_deg = 1
            req_v = 0
        elif op == "iter":
            m = expr[1]
            if not (isinstance(m, int) and 0 <= m <= 6):
                raise ValueError(f"Side slot {idx} invalid iter m={m}")
            poly = build_iter_poly(m)
            exp_deg = m + 2
            req_v = m
        elif op == "sq":
            ref = expr[1]
            if not (isinstance(ref, int) and 0 <= ref < idx):
                raise ValueError(f"Side slot {idx} invalid sq ref {ref}")
            poly = poly_sq(polys[ref])
            exp_deg = 2 * degs[ref]
            req_v = min_vs[ref]
        elif op == "br":
            r1, r2 = expr[1], expr[2]
            if not (isinstance(r1, int) and isinstance(r2, int) and 0 <= r1 < idx and 0 <= r2 < idx):
                raise ValueError(f"Side slot {idx} invalid br refs {r1}, {r2}")
            poly = poly_br(polys[r1], polys[r2])
            exp_deg = degs[r1] + degs[r2]
            req_v = max(min_vs[r1], min_vs[r2])
        else:
            raise ValueError(f"Unknown Side op {op}")

        if deg != exp_deg or not (1 <= deg <= 8):
            raise ValueError(f"Side slot {idx} degree mismatch {deg} vs {exp_deg}")
        if min_v < req_v or not (0 <= min_v <= 6):
            raise ValueError(f"Side slot {idx} min_v {min_v} < required {req_v}")
        if idx >= counts[min_v]:
            raise ValueError(f"Side slot {idx} outside counts[{min_v}]={counts[min_v]}")
        for v in range(min_v):
            if idx < counts[v]:
                raise ValueError(f"Side slot {idx} (min_v={min_v}) used prematurely at v={v}")
        if not poly or any(len(w) != deg for w in poly):
            raise ValueError(f"Side slot {idx} empty or non-homogeneous poly")

        pr = [tuple(w) for w in sl["probe"]]
        if not check_cancel(pr, deg, folded):
            raise ValueError(f"Side probe {idx} failed cancel test")

        polys.append(poly)
        degs.append(deg)
        min_vs.append(min_v)
        probes.append(pr)

    # Verify exact n_slots x n_slots identity pairing over F_2
    for i in range(n_slots):
        pr_i = probes[i]
        for k in range(n_slots):
            val = sum(1 for w in pr_i if w in polys[k]) % 2
            expected = 1 if i == k else 0
            if val != expected:
                raise ValueError(f"Side pairing mismatch at ({i}, {k}): got {val}, expected {expected}")

    return tuple(degs), counts


def compute_prices(
    t: Fraction,
    p0: int,
    gaps: tuple[int, ...],
    shift_per: int,
    double_degs: tuple[int, ...],
    side_degs: tuple[int, ...],
    side_counts: tuple[int, ...],
) -> dict:
    if not (Fraction(0) < t < Fraction(1)):
        raise ValueError("t must satisfy 0 < t < 1")

    h_val = (Fraction(1) + t) * (Fraction(1) + t * t)
    a_val = Fraction(1)
    for d in double_degs:
        a_val *= Fraction(1) + (t ** d)

    max_k = max(p0, max(gaps))
    h_list: list[Fraction] = []
    for v in range(max_k + 1):
        cnt = side_counts[min(v, len(side_counts) - 1)]
        prod = Fraction(1)
        for i in range(cnt):
            prod *= Fraction(1) + (t ** side_degs[i])
        h_list.append(prod)

    u_list: list[Fraction] = [t * ((Fraction(1) - t) / a_val + t / h_val)]
    pref = Fraction(0)
    for k in range(max_k):
        u_list.append(Fraction(1) / h_val + pref + (t ** (2 * k + 3)) / h_list[k])
        pref += (t ** (2 * k + 2)) / h_list[k]

    cstar = Fraction(1) - (Fraction(1) - t) * (t ** 3) / h_val
    if not (cstar > 0 and all(u > 0 for u in u_list)):
        raise ValueError("cstar and u_k must be strictly positive")

    v_map: dict[int, Fraction] = {}
    for g in set(gaps):
        v_map[g] = cstar + sum((t ** (aa + 2)) * u_list[g - 1 - aa] for aa in range(g))

    init_price = sum((t ** (j + 4)) * u_list[p0 - j] for j in range(p0 + 1))

    d_list = [p0 + 2]
    for g in gaps[:-1]:
        d_list.append(d_list[-1] + g - 1)
    period_price = sum((t ** d_list[idx]) * v_map[gaps[idx]] for idx in range(len(gaps)))

    denom = Fraction(1) - (t ** shift_per)
    if not (denom > 0):
        raise ValueError("1 - t^shift_per must be strictly positive")

    # Direct Code.price cross-check
    direct_period = Fraction(0)
    for idx, g in enumerate(gaps):
        d_b = d_list[idx]
        direct_period += (t ** d_b) * cstar
        for a_off in range(1, g + 1):
            direct_period += (t ** (d_b + a_off + 1)) * u_list[g - a_off]
    if direct_period != period_price:
        raise ValueError("Direct Code.price sum mismatch")

    r_val = init_price + period_price / denom
    score = Fraction(1) - Fraction(3) * t + Fraction(7) * r_val
    return {"A": a_val, "R": r_val, "score": score}


def verify_cut_and_bound(
    cut: dict,
    double_degs: tuple[int, ...],
    side_degs: tuple[int, ...],
    side_counts: tuple[int, ...],
) -> dict:
    t = Fraction(cut["t_num"], cut["t_den"])
    p0 = cut["p0"]
    gaps = tuple(cut["gaps"])
    if p0 != 9:
        raise ValueError(f"Expected p0 == 9, got {p0}")
    if not gaps or any(not (1 <= g <= 9) for g in gaps):
        raise ValueError("All gaps must satisfy 1 <= g <= 9 (matching hp : p <= 9)")

    period = sum(gaps)
    r_bits = len(gaps)
    shift_per = period - r_bits
    if shift_per <= 0:
        raise ValueError("shift_per must be positive")

    pos = [p0]
    for g in gaps[:-1]:
        pos.append(pos[-1] + g)
    if pos[-1] + gaps[-1] != p0 + period or pos[-1] > period:
        raise ValueError("Gap sum / occupied positions inconsistent with period")

    b_unred = (1 << period) - 1
    num_3_minus_z = sum(1 << (period - p) for p in pos)
    a_unred = 3 * b_unred - num_3_minus_z

    if not (2 * b_unred < a_unred < 3 * b_unred):
        raise ValueError("Cut must satisfy 2 < a/b < 3")
    if not (191 * b_unred <= 64 * a_unred):
        raise ValueError("Cut violates 191*b <= 64*a (Eight/Raw/Labels.lean)")
    if ones(b_unred - num_3_minus_z) != shift_per:
        raise ValueError("ones(b - num) != shift_per")

    d_list = [p0 + 2]
    for g in gaps[:-1]:
        d_list.append(d_list[-1] + g - 1)
    offsets = [p - p0 for p in pos]

    def classify_entry(jj: int, m: int):
        if jj < p0 + 1 and 3 * (1 << jj) < m:
            return ("inl", jj), False, jj + 4, p0 - jj, 4, jj
        s = 1 if a_unred * (1 << jj) < b_unred * (m - 1) else 0
        i_val = jj - (p0 + s)
        if i_val < 0:
            raise ValueError(f"Negative periodic index at ({jj}, {m})")
        n_per, rem = divmod(i_val, period)
        idx = 0
        for k in range(r_bits):
            if offsets[k] <= rem:
                idx = k
        a_off = rem + p0 + s - pos[idx]
        if not (0 <= a_off <= gaps[idx]):
            raise ValueError(f"Invalid a_off={a_off} at ({jj}, {m})")
        is_anchor = a_off == 0
        shift = shift_per * n_per + d_list[idx] + (0 if is_anchor else a_off + 1)
        p_val = gaps[idx] - a_off
        raw_order = shift_per * n_per + d_list[idx] + (0 if is_anchor else 1)
        level = period * n_per + pos[idx] + a_off
        return ("inr", n_per, idx, a_off), is_anchor, shift, p_val, raw_order, level

    base_end = p0 + 1 + period
    second_end = p0 + 1 + 2 * period
    all_entries: list[tuple[int, int]] = []
    for jj in range(second_end):
        if jj == 0:
            all_entries.append((0, 4))
        else:
            lo = (a_unred * (1 << jj)) // b_unred + 1
            hi = (a_unred * ((1 << jj) + 1)) // b_unred
            for m in range(lo, hi + 1):
                if m % 2 == 1:
                    all_entries.append((jj, m))

    entry_set = set(all_entries)
    used_codes = set()
    for jj, m in all_entries:
        code, is_anchor, shift, p_val, raw_order, level = classify_entry(jj, m)
        if code in used_codes:
            raise ValueError(f"Duplicate code {code} at ({jj}, {m})")
        used_codes.add(code)
        if level != jj or raw_order != high_weight(jj, m):
            raise ValueError(f"Level/rawOrder mismatch at ({jj}, {m})")
        if (not is_anchor) != (a_unred * (1 << jj) < b_unred * (m - 1)):
            raise ValueError(f"Anchor predicate mismatch at ({jj}, {m})")
        if is_anchor:
            if not (jj > 0 and m % 2 == 1 and m < 3 * (1 << jj) and high_weight(jj, m) == shift and shift >= 11):
                raise ValueError(f"Anchor invariant failed at ({jj}, {m})")
        else:
            diff = b_unred * (m - 1) - a_unred * (1 << jj)
            if not (m > 3 and 0 <= p_val <= 9 and diff > 0):
                raise ValueError(f"Companion bounds failed at ({jj}, {m})")
            if not (b_unred < diff * (1 << p_val) < 2 * b_unred):
                raise ValueError(f"Companion distance window failed at ({jj}, {m}): p={p_val}")
            if high_weight(jj, m - 3) + 3 != shift:
                raise ValueError(f"Companion coin weight mismatch at ({jj}, {m})")
        if jj >= p0 + 1:
            if not (2 * (1 << jj) <= m - 3 and m < 3 * (1 << jj)):
                raise ValueError(f"Late condition failed at ({jj}, {m})")
        if p0 + 1 <= jj < base_end:
            jj2 = jj + period
            m2 = m + (1 << jj) * a_unred
            if (jj2, m2) not in entry_set:
                raise ValueError(f"Periodic image ({jj2}, {m2}) missing for ({jj}, {m})")
            if high_weight(jj2, m2) != high_weight(jj, m) + shift_per:
                raise ValueError(f"weight_shift failed at ({jj}, {m})")
            if high_weight(jj2, m2 - 3) != high_weight(jj, m - 3) + shift_per:
                raise ValueError(f"coin_shift failed at ({jj}, {m})")
            if b_unred * (m2 - 1) - a_unred * (1 << jj2) != b_unred * (m - 1) - a_unred * (1 << jj):
                raise ValueError(f"distance_shift failed at ({jj}, {m})")

    prices = compute_prices(t, p0, gaps, shift_per, double_degs, side_degs, side_counts)
    if not (prices["score"] < 0):
        raise ValueError(f"Score not strictly negative: {fmt_decimal(prices['score'], 18)}")

    z_frac = Fraction(a_unred, b_unred)
    bound = Fraction(10, 7) / (Fraction(1) + z_frac)
    return {
        "z": z_frac,
        "bound": bound,
        "score": prices["score"],
        "R": prices["R"],
        "A": prices["A"],
        "entries_checked": len(all_entries),
    }


def verify_all(cert: dict) -> dict:
    folded = build_folded(cert["raw_templates"])
    double_degs = verify_double_frame(cert["double_frame"], folded)
    side_degs, side_counts = verify_side_frame(cert["side_frame"], folded)
    res = verify_cut_and_bound(cert["cut"], double_degs, side_degs, side_counts)
    res["double_slots"] = len(double_degs)
    res["side_slots"] = len(side_degs)
    return res


def run_negative_controls(cert: dict) -> int:
    def expect_fail(name: str, mutator) -> None:
        mut = copy.deepcopy(cert)
        mutator(mut)
        try:
            verify_all(mut)
        except ValueError:
            print(f"  [PASS NC] {name}: rejected as expected")
            return
        raise RuntimeError(f"Negative control FAILED to reject: {name}")

    # NC1: Mutate a Double probe word (breaks cancel or pairing)
    def nc1(c):
        c["double_frame"]["slots"][-1]["probe"][0][0] ^= 1

    # NC2: Inject non-ideal generator 2 into a Double AST
    def nc2(c):
        c["double_frame"]["slots"][0]["expr"] = ["gen", 2]

    # NC3: Mutate one of the 6 new Side probes (v=4,5,6)
    def nc3(c):
        c["side_frame"]["slots"][22]["probe"][0][0] = 5

    # NC4: Duplicate a Double slot (breaks linear independence)
    def nc4(c):
        c["double_frame"]["slots"][5]["expr"] = c["double_frame"]["slots"][4]["expr"]

    # NC5: Violate max(gaps) <= 9
    def nc5(c):
        c["cut"]["gaps"][-1] = 10

    # NC6: Violate 191*b <= 64*a (place occupied bit at position 1 via p0=9, gap tweak impossible, so mutate gaps to shrink z below 191/64)
    def nc6(c):
        c["cut"]["p0"] = 5

    # NC7: Revert Double to original 5-slot degree-2 A(t) on our period-54 cut -> score > 0
    def nc7(c):
        c["double_frame"]["slots"] = c["double_frame"]["slots"][:5]

    # NC8: Tighten cut by shrinking gap 5 -> 4 (unlocking forbidden bit 17) -> score > 0
    def nc8(c):
        c["cut"]["gaps"][2] = 4

    controls = [
        ("NC1: mutated Double probe word", nc1),
        ("NC2: non-ideal generator in Double AST", nc2),
        ("NC3: mutated new Side probe (v=4)", nc3),
        ("NC4: duplicated Double slot (rank drop)", nc4),
        ("NC5: gap > 9 violating hp : p <= 9", nc5),
        ("NC6: p0 != 9 / cut below 191/64", nc6),
        ("NC7: revert Double to 5-slot deg-2 on period-54 cut", nc7),
        ("NC8: forbidden bit 17 (gap 5 -> 4)", nc8),
    ]
    for name, fn in controls:
        expect_fail(name, fn)
    return len(controls)


def main() -> None:
    t0 = time.monotonic()
    script_path = os.path.abspath(__file__)
    ast_audit_self(script_path)
    print("[PASS] AST self-audit: 0 float literals, 0 float() calls, 0 assert statements")

    cert_path = os.path.join(os.path.dirname(script_path), "certificate.json")
    with open(cert_path, "r", encoding="utf-8") as fh:
        cert = json.load(fh)

    res = verify_all(cert)
    cut = cert["cut"]
    exp_z = Fraction(cut["cut_a"], cut["cut_b"])
    exp_b = Fraction(cut["bound_num"], cut["bound_den"])
    if res["z"] != exp_z or res["bound"] != exp_b:
        raise ValueError("Computed cut/bound does not match certificate metadata")

    live = Fraction(16382, 45843)
    pr1075 = Fraction(3495250, 9781023)
    pr1102 = Fraction(9007199254740990, 25205528006163757)
    if not (res["bound"] > pr1102 > pr1075 > live):
        raise ValueError("Bound does not strictly beat live + PR #1075 + PR #1102")

    print(f"[PASS] Double PBW frame: {res['double_slots']} slots through deg 8, 40/40 cancel + 40x40 F_2 identity")
    print(f"[PASS] Side PBW frame:   {res['side_slots']} slots through deg 8 (m<=6), 28/28 cancel + 28x28 F_2 identity")
    print(f"[PASS] Cut verification: {res['entries_checked']} entries across 2 periods, z = {res['z']}")
    print(f"[PASS] Exact score:      1 - 3t + 7R = {fmt_decimal(res['score'], 18)} < 0")
    print(f"[PASS] Exact A(2) LB:    {res['bound']} = {fmt_decimal(res['bound'], 18)}")
    print(f"       Gain vs live:     +{fmt_decimal(res['bound'] - live, 15)}")
    print(f"       Gain vs PR #1075: +{fmt_decimal(res['bound'] - pr1075, 15)}")
    print(f"       Gain vs PR #1102: +{fmt_decimal(res['bound'] - pr1102, 15)}")

    nc_passed = run_negative_controls(cert)
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(f"[PASS] Negative controls: {nc_passed}/{nc_passed} rejected")
    print(f"[PASS] ALL CHECKS PASSED in {elapsed_ms} ms")


if __name__ == "__main__":
    main()
