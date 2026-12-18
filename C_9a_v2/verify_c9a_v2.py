#!/usr/bin/env python3
"""Standalone zero-float pure-stdlib verifier for C_9a v2 (Shannon capacity of C_7).

Certifies the strict lower bound:
    Theta(C_7) > 3.2588494081150236

Beating:
  - Live record in constants/9a.md ([AH2026C7b]): 3.258840854198368095938177042064
  - Open PR #1088 (d3lefts / NIGHTFALL):          3.258849407268554
  - Open PR #1101 (C_9a v1 / [Tir2026-9a]):       3.258849407268566138

All arithmetic uses exact Python int and fractions.Fraction (zero floats, zero asserts).
"""

import ast
import copy
import gzip
import hashlib
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import chain, product
from math import isqrt, prod
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent

LOWER_STR = "3.2588494081150236"
LIVE_RECORD_STR = "3.258840854198368095938177042064"
PR1088_STR = "3.258849407268554"
PR1101_STR = "3.258849407268566138"

DATA_SHA256 = {
    "bpz_seed.json":
        "fc10630c2b33803fbac4987fb3d195cfa0c7af308e1cc46a66a0f39e74fdc5e8",
    "rules.json":
        "074adea9b28907e5a14cb40a1f7f34509e6c0a99d103ad915cd8c6044e479e80",
    "exchanges.txt":
        "6c51c1bb85045e7afb575f1d570ea9e13ac52211375a646f854b645b3c9be131",
    "rectangles.json.gz":
        "3ce42a57757da666b9ed07b705b023d28907be6bf02f97636f247e7f3092055c",
    "certificate.json":
        "e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1",
}
CERT_SHA256 = {
    "mira_sides.json":
        "39e6fe7d71f208f5716c07d3b31298fd749ad8ab2e65a18b0d6323b2d77fc1d1",
    "side_patch.json":
        "9b1354147e6bfff86a81f0ce3651dd06c7651f79125fab147e5788b4203ecedc",
    "layout_v2.json":
        "c022619ffaeb5963fd3ebe3a9f619ee976868bf1432d8bbeb3c9a5c4edcad667",
}

LABELS = "BNADOHV"
BASE_EDGES = {
    xy for edge in "BO BH BV NA ND NO NH NV AD AH DV".split()
    for xy in (edge, edge[::-1])
}
STRIDES = (1, 7, 49, 343, 2401)
LIMIT = 7 ** 5
UNIVERSE = (1 << LIMIT) - 1
LOW = {s: UNIVERSE // ((1 << (7 * s)) - 1) * ((1 << s) - 1) for s in STRIDES}

LAYOUT_FLIP = dict(zip(LABELS + "XY", "BNDAOVHYX"))
FIXED = {"B": "BB HD VA DV AH", "O": "ON NO", "H": "HN NV", "V": "VN NH"}
SLOT_WIDTHS = (35, 65, 50)
REFERENCE_WIDTHS = (40, 80, 55, 40, 80, 55, 175, 40, 80, 55)

BATCH_LETTERS = "BNADHVZWFXY"
BATCH_FLIP = "BNDAVHWZFYX"
BATCH_INDICES = (0, 1, 2, 3, 5, 6, 7, 1, 7)
BATCH_EDGES = {
    uv for pair in (
        "BH BV NA ND NH NV AD AH DV ZA ZD ZH WA WD WV FA FD XA XV YD YH"
    ).split()
    for uv in (pair, pair[::-1])
}
BATCH_RULE = {
    "B": "BB HD VA DV AH", "A": "AF FD", "D": "DF FA",
    "H": "HW WV", "V": "VZ ZH",
    "N": "NN AA AD DA DD", "Z": "ZW AA AD DA DD",
    "W": "WZ AA AD DA DD", "F": "FF AA AD DA DD",
    "X": "XZ AD DD *A", "Y": "YW AA DA *D",
}
# Upgraded length-4 batch code: 4 parity-lifting replacements
# (NVAB -> ZVAB, NVNA -> ZVNA, HADH -> VADH, VVNV -> HVZV)
BATCH_WORDS = {
    2: "BB HD VA DV AH HN NV".split(),
    3: "AHB AZH BAV BBB BDH HXX VAX VBA VHV XHA XVX XZV".split(),
    4: (
        "AHBB AVVA AXBH AXHX BABH BAHX BBBB BBHA DVBB DVHA HAAV HVZV HVVX "
        "HXDB HXNX VADB VADH VANX VBAB VBZA VXHV XXDH XXVX XXYV ZHDB ZHNX "
        "ZVAB ZVNA ZVVV"
    ).split(),
}

ANCHOR_WIDTHS = range(1, 10)
GRID = 10 ** 45


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Counting:
    """Exact integer masses at rational rate t = q/d."""

    def __init__(self, rate=None):
        if rate is None:
            self.q = self.d = 1
        else:
            self.q = int(rate.replace(".", ""))
            self.d = 10 ** len(rate.split(".")[1])

    @cache
    def free(self, width):
        return self.q ** width

    def count(self, size, fixed, free=0):
        return size * (self.d ** fixed) * self.free(free)


def read_pinned_data(directory: Path) -> dict:
    data = {}
    for name, expected_sha in DATA_SHA256.items():
        path = directory / name
        raw = path.read_bytes()
        got = hashlib.sha256(raw).hexdigest()
        require(got == expected_sha, f"SHA-256 mismatch for {name}")
        if name.endswith(".gz"):
            raw = gzip.decompress(raw)
        key = name.split(".")[0]
        data[key] = raw.decode() if name.endswith(".txt") else json.loads(raw)
    return data


def read_pinned_json(name: str):
    raw = (HERE / name).read_bytes()
    got = hashlib.sha256(raw).hexdigest()
    require(got == CERT_SHA256[name], f"SHA-256 mismatch for {name}")
    return json.loads(raw)


def plus(bits, step):
    end = LOW[step] << (6 * step)
    return ((bits & end) >> (6 * step)) | ((bits & ~end) << step)


def closed(bits):
    for s in STRIDES:
        start = LOW[s]
        minus = ((bits & start) << (6 * s)) | ((bits & ~start) >> s)
        bits |= plus(bits, s) | minus
    return bits


def independent(points):
    bits = 0
    for x in points:
        require(type(x) is int and 0 <= x < LIMIT, "invalid five-coordinate point")
        require(not ((bits >> x) & 1), "repeated point")
        bits |= 1 << x
    box = bits
    for s in STRIDES:
        other = plus(box, s)
        require(not (box & other), "overlapping binary cubes")
        box |= other
    return bits


def transform(x, width):
    a, b, c, d, e = (x // s % 7 for s in STRIDES)
    y = (2 - b, d, a, 2 - c, e) if width == 2 else (a, 2 - c, e, b, 2 - d)
    return sum(s * (v % 7) for s, v in zip(STRIDES, y))


def base_factors(seed):
    h, v = seed["PH"], seed["PV"]
    h_ball, v_ball = closed(independent(h)), closed(independent(v))
    o = [x for x, _ in seed["private_pairs"]]
    b = sorted(set(seed["I0"]) - set(o))
    x = seed["X"]
    a = [p for p in x if (v_ball >> p) & 1]
    d = [p for p in x if (h_ball >> p) & 1]
    n = sorted(set(x) - set(a) - set(d))
    factors = dict(zip(LABELS, (b, n, a, d, o, h, v), strict=True))
    sets = {k: independent(f) for k, f in factors.items()}
    for i, j in BASE_EDGES:
        require(not (closed(sets[i]) & sets[j]), f"base edge {i}{j}")
    return factors, closed(sets["N"]), closed(sets["A"] | sets["D"])


def check_ten(factors, even, odd, edits):
    images = {k: [transform(x, 2) for x in f] for k, f in factors.items()}
    fibers = defaultdict(set)
    for a, b in "BB HD VA DV AH ON NO".split():
        for x in images[a]:
            fibers[x].update(images[b])
    for line in edits.splitlines():
        if line.strip() and not line.startswith("#"):
            sign, i, j = line.split()
            x, y = int(i), int(j)
            require(sign in ("+", "-") and 0 <= x < LIMIT, "invalid exchange")
            if sign == "+":
                fibers[x].add(y)
            else:
                fibers[x].remove(y)
    sets = {x: independent(f) for x, f in fibers.items() if f}
    support = sum(1 << x for x in sets)
    j_cnt = q_cnt = 0
    for x, fset in sets.items():
        neighbors = closed(1 << x) & support & ((1 << x) - 1)
        banned = closed(fset)
        while neighbors:
            top = neighbors.bit_length() - 1
            require(not (banned & sets[top]), "ten-coordinate fiber conflict")
            neighbors ^= 1 << top
        hits = (even if (even >> x) & 1 else 0) | (odd if (odd >> x) & 1 else 0)
        j_cnt += fset.bit_count()
        q_cnt += (fset & ~hits).bit_count()
    return j_cnt, q_cnt


def conflict_index(rows, separates):
    columns = []
    for entries in zip(*rows, strict=True):
        classes = defaultdict(int)
        for i, value in enumerate(entries):
            classes[value] |= 1 << i
        columns.append(classes)

    @cache
    def at(j, x):
        return sum(mask for y, mask in columns[j].items() if not separates(x, y))

    def matches(row):
        require(len(row) == len(columns), "rectangle width")
        bits = (1 << len(rows)) - 1
        for j, x in enumerate(row):
            bits &= at(j, x)
        return bits

    return matches


def separated_rows(rows, separates):
    matches = conflict_index(rows, separates)
    for i, row in enumerate(rows):
        require(matches(row) == 1 << i, f"rectangle conflict in row {i}")


def profile(fset, even, odd):
    hist = Counter()
    for p in fset:
        x = transform(p, 3)
        hist[((even >> x) & 1) + 2 * ((odd >> x) & 1)] += 1
    e, o = hist[1], hist[2]
    return len(fset), len(fset) - hist[0], e + o, e - o


def expand_sides(library, edit):
    for parent, *toggles in edit["factors"]:
        require(-1 <= parent < len(library), "unknown parent factor")
        start = set() if parent == -1 else set(library[parent])
        library.append(sorted(start.symmetric_difference(toggles)))
    values = [[(i,)] for i in range(len(library) + 1)]
    for rule in edit["rules"]:
        rows = []
        for term in rule:
            require(term and all(0 <= i < len(values) for i in term), "invalid product")
            for factors in product(*(values[i] for i in term)):
                rows.append(tuple(chain.from_iterable(factors)))
        values.append(rows)
    roots = edit["roots"]
    require(len(roots) == 7 and all(0 <= i < len(values) for i in roots), "side roots")
    return {width: values[i] for width, i in enumerate(roots, 3)}


def side_codes(data, edit, count, patch=None):
    seed, cert = data["bpz_seed"], data["certificate"]
    f, even, odd = base_factors(seed)
    size = {k: count.count(len(v), 5) for k, v in f.items()}
    j_cnt, q_cnt = check_ten(f, even, odd, data["exchanges"])
    sides = {2: (count.count(j_cnt - q_cnt, 10), count.count(q_cnt, 10))}
    z = sorted(set(f["N"]) - {4092, 15643} | {6494, 15685})
    library = [f[a] for a in LABELS] + [z] + list(cert["factors"])
    codes = (
        expand_sides(library, edit)
        if edit
        else {int(k): list(map(tuple, v)) for k, v in cert["rows"].items()}
    )
    if patch:
        for w, row_i, slot_j, new_a in patch:
            require(w in codes, "invalid patch width")
            require(0 <= row_i < len(codes[w]), "invalid patch row")
            require(0 <= slot_j < w, "invalid patch slot")
            r = codes[w][row_i]
            codes[w][row_i] = r[:slot_j] + (new_a,) + r[slot_j + 1:]
    sets = [independent(points) for points in library]
    balls = [closed(bits) for bits in sets]
    table = [[not (ball & y) for y in sets] for ball in balls]
    profiles = [profile(points, even, odd) for points in library]
    wildcard = len(library)
    profiles.append((1, 1, 0, 0))

    def separates(x, y):
        return x != wildcard and y != wildcard and table[x][y]

    for width, rows in codes.items():
        limit = wildcard + int(bool(edit))
        require(
            all(len(t) == width and all(0 <= x < limit for x in t) for t in rows),
            "invalid side row",
        )
        separated_rows(rows, separates)
        p_mass = q_mass = 0
        for row in rows:
            total, nonempty, singleton, signed = map(
                prod, zip(*(profiles[a] for a in row))
            )
            q = total - nonempty + (singleton - signed) // 2
            fixed = 5 * (width - row.count(wildcard))
            p_mass += count.count(total - q, fixed, 5 * width - fixed)
            q_mass += count.count(q, fixed, 5 * width - fixed)
        sides[width] = (p_mass, q_mass)
    return size, sides, ([row[:8] for row in table[:8]], profiles[:8])


@dataclass
class Node:
    width: int
    weights: dict
    frame: tuple
    ordinary: bool
    source: tuple


def side_weight(left, mode, sides, count):
    if mode == "zero":
        return count.free(left.width), 0
    if mode == "own":
        x = left.weights
        return x["N"], x["A"] + x["D"]
    require(mode == "flat" and left.ordinary, "side code requires ordinary left")
    return sides[left.width // 5]


def assemble(instructions, seed, sides, count):
    nodes = []
    for op, *args in instructions:
        if op == "b":
            weights = dict(seed, X=seed["N"] + seed["D"], Y=seed["N"] + seed["A"])
            nodes.append(Node(5, weights, (), True, ()))
            continue
        if op == "f":
            (i,) = args
            require(0 <= i < len(nodes), "flip source")
            u = nodes[i]
            weights = {a: u.weights[LAYOUT_FLIP[a]] for a in LAYOUT_FLIP}
            nodes.append(Node(u.width, weights, ("f", u.frame), u.ordinary, (i,)))
            continue
        require(op in ("p", "h"), "unknown instruction")
        l, r, *options = args
        s, h, v = (l, "own", "own") if op == "p" else options
        require(all(0 <= i < len(nodes) for i in (l, r, s)), "product source")
        left, right, source = nodes[l], nodes[r], nodes[s]
        require(source.frame == left.frame and source.width == left.width, "source frame")
        x, y, z = left.weights, right.weights, source.weights
        ph, qh = side_weight(left, h, sides, count)
        pv, qv = side_weight(left, v, sides, count)
        w = {
            a: sum(x[i] * y[j] for i, j in words.split())
            for a, words in FIXED.items()
        }
        w["N"] = z["N"] * y["N"] + qh * y["D"] + qv * y["A"]
        w["A"] = z["A"] * y["N"] + ph * y["D"]
        w["D"] = z["D"] * y["N"] + pv * y["A"]
        w["X"] = z["X"] * y["N"] + qh * y["D"] + count.free(left.width) * y["A"]
        w["Y"] = z["Y"] * y["N"] + count.free(left.width) * y["D"] + qv * y["A"]
        ordinary = op == "p" and left.ordinary and right.ordinary
        nodes.append(Node(left.width + right.width, w, (l, r), ordinary, (s, h, v)))
    return nodes


def node_test(nodes):
    order = {"zero": 0, "flat": 1, "own": 2}

    @cache
    def separated(i, a, j, b):
        extended = {"X": "AV", "Y": "DH"}
        if a in extended:
            return b in extended[a] and separated(i, "N", j, b)
        if b in extended:
            return a in extended[b] and separated(i, a, j, "N")
        u, v = nodes[i], nodes[j]
        if a + b not in BASE_EDGES or u.frame != v.frame:
            return False
        if i == j or a in FIXED or b in FIXED:
            return True
        if u.frame[0] == "f":
            return separated(u.source[0], LAYOUT_FLIP[a], v.source[0], LAYOUT_FLIP[b])
        if b == "N":
            return separated(j, b, i, a)
        s, h, k = u.source
        t, g, m = v.source
        if a == "N" and (order[h] > order[g] if b == "A" else order[k] > order[m]):
            return False
        return separated(s, a, t, b)

    return separated


def reference_size(data, seed, sides, count):
    layout = data["rectangles"]
    nodes = assemble(layout["nodes"], seed, sides, count)
    simple = {
        i: ns[0] for i, ns in enumerate(layout["representations"]) if len(ns) == 1
    }
    widths = {i: nodes[j].width for i, j in simple.items()}
    weights = {i: nodes[j].weights for i, j in simple.items()}
    compare = node_test(nodes)

    @cache
    def separated(x, y):
        i, a = x
        j, b = y
        if i == 3 or j == 3:
            return i == j and a + b in BASE_EDGES
        return compare(simple[i], a, simple[j], b)

    def mass(row):
        return prod(weights[i][a] for i, a in row)

    rule = data["rules"]["S3b"]
    triples = {a: [tuple(enumerate(w)) for w in rule[a]] for a in LABELS}
    require(tuple(widths[i] for i in range(3)) == REFERENCE_WIDTHS[:3], "reference triple")
    for words in triples.values():
        separated_rows(words, separated)
    for a, b in BASE_EDGES:
        for u, v in product(triples[a], triples[b]):
            require(any(separated(x, y) for x, y in zip(u, v, strict=True)), "ternary edge")
    widths[3] = 175
    weights[3] = {a: sum(map(mass, words)) for a, words in triples.items()}
    tokens = list(map(tuple, layout["tokens"]))
    rows = []
    for p in layout["parents"]:
        for j in layout["templates"][p[7]]:
            row = tuple(tokens[i] for i in p[:7] + layout["tail_triples"][j])
            require(tuple(widths[i] for i, a in row) == REFERENCE_WIDTHS, "reference widths")
            rows.append(row)
    separated_rows(rows, separated)
    return sum(map(mass, rows))


def verify_batches(table, words_dict=BATCH_WORDS):
    def check(rows, n):
        require(all(len(w) == n for w in rows), "frame word width")
        separated_rows(rows, lambda x, y: x + y in BATCH_EDGES)

    idx = {a: [i] for a, i in zip(BATCH_LETTERS[:-2], BATCH_INDICES, strict=True)}
    idx.update(X=idx["W"] + idx["D"], Y=idx["Z"] + idx["A"])
    for seq in idx.values():
        separated_rows([(i,) for i in seq], lambda i, j: table[i][j])
    flip = dict(zip(BATCH_LETTERS, BATCH_FLIP, strict=True))
    for a, b in BATCH_EDGES:
        require(all(table[i][j] for i in idx[a] for j in idx[b]), "base physical edge")
        require(flip[a] + flip[b] in BATCH_EDGES, "flip edge")
    for rows in BATCH_RULE.values():
        check(rows.split(), 2)
    for a, b in BATCH_EDGES:
        check(BATCH_RULE[a].split() + BATCH_RULE[b].split(), 2)
    for n, rows in words_dict.items():
        check(rows, n)


def batch_weights(base_data, count, batches_set, words_dict=BATCH_WORDS):
    table, profiles = base_data
    verify_batches(table, words_dict)

    def frame(i):
        total, nonempty, singleton, signed = profiles[i]
        require(total == nonempty, "empty base parity mark")
        return tuple(count.count(a, 5) for a in (total, singleton, signed))

    def join(left, right):
        k, l = left[0], right[0]
        left_d = {**left[1], "*": (count.free(5 * k), 0, 0)}
        result = {
            a: tuple(
                sum(left_d[x][j] * right[1][y][j] for x, y in rows.split())
                for j in range(3)
            )
            for a, rows in BATCH_RULE.items()
        }
        return k + l, result

    base = dict(zip(BATCH_LETTERS[:-2], map(frame, BATCH_INDICES), strict=True))
    base["X"] = tuple(x + y for x, y in zip(base["W"], base["D"], strict=True))
    base["Y"] = tuple(x + y for x, y in zip(base["Z"], base["A"], strict=True))
    a = (1, base)
    b = (1, dict(zip(BATCH_LETTERS, (base[t] for t in BATCH_FLIP), strict=True)))

    # Improved frame trees: t7 = join(t5, ba) and t9 = join(t7, ba)
    t1 = a
    t2 = join(t1, b)
    t3 = join(t2, b)
    t4 = join(t3, b)
    t5 = join(t4, b)
    t6 = join(t5, b)
    ba = join(b, a)
    t7 = join(t5, ba)
    t8 = join(t6, ba)
    t9 = join(t7, ba)
    frames = dict((t1, t2, t3, t4, t5, t6, t7, t8, t9))

    tables = {}
    for batch in batches_set:
        m = len(batch)
        require(m in words_dict and all(k in frames for k in batch), "invalid batch")
        bins = [0] * (1 << m)
        for word in words_dict[m]:
            terms = [1]
            for k, c in zip(batch, word, strict=True):
                total, single, signed = frames[k][c]
                q = (single - signed) // 2
                terms = [x * (total - q) for x in terms] + [x * q for x in terms]
            bins = [x + y for x, y in zip(bins, terms, strict=True)]
        tables[batch] = bins
    return tables


class Piece(NamedTuple):
    token: tuple
    factors: tuple
    marked: int = 0


def coefficients(seed, sides, layout, count, subcodes):
    nodes = assemble(layout["nodes"], seed, sides, count)
    compare = node_test(nodes)

    @cache
    def layers(i, a):
        node = nodes[i]
        if not node.frame:
            even = (((i, "N"),),)
            odd = (((i, a),),)
            return ((even, odd, even + odd),)
        if node.frame[0] == "f":
            return layers(node.source[0], LAYOUT_FLIP[a])
        l, r = node.frame
        s, h, v = node.source
        first, second = (h, v) if a == "D" else (v, h)

        def cut(kind, mode, letter):
            if kind == "Q" and mode == "zero":
                return ()
            return (((l, kind, mode), (r, letter)),)

        out = [
            tuple(tuple(p + ((r, "N"),) for p in part) for part in layer)
            for layer in layers(s, a)
        ]
        x, y, z = out[0]
        extra = cut("Q", first, a)
        out[0] = x + extra, y, z + extra
        out.append(
            (
                cut("Q", second, LAYOUT_FLIP[a]),
                cut("P", second, LAYOUT_FLIP[a]),
                cut("P", "zero", LAYOUT_FLIP[a]),
            )
        )
        return tuple(out)

    @cache
    def mass(factors, marked=False):
        value = 1
        for unit in factors:
            if len(unit) == 2:
                i, a = unit
                value *= (
                    count.free(SLOT_WIDTHS[-1 - i]) if i < 0 else nodes[i].weights[a]
                )
            elif not marked:
                l, kind, mode = unit
                value *= side_weight(nodes[l], mode, sides, count)[kind == "Q"]
        return value

    @cache
    def parts(j, token):
        i, a = token
        if i == -1:
            require(a == "B", "invalid free slot")
            return (Piece(token, ((-1 - j, "B"),)),)
        require(
            0 <= i < len(nodes)
            and nodes[i].width == SLOT_WIDTHS[j]
            and a in LAYOUT_FLIP,
            "invalid token",
        )
        if a in FIXED:
            return (Piece(token, (token,)),)
        letter = "A" if a in "AY" else "D"
        col = 0 if a == "N" else 1 if a in "AD" else 2
        out = tuple(Piece(token, p) for layer in layers(i, letter) for p in layer[col])
        require(sum(mass(x.factors) for x in out) == nodes[i].weights[a], "token mass")
        return out

    def expand(cell):
        for triple in cell:
            require(len(triple) == 3, "wrong number of slots")
            for j, t in enumerate(triple):
                parts(j, t)
        if len(cell) == 1:
            yield from product(*(parts(j, t) for j, t in enumerate(cell[0])))
            return
        u, v = cell
        j = 0 if u[0][1] == "X" else 1
        require(
            u[1 - j] == v[1 - j]
            and u[j][1] == v[2][1] == "X"
            and u[2][1] == v[j][1] == "D",
            "cell shape",
        )
        require(u[j][0] == v[j][0] and u[2][0] == v[2][0], "layer nodes differ")
        for a, b in product(layers(u[j][0], "D"), layers(v[2][0], "D")):
            x, y, z = (sum(map(mass, group)) for group in a)
            w, c, d = (sum(map(mass, group)) for group in b)
            plan = ((2, 1), (1, 0)) if z * c + y * w >= x * c + y * d else ((0, 1), (1, 2))
            for left_i, right_i in plan:
                for fixed_p, p, q in product(parts(1 - j, u[1 - j]), a[left_i], b[right_i]):
                    row = [fixed_p, fixed_p, None]
                    row[j] = Piece((u[j][0], "NDX"[left_i]), p)
                    row[2] = Piece((u[2][0], "NDX"[right_i]), q)
                    yield tuple(row)

    def apply_marks(rows, runs):
        indices = (marks for *marks, n in runs for _ in range(n))
        for row, marks in zip(rows, indices, strict=True):
            require(len(set(marks)) == len(marks) <= 2, "invalid list of slots")
            for level, a in enumerate(marks, 1):
                require(a in (1, 2, 3), "invalid slot to mark")
                p = row[a - 1]
                l, kind, mode = p.factors[0]
                require(
                    mode in ("flat", "own")
                    and 5 <= nodes[l].width <= 45
                    and nodes[l].ordinary,
                    "invalid marked side",
                )
                row = row[: a - 1] + (p._replace(marked=level),) + row[a:]
            yield row

    def tags(row):
        result = [None] * sum(bool(x.marked) for x in row)
        for j, x in enumerate(row):
            if x.marked:
                i, a, _ = x.factors[0]
                result[x.marked - 1] = j, nodes[i].width // 5, a
        return result

    def conditional(x, y):
        for p, q in zip(x, y):
            if p == q:
                continue
            return p[:2] == q[:2]
        return False

    @cache
    def separated(x, y):
        i, a = x.token
        j, b = y.token
        if min(i, j) < 0:
            return False
        if not (x.marked or y.marked) or a in FIXED or b in FIXED:
            if compare(i, a, j, b):
                return True
        for p, q in zip(reversed(x.factors), reversed(y.factors)):
            if nodes[p[0]].width != nodes[q[0]].width:
                break
            if len(p) == len(q) == 2 and compare(*p, *q):
                return True
            if len(p) == len(q) == 3 and p[0] == q[0] and p[1] != q[1]:
                e = "marked" if x.marked else p[2]
                f = "marked" if y.marked else q[2]
                if p[1] == "P":
                    e, f = f, e
                return e == f != "marked" or f == "own"
        return False

    cells = [tuple(tuple(map(tuple, triple)) for triple in cell) for cell in layout["cells"]]
    original = [list(expand(cell)) for cell in cells]
    marked = [
        list(apply_marks(rows, runs))
        for rows, runs in zip(original, layout["marks"], strict=True)
    ]
    blocks = layout["blocks"]

    def check_blocks(rows):
        words, ids = [], []
        sizes = [Counter() for _ in blocks]
        for b, block in enumerate(blocks):
            require(block and all(0 <= i < len(rows) for i in block), "invalid block")
            for i in block:
                for row in rows[i]:
                    ids.append(b)
                    words.append(row)
                    key = tuple(t[1:] for t in tags(row))
                    sizes[b][key] += prod(mass(x.factors, x.marked) for x in row)
        matches = conflict_index(words, separated)
        masks = [
            sum(1 << i for i, b in enumerate(ids) if b == j)
            for j in range(len(blocks))
        ]
        labels = list(map(tags, words))
        edges = [[i != j for j in range(len(blocks))] for i in range(len(blocks))]
        for i, row in enumerate(words):
            bits = matches(row) & ((1 << i) - 1)
            a = ids[i]
            for b, mask in enumerate(masks):
                if a != b and not edges[a][b]:
                    continue
                clash = bits & mask
                while clash:
                    j = clash.bit_length() - 1
                    if not conditional(labels[i], labels[j]):
                        require(a != b, "conflict within block")
                        edges[a][b] = edges[b][a] = False
                        break
                    clash ^= 1 << j
        return sizes, edges

    left, left_edges = check_blocks(marked)
    right, right_edges = check_blocks(original)
    pairs = layout["rows"]
    require(
        all(len(row) == 2 and all(0 <= i < len(blocks) for i in row) for row in pairs),
        "terminal shape",
    )
    edges = (left_edges, right_edges)
    tagged = [tuple(enumerate(row)) for row in pairs]
    separated_rows(tagged, lambda x, y: edges[x[0]][x[1]][y[1]])
    separated_rows(tagged, lambda x, y: left_edges[x[1]][y[1]])
    grouped = Counter()
    for i, j in pairs:
        for tag, value in left[i].items():
            grouped[tag] += value * right[j][()]
    result = Counter()
    for key, value in grouped.items():
        if len(key) < 2:
            result[key[0] if key else None] += value
    pair_keys = {(key[0], key[1][0]) for key in grouped if len(key) == 2}
    for s, k in pair_keys:
        p_val, q_val = (grouped[s, (k, a)] for a in "PQ")
        value = sum(
            w * (p_val ** (4 - i.bit_count())) * (q_val ** i.bit_count())
            for i, w in enumerate(subcodes[k])
        )
        require(value > 0, "empty secondary family")
        result[s] += isqrt(isqrt(value))
    require(
        result[None] > 0
        and all(result[k, a] > 0 for k in range(1, 10) for a in "PQ"),
        "missing coefficient",
    )
    return result, left


def lower_grid(x: Fraction) -> Fraction:
    return Fraction((x * GRID) // 1, GRID)


@dataclass(frozen=True)
class Mass:
    value: Fraction = Fraction(0)
    counts: tuple = (Fraction(0),) * 9

    def __add__(self, other):
        return Mass(
            self.value + other.value,
            tuple(a + b for a, b in zip(self.counts, other.counts, strict=True)),
        )

    def __mul__(self, other):
        return Mass(
            self.value * other.value,
            tuple(
                a * other.value + b * self.value
                for a, b in zip(self.counts, other.counts, strict=True)
            ),
        )

    def quarter(self):
        require(self.value > 0, "empty group of four")
        ratio = Fraction(GRID ** 4, 1) / (self.value ** 3)
        factor = Fraction(isqrt(isqrt(ratio.numerator // ratio.denominator)), GRID)
        require(factor > 0, "empty fourth-root bound")
        return Mass(
            factor * self.value,
            tuple(factor * v / Fraction(4) for v in self.counts),
        )


def batch_lists(layout):
    return (
        {tuple(b) for _, *b in layout["left"]}
        | {tuple(b) for _, _, *b in layout["right"]}
        | {(k,) * 4 for k in ANCHOR_WIDTHS}
    )


def check_anchors(layout, tables, anchors_map, blocks, count):
    denominator = layout["denominator"]
    require(type(denominator) is int and denominator > 0, "denominator")

    def number(n):
        require(type(n) is int and n > 0, "positive numerator")
        return Fraction(n, denominator)

    def weight(n, length):
        return lower_grid(Fraction(n, count.free(length)))

    gamma = dict(zip(ANCHOR_WIDTHS, map(number, layout["prices"]), strict=True))
    c = {
        s: weight(v, 300 - (5 * s[0] if s else 0))
        for s, v in anchors_map.items()
    }
    require(0 < c[None] < 1, "unmarked anchor coefficient")
    rows = {}
    for batch, bins in tables.items():
        rows[batch] = []
        for mask, n in enumerate(bins):
            types = tuple((k, "PQ"[(mask >> i) & 1]) for i, k in enumerate(batch))
            rows[batch].append((types, weight(n, 5 * sum(batch))))

    right = defaultdict(Mass)
    probabilities = Counter()
    for numerator, j, *batch in layout["right"]:
        require(type(j) is int and 0 <= j < len(batch), "distinguished entry")
        chance = number(numerator)
        probabilities[batch[j]] += chance
        other = batch[:j] + batch[j + 1:]
        for types, w in rows[tuple(batch)]:
            value = lower_grid(
                chance
                * w
                * prod(
                    c[t] / gamma[t[0]]
                    for i, t in enumerate(types)
                    if i != j
                )
            )
            right[types[j]] += Mass(
                value, tuple(value * other.count(k) for k in ANCHOR_WIDTHS)
            )
    require(all(probabilities[k] == 1 for k in ANCHOR_WIDTHS), "probability sums")

    local = [
        {
            seq: weight(v, 150 - 5 * sum(k for k, _ in seq))
            for seq, v in row.items()
        }
        for row in blocks
    ]
    totals = [
        sum(
            (prod((right[t] for t in seq), start=Mass(w)) for seq, w in row.items()),
            Mass(),
        )
        for row in local
    ]
    grouped = defaultdict(Mass)
    for i, j in layout["rows"]:
        for seq, w in local[i].items():
            grouped[seq] += Mass(w) * totals[j]

    def fill(batch, lookup):
        return sum(
            (prod((lookup(t) for t in types), start=Mass(w)) for types, w in rows[batch]),
            Mass(),
        )

    pair_keys = {(seq[0], seq[1][0]) for seq in grouped if len(seq) == 2}
    for s, k in pair_keys:
        group = fill((k,) * 4, lambda t: grouped[s, t])
        grouped[(s,)] += group.quarter()

    support = Counter()
    contributions = []
    for numerator, *batch in layout["left"]:
        beta = number(numerator)
        for k in batch:
            support[k] += beta
        group = fill(tuple(batch), lambda t: grouped[(t,)])
        contributions.append((beta, group, batch))
    z = Fraction(1) - sum(support.values(), Fraction(0))
    require(0 < z < grouped[()].value, "unmarked target surplus")
    require(all(support[k] > 0 for k in ANCHOR_WIDTHS), "unused first width")
    for _, group, batch in contributions:
        require(
            group.value >= prod((support[k] for k in batch), start=Fraction(1)),
            "target batch inequality",
        )

    contributions.append((z, grouped[()], []))
    demand = [
        sum(
            (p * m.counts[k - 1] / m.value for p, m, _ in contributions),
            Fraction(0),
        )
        for k in ANCHOR_WIDTHS
    ]
    scale = sum(demand, Fraction(0)) / (Fraction(1) - c[None])
    require(
        all(0 < demand[k - 1] <= scale * gamma[k] for k in ANCHOR_WIDTHS),
        "anchor supply",
    )
    surplus = (grouped[()].value - z) * GRID
    return surplus.numerator // surplus.denominator


def ast_hygiene_check():
    tree = ast.parse(Path(__file__).read_text())
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError(f"assert statement found at line {node.lineno}")
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise RuntimeError(f"Float literal found at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise RuntimeError(f"float builtin referenced at line {node.lineno}")


def run_negative_controls(data, mira_edit, patch, layout, base_data, tables, anc, blk, count):
    passed = 0
    total = 8

    # NC1: Corrupt a 5-coordinate factor with an adjacent point
    try:
        f, _, _ = base_factors(data["bpz_seed"])
        bad = list(f["B"])
        bad.append((bad[0] + 1) % LIMIT)
        independent(bad)
        raise RuntimeError("NC1 failed to reject adjacent 5D points")
    except ValueError:
        passed += 1

    # NC2: Corrupt 10-coordinate exchange fiber with a conflicting point
    try:
        f, even, odd = base_factors(data["bpz_seed"])
        bad_ex = data["exchanges"] + "\n+ 0 0\n+ 0 1\n"
        check_ten(f, even, odd, bad_ex)
        raise RuntimeError("NC2 failed to reject 10D fiber conflict")
    except ValueError:
        passed += 1

    # NC3: Corrupt a side-book row in width 7 to collide with row 0
    try:
        bad_patch = list(patch) + [[7, 1, j, 217] for j in range(7)]
        side_codes(data, mira_edit, count, bad_patch)
        raise RuntimeError("NC3 failed to reject colliding side-book row")
    except ValueError:
        passed += 1

    # NC4: Corrupt upgraded BATCH_WORDS[4] by swapping an incompatible N -> Z
    try:
        bad_words = {k: list(v) for k, v in BATCH_WORDS.items()}
        bad_words[4] = ["ZHNX" if w == "HXNX" else w for w in bad_words[4]]
        verify_batches(base_data[0], bad_words)
        raise RuntimeError("NC4 failed to reject conflicting BATCH_WORDS[4] mutation")
    except ValueError:
        passed += 1

    # NC5: Corrupt frame WORDS[2] with a duplicate word
    try:
        bad_words = dict(BATCH_WORDS)
        bad_words[2] = list(BATCH_WORDS[2]) + ["BB"]
        verify_batches(base_data[0], bad_words)
        raise RuntimeError("NC5 failed to reject duplicate frame word")
    except ValueError:
        passed += 1

    # NC6: Corrupt terminal layout["rows"] with a duplicate pair
    try:
        bad_layout = copy.deepcopy(layout)
        bad_layout["rows"].append(bad_layout["rows"][0])
        subcodes = {k: tables[(k,) * 4] for k in ANCHOR_WIDTHS}
        seed_sz, sides_map, _ = side_codes(data, mira_edit, count, patch)
        coefficients(seed_sz, sides_map, bad_layout, count, subcodes)
        raise RuntimeError("NC6 failed to reject duplicate terminal row")
    except ValueError:
        passed += 1

    # NC7: Inflate rate above threshold (3.258849408115024)
    try:
        bad_count = Counting("3.258849408115024")
        s_sz, s_map, bd = side_codes(data, mira_edit, bad_count, patch)
        bt = batch_weights(bd, bad_count, batch_lists(layout))
        sc = {k: bt[(k,) * 4] for k in ANCHOR_WIDTHS}
        a2, b2 = coefficients(s_sz, s_map, layout, bad_count, sc)
        check_anchors(layout, bt, a2, b2, bad_count)
        raise RuntimeError("NC7 failed to reject inflated rate")
    except ValueError:
        passed += 1

    # NC8: Tamper with anchor price prices[0] (lower by 1%)
    try:
        bad_layout = copy.deepcopy(layout)
        bad_layout["prices"][0] = bad_layout["prices"][0] * 99 // 100
        check_anchors(bad_layout, tables, anc, blk, count)
        raise RuntimeError("NC8 failed to reject tampered anchor price")
    except ValueError:
        passed += 1

    require(passed == total, f"Negative controls: {passed}/{total}")
    return passed, total


def main():
    ast_hygiene_check()
    data = read_pinned_data(HERE / "data")
    mira_edit = read_pinned_json("mira_sides.json")
    patch = read_pinned_json("side_patch.json")
    layout = read_pinned_json("layout_v2.json")

    # 1. Reproduce Sparks X002 reference cardinality exactly
    exact_one = Counting()
    ref_seed, ref_sides, _ = side_codes(data, {}, exact_one)
    cert = data["certificate"]
    require(
        {k: (p + q, q) for k, (p, q) in ref_sides.items()}
        == {int(k): tuple(map(int, v)) for k, v in cert["sideCounts"].items()},
        "reference side counts mismatch",
    )
    ref_m = reference_size(data, ref_seed, ref_sides, exact_one)
    require(ref_m == int(cert["M"]), "reference M mismatch")

    # 2. Verify strict rate dominance over live record, PR #1088, and PR #1101
    bound_frac = Fraction(LOWER_STR)
    live_frac = Fraction(LIVE_RECORD_STR)
    pr1088_frac = Fraction(PR1088_STR)
    pr1101_frac = Fraction(PR1101_STR)
    require(bound_frac > live_frac, "must beat live record")
    require(bound_frac > pr1088_frac, "must beat PR #1088")
    require(bound_frac > pr1101_frac, "must beat PR #1101")

    # 3. Verify patched side codes (821 slot upgrades across widths 7, 8, 9)
    count = Counting(LOWER_STR)
    seed_sz, sides_map, base_data = side_codes(data, mira_edit, count, patch)
    length = 2 * sum(SLOT_WIDTHS)
    require(length == 300, "base length must be 300")

    # 4. Verify upgraded frame trees, upgraded BATCH_WORDS[4], marked construction, and anchor LP
    tables = batch_weights(base_data, count, batch_lists(layout))
    subcodes = {k: tables[(k,) * 4] for k in ANCHOR_WIDTHS}
    anc, blk = coefficients(seed_sz, sides_map, layout, count, subcodes)
    surplus = check_anchors(layout, tables, anc, blk, count)
    require(surplus > 0, "nonpositive unmarked surplus")

    # 5. Run 8/8 planted-error negative controls
    nc_pass, nc_total = run_negative_controls(
        data, mira_edit, patch, layout, base_data, tables, anc, blk, count
    )

    print("C_9a v2 (Shannon capacity of C_7) VERIFIED")
    print(f"  Exact rational lower bound: {bound_frac.numerator}/{bound_frac.denominator}")
    print(f"  Strict decimal lower bound: > {LOWER_STR}")
    print(f"  Gain over live record 9a.md: +{bound_frac - live_frac}")
    print(f"  Gain over PR #1088:          +{bound_frac - pr1088_frac}")
    print(f"  Gain over PR #1101 (v1):     +{bound_frac - pr1101_frac}")
    print(f"  Unmarked surplus (10^-45):   {surplus}")
    print("  AST hygiene (zero-float, zero-assert): PASS")
    print(f"  Negative controls:           {nc_pass}/{nc_total} PASS")


if __name__ == "__main__":
    main()
