#!/usr/bin/env python3
"""Standalone pure-Python-stdlib zero-float verifier for Constant 18a (Marton / PFR Upper Bound).

Verifies `c18a_v2_cert.json.gz` from first principles using ONLY Python standard library
exact integer and `fractions.Fraction` arithmetic (ZERO floats anywhere in the file,
ZERO third-party dependencies, Python 3.9+ compatible).

Usage:
    python3 -W error verify_c18a_v2.py
"""
import argparse
import copy
import gzip
import json
import sys
import time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
U2026_COVER = F(312380397, 62500000)             # 4.998086352 ([U2026])
LIVE_RECORD_COVER = F(4986800651, 1000000000)    # 4.986800651 ([Iqb2026h])
PR1062_COVER = F(4986140568960, 1000000000000)   # 4.986140568960 (PR #1062)
PR1100_COVER = F(2492945963, 500000000)          # 4.985891926 (PR #1100)
ELEMENTARY_START = F(16)


def _require(cond, msg="Verification check failed"):
    if not cond:
        raise ValueError(msg)

xx, ss, goal = {-2: 1}, {-3: 1}, {-1: 1}


def fmt_frac(q: F, digits: int = 12) -> str:
    """Format an exact Fraction as a fixed-point decimal string using integer arithmetic only."""
    sign = "-" if q < 0 else ""
    a = -q if q < 0 else q
    scale = 10 ** digits
    scaled = (a.numerator * scale) // a.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def _bc(n: int) -> int:
    return n.bit_count() if hasattr(int, "bit_count") else bin(n).count("1")


def lin(*terms):
    out = Counter()
    for k, row in terms:
        for i, v in row.items():
            out[i] += k * v
    return {i: v for i, v in out.items() if v}


def add(*a):
    return lin(*[(1, x) for x in a])


def diff(a, b):
    return lin((1, a), (-1, b))


def times(k, a):
    return lin((k, a))


def indices(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a ^= b


def reduce_vec(v, w):
    for r in w:
        if v >> (r.bit_length() - 1) & 1:
            v ^= r
    return v


@lru_cache(maxsize=300000)
def space(rows):
    basis = {}
    for value in rows:
        v = reduce_vec(value, tuple(basis[k] for k in sorted(basis, reverse=True)))
        if v:
            k = v.bit_length() - 1
            for i, old in list(basis.items()):
                if old >> k & 1:
                    basis[i] ^= v
            basis[k] = v
    return tuple(basis[k] for k in sorted(basis, reverse=True))


def join(w, *v):
    return space(w + tuple(v))


def supp(w):
    s = 0
    for v in w:
        s |= v
    return s


def parts(w):
    blocks = []
    for r in w:
        block = r
        other = []
        for b in blocks:
            if b & r:
                block |= b
            else:
                other.append(b)
        blocks = other + [block]
    return blocks


def remap(v, ii):
    return sum(1 << j for j, i in enumerate(ii) if v >> i & 1)


def orth(w, n):
    piv = {v.bit_length() - 1 for v in w}
    return space(
        tuple(
            (1 << j) | sum(1 << (v.bit_length() - 1) for v in w if v >> j & 1)
            for j in range(n)
            if j not in piv
        )
    )


@lru_cache(maxsize=150000)
def basis_histogram(counts):
    order = len(counts)

    def walk(seq):
        if len(seq) == order:
            return tuple(counts[i] for i in seq)
        candidates = [
            (tuple(counts[z ^ i] for i in seq), z)
            for z in range(1, order)
            if z not in seq
        ]
        best = max(v for v, _ in candidates)
        return max(
            walk(seq + tuple(z ^ i for i in seq)) for v, z in candidates if v == best
        )

    return walk((0,))


@lru_cache(maxsize=125000)
def compact_key(W, bits):
    n = len(bits)
    dual = 2 * len(W) > n
    cols = orth(W, n) if dual else W
    r = len(cols)
    if r >= 5:
        for side, code in [("parallel", W), ("series", orth(W, n))]:
            groups = {}
            for i in range(n):
                col = sum(1 << j for j, v in enumerate(code) if v >> i & 1)
                groups.setdefault(col, []).append(i)
            if all(len(g) == 1 for g in groups.values()):
                continue
            groups = list(groups.values())
            ii = tuple(g[0] for g in groups)
            small = space(tuple(remap(v, ii) for v in code))
            if side == "series":
                small = orth(small, len(groups))
            labels = tuple(
                bits[g[0]] if len(g) == 1 else repr((side, sorted(bits[i] for i in g)))
                for g in groups
            )
            return ("collapsed", n, side, compact_key(small, labels))
        return ("label", bits, W)
    palette = sorted(set(bits))
    k = len(palette)
    counts = [[0] * k for _ in range(1 << r)]
    for j, c in enumerate(bits):
        v = sum((1 << i) for i, a in enumerate(cols) if a >> j & 1)
        counts[v][palette.index(c)] += 1
    counts = tuple(map(tuple, counts))
    return (n, dual, r, tuple(palette), basis_histogram(counts))


@lru_cache(maxsize=250000)
def code_key(w, colors):
    ii = tuple(indices(supp(w)))
    bits = tuple(colors[i] for i in ii)
    W = tuple(remap(v, ii) for v in w)
    return compact_key(W, bits)


def flag(w, v):
    w = space(tuple(w))
    v = reduce_vec(v, w)
    if not v:
        raise ValueError("posterior has determined output")
    keep = v
    for b in parts(w):
        if b & v:
            keep |= b
    return tuple(r for r in w if r & keep), v


def decode_f(f):
    return flag(tuple(f[0]), f[1])


def shifted(f, n):
    w, v = f
    return tuple(r << n for r in w), v << n


def intersection(w, z):
    piv = {}
    common = []
    for a in w:
        b = reduce_vec(a, z)
        while b:
            k = b.bit_length() - 1
            if k not in piv:
                piv[k] = (b, a)
                break
            c, t = piv[k]
            b ^= c
            a ^= t
        else:
            common.append(a)
    return space(tuple(common))


def pair_mask(v):
    mask = 0
    for i in indices(v):
        mask |= 1 << (i // 2)
    return mask


def paired_blocks(w):
    masks = parts(space(tuple(w)))
    result = []
    for b in masks:
        b = pair_mask(b)
        other = []
        for t in result:
            if b & t:
                b |= t
            else:
                other.append(t)
        result = other + [b]
    return result


@lru_cache(maxsize=50000)
def pair_key(w, v=None):
    used = tuple(indices(pair_mask(supp(w) | (v or 0))))
    n = len(used)
    _require(n <= 6)
    best = None
    for perm in permutations(used):
        for flips in range(1 << n):
            def transform(a):
                out = 0
                for j, i in enumerate(perm):
                    pair = (a >> (2 * i)) & 3
                    if flips >> j & 1:
                        pair ^= pair >> 1
                    out |= pair << (2 * j)
                return out

            z = space(tuple(transform(a) for a in w))
            key = z if v is None else (z, reduce_vec(transform(v), z))
            if best is None or key < best:
                best = key
    return best


@lru_cache(maxsize=1)
def cluster_permutations():
    perms = []
    for exchange, s0, s1, f0, f1 in product(range(2), range(2), range(2), range(4), range(4)):
        table = []
        for v in range(64):
            image = 0
            for j in range(2):
                block = (v >> (3 * j)) & 7
                c, a, b = block & 1, (block >> 1) & 1, block >> 2
                flip = (f0, f1)[j]
                c ^= (a & (flip & 1)) ^ (b & (flip >> 1))
                if (s0, s1)[j]:
                    a, b = b, a
                image |= (c | (a << 1) | (b << 2)) << (3 * (j ^ exchange))
            table.append(image)
        perms.append(tuple(table))
    return perms


@lru_cache(maxsize=2048)
def cluster_key(w):
    return min(space(tuple(table[v] for v in w)) for table in cluster_permutations())


class Diagram:
    """Exact binary-copy entropy and penalty functional diagram (zero-float)."""

    ALLOWED_KL_TAGS = {
        "minor", "column_gain", "klupper", "sub", "pos", "fiberpos",
        "cond", "revcond", "bridge", "conv", "revconv",
        "klpos", "klflag", "shearer", "lift_ineq", "channel_loss",
        "triangle", "noise_gain", "series_gain", "cyc",
        "klself_match", "klself_mix", "klself_ensemble",
    }
    ALLOWED_INNER_TAGS = {
        "x", "s", "minor", "column_gain", "direct", "usub_multi", "uinfo", "uminfo",
        "sub", "usub", "pos", "fiberpos", "drop", "reflect",
        "cond", "revcond", "ucond", "urevcond", "anycyc",
        "psub", "pcond", "prevcond", "bridge", "pconv", "prevconv",
        "pcyc", "pmatch", "pmix", "conv", "revconv",
        "ensemble", "match", "mix", "cyc", "ucyc", "rotate",
        "shearer", "ushearer", "cluster_sub", "lift_ineq",
        "channel_loss", "triangle", "noise_gain", "series_gain",
    }

    def __init__(self, mode):
        _require(mode in ("one", "gen", "outer", "inner", "kl"))
        self.mode = mode
        self.symbols = {}
        self.colors = ("X",) * 256
        self.ref = mode == "one"
        self.kl = mode == "kl"
        if mode == "gen":
            self.colors = tuple("XY"[i % 2] for i in range(256))
        self.special = ("C",) + self.colors
        self.kl_cap = None

    def var(self, k):
        if k not in self.symbols:
            self.symbols[k] = len(self.symbols) + 1
        return {self.symbols[k]: 1}

    @lru_cache(maxsize=60000)
    def H(self, w):
        w = space(w)
        out = []
        for b in parts(w):
            z = tuple(v for v in w if v & b)
            if self.ref or _bc(b) > 1:
                key = code_key(z, self.colors)
                if self.mode == "gen":
                    swapped = tuple("Y" if c == "X" else "X" for c in self.colors)
                    key = min(key, code_key(z, swapped), key=repr)
                out.append(self.var(("H", key)))
        return add(*out)

    @lru_cache(maxsize=60000)
    def U(self, w):
        _require(self.mode == "inner")
        w = space(w)
        p = space(tuple(v >> 1 for v in w))
        if not w:
            return {}
        if 1 in w:
            return add(diff(ss, xx), self.H(p))
        if len(w) == 1 and _bc(w[0] >> 1) == 1:
            return times(F(1, 2), ss)
        return self.var(("U", code_key(p, self.colors)))

    @lru_cache(maxsize=100000)
    def h(self, f):
        w, v = f
        return diff(self.H(join(w, v)), self.H(w))

    @lru_cache(maxsize=100000)
    def R(self, f):
        w, v = flag(*f)
        if not w and _bc(v) == 1:
            return {}
        _require(not self.ref)
        enc = space(tuple(a << 1 for a in w) + ((v << 1) | 1,))
        key = code_key(enc, self.special)
        if self.mode == "gen":
            swapped = ("C",) + tuple("Y" if c == "X" else "X" for c in self.colors)
            key = min(key, code_key(enc, swapped), key=repr)
        return self.var(("R", key))

    def hu(self, w, v):
        return diff(self.U(join(w, v)), self.U(w))

    @lru_cache(maxsize=60000)
    def RU(self, w, v):
        _require(self.mode == "inner" and reduce_vec(v, w))
        if 1 in w:
            return self.R((space(tuple(t >> 1 for t in w)), v >> 1))

        def encode(ww, vv):
            z = space(tuple(a << 1 for a in ww) + ((vv << 1) | 1,))
            return code_key(z, ("mark",) + self.special)

        p = space(tuple(t >> 1 for t in w))
        bare = tuple(t << 1 for t in p)
        u = 1 if not reduce_vec(v >> 1, p) else (v >> 1) << 1
        return self.var(("RU", encode(bare, u)))

    @lru_cache(maxsize=55000)
    def PH(self, w):
        _require(self.mode == "inner")
        w = space(w)
        terms = []
        for b in paired_blocks(w):
            z = tuple(r for r in w if pair_mask(r) & b)
            if _bc(b) == 1:
                idx = next(indices(b))
                terms.append(self.U(tuple(r >> (2 * idx) for r in z)))
            else:
                terms.append(self.var(("PH", pair_key(z))))
        return add(*terms)

    def ph(self, w, v):
        return diff(self.PH(join(w, v)), self.PH(w))

    @lru_cache(maxsize=40000)
    def PR(self, w, v):
        w = space(w)
        v = reduce_vec(v, w)
        _require(v)
        used = pair_mask(v)
        for b in paired_blocks(w):
            if b & used:
                used |= b
        z = tuple(r for r in w if pair_mask(r) & used)
        if _bc(used) == 1:
            i = 2 * next(indices(used))
            return self.RU(tuple(r >> i for r in z), v >> i)
        return self.var(("PR", pair_key(z, v)))

    def pcost(self, f):
        return diff(self.PR(*f), self.ph(*f))

    def pd(self, f, g):
        w, v = f
        z, u = g
        _require(not (pair_mask(supp(w) | v) & pair_mask(supp(z) | u)))
        base = space(w + z)
        return lin(
            (1, self.ph(base, v ^ u)),
            (-F(1, 2), self.ph(w, v)),
            (-F(1, 2), self.ph(z, u)),
        )

    def distance(self, f, g):
        w, v = f
        z, u = g
        _require(not ((supp(w) | v) & (supp(z) | u)))
        base = space(w + z)
        return lin(
            (1, self.H(join(base, v ^ u))),
            (-1, self.H(base)),
            (-F(1, 2), self.h(f)),
            (-F(1, 2), self.h(g)),
        )

    def cost(self, f):
        if self.kl:
            return add(times(2, self.R(f)), self.h(f))
        return diff(self.R(f), self.h(f))

    def cyclic(self, H_fn, w, v, k):
        _require(len(w) == len(k) + 1 and all(reduce_vec(a, w) == 0 for a in k) and reduce_vec(v, w))
        b = next(t for t in w if reduce_vec(t, k))
        sides = add(H_fn(join(k, v)), H_fn(join(k, v ^ b)))
        top = H_fn(join(w, v))
        x = lin((1, sides), (-1, top), (-1, H_fn(k)))
        s = lin((2, H_fn(w)), (1, sides), (-2, top), (-2, H_fn(k)))
        return x, s

    def cluster_entropy(self, w):
        _require(self.mode == "inner")
        w = space(tuple(w))
        _require(not supp(w) >> 6)
        if all(not (r & 7) or not (r & 56) for r in w):
            return add(
                self.U(tuple(r for r in w if r & 7)),
                self.U(tuple(r >> 3 for r in w if r & 56)),
            )
        return self.var(("cluster", cluster_key(w)))

    def substituted_inequality(self, input_flag, name):
        f = decode_f(input_flag)
        _require(name[0] in (
            "minor", "column_gain", "pos", "direct", "sub",
            "channel_loss", "triangle", "noise_gain", "series_gain", "fiberpos",
        ))
        width = (supp(f[0]) | f[1]).bit_length()
        if self.mode == "gen":
            width += width % 2

        def lift(rows, output=0):
            active = tuple(indices(supp(rows) | output))
            copies = {j: shifted(f, width * j) for j in active}
            labels = space(tuple(t for z, _ in copies.values() for t in z))

            def vector(r):
                return sum(copies[j][1] for j in indices(r))

            return labels, space(labels + tuple(vector(r) for r in rows)), vector(output)

        def entropy(w):
            w = space(tuple(w))
            labels, top, _ = lift(w)
            return lin((1, self.H(top)), (-1, self.H(labels)), (-len(w), self.h(f)))

        def potential(g):
            _, w, v = lift(*g)

            def value(state):
                if self.kl:
                    return add(self.cost(state), self.h(state))
                return self.R(state)

            return diff(value((w, v)), value(f))

        child = Diagram("outer")
        child.H, child.R = entropy, potential
        return child.row(name, F(0), [])

    def row(self, name, c, ab, enforce_policy=True):
        tag, *a = name
        if enforce_policy:
            if self.mode == "kl":
                _require(tag in self.ALLOWED_KL_TAGS, f"Disallowed tag in kl mode: {tag}")
            elif self.mode == "inner":
                _require(tag in self.ALLOWED_INNER_TAGS, f"Disallowed tag in inner mode: {tag}")
        if tag.startswith("klself_"):
            _require(self.mode == "kl" and tag[7:] in ("match", "mix", "ensemble"))
            _require(self.kl_cap is not None and self.kl_cap > 0)
            return self.row((tag[7:], *a), self.kl_cap, ab, enforce_policy=False)
        if tag in ("shearer", "ushearer"):
            k, forms = space(tuple(a[0])), tuple(a[1])
            top = space(k + forms)
            _require(2 <= len(forms) <= 64 and len(top) == len(k) + len(forms))
            H_fn = self.U if tag == "ushearer" else self.H
            faces = [H_fn(space(k + forms[:j] + forms[j + 1:])) for j in range(len(forms))]
            return lin(*[(1, face) for face in faces], (1 - len(forms), H_fn(top)), (-1, H_fn(k)))
        if tag == "cluster_sub":
            w, z = (space(tuple(matrix)) for matrix in a)
            h_fn = self.cluster_entropy
            return lin((1, h_fn(w)), (1, h_fn(z)), (-1, h_fn(intersection(w, z))), (-1, h_fn(space(w + z))))
        if tag == "lift_ineq":
            return self.substituted_inequality(a[0], a[1])
        if tag == "channel_loss":
            w, v, k, shift, noise = a
            w, k = space(tuple(w)), space(tuple(k))
            _require(all(reduce_vec(r, w) == 0 for r in k) and not reduce_vec(shift, w) and reduce_vec(v, w))
            fine, coarse = (w, v), (k, v ^ shift)
            z, u = decode_f(noise)
            _require(not ((supp(w) | v | shift) & (supp(z) | u)))

            def noisy(f):
                labels, output = f
                return space(labels + z), output ^ u

            return lin(
                (1, self.h(coarse)), (-1, self.h(fine)),
                (-1, self.h(noisy(coarse))), (1, self.h(noisy(fine))),
            )
        if tag in ("triangle", "noise_gain", "series_gain"):
            f, g, h_f = map(decode_f, a)
            copies = []
            offset = 0
            for z in (f, g, h_f):
                copies.append(shifted(z, offset))
                offset += (supp(z[0]) | z[1]).bit_length()
                if self.mode == "gen":
                    offset += offset % 2
            f, g, h_f = copies
            if tag == "triangle":
                return lin((1, self.distance(f, g)), (1, self.distance(g, h_f)), (-1, self.distance(f, h_f)))

            def combine(p, q):
                w, v = p
                z, u = q
                if tag == "noise_gain":
                    return space(w + z), v ^ u
                return join(space(w + z), v ^ u), v

            left, right = combine(f, g), combine(g, h_f)
            total = combine(left, h_f)
            row = lin((1, self.h(left)), (1, self.h(right)), (-1, self.h(g)), (-1, self.h(total)))
            return row if tag == "noise_gain" else times(-1, row)
        if tag in ("x", "s"):
            _require(self.mode == "inner")
            return xx if tag == "x" else ss
        if tag in ("minor", "column_gain"):
            w = space(tuple(a[0]))
            full = supp(w)

            def restrict(mask, shorten):
                if shorten:
                    return intersection(w, tuple(1 << i for i in reversed(tuple(indices(mask)))))
                return space(tuple(r & mask for r in w))

            if tag == "minor":
                cut = a[1]
                _require(cut & ~full == 0)
                return lin((1, self.H(w)), (-1, self.H(restrict(cut, True))), (-1, self.H(restrict(full ^ cut, False))))
            direction, mask, j = a[1:]
            bit = 1 << j
            _require(direction in ("delete", "contract") and full & bit)
            _require(mask & ~full == 0 and not (mask & bit))
            shorten = direction == "contract"
            small, ext, large = (restrict(m, shorten) for m in (mask, mask | bit, full ^ bit))
            step = int(shorten)
            _require(len(ext) == len(small) + step and len(w) == len(large) + step)
            return lin((1, self.H(ext)), (-1, self.H(small)), (1, self.H(large)), (-1, self.H(w)))
        if tag == "klupper":
            _require(self.mode == "kl")
            w, v, rep = space(tuple(a[0][0])), a[0][1], a[1]
            _require(reduce_vec(v, w) and not reduce_vec(rep ^ v, w))
            return lin((1, self.H((rep,))), (-1, self.h((w, v))), (-1, self.R((w, v))))
        if tag == "direct":
            _require(self.mode in ("outer", "inner", "gen"))
            f, rep = a
            w, v = space(tuple(f[0])), f[1]
            _require(reduce_vec(v, w) and reduce_vec(rep ^ v, w) == 0)
            return diff(times(2, self.H((rep,))), self.R((w, v)))
        if tag == "usub_multi":
            _require(self.mode == "inner")
            blocks = [space(tuple(block)) for block in a[0]]
            _require(1 <= len(blocks) <= 33)
            top = space(tuple(v for block in blocks for v in block))
            _require(len(top) == sum(map(len, blocks)))
            return diff(add(*(self.U(block) for block in blocks)), self.U(top))
        if tag == "uinfo":
            _require(self.mode == "inner")
            w = space(tuple(a[0]))
            blocks = [space(tuple(b)) for b in a[1]]
            _require(1 not in w and blocks)
            used = 0
            for b in blocks:
                mask = supp(b) >> 1
                _require(mask and not (used & mask) and 1 not in b)
                used |= mask
            total = space(tuple(v for b in blocks for v in b))
            _require(all(reduce_vec(v, total) == 0 for v in w))

            def information(z):
                return diff(self.U(z), self.H(space(tuple(v >> 1 for v in z))))

            return diff(add(*(information(b) for b in blocks)), information(w))
        if tag == "uminfo":
            _require(self.mode == "inner")
            w = space(tuple(a[0]))
            _require(1 not in w)
            projected = space(tuple(v >> 1 for v in w))
            count = _bc(supp(projected))
            return lin((F(count, 2), ss), (1, self.H(projected)), (-1, self.U(w)))
        if tag in ("sub", "usub"):
            w, z = map(lambda b: space(tuple(b)), a)
            H_fn = self.U if tag == "usub" else self.H
            return lin((1, H_fn(w)), (1, H_fn(z)), (-1, H_fn(intersection(w, z))), (-1, H_fn(space(w + z))))
        if tag == "pos":
            _require(not self.ref)
            return self.H(space(tuple(a[0])))
        if tag == "fiberpos":
            f = (space(tuple(a[0][0])), a[0][1])
            matrix = space(tuple(a[1]))
            _require(not self.ref)
            width = (supp(f[0]) | f[1]).bit_length()
            if self.mode == "gen":
                width += width % 2
            copies = [shifted(f, width * j) for j in range(supp(matrix).bit_length())]
            labels = space(tuple(t for w, _ in copies for t in w))
            top = space(labels + tuple(sum(copies[j][1] for j in indices(r)) for r in matrix))
            return lin((1, self.H(top)), (-1, self.H(labels)), (-len(matrix), self.h(f)))
        if tag == "drop":
            w = space(tuple(a[0]))
            _require(1 not in w)
            return diff(self.U(w), self.H(space(tuple(v >> 1 for v in w))))
        if tag == "reflect":
            w = space(tuple(a[0]))
            blocks = [space(tuple(t)) for t in a[1]]
            _require(space(tuple(v for z in blocks for v in z)) == w and sum(map(len, blocks)) == len(w))

            def flip(z):
                return space(tuple(v ^ (_bc(v >> 1) % 2) for v in z))

            q = flip(w)
            return lin(
                *[(1, self.U(z)) for z in blocks + list(map(flip, blocks))],
                (-1, self.U(intersection(w, q))),
                (-1, self.U(space(w + q))),
            )
        if tag in ("cond", "revcond"):
            w, v, z, shift = a
            w, z = space(tuple(w)), space(tuple(z))
            _require(all(reduce_vec(t, w) == 0 for t in z) and reduce_vec(shift, w) == 0 and reduce_vec(v, w))
            f, g = (w, v), (z, v ^ shift)
            loss = diff(self.h(g), self.h(f))
            dr = diff(self.R(g), self.R(f))
            if self.kl:
                return times(-1, dr) if tag == "cond" else add(dr, loss)
            return dr if tag == "cond" else diff(times(2, loss), dr)
        if tag in ("ucond", "urevcond"):
            w, v, z, shift = a
            w, z = space(tuple(w)), space(tuple(z))
            _require(all(reduce_vec(t, w) == 0 for t in z) and reduce_vec(shift, w) == 0 and reduce_vec(v, w))
            dr = diff(self.RU(z, v ^ shift), self.RU(w, v))
            loss = diff(self.hu(z, v ^ shift), self.hu(w, v))
            return dr if tag == "ucond" else diff(times(2, loss), dr)
        if tag == "anycyc":
            w, v, k, i = a
            w, k = space(tuple(w)), space(tuple(k))
            x, s = self.cyclic(self.U, w, v, k)
            aa, bb = ab[i]
            return lin((aa, x), (bb, s), (1, self.RU(w, v)), (-1, self.hu(w, v)), (-1, goal))
        if tag == "psub":
            w, z = map(lambda b: space(tuple(b)), a)
            return lin((1, self.PH(w)), (1, self.PH(z)), (-1, self.PH(intersection(w, z))), (-1, self.PH(space(w + z))))
        if tag in ("pcond", "prevcond"):
            w, v, z, shift = a
            w, z = space(tuple(w)), space(tuple(z))
            _require(all(reduce_vec(t, w) == 0 for t in z) and reduce_vec(shift, w) == 0 and reduce_vec(v, w))
            dr = diff(self.PR(z, v ^ shift), self.PR(w, v))
            loss = diff(self.ph(z, v ^ shift), self.ph(w, v))
            return dr if tag == "pcond" else diff(times(2, loss), dr)
        if tag == "bridge":
            f, g = map(decode_f, a)
            w, v = f
            k, u = g
            common = space(w + k + (u ^ v,))
            _require(reduce_vec(u, common))
            same = self.h((common, u))
            if self.kl:
                return lin((1, self.R(g)), (-1, self.R(f)), (1, self.h(g)), (-1, same))
            return lin((1, self.R(g)), (-1, self.R(f)), (2, self.h(f)), (-2, same))
        if tag in ("pconv", "prevconv"):
            f, g = [(space(tuple(w)), v) for w, v in a]
            self.pd(f, g)
            z = (space(f[0] + g[0]), f[1] ^ g[1])
            gain = diff(self.ph(*z), self.ph(*f))
            dr = diff(self.PR(*z), self.PR(*f))
            return dr if tag == "prevconv" else diff(times(2, gain), dr)
        if tag == "pcyc":
            w, v, k, i = a
            w, k = space(tuple(w)), space(tuple(k))
            x, s = self.cyclic(self.PH, w, v, k)
            aa, bb = ab[i]
            return lin((aa, x), (bb, s), (1, self.pcost((w, v))), (-1, goal))
        if tag in ("pmatch", "pmix"):
            f = (space(tuple(a[0][0])), a[0][1])
            n = 2 * pair_mask(supp(f[0]) | f[1]).bit_length()
            df = self.pd(f, shifted(f, n))
            if tag == "pmatch":
                return lin((c, df), (1, self.pcost(f)), (-1, goal))
            g = (space(tuple(a[1][0])), a[1][1])
            p = F(a[2])
            _require(0 < p < 1)
            q = 1 - p
            ng = 2 * pair_mask(supp(g[0]) | g[1]).bit_length()
            dg = self.pd(g, shifted(g, ng))
            return lin(
                (p, self.pcost(f)), (q, self.pcost(g)),
                (c * p * p, df), (c * 2 * p * q, self.pd(f, shifted(g, n))),
                (c * q * q, dg), (-1, goal),
            )
        if tag in ("conv", "revconv"):
            f, g = map(decode_f, a)
            _require(not ((supp(f[0]) | f[1]) & (supp(g[0]) | g[1])))
            z = (space(f[0] + g[0]), f[1] ^ g[1])
            gain = diff(self.h(z), self.h(f))
            dr = diff(self.R(z), self.R(f))
            if self.kl:
                return times(-1, dr) if tag == "conv" else add(dr, gain)
            return diff(times(2, gain), dr) if tag == "conv" else dr
        if tag in ("klpos", "klflag"):
            _require(self.kl)
            f = decode_f(a[0])
            if tag == "klpos":
                return self.R(f)
            larger, idx, shift = a[1:]
            z = space(tuple(larger))
            w, v = f
            _require(all(reduce_vec(t, z) == 0 for t in w) and reduce_vec(v, z) and reduce_vec(shift, z) == 0)
            u = v ^ shift
            _require(u >> idx & 1)
            k = intersection(z, space(tuple(1 << j for j in indices(supp(z)) if j != idx)))
            return lin((1, self.h((k, u))), (-1, self.h((z, u))), (-1, self.R(f)))
        if tag == "ensemble":
            families = [(decode_f(f), F(p)) for f, p in a[0]]
            _require(all(p > 0 for _, p in families) and sum(p for _, p in families) == 1)
            terms = [(-1, goal)]
            for f, p in families:
                terms.append((p, self.cost(f)))
                n = (supp(f[0]) | f[1]).bit_length()
                for g, q in families:
                    terms.append((c * p * q, self.distance(f, shifted(g, n))))
            return lin(*terms)
        if tag in ("match", "mix"):
            f, g = map(decode_f, a[:2])

            def duplicate(z):
                n = (supp(z[0]) | z[1]).bit_length()
                return shifted(z, n)

            if tag == "match":
                _require(f == g)
                _require(not (not f[0] and _bc(f[1]) == 1), "Forbidden trivial self-match tautology")
                return lin((c, self.distance(f, duplicate(f))), (1, self.cost(f)), (-1, goal))
            p = F(a[2])
            _require(0 < p < 1)
            q = 1 - p
            return lin(
                (p, self.cost(f)), (q, self.cost(g)),
                (c * p * p, self.distance(f, duplicate(f))),
                (c * 2 * p * q, self.distance(f, g)),
                (c * q * q, self.distance(g, duplicate(g))),
                (-1, goal),
            )
        if tag in ("cyc", "ucyc"):
            w, v, k, i = a
            w, k = space(tuple(w)), space(tuple(k))
            if tag == "ucyc":
                _require(1 in w and 1 not in k)
                f = (space(tuple(t >> 1 for t in w)), v >> 1)
                H_fn = self.U
            else:
                f = (w, v)
                H_fn = self.H
            x, s = self.cyclic(H_fn, w, v, k)
            aa, bb = ab[i]
            return lin((aa, x), (bb, s), (1, self.cost(f)), (-1, goal))
        if tag == "rotate":
            _require(self.mode == "inner")
            aa, bb = ab[a[0]]
            return lin((1 + bb, xx), (F(1, 2) * (1 + aa + bb), ss), (-1, goal))
        raise ValueError(f"Unsupported or disallowed row tag: {tag}")

    def primary(self):
        return self.H((3,))


def check_elementary_identities():
    """Verify elementary initialization at 16, inner reflection+drop, and typed fiberpos parity."""
    m = Diagram("one")
    m.colors = tuple(str(i) for i in range(256))
    f = lambda v: ((), v)
    a, b, c, d = 1, 2, 4, 8
    p, q, r, s = a ^ b, c ^ d, a ^ c, a ^ b ^ c ^ d
    cmi = m.row(("sub", space((p, s)), space((r, s))), F(0), [], enforce_policy=False)
    primary = lin(
        (1, m.distance(f(p), f(q))),
        (1, m.distance(((p,), a), ((q,), c))),
        (1, cmi),
        (-1, m.distance(f(a), f(c))),
        (-1, m.distance(f(b), f(d))),
    )
    _require(not primary, "Four-input elementary identity failed")
    _require(F(14, 16) < 1, "Elementary contraction 14/16 < 1 failed")

    mi = Diagram("inner")
    refl = mi.row(("reflect", (4, 2), ((4,), (2,))), F(0), [])
    cond = mi.row(("drop", (6,)), F(0), [])
    _require(add(refl, cond) == lin((1, xx), (1, ss), (-1, mi.H((3,)))), "Inner reflection+drop identity failed")

    typed = Diagram("gen")
    two_copies = typed.row(("fiberpos", ((), 1), (3,)), F(0), [], enforce_policy=False)
    _require(two_copies == typed.H((5,)) and two_copies != typed.H((3,)), "Typed fiberpos parity check failed")


def verify_identity_exact(entry, model, diagonal, curve, expected):
    """Exact zero-float integer+Fraction check of one weighted identity."""
    _require("weight_denominator" in entry, f"{entry.get('id')}: missing weight_denominator")
    encoded = [entry["weight_denominator"], *(value for _, value in entry["weights"])]
    _require(all(
        isinstance(val, str) and val.isascii() and val.isdecimal()
        for val in encoded
    ), f"{entry.get('id')}: non-decimal weight encoding")
    denominator = int(encoded[0])
    multipliers = [int(val) for val in encoded[1:]]
    _require(denominator > 0, f"{entry.get('id')}: nonpositive denominator")
    _require(multipliers and all(w > 0 for w in multipliers), f"{entry.get('id')}: nonpositive multiplier")

    totals = {}
    for (name, _), mult in zip(entry["weights"], multipliers):
        row_vec = model.row(name, diagonal, curve, enforce_policy=True)
        for key, coeff in row_vec.items():
            d_cnt = totals.setdefault(key, Counter())
            d_cnt[coeff.denominator] += mult * coeff.numerator

    for key in totals.keys() | expected.keys():
        accum = sum((F(n, d) for d, n in totals.get(key, {}).items() if n), F(0))
        target_val = denominator * expected.get(key, F(0))
        _require(accum == target_val, f"{entry['id']}: exact coordinate mismatch at key={key}")


def check_reported_bounds(exact_ckl, rep):
    """Exact rational check of reported headline bounds against live record and PR #1062."""
    exact_c18 = 1 + exact_ckl
    _require(0 < exact_ckl < 4, "Universal KL bound not below 4")
    _require(0 < exact_c18 < 5, "Covering exponent not below 5")
    _require(exact_c18 < LIVE_RECORD_COVER, "Did not strictly beat live record (4.986800651)")
    _require(exact_c18 < PR1062_COVER, "Did not strictly beat PR #1062 (4.986140568960)")
    _require(exact_c18 < PR1100_COVER, "Did not strictly beat PR #1100 (4.985891926)")
    rep_ckl = F(rep["universal_kl"])
    rep_c18 = F(rep["cover"])
    _require(rep_c18 == 1 + rep_ckl, "reported cover != 1 + universal_kl")
    _require(exact_ckl < rep_ckl, "exact_ckl not strictly below reported universal_kl")
    _require(
        exact_c18 < rep_c18 < PR1100_COVER < PR1062_COVER < LIVE_RECORD_COVER < U2026_COVER,
        "reported cover does not strictly beat PR #1100, PR #1062, and live record",
    )
    return exact_c18, rep_ckl, rep_c18


def verify_certificate_dict(data, quiet=True):
    """Verify full certificate dictionary from first principles (ZERO float arithmetic)."""
    check_elementary_identities()

    start_cap = F(data["elementary_start"])
    _require(start_cap == ELEMENTARY_START, f"Expected elementary_start=16, got {start_cap}")
    kl_trial = F(data["kl_trial"])
    _require(kl_trial > 0, "kl_trial must be strictly positive")

    kab = [tuple(map(F, pair)) for pair in data["kl_curve"]]
    _require(len(kab) > 0 and all(len(p) == 2 and p[0] > 0 and p[1] > 0 for p in kab), "Invalid kl_curve")

    identities = data["identities"]
    _require(isinstance(identities, list) and len(identities) > len(kab))

    results = {}
    expected_klbranches = {f"klbranch{j}" for j in range(len(kab))}
    seen_klstep = False
    prior_kl_bound = start_cap

    for entry in identities:
        tag = entry["id"]
        mode = entry["mode"]
        _require(tag not in results, f"Duplicate identity id: {tag}")
        bound = F(entry["bound"])
        _require(bound > 0, f"{tag}: bound must be strictly positive")

        if tag.startswith("klbranch"):
            _require(not seen_klstep, f"{tag}: klbranch cannot appear after klstep (DAG violation)")
            _require(mode == "inner", f"{tag}: klbranch must have mode=inner")
            idx = entry["target"]
            _require(isinstance(idx, int) and 0 <= idx < len(kab), f"{tag}: invalid target index")
            _require(tag == f"klbranch{idx}", f"{tag}: id/target mismatch")
            _require(bound < 1, f"{tag}: klbranch contraction failed (bound >= 1)")
            m = Diagram("inner")
            norm = lin((kab[idx][0], xx), (kab[idx][1], ss))
            expected = lin((bound, norm), (-1, goal))
            verify_identity_exact(entry, m, kl_trial, kab, expected)
            results[tag] = bound
        elif tag.startswith("klstep"):
            _require(expected_klbranches <= results.keys(), f"{tag}: klstep before all klbranches verified")
            seen_klstep = True
            _require(mode == "kl", f"{tag}: klstep must have mode=kl")
            _require(entry.get("use_klcurve") is True, f"{tag}: klstep must set use_klcurve=True")
            kl_cap = F(entry["kl_cap"])
            _require(kl_cap >= prior_kl_bound, f"{tag}: circular kl_cap ({kl_cap} < prior {prior_kl_bound})")
            _require(bound < kl_cap, f"{tag}: non-descending klstep ({bound} >= {kl_cap})")
            scale = max(F(1), kl_cap / kl_trial)
            scaled_curve = [(scale * a, scale * b) for a, b in kab]
            m = Diagram("kl")
            m.kl_cap = kl_cap
            norm = m.primary()
            expected = lin((bound, norm), (-1, goal))
            verify_identity_exact(entry, m, F(0), scaled_curve, expected)
            results[tag] = bound
            prior_kl_bound = bound
        else:
            raise ValueError(f"Unknown identity id: {tag}")

        if not quiet:
            print(f"  OK {tag:12} {fmt_frac(bound, 12)}  ({len(entry['weights'])} exact multipliers)")

    _require(expected_klbranches <= results.keys(), "Missing klbranch identities")
    klstep_vals = [v for k, v in results.items() if k.startswith("klstep")]
    _require(klstep_vals, "No klstep identities present")

    kl_ratio = max(results[f"klbranch{j}"] for j in range(len(kab)))
    _require(kl_ratio < 1, "KL cyclic bootstrap did not strictly contract")

    exact_ckl = min(klstep_vals)
    exact_c18, rep_ckl, rep_c18 = check_reported_bounds(exact_ckl, data["reported"])

    return {
        "n_identities": len(results),
        "n_klbranches": len(kab),
        "n_klsteps": len(klstep_vals),
        "total_multipliers": sum(len(e["weights"]) for e in identities),
        "kl_ratio": kl_ratio,
        "exact_ckl": exact_ckl,
        "exact_c18": exact_c18,
        "reported_ckl": rep_ckl,
        "reported_c18": rep_c18,
    }


def run_negative_controls(data):
    """Run 14 adversarial negative controls; every single one must be rejected."""
    idx_br0 = next(i for i, e in enumerate(data["identities"]) if e["id"] == "klbranch0")
    idx_st0 = next(i for i, e in enumerate(data["identities"]) if e["id"] == "klstep0")
    idx_st_last = len(data["identities"]) - 1
    idx_st_prev = idx_st_last - 1

    def expect_reject(name, fn):
        try:
            fn()
        except (AssertionError, ValueError, KeyError, ZeroDivisionError) as exc:
            print(f"  [PASS REJECT] {name:40} -> {type(exc).__name__}: {str(exc)[:75]}")
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    kab = [tuple(map(F, p)) for p in data["kl_curve"]]
    kl_trial = F(data["kl_trial"])

    def check_single_klstep(entry, prior_cap=F(16)):
        kl_cap = F(entry["kl_cap"])
        bound = F(entry["bound"])
        _require(kl_cap >= prior_cap, f"circular kl_cap ({kl_cap} < prior {prior_cap})")
        _require(bound < kl_cap, f"non-descending klstep ({bound} >= {kl_cap})")
        scale = max(F(1), kl_cap / kl_trial)
        m = Diagram("kl")
        m.kl_cap = kl_cap
        verify_identity_exact(entry, m, F(0), [(scale * a, scale * b) for a, b in kab], lin((bound, m.primary()), (-1, goal)))

    def check_single_klbranch(entry):
        idx = entry["target"]
        bound = F(entry["bound"])
        _require(bound < 1, f"klbranch contraction failed ({bound} >= 1)")
        m = Diagram("inner")
        norm = lin((kab[idx][0], xx), (kab[idx][1], ss))
        verify_identity_exact(entry, m, kl_trial, kab, lin((bound, norm), (-1, goal)))

    # 1. Perturb one integer multiplier by +1 on final klstep
    def neg_01():
        e = copy.deepcopy(data["identities"][idx_st_last])
        e["weights"][0][1] = str(int(e["weights"][0][1]) + 1)
        check_single_klstep(e, prior_cap=F(data["identities"][idx_st_prev]["bound"]))
    expect_reject("neg_01_perturb_multiplier_plus1", neg_01)

    # 2. Zero multiplier
    def neg_02():
        e = copy.deepcopy(data["identities"][idx_st_last])
        e["weights"][0][1] = "0"
        check_single_klstep(e, prior_cap=F(data["identities"][idx_st_prev]["bound"]))
    expect_reject("neg_02_zero_multiplier", neg_02)

    # 3. Negative multiplier
    def neg_03():
        e = copy.deepcopy(data["identities"][idx_st_last])
        e["weights"][0][1] = "-5"
        check_single_klstep(e, prior_cap=F(data["identities"][idx_st_prev]["bound"]))
    expect_reject("neg_03_negative_multiplier", neg_03)

    # 4. Inject forbidden uniform-only klplus row
    def neg_04():
        e = copy.deepcopy(data["identities"][idx_st_last])
        e["weights"].append([["klplus", [[], 1]], "1"])
        check_single_klstep(e, prior_cap=F(data["identities"][idx_st_prev]["bound"]))
    expect_reject("neg_04_inject_klplus_uniform_leak", neg_04)

    # 5. Inject forbidden general row into klstep
    def neg_05():
        e = copy.deepcopy(data["identities"][idx_st_last])
        e["weights"].append([["general", [[], 1], [[], 2]], "1"])
        check_single_klstep(e, prior_cap=F(data["identities"][idx_st_prev]["bound"]))
    expect_reject("neg_05_inject_general_row", neg_05)

    # 6. Forge circular kl_cap < prior_bound
    def neg_06():
        e = copy.deepcopy(data["identities"][idx_st_last])
        prior_b = F(data["identities"][idx_st_prev]["bound"])
        e["kl_cap"] = str(prior_b - F(1, 1000))
        check_single_klstep(e, prior_cap=prior_b)
    expect_reject("neg_06_circular_kl_cap", neg_06)

    # 7. Non-contracting klbranch (bound = 1)
    def neg_07():
        e = copy.deepcopy(data["identities"][idx_br0])
        e["bound"] = "1"
        check_single_klbranch(e)
    expect_reject("neg_07_non_contracting_klbranch", neg_07)

    # 8. Unscaled kl_curve when kl_cap > kl_trial
    def neg_08():
        e = copy.deepcopy(data["identities"][idx_st0])
        m = Diagram("kl")
        m.kl_cap = F(e["kl_cap"])
        verify_identity_exact(e, m, F(0), kab, lin((F(e["bound"]), m.primary()), (-1, goal)))
    expect_reject("neg_08_unscaled_kl_curve", neg_08)

    # 9. Trivial self-match tautology
    def neg_09():
        e = copy.deepcopy(data["identities"][idx_st_last])
        e["weights"].append([["klself_match", [[], 1], [[], 1]], "1"])
        check_single_klstep(e, prior_cap=F(data["identities"][idx_st_prev]["bound"]))
    expect_reject("neg_09_trivial_match_tautology", neg_09)

    # 10. Non-decimal float weight injection
    def neg_10():
        e = copy.deepcopy(data["identities"][idx_st_last])
        e["weights"][0][1] = "1.5"
        check_single_klstep(e, prior_cap=F(data["identities"][idx_st_prev]["bound"]))
    expect_reject("neg_10_float_weight_string", neg_10)

    # 11. DAG violation: klstep0 placed before klbranch0
    def neg_11():
        d_bad = copy.copy(data)
        d_bad["identities"] = [data["identities"][idx_st0], data["identities"][idx_br0]]
        verify_certificate_dict(d_bad, quiet=True)
    expect_reject("neg_11_dag_klstep_before_klbranch", neg_11)

    # 12. Forged reported cover >= PR #1100 bound
    def neg_12():
        exact_ckl = min(F(e["bound"]) for e in data["identities"] if e["id"].startswith("klstep"))
        bad_rep = {"universal_kl": str(PR1100_COVER - 1), "cover": str(PR1100_COVER)}
        check_reported_bounds(exact_ckl, bad_rep)
    expect_reject("neg_12_headline_not_beating_pr1100", neg_12)

    # 13. Forged reported cover below exact_C_18 (dishonest downward rounding)
    def neg_13():
        exact_ckl = min(F(e["bound"]) for e in data["identities"] if e["id"].startswith("klstep"))
        bad_rep = {"universal_kl": str(exact_ckl - F(1, 10**9)), "cover": str(1 + exact_ckl - F(1, 10**9))}
        check_reported_bounds(exact_ckl, bad_rep)
    expect_reject("neg_13_dishonest_downward_rounding", neg_13)

    # 14. Inconsistent reported cover != 1 + universal_kl
    def neg_14():
        exact_ckl = min(F(e["bound"]) for e in data["identities"] if e["id"].startswith("klstep"))
        bad_rep = {"universal_kl": data["reported"]["universal_kl"], "cover": str(F(data["reported"]["cover"]) - F(1, 1000))}
        check_reported_bounds(exact_ckl, bad_rep)
    expect_reject("neg_14_inconsistent_cover_formula", neg_14)

    print("ALL 14/14 ADVERSARIAL NEGATIVE CONTROLS REJECTED CLEANLY!")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=ROOT / "c18a_v2_cert.json.gz")
    parser.add_argument("--verbose", action="store_true", help="Print per-identity verification lines")
    parser.add_argument("--no-nc", action="store_true", help="Skip negative controls")
    args = parser.parse_args()

    t0 = time.monotonic_ns()
    print(f"Loading exact rational certificate: {args.data}")
    if args.data.suffix == ".gz":
        with gzip.open(args.data, "rt", encoding="utf-8") as fh:
            data = json.load(fh)
    else:
        data = json.loads(args.data.read_text(encoding="utf-8"))

    summary = verify_certificate_dict(data, quiet=not args.verbose)
    t1 = time.monotonic_ns()
    elapsed_ms = (t1 - t0) // 1000000

    gain_live = LIVE_RECORD_COVER - summary["reported_c18"]
    gain_pr1062 = PR1062_COVER - summary["reported_c18"]
    gain_pr1100 = PR1100_COVER - summary["reported_c18"]
    gain_u2026 = U2026_COVER - summary["reported_c18"]

    print("\n=== ZERO-FLOAT EXACT VERIFICATION PASSED ===")
    print(f"  Identities verified:   {summary['n_identities']} ({summary['n_klbranches']} klbranch + {summary['n_klsteps']} klstep)")
    print(f"  Positive multipliers:  {summary['total_multipliers']}")
    print(f"  KL branch max ratio:   {fmt_frac(summary['kl_ratio'], 12)} < 1")
    print(f"  Exact universal c_KL:  {fmt_frac(summary['exact_ckl'], 12)}  (< {summary['reported_ckl']})")
    print(f"  Exact covering C_18:   {fmt_frac(summary['exact_c18'], 12)}  (< {summary['reported_c18']})")
    print(f"  Reported C_18 bound:   {summary['reported_c18']} = {fmt_frac(summary['reported_c18'], 9)}")
    print(f"  Gain vs live record:   -{fmt_frac(gain_live, 9)} (live {fmt_frac(LIVE_RECORD_COVER, 9)})")
    print(f"  Gain vs PR #1100:      -{fmt_frac(gain_pr1100, 9)} (PR #1100 {fmt_frac(PR1100_COVER, 9)})")
    print(f"  Gain vs PR #1062:      -{fmt_frac(gain_pr1062, 12)} (PR #1062 {fmt_frac(PR1062_COVER, 12)})")
    print(f"  Gain vs [U2026]:       -{fmt_frac(gain_u2026, 9)} ([U2026] {fmt_frac(U2026_COVER, 9)})")
    print(f"  Verification time:     {elapsed_ms // 1000}.{elapsed_ms % 1000:03d}s")

    if not args.no_nc:
        print("\n=== RUNNING 14 ADVERSARIAL NEGATIVE CONTROLS ===")
        run_negative_controls(data)


if __name__ == "__main__":
    main()
