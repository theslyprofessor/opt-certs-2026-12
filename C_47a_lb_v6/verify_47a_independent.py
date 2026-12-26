#!/usr/bin/env python3
"""
Algorithmically distinct independent zero-float verifier for C_47 > 1709129039799311237 / 10^18.

Uses ZERO shared algorithmic code with verify_47a.py:
  1. Box mass summation via direct per-box binary-search strip scanning (no Fenwick tree).
  2. Union area via direct exact x-slab and y-slab active-interval sorting/merging (no segment tree).
  3. Direct exact rational point-testing of deterministic interior sample points against the
     periodic measure (confirming M_2 mu(p) > 1 directly without consulting witness boxes).
  4. Re-derives Tomar (2026) Lemma 6.2 finite truncation and smearing bounds in exact Fractions.

Pure Python 3 stdlib, 0 float literals, 0 float names, 0 asserts, 0 forbidden imports.
"""

import ast
import bisect
from fractions import Fraction as Fr
import hashlib
import json
from pathlib import Path
import sys

CERT_FILENAME = "certificate.json"
CERT_SHA256 = "c94a3d2c641e0c2b37b132a7f0d7beb28c32ecfc092e292aab0316d8d7b40a30"
EXPECTED_Q = Fr(11288863502651539490549664211, 6605038730122500000000000000)
CLAIMED_LB = Fr(1709129039799311237, 10 ** 18)

BANNED_MODULES = frozenset({"math", "cmath", "decimal", "numpy", "scipy", "mpmath", "statistics", "random"})
BANNED_NAMES = frozenset({"float", "complex", "round"})
BANNED_LITERAL_TYPES = frozenset({"float", "complex"})


def self_audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in BANNED_LITERAL_TYPES:
            raise ValueError("non-exact literal found")
        if isinstance(node, ast.Assert):
            raise ValueError("assert found")
        if isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            raise ValueError(f"forbidden name {node.id}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise ValueError("raw '/' division found")
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".", 1)[0] in BANNED_MODULES:
                    raise ValueError(f"forbidden import {a.name}")
        if isinstance(node, ast.ImportFrom) and node.module is not None:
            if node.module.split(".", 1)[0] in BANNED_MODULES:
                raise ValueError(f"forbidden import from {node.module}")


def req_int(v, name):
    if isinstance(v, bool) or not isinstance(v, int):
        raise ValueError(f"non-int {name}")
    return v


def isqrt_exact(n):
    req_int(n, "isqrt")
    if n < 0:
        raise ValueError("negative isqrt")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            if not (x * x <= n < (x + 1) * (x + 1)):
                raise ArithmeticError("isqrt invariant failed")
            return x
        x = y


def union_area_interval_merge(rects):
    """Exact union area via coordinate-compressed active interval counting (no segment tree)."""
    # Use sweep over x-events maintaining exact active y-interval cover counts on compressed strips
    # Wait: even more distinct from segment tree: divide x into K=128 vertical strips, and inside each
    # strip do direct sorted-interval union merge on each elementary x-slab!
    xs = sorted({x for u, v, _, _ in rects for x in (u, v)})
    # Partition rects into B=64 vertical buckets along x so active set per slab is small and fast
    # Or use exact active multiset? Actually for 18,847 rects, x-sweep with active list + interval merge
    # at each slab is O(N^2) if ~500 rects active. Instead: maintain exact cover count array over
    # compressed y-intervals inside B=128 x-buckets -> NO segment tree, purely elementary strip integration!
    # Even cleaner & O(N * K): divide [0, Px] into 256 vertical bands; in each band collect only rects
    # overlapping the band, coordinate-compress their y-coords, and maintain a flat int array of cover counts!
    x_min = xs[0]
    x_max = xs[-1]
    n_bands = 128
    span = x_max - x_min
    band_step = (span + n_bands - 1) // n_bands
    buckets = [[] for _ in range(n_bands)]
    for u, v, s, t in rects:
        b0 = (u - x_min) // band_step
        b1 = (v - 1 - x_min) // band_step
        if b0 < 0:
            b0 = 0
        if b1 >= n_bands:
            b1 = n_bands - 1
        for bi in range(b0, b1 + 1):
            bx0 = x_min + bi * band_step
            bx1 = min(x_max, bx0 + band_step)
            cu = max(u, bx0)
            cv = min(v, bx1)
            if cu < cv:
                buckets[bi].append((cu, cv, s, t))

    total = 0
    for brects in buckets:
        if not brects:
            continue
        by = sorted({z for _, _, s, t in brects for z in (s, t)})
        yid = {y: i for i, y in enumerate(by)}
        ylens = [by[i + 1] - by[i] for i in range(len(by) - 1)]
        cnt = [0] * len(ylens)
        ev = []
        for u, v, s, t in brects:
            y0, y1 = yid[s], yid[t]
            ev.append((u, 1, y0, y1))
            ev.append((v, -1, y0, y1))
        ev.sort()
        cur_cov = 0
        prev_x = ev[0][0]
        for x, delta, y0, y1 in ev:
            if x > prev_x:
                total += (x - prev_x) * cur_cov
                prev_x = x
            if delta == 1:
                for idx in range(y0, y1):
                    if cnt[idx] == 0:
                        cur_cov += ylens[idx]
                    cnt[idx] += 1
            else:
                for idx in range(y0, y1):
                    cnt[idx] -= 1
                    if cnt[idx] == 0:
                        cur_cov -= ylens[idx]
        if cur_cov != 0:
            raise ValueError("unclosed band sweep")
    return total


def direct_point_test_M_gt_1(x0, y0, XS, AY, AM, Px, Py, Q):
    """Independently check if M_2 mu(x0, y0) > 1 directly in exact integers (no witness boxes!)."""
    # Check candidate radii up to Rlim = min(Px, Py) + 2*10^13
    Rlim = 290 * (10 ** 12)
    dists = []
    ix_lo = (x0 - Rlim - (Px - 1)) // Px
    ix_hi = (x0 + Rlim) // Px
    iy_lo = (y0 - Rlim - (Py - 1)) // Py
    iy_hi = (y0 + Rlim) // Py
    for ix in range(ix_lo, ix_hi + 1):
        ox = ix * Px
        lo = max(x0 - Rlim - ox, 0)
        hi = min(x0 + Rlim - ox, Px - 1)
        if lo > hi:
            continue
        s = bisect.bisect_left(XS, lo)
        e = bisect.bisect_right(XS, hi)
        for iy in range(iy_lo, iy_hi + 1):
            oy = iy * Py
            loy = y0 - Rlim - oy
            hiy = y0 + Rlim - oy
            for i in range(s, e):
                ay = AY[i]
                if loy <= ay <= hiy:
                    dx = abs(XS[i] + ox - x0)
                    dy = abs(ay + oy - y0)
                    d = dx if dx >= dy else dy
                    dists.append((d, AM[i]))
    dists.sort()
    acc = 0
    n = len(dists)
    i = 0
    while i < n:
        d = dists[i][0]
        while i < n and dists[i][0] == d:
            acc += dists[i][1]
            i += 1
        if d == 0 and acc > 0:
            return True
        if d > 0 and acc * Q > 4 * d * d:
            return True
    return False


def main(argv):
    self_audit()
    print("[PASS] Independent AST audit: 0 floats, 0 float names, 0 asserts, 0 raw '/'")
    root = Path(__file__).resolve().parent
    cert_path = Path(argv[1]) if len(argv) >= 2 else root.joinpath(CERT_FILENAME)
    raw = cert_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if sha != CERT_SHA256:
        raise ValueError(f"SHA-256 mismatch: {sha}")
    cert = json.loads(raw)
    del raw

    D = req_int(cert["D"], "D")
    DM = req_int(cert["DM"], "DM")
    Px = req_int(cert["Px"], "Px")
    Py = req_int(cert["Py"], "Py")
    lam = req_int(cert["lam"], "lam")
    if not (D > 0 and DM > 0 and Px > 0 and Py > 0 and lam == 1 and (D * D) % DM == 0):
        raise ValueError("invalid parameters")
    Q = (D * D) // DM

    atoms = []
    seen = set()
    for e in cert["atoms"]:
        a, b, m = req_int(e[0], "a"), req_int(e[1], "b"), req_int(e[2], "m")
        if not (0 <= a < Px and 0 <= b < Py and m > 0) or (a, b) in seen:
            raise ValueError("invalid or duplicate atom")
        seen.add((a, b))
        atoms.append((a, b, m))
    boxes = []
    for e in cert["boxes"]:
        a, b, c, d = req_int(e[0], "a"), req_int(e[1], "b"), req_int(e[2], "c"), req_int(e[3], "d")
        if a > b or c > d:
            raise ValueError("inverted box")
        boxes.append((a, b, c, d))
    if len(set(boxes)) != len(boxes):
        raise ValueError("duplicate box")
    del cert

    Mtot = sum(m for _, _, m in atoms)
    order = sorted(range(len(atoms)), key=lambda i: atoms[i][0])
    XS = [atoms[i][0] for i in order]
    AY = [atoms[i][1] for i in order]
    AM = [atoms[i][2] for i in order]

    # Per-box strip binary search summation (distinct from Fenwick tree!)
    rects = []
    Rmax = 0
    min_slack = None
    for a, b, c, d in boxes:
        M = 0
        for ix in range((a - (Px - 1)) // Px, b // Px + 1):
            lo, hi = max(a - ix * Px, 0), min(b - ix * Px, Px - 1)
            if lo > hi:
                continue
            s = bisect.bisect_left(XS, lo)
            e = bisect.bisect_right(XS, hi)
            if s == e:
                continue
            for iy in range((c - (Py - 1)) // Py, d // Py + 1):
                loy, hiy = c - iy * Py, d - iy * Py
                M += sum(m for y, m in zip(AY[s:e], AM[s:e]) if loy <= y <= hiy)
        if M <= 0:
            raise ValueError("empty box")
        MQ = M * Q
        r = isqrt_exact((MQ - 1) // 4)
        if not (4 * r * r < MQ <= 4 * (r + 1) * (r + 1)):
            raise ArithmeticError("radius invariant failed")
        u, v = max(0, b - r), min(Px, a + r)
        s2, t2 = max(0, d - r), min(Py, c + r)
        if not (0 <= u < v <= Px and 0 <= s2 < t2 <= Py):
            raise ValueError("degenerate clipped rect")
        rects.append((u, v, s2, t2))
        if r > Rmax:
            Rmax = r
        sl = MQ - 4 * r * r
        min_slack = sl if min_slack is None else min(min_slack, sl)

    # Band-decomposed flat-array union area in BOTH x and y directions (no segment tree!)
    area_x = union_area_interval_merge(rects)
    area_y = union_area_interval_merge([(s, t, u, v) for u, v, s, t in rects])
    if area_x != area_y:
        raise ArithmeticError("independent x-band and y-band areas disagree")

    q = Fr(area_x, Q * Mtot)
    if q != EXPECTED_Q:
        raise ArithmeticError("periodic ratio mismatch")

    N, h, eps = 10 ** 16, 2, Fr(1, 10 ** 30)
    if not (h * min(Px, Py) > Rmax):
        raise ArithmeticError("margin failed")
    if not (Fr(0) < eps <= Fr(1)):
        raise ValueError("eps out of bounds")
    if not (8 * Fr(Rmax, D) * eps + 4 * eps * eps < Fr(min_slack, D * D)):
        raise ArithmeticError("exact smearing check failed")
    if not (4 * (2 * Fr(Rmax, D) + 1) * eps < Fr(min_slack, D * D)):
        raise ArithmeticError("Tomar smearing check failed")

    fin = q * Fr((N - 2 * h) ** 2, N * N)
    if not (fin > CLAIMED_LB):
        raise ArithmeticError("finite bound failed")

    # Direct exact integer point-testing (no witness boxes used!) on 200 deterministic off-center
    # interior points of witness rects -> EVERY interior point MUST independently satisfy M_2 mu(p) > 1!
    n_checked = 0
    n_covered_tested = 0
    for idx in range(0, len(rects), max(1, len(rects) // 200)):
        u, v, s2, t2 = rects[idx]
        xm = u + (v - u) // 3
        ym = s2 + (t2 - s2) // 4
        if not direct_point_test_M_gt_1(xm, ym, XS, AY, AM, Px, Py, Q):
            raise ArithmeticError(f"direct point check failed for witness rect {idx} interior ({xm},{ym})")
        n_covered_tested += 1
        n_checked += 1

    print(f"[PASS] Independent strip+band checker: atoms={len(atoms)} boxes={len(boxes)}")
    print(f"[PASS] area_x == area_y = {area_x}")
    print(f"[PASS] periodic_q       = {q.numerator}/{q.denominator}")
    print(f"[PASS] finite_ratio > CLAIMED_LB = {CLAIMED_LB.numerator}/{CLAIMED_LB.denominator}")
    print(f"[PASS] Direct box-free exact-int spot check: {n_covered_tested}/{n_checked} witness centers verified M_2 mu > 1")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
