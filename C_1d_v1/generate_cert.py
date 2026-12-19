#!/usr/bin/env python3
"""
Search/generator for the improved C_1d lower bound transfer certificate:
  M = 100000000009 / 75000000000 = 4/3 + 1.2e-10
  (improving Kir2026b's 1000000000081 / 750000000000 = 4/3 + 1.08e-10 by +11.11% of the gap above 4/3).

This script only selects integer parameters (a_num, K) per surviving (pi, ci) pair;
all mathematical certification is performed independently by verify_c1d_lb.py in
pure zero-float integer/Fraction arithmetic.
"""
import gzip
import json
import math
from fractions import Fraction

IN_PATH = "/Users/ntiruviluamala/math-wave/C_1d_v1/kir_transfer.json.gz"
OUT_PATH = "/Users/ntiruviluamala/math-wave/C_1d_v1/transfer_v1.json.gz"

M_STR = "100000000009/75000000000"
M_FRAC = Fraction(M_STR)
DELTA_FRAC = Fraction(1, 1) - Fraction(1, M_FRAC) - Fraction(1, 4)
DELTA_TARGET = float(DELTA_FRAC)


def min_z2(b):
    xa, xb, ya, yb = b
    rx = min(abs(xa), abs(xb)) if xa * xb > 0 else 0.0
    ry = min(abs(ya), abs(yb)) if ya * yb > 0 else 0.0
    return rx * rx + ry * ry


def max_box_dist2(b1, b2, conj2=False):
    x1a, x1b, y1a, y1b = b1
    x2a, x2b, y2a, y2b = b2
    if conj2:
        dx = max(abs(x1a + x2a), abs(x1a + x2b), abs(x1b + x2a), abs(x1b + x2b))
        dy = max(abs(y1a - y2a), abs(y1a - y2b), abs(y1b - y2a), abs(y1b - y2b))
    else:
        dx = max(abs(x1a - x2a), abs(x1a - x2b), abs(x1b - x2a), abs(x1b - x2b))
        dy = max(abs(y1a - y2a), abs(y1a - y2b), abs(y1b - y2a), abs(y1b - y2b))
    return dx * dx + dy * dy


def main():
    with gzip.open(IN_PATH, "rt") as f:
        tr = json.load(f)

    scale = tr["scale"]
    prim_boxes = [(x0 / scale, x1 / scale, y0 / scale, y1 / scale) for x0, x1, y0, y1 in tr["primary"]]
    curr_boxes = [(x0 / scale, x1 / scale, y0 / scale, y1 / scale) for tile in tr["current"] for x0, x1, y0, y1 in tile]
    older_boxes = [(x0 / scale, x1 / scale, y0 / scale, y1 / scale) for tile in tr["older"] for x0, x1, y0, y1 in tile]
    tests = tr["tests"]

    older_tiles = []
    tile_slices = []
    off = 0
    for tile in tr["older"]:
        xs = [x / scale for b in tile for x in (b[0], b[1])]
        ys = [y / scale for b in tile for y in (b[2], b[3])]
        older_tiles.append((min(xs), max(xs), min(ys), max(ys)))
        tile_slices.append((off, off + len(tile)))
        off += len(tile)

    older_y = [max(abs(y0), abs(y1)) for x0, x1, y0, y1 in older_boxes]
    surv_pis = [pi for pi, t in enumerate(tests) if "K" in t]

    a_nums = [50, 49, 48]  # a = a_num / 100
    tile_exps = {
        an: [math.exp(2.0 * math.pi * (an / 100.0) * max(abs(y0), abs(y1))) for x0, x1, y0, y1 in older_tiles]
        for an in a_nums
    }

    f0_tile = {}
    for pi in surv_pis:
        pb = prim_boxes[pi]
        z0m2 = min_z2(pb)
        f0_tile[pi] = [
            math.sqrt(max_box_dist2(tb, pb, False) * max_box_dist2(tb, pb, True)) / z0m2
            for tb in older_tiles
        ]

    f1_tile = []
    c_params = []
    for cb in curr_boxes:
        z1m2 = min_z2(cb)
        f1_tile.append([
            math.sqrt(max_box_dist2(tb, cb, False) * max_box_dist2(tb, cb, True)) / z1m2
            for tb in older_tiles
        ])
        c_params.append((z1m2, max(abs(cb[0]), abs(cb[1])), max(abs(cb[2]), abs(cb[3]))))

    new_tests = []
    counts = {50: 0, 49: 0, 48: 0}
    min_mass_margin = float("inf")
    min_err_margin = float("inf")

    for pi, t in enumerate(tests):
        if "K" not in t:
            new_tests.append(t)
            continue
        pb = prim_boxes[pi]
        z0m2 = min_z2(pb)
        x0m = max(abs(pb[0]), abs(pb[1]))
        y0m = max(abs(pb[2]), abs(pb[3]))
        f0t = f0_tile[pi]

        Ks = []
        As = []
        for ci in range(len(curr_boxes)):
            z1m2, x1m, y1m = c_params[ci]
            f1t = f1_tile[ci]
            R = 4.0 * math.pi * (y0m + y1m)
            B = 4.0 * math.pi * (x0m + x1m)
            Q = 8.0 * (math.pi ** 2) * (x0m ** 2 + x1m ** 2)
            prod_lam = ((2.0 * math.pi) ** 4) * z0m2 * z1m2

            found = None
            # Fast pass using tile-level upper bounds
            for an in a_nums:
                a = an / 100.0
                beta_in = 4.0 * a - 1.75
                te = tile_exps[an]
                max_tile_prod = max(e * f0 * f1 for e, f0, f1 in zip(te, f0t, f1t))
                for K in range(10, 50):
                    h = 2.0 * a / K
                    if h * 2.0 * math.pi * x0m >= math.pi * 0.999:
                        continue
                    c4 = max(
                        math.cos(h * B / 2.0) if h * B / 2.0 < math.pi / 2.0 else 0.0,
                        1.0 - math.exp(h * R) * 4.0 * (h ** 2) * Q / (8.0 * 15.0),
                    )
                    if c4 <= 0.01:
                        continue
                    c5 = max(
                        math.cos(h * B / 2.0) if h * B / 2.0 < math.pi / 2.0 else 0.0,
                        1.0 - math.exp(h * R) * 5.0 * (h ** 2) * Q / (8.0 * 24.0),
                    )
                    if c5 <= 0.01:
                        continue
                    A = prod_lam / 24.0 * c5 * math.exp(-h * R)
                    mass_rem = A * (beta_in ** 5) / (5120.0 * (K ** 4))
                    if mass_rem <= DELTA_TARGET * 1.005:
                        continue
                    d_err = 1e-6 * c5 / max_tile_prod
                    if d_err > DELTA_TARGET * 1.001:
                        found = (an, K, mass_rem / DELTA_TARGET, d_err / DELTA_TARGET)
                        break
                if found:
                    break

            if found is None:
                # Exact older-box drill-down for tiles that didn't clear coarse bound
                cb = curr_boxes[ci]
                best_cand = None
                for an in a_nums:
                    a = an / 100.0
                    beta_in = 4.0 * a - 1.75
                    te = tile_exps[an]
                    max_exact_prod = 0.0
                    for ti in range(len(older_tiles)):
                        tp = te[ti] * f0t[ti] * f1t[ti]
                        if tp * DELTA_TARGET * 1.02 < 1e-6:
                            if tp > max_exact_prod:
                                max_exact_prod = tp
                        else:
                            s0, s1 = tile_slices[ti]
                            for oi in range(s0, s1):
                                ob = older_boxes[oi]
                                f0 = math.sqrt(max_box_dist2(ob, pb, False) * max_box_dist2(ob, pb, True)) / z0m2
                                f1 = math.sqrt(max_box_dist2(ob, cb, False) * max_box_dist2(ob, cb, True)) / z1m2
                                p = math.exp(2.0 * math.pi * a * older_y[oi]) * f0 * f1
                                if p > max_exact_prod:
                                    max_exact_prod = p
                    for K in range(10, 50):
                        h = 2.0 * a / K
                        if h * 2.0 * math.pi * x0m >= math.pi * 0.999:
                            continue
                        c4 = max(
                            math.cos(h * B / 2.0) if h * B / 2.0 < math.pi / 2.0 else 0.0,
                            1.0 - math.exp(h * R) * 4.0 * (h ** 2) * Q / (8.0 * 15.0),
                        )
                        if c4 <= 0.01:
                            continue
                        c5 = max(
                            math.cos(h * B / 2.0) if h * B / 2.0 < math.pi / 2.0 else 0.0,
                            1.0 - math.exp(h * R) * 5.0 * (h ** 2) * Q / (8.0 * 24.0),
                        )
                        if c5 <= 0.01:
                            continue
                        A = prod_lam / 24.0 * c5 * math.exp(-h * R)
                        mass_rem = A * (beta_in ** 5) / (5120.0 * (K ** 4))
                        d_err = 1e-6 * c5 / max_exact_prod
                        score = min(mass_rem, d_err) / DELTA_TARGET
                        if best_cand is None or score > best_cand[0]:
                            best_cand = (score, an, K, mass_rem / DELTA_TARGET, d_err / DELTA_TARGET)
                if best_cand is None or best_cand[0] <= 1.0005:
                    raise RuntimeError(f"Failed at pi={pi}, ci={ci}, best={best_cand}")
                found = (best_cand[1], best_cand[2], best_cand[3], best_cand[4])

            an, K, mm, em = found
            counts[an] += 1
            if mm < min_mass_margin:
                min_mass_margin = mm
            if em < min_err_margin:
                min_err_margin = em
            As.append(an)
            Ks.append(K)
        new_tests.append({"K": Ks, "a_num": As, "a_den": 100})

    out = {
        "M": M_STR,
        "scale": scale,
        "part_sha256": tr["part_sha256"],
        "primary": tr["primary"],
        "tiles": tr["tiles"],
        "current": tr["current"],
        "older": tr["older"],
        "tests": new_tests,
    }
    with gzip.open(OUT_PATH, "wt", compresslevel=9) as f:
        json.dump(out, f, separators=(",", ":"))

    print(f"Wrote {OUT_PATH}")
    print(f"M = {M_STR} = 4/3 + {float(M_FRAC - Fraction(4, 3)):.6e}")
    print(f"delta = {DELTA_FRAC} = {DELTA_TARGET:.12e}")
    print(f"a_num counts: {counts}")
    print(f"min_mass_margin = {min_mass_margin:.6f}x, min_err_margin = {min_err_margin:.6f}x")


if __name__ == "__main__":
    main()
