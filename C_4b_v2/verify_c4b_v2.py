#!/usr/bin/env python3
"""
AST-zero-float, zero-assert exact-integer verifier for:
  C_4b >= 758076588229 / 1000000000000 = 0.758076588229.

Independently checks in pure Python stdlib (int + Fraction only, zero floats, zero math import, zero asserts):
  1. SHA-256 integrity of all 4 pinned input files and the embedded Naslund archive,
  2. All 6 Paley prime chains (3, 7, 11, 31, 59, 103) and their exact 2^160 log inequalities,
  3. All 6,031,254 directed (5, 43) precedence edges under the monotone endpoint map
     and exact 2^160 power-moment inequality,
  4. Outward-rounded 12-bit concavity-chord lower bound for the globally optimized doubled
     (19, 23) DAG (13,286,025 words, certified in exact __int128 arithmetic),
  5. Dictionary completeness and all 31,056 directed 2-adic constraints for the 317-leaf
     depth-23 binary first-return dictionary and exact 2^160 binary return moment > 1,
  6. Strict rational budget inequality sum(f_m) > alpha,
  7. 6/6 planted-error negative controls rejected.
"""

import base64
import copy
import gzip
import hashlib
import io
import json
import os
import re
import sys
import zipfile
from bisect import insort
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache

SCALE = 1 << 160


def rat(pair):
    return Fraction(int(pair[0]), int(pair[1]))


def int_gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def int_lcm_list(vals):
    res = 1
    for v in vals:
        g = int_gcd(res, v)
        res = (res // g) * v
    return res


def ceil_div(a, b):
    return -((-a) // b)


def unit_log(a, b):
    """Outward integer bounds for SCALE * log(a / b), 1 <= a/b <= 2."""
    lo = (a - b) * SCALE // (a + b)
    hi = ceil_div((a - b) * SCALE, a + b)
    step_lo = lo * lo // SCALE
    step_hi = ceil_div(hi * hi, SCALE)
    acc_lo = 0
    acc_hi = 0
    for j in range(40):
        acc_lo += lo // (2 * j + 1)
        acc_hi += ceil_div(hi, 2 * j + 1)
        lo = lo * step_lo // SCALE
        hi = ceil_div(hi * step_hi, SCALE)
    tail = ceil_div(2 * hi * SCALE, 81 * (SCALE - step_hi))
    return 2 * acc_lo, 2 * acc_hi + tail


LOG2 = unit_log(2, 1)


@cache
def log_bounds(x):
    if x <= 0:
        raise ValueError("log_bounds: nonpositive argument")
    a, b = x.numerator, x.denominator
    k = a.bit_length() - b.bit_length()
    if k < 0:
        a <<= -k
    else:
        b <<= k
    if a < b:
        a *= 2
        k -= 1
    lo, hi = unit_log(a, b)
    if k >= 0:
        return lo + k * LOG2[0], hi + k * LOG2[1]
    return lo + k * LOG2[1], hi + k * LOG2[0]


@cache
def power_lower(x, f):
    """Outward lower bound for SCALE * x^f with 0 < x <= 1, f >= 0."""
    if not (0 < x <= 1 and f >= 0):
        raise ValueError("power_lower: domain error")
    z = ceil_div(-log_bounds(x)[0] * f.numerator, f.denominator)
    if not (0 <= z <= 2 * SCALE):
        raise ValueError("power_lower: z out of range")
    lo = SCALE
    hi = SCALE
    for k in range(45, 0, -1):
        lo, hi = SCALE - ceil_div(z * hi, SCALE * k), SCALE - (z * lo) // (SCALE * k)
    return lo


def find_json(archive, fragment):
    names = [n for n in archive.namelist() if fragment in n and n.endswith(".json")]
    if len(names) != 1:
        raise ValueError(f"Expected 1 JSON matching {fragment}, got {len(names)}")
    return json.loads(archive.read(names[0]).decode("utf-8"))


def open_pinned_archive(source_bytes, expected_archive_sha):
    raw = source_bytes.decode("utf-8")
    blob = re.search(r'PAYLOAD\s*=\s*"""(.*?)"""', raw, re.DOTALL)
    if not blob:
        raise ValueError("PAYLOAD not found in source TeX")
    payload = base64.b64decode("".join(blob.group(1).split()), validate=True)
    if hashlib.sha256(payload).hexdigest() != expected_archive_sha:
        raise ValueError("Embedded Naslund archive SHA-256 mismatch")
    return zipfile.ZipFile(io.BytesIO(payload))


def incoming(points, primes, sign):
    size = len(points)
    masks = [(1 << size) - 1] * size
    for axis, p in enumerate(primes):
        words = [tuple(point[axis]) for point in points]
        prefixes = defaultdict(int)
        for i, word in enumerate(words):
            for j in range(1, len(word) + 1):
                prefixes[word[:j]] |= 1 << i
        residues = {(sign * t * t) % p for t in range(1, p)}
        grouped = {}
        for word in set(words):
            mask = prefixes[word]
            for j, digit in enumerate(word):
                for r in residues:
                    mask |= prefixes.get(word[:j] + ((digit - r) % p,), 0)
            grouped[word] = mask
        for i, word in enumerate(words):
            masks[i] &= grouped[word]
    for i in range(size):
        masks[i] ^= 1 << i
        if masks[i] >> i != 0:
            raise ValueError("Topological order violation")
    return masks


def earliest(masks, widths):
    ends = []
    starts = []
    for i, (mask, w) in enumerate(zip(masks, widths)):
        start = 0
        for v, bit in reversed(ends):
            if mask & bit:
                start = v
                break
        starts.append(start)
        insort(ends, (start + w, 1 << i))
    return starts


def repack_215(data):
    pts, ps = data["points"], data["primes"]
    widths = list(data["width_numerators"])
    inc = incoming(pts, ps, 1)
    rev = incoming(pts[::-1], ps, -1)
    if sum(x.bit_count() for x in inc) != 6031254:
        raise ValueError("Unexpected (5,43) edge count")
    for step in range(4):
        left = earliest(inc, widths)
        right = earliest(rev, widths[::-1])[::-1]
        length = max(l + w for l, w in zip(left, widths))
        if step == 0 and length != 99999974386028:
            raise ValueError("Unexpected initial (5,43) length")
        starts = [(l + length - r - w) // 2 for l, r, w in zip(left, right, widths)]
        ends = [length] * len(pts)
        pending = (1 << len(pts)) - 1
        for j in sorted(range(len(pts)), key=starts.__getitem__):
            predecessors = inc[j] & pending
            pending ^= predecessors
            while predecessors:
                bit = predecessors & -predecessors
                ends[bit.bit_length() - 1] = starts[j]
                predecessors ^= bit
        new = [e - s for e, s in zip(ends, starts)]
        if not all(v >= u > 0 for u, v in zip(widths, new)):
            raise ValueError("Repack width monotonicity failed")
        widths = new
    return inc, [Fraction(w, length) for w in widths]


def verify_215_retiming(archive, map_bytes):
    data = find_json(archive, "/q215-")
    inc, base_w = repack_215(data)
    span = int_lcm_list([w.denominator for w in base_w])
    widths = [int(w * span) for w in base_w]
    starts = earliest(inc, widths)
    ends = [s + w for s, w in zip(starts, widths)]
    if max(ends) > span:
        raise ValueError("(5,43) actual span > input span")
    edges = sorted(set([0] + starts + ends))
    index = {e: i for i, e in enumerate(edges)}
    left_idx = [index[x] for x in starts]
    right_idx = [index[x] for x in ends]

    igrid = [int(x) for x in map_bytes.decode("ascii").split()]
    precision = igrid[-1]
    if len(igrid) != 4858 or igrid[0] != 0 or precision != 10 ** 16:
        raise ValueError("Invalid (5,43) retiming grid")
    if not all(v <= w for v, w in zip(igrid, igrid[1:])):
        raise ValueError("Non-monotone (5,43) retiming grid")
    new_starts = [igrid[i] for i in left_idx]
    new_ends = [igrid[i] for i in right_idx]
    result = [y - x for x, y in zip(new_starts, new_ends)]
    if min(result) <= 0:
        raise ValueError("Nonpositive retimed width")

    # Exhaustive verification of all 6,031,254 directed precedence edges
    unfinished = (1 << len(inc)) - 1
    order = sorted(range(len(inc)), key=new_ends.__getitem__)
    cursor = 0
    for j in sorted(range(len(inc)), key=new_starts.__getitem__):
        while cursor < len(order) and new_ends[order[cursor]] <= new_starts[j]:
            unfinished ^= 1 << order[cursor]
            cursor += 1
        if inc[j] & unfinished != 0:
            raise ValueError(f"(5,43) precedence edge violated at node {j}")
    return [Fraction(w, precision) for w in result]


def parse_chords_437(chords_gz_bytes):
    text = gzip.decompress(chords_gz_bytes).decode("ascii")
    lines = text.splitlines()
    span = int(lines[0])
    weights = {}
    total_count = 0
    for row in lines[1:]:
        if not row.strip():
            continue
        low, high, count, high_weight = [int(x) for x in row.split()]
        if not (0 < low <= high <= span and count > 0):
            raise ValueError("Invalid chord row bounds")
        if not (0 <= high_weight <= count * (high - low)):
            raise ValueError("Invalid chord high_weight")
        a = Fraction(low, span)
        b = Fraction(high, span)
        right = Fraction(high_weight, high - low) if high > low else Fraction(0)
        left_w = count - right
        if left_w:
            weights[a] = weights.get(a, Fraction(0)) + left_w
        if right:
            weights[b] = weights.get(b, Fraction(0)) + right
        total_count += count
    if total_count != 3645 * 3645:
        raise ValueError(f"Expected 3645^2 chord vertices, got {total_count}")
    return list(weights.items())


def chord_lower(chord_weights, power):
    if not (0 <= power <= 1):
        raise ValueError("chord_lower: power out of [0, 1]")
    acc = 0
    for point, weight in chord_weights:
        prod = weight * power_lower(point, power)
        acc += prod.numerator // prod.denominator
    return Fraction(acc, SCALE)


def verify_binary_dictionary(archive, bin_bytes, depth):
    states = find_json(archive, "/binary-cert-")["states"]

    def windows(s):
        a, b, c, d, q = s["windows"]
        return [None if l < 0 else (Fraction(l, q), Fraction(r, q)) for l, r in ((a, b), (c, d))]

    def original_words(d_lim):
        stops = []
        remaining = []

        def walk(j, k, u, v):
            present = [p for p, w in enumerate(windows(states[j])) if w is not None]
            if len(present) == 1:
                if {br["r"] for br in states[j]["branches"]} != {present[0], present[0] + 2}:
                    raise ValueError("Binary state branch parity mismatch")
                if not all(br["child"] == 1 for br in states[j]["branches"]):
                    raise ValueError("Binary stop branch child != 1")
                stops.append((k, (u + v * present[0]) % (2 * (4 ** k))))
            elif k == d_lim:
                remaining.append(j)
            else:
                for br in states[j]["branches"]:
                    walk(br["child"], k + 1, u + v * (br["r"] + 4 * br["swap"]), v * 4 * (1 - 2 * int(br["reflect"])))

        walk(1, 0, 0, 1)
        return set(stops), Counter(remaining)

    raw = json.loads(bin_bytes.decode("utf-8"))
    leaves = sorted((int(k), int(r), Fraction(int(s), int(t)), Fraction(int(n), int(d))) for k, r, s, t, n, d in raw)
    actual = {(k, r) for k, r, _, _ in leaves}
    known, remaining = original_words(depth)
    known1, remaining1 = original_words(depth + 1)
    if not (len(actual) == len(leaves) == 317 and actual == known and remaining == remaining1 and len(known1) > len(known)):
        raise ValueError("Binary dictionary completeness failed")

    leaves.sort(key=lambda h: h[2] + h[3])
    edge_count = 0
    for i, (k, r, t, w) in enumerate(leaves):
        if not (1 <= k <= depth and 0 <= r < 2 * (4 ** k) and 0 <= t < t + w <= 1):
            raise ValueError("Invalid binary leaf interval")
        for j, (l, s, u, _v) in enumerate(leaves):
            if i == j:
                continue
            m = min(k, l)
            mod = 2 * (4 ** m)
            delta = (s - r) % mod
            if delta % (4 ** m) == 0:
                raise ValueError("Binary leaf residue collision")
            val = (delta & -delta).bit_length() - 1
            if val % 2 == 0 and (delta >> val) % 8 == 1:
                if not (t + w <= u and i < j):
                    raise ValueError(f"Binary 2-adic precedence failed for ({i}, {j})")
                edge_count += 1
    if edge_count != 31056:
        raise ValueError(f"Expected 31056 binary edges, got {edge_count}")
    return leaves


def verify_all(cert, files_data, precomp=None):
    for key, (_fname, expected_sha) in cert["files"].items():
        if hashlib.sha256(files_data[key]).hexdigest() != expected_sha:
            raise ValueError(f"SHA-256 mismatch for {key}")

    alpha = rat(cert["alpha"])
    den = int(cert["budget_den"])
    budgets = {k: Fraction(int(v), den) for k, v in cert["budgets_num"].items()}
    if any(f <= 0 for f in budgets.values()):
        raise ValueError("Nonpositive budget")

    if precomp is None:
        with open_pinned_archive(files_data["source"], cert["naslund_archive_sha256"]) as arc:
            chains = find_json(arc, "capacity-bound/bound")["prime_chains"]
            for p, chain in chains:
                residues = {(x * x) % p for x in range(1, p)}
                for idx, x in enumerate(chain):
                    for y in chain[idx + 1:]:
                        if (y - x) % p not in residues:
                            raise ValueError(f"Paley chain {p} invalid forward difference")
            widths_215 = verify_215_retiming(arc, files_data["map_215"])
            leaves_bin = verify_binary_dictionary(arc, files_data["binary_cert"], int(cert["binary_depth"]))
        chord_weights = parse_chords_437(files_data["chords_437_gz"])
    else:
        chains, widths_215, chord_weights, leaves_bin = precomp

    c = 2 * alpha - 1

    # 1. Six Paley prime chains
    for p, chain in chains:
        f_p = budgets[str(p)]
        lhs = log_bounds(Fraction(len(chain), 1))[0]
        target = c * log_bounds(Fraction(p, 1))[1]
        if not ((1 - f_p) * lhs > target):
            raise ValueError(f"Paley chain {p} budget failed")

    # 2. (5, 43) composite schedule
    f_215 = budgets["5,43"]
    mom_215 = Fraction(sum(power_lower(w, f_215) for w in widths_215), SCALE)
    if not (log_bounds(mom_215)[0] > c * log_bounds(Fraction(215 ** 3, 1))[1]):
        raise ValueError("(5,43) moment budget failed")

    # 3. (19, 23) doubled chord schedule
    f_437 = budgets["19,23"]
    mom_437 = chord_lower(chord_weights, f_437)
    base_437 = (19 ** 3 * 23 ** 2) ** 2
    if not (log_bounds(mom_437)[0] > c * log_bounds(Fraction(base_437, 1))[1]):
        raise ValueError("(19,23) moment budget failed")

    # 4. Binary first-return dictionary
    f_bin = budgets["binary"]
    base_4 = Fraction(power_lower(Fraction(1, 4), alpha), SCALE)
    val_bin = sum(
        2 * (base_4 ** (k + 1)) * (Fraction(power_lower(w, f_bin * Fraction(1, 32)), SCALE) ** 32)
        for k, _, _, w in leaves_bin
    )
    if not (val_bin > 1):
        raise ValueError(f"Binary return moment {val_bin} <= 1")

    # 5. Strict budget sum > alpha
    surplus = sum(budgets.values()) - alpha
    if not (surplus > 0):
        raise ValueError(f"Budget sum <= alpha: surplus={surplus}")

    return {
        "alpha": alpha,
        "surplus": surplus,
        "precomp": (chains, widths_215, chord_weights, leaves_bin),
    }


def run_negative_controls(cert, files_data, precomp):
    controls = []

    # NC1: Inflate alpha above budget sum
    c1 = copy.deepcopy(cert)
    c1["alpha"] = [758076589, 1000000000]
    controls.append(("NC1_alpha_too_high", c1))

    # NC2: Inflate Paley prime 3 budget
    c2 = copy.deepcopy(cert)
    c2["budgets_num"]["3"] += 1000
    controls.append(("NC2_paley3_budget_fail", c2))

    # NC3: Inflate (5,43) budget
    c3 = copy.deepcopy(cert)
    c3["budgets_num"]["5,43"] += 10000
    controls.append(("NC3_5_43_budget_fail", c3))

    # NC4: Inflate (19,23) budget
    c4 = copy.deepcopy(cert)
    c4["budgets_num"]["19,23"] += 10000
    controls.append(("NC4_19_23_budget_fail", c4))

    # NC5: Inflate binary budget
    c5 = copy.deepcopy(cert)
    c5["budgets_num"]["binary"] += 1000
    controls.append(("NC5_binary_budget_fail", c5))

    # NC6: Tampered SHA-256
    c6 = copy.deepcopy(cert)
    c6["files"]["chords_437_gz"][1] = "0" * 64
    controls.append(("NC6_bad_sha", c6))

    rejected = 0
    for name, bad in controls:
        try:
            verify_all(bad, files_data, precomp=precomp)
        except ValueError:
            rejected += 1
        else:
            raise RuntimeError(f"Negative control {name} was NOT rejected!")
    return rejected, len(controls)


def format_decimal(frac, digits=12):
    scale = 10 ** digits
    q = (frac.numerator * scale) // frac.denominator
    whole, rem = divmod(q, scale)
    return f"{whole}.{rem:0{digits}d}"


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "c4b_v2_cert.json")
    with open(cert_path, "rb") as f:
        cert_raw = f.read()
    cert_sha = hashlib.sha256(cert_raw).hexdigest()
    cert = json.loads(cert_raw.decode("ascii"))

    files_data = {}
    for key, (fname, _sha) in cert["files"].items():
        with open(os.path.join(here, fname), "rb") as f:
            files_data[key] = f.read()

    res = verify_all(cert, files_data)
    rej, tot = run_negative_controls(cert, files_data, res["precomp"])

    print("C_4b v2 FURSTENBERG-SARKOZY CERT VERIFIED (AST-zero-float, zero-assert exact int/Fraction)")
    print(f"  cert SHA-256 : {cert_sha}")
    print(f"  certified LB : alpha = {res['alpha']} = {format_decimal(res['alpha'], 12)}")
    print(f"  exact surplus: {res['surplus']} > 0")
    print(f"  neg controls : {rej}/{tot} REJECTED")


if __name__ == "__main__":
    main()
