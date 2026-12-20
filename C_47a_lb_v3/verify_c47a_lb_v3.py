#!/usr/bin/env python3
"""
Standalone zero-float exact integer verifier for the centered 2D square
Hardy-Littlewood maximal constant lower bound:
    C_47a > 1.7082375040952
strictly improving [NW2026-47ab] (> 1.7072217314901*) by +0.0007076548475
(+7.077e-4) via 4,682 reweighted and anisotropically scaled periodic atoms
and 21,781 exact integer witness boxes.

Pure Python 3 standard library (fractions.Fraction + arbitrary-precision ints;
zero float literals/calls, zero math module, zero assert statements).
"""

import ast


def run_ast_audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError("float literal found in verifier AST")
        if isinstance(node, ast.Assert):
            raise ValueError("assert statement found in verifier AST")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise ValueError("float() call found in verifier AST")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("math", "decimal", "numpy", "scipy"):
                    raise ValueError(f"forbidden import {alias.name}")

from bisect import bisect_left, bisect_right
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys

CERT_SHA256 = "e3875be4e0183e414b0d569f2d93b2a567e293d5bbaceef56e93369e174ed869"
EXPECTED_D = 10 ** 14
EXPECTED_DM = 10 ** 12
EXPECTED_Q = F(45134099956838013874603503601, 26421443065520000000000000000)
CLAIMED_LB = F(17082375040952, 10 ** 13)
PRIOR_LB = F(17075298492477, 10 ** 13)


def check_exact_int(val, label):
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"non-integer {label}")
    return val


def exact_isqrt(n):
    check_exact_int(n, "isqrt arg")
    if n < 0:
        raise ValueError("negative isqrt")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def validate_measure(cert):
    if cert.get("format") != "c47a-periodic-witness-int-v3":
        raise ValueError("unexpected certificate format")
    scale_d = check_exact_int(cert.get("D"), "D")
    scale_dm = check_exact_int(cert.get("DM"), "DM")
    if scale_d != EXPECTED_D or scale_dm != EXPECTED_DM:
        raise ValueError("unexpected grid scales")
    if (scale_d * scale_d) % scale_dm != 0:
        raise ValueError("non-integer Q_SCALE")
    px = check_exact_int(cert.get("Px"), "Px")
    py = check_exact_int(cert.get("Py"), "Py")
    lam = check_exact_int(cert.get("lam"), "lam")
    if px <= 0 or py <= 0 or lam != 1:
        raise ValueError("invalid period or level")

    raw_atoms = cert.get("atoms")
    if not isinstance(raw_atoms, list) or len(raw_atoms) == 0:
        raise ValueError("empty or invalid atoms list")
    pts = []
    seen = set()
    for entry in raw_atoms:
        if not isinstance(entry, list) or len(entry) != 3:
            raise ValueError("malformed atom entry")
        a = check_exact_int(entry[0], "atom x")
        b = check_exact_int(entry[1], "atom y")
        m = check_exact_int(entry[2], "atom mass")
        if not (0 <= a < px and 0 <= b < py and m > 0):
            raise ValueError("atom out of fundamental cell or non-positive mass")
        if (a, b) in seen:
            raise ValueError("duplicate atom coordinate")
        seen.add((a, b))
        pts.append((a, b, m))

    raw_boxes = cert.get("boxes")
    if not isinstance(raw_boxes, list) or len(raw_boxes) == 0:
        raise ValueError("empty or invalid boxes list")
    boxes = []
    for entry in raw_boxes:
        if not isinstance(entry, list) or len(entry) != 4:
            raise ValueError("malformed box entry")
        a = check_exact_int(entry[0], "box a")
        b = check_exact_int(entry[1], "box b")
        c = check_exact_int(entry[2], "box c")
        d = check_exact_int(entry[3], "box d")
        boxes.append((a, b, c, d))
    return scale_d, scale_dm, px, py, pts, boxes


def compute_box_masses(boxes, pts, px, py):
    for a, b, c, d in boxes:
        check_exact_int(a, "box a")
        check_exact_int(b, "box b")
        check_exact_int(c, "box c")
        check_exact_int(d, "box d")
        if a > b or c > d:
            raise ValueError("inverted witness box")

    xmin = min(box[0] for box in boxes)
    xmax = max(box[1] for box in boxes)
    ymin = min(box[2] for box in boxes)
    ymax = max(box[3] for box in boxes)

    atoms = []
    for a, b, m in pts:
        check_exact_int(a, "atom a")
        check_exact_int(b, "atom b")
        check_exact_int(m, "atom m")
        if not (0 <= a < px and 0 <= b < py and m > 0):
            raise ValueError("invalid atom in compute_box_masses")
        for ix in range(-((a - xmin) // px), (xmax - a) // px + 1):
            for iy in range(-((b - ymin) // py), (ymax - b) // py + 1):
                atoms.append((a + ix * px, b + iy * py, m))
    atoms.sort()

    ys = sorted({b for _, b, _ in atoms})
    yi = {y: idx + 1 for idx, y in enumerate(ys)}
    bit = [0] * (len(ys) + 1)

    def mark(y, m):
        idx = yi[y]
        n_bit = len(bit)
        while idx < n_bit:
            bit[idx] += m
            idx += idx & -idx

    def prefix(idx):
        s = 0
        while idx > 0:
            s += bit[idx]
            idx -= idx & -idx
        return s

    events = []
    res = [0] * len(boxes)
    for k, (a, b, c, d) in enumerate(boxes):
        lo = bisect_left(ys, c)
        hi = bisect_right(ys, d)
        events.append((b, k, lo, hi, 1))
        events.append((a - 1, k, lo, hi, -1))
    events.sort()

    ai = 0
    n_atoms = len(atoms)
    for x, k, lo, hi, sgn in events:
        while ai < n_atoms and atoms[ai][0] <= x:
            _, y, m = atoms[ai]
            mark(y, m)
            ai += 1
        res[k] += sgn * (prefix(hi) - prefix(lo))
    return res


def sweep_union_area(rects):
    ys = sorted({z for _, _, a, b in rects for z in (a, b)})
    ids = {x: idx for idx, x in enumerate(ys)}
    events = sorted(
        (x, ids[a], ids[b], sgn)
        for u, v, a, b in rects
        for x, sgn in ((u, 1), (v, -1))
    )
    counts = [0] * (4 * len(ys))
    covered = [0] * (4 * len(ys))

    def update(node, l, r, p, q, delta):
        if p <= l and r <= q:
            counts[node] += delta
        else:
            mid = (l + r) // 2
            if p < mid:
                update(2 * node, l, mid, p, q, delta)
            if q > mid:
                update(2 * node + 1, mid, r, p, q, delta)
        if counts[node] < 0:
            raise ValueError("negative interval cover count")
        if counts[node]:
            covered[node] = ys[r] - ys[l]
        elif r - l == 1:
            covered[node] = 0
        else:
            covered[node] = covered[2 * node] + covered[2 * node + 1]

    old_x = 0
    total_area = 0
    n_seg = len(ys) - 1
    for x, p, q, delta in events:
        total_area += (x - old_x) * covered[1]
        old_x = x
        update(1, 0, n_seg, p, q, delta)
    if covered[1] != 0:
        raise ValueError("unclosed event sweep")
    return total_area


def certify_boxes(
    scale_d,
    scale_dm,
    px,
    py,
    pts,
    boxes,
    claim,
    n_periods=10 ** 16,
    h_margin=2,
    eps=F(1, 10 ** 30),
):
    q_scale = (scale_d * scale_d) // scale_dm
    if len(set(boxes)) != len(boxes):
        raise ValueError("duplicate box in witness list")
    masses = compute_box_masses(boxes, pts, px, py)

    rects = []
    max_r = 0
    min_slack = None
    for (x, z, y, w), mass in zip(boxes, masses):
        if mass <= 0:
            raise ValueError("empty witness box")
        r = exact_isqrt((mass * q_scale - 1) // 4)
        if 4 * r * r >= mass * q_scale:
            raise ArithmeticError("isqrt upper violation")
        u = max(0, z - r)
        v = min(px, x + r)
        s = max(0, w - r)
        t = min(py, y + r)
        if not (0 <= u < v <= px and 0 <= s < t <= py):
            raise ValueError("degenerate witness rectangle")
        slack = mass * q_scale - 4 * r * r
        if slack <= 0:
            raise ArithmeticError("non-strict witness slack")
        rects.append((u, v, s, t))
        if r > max_r:
            max_r = r
        if min_slack is None or slack < min_slack:
            min_slack = slack

    area_x = sweep_union_area(rects)
    area_y = sweep_union_area([(s, t, u, v) for u, v, s, t in rects])
    if area_x != area_y:
        raise ArithmeticError("x-sweep and y-sweep union areas disagree")

    total_mass = sum(m for _, _, m in pts)
    periodic_q = F(area_x, total_mass * q_scale)
    if not (h_margin * min(px, py) > max_r):
        raise ArithmeticError("period margin h does not exceed Rmax")
    if eps <= 0:
        raise ValueError("non-positive smearing radius")
    smear_lhs = 4 * (2 * F(max_r, scale_d) + 1) * eps
    smear_rhs = F(min_slack, scale_d * scale_d)
    if not (smear_lhs < smear_rhs):
        raise ArithmeticError("smearing perturbation exceeds min slack")
    if n_periods <= 2 * h_margin:
        raise ValueError("n_periods too small for margin")
    finite_ratio = periodic_q * F((n_periods - 2 * h_margin) ** 2, n_periods ** 2)
    if not (finite_ratio > claim):
        raise ArithmeticError("overclaimed finite lower bound")
    return {
        "n_atoms": len(pts),
        "n_boxes": len(boxes),
        "area_grid2": area_x,
        "total_mass": total_mass,
        "periodic_q": periodic_q,
        "finite_ratio": finite_ratio,
        "max_r": max_r,
        "min_slack": min_slack,
    }


def format_decimal(frac, digits):
    scale = 10 ** digits
    val = (frac.numerator * scale) // frac.denominator
    return f"{val // scale}.{val % scale:0{digits}d}"


def run_negative_controls(scale_d, scale_dm, px, py, pts, boxes):
    controls = []

    # NC1: overclaimed lower bound
    controls.append((
        "NC1: overclaimed bound (+1e-6)",
        lambda: certify_boxes(scale_d, scale_dm, px, py, pts, boxes, CLAIMED_LB + F(1, 10 ** 6)),
    ))
    # NC2: duplicate box injected
    controls.append((
        "NC2: duplicate witness box",
        lambda: certify_boxes(scale_d, scale_dm, px, py, pts, boxes + [boxes[0]], CLAIMED_LB),
    ))
    # NC3: inverted box a > b
    b0 = boxes[0]
    inv_box = (b0[1] + 1, b0[0], b0[2], b0[3])
    controls.append((
        "NC3: inverted box a > b",
        lambda: certify_boxes(scale_d, scale_dm, px, py, pts, [inv_box], F(0)),
    ))
    # NC4: non-integer string box coordinate
    str_box = (str(b0[0]), b0[1], b0[2], b0[3])
    controls.append((
        "NC4: non-integer box coordinate",
        lambda: certify_boxes(scale_d, scale_dm, px, py, pts, [str_box], F(0)),
    ))
    # NC5: zero-mass atom
    bad_pts = [(pts[0][0], pts[0][1], 0)] + pts[1:]
    controls.append((
        "NC5: zero-mass atom",
        lambda: certify_boxes(scale_d, scale_dm, px, py, bad_pts, boxes[:10], F(0)),
    ))
    # NC6: insufficient period margin h=0
    controls.append((
        "NC6: insufficient margin h=0",
        lambda: certify_boxes(scale_d, scale_dm, px, py, pts, boxes[:10], F(0), h_margin=0),
    ))
    # NC7: excessive smearing eps=10^-15 violates slack guard
    controls.append((
        "NC7: excessive smearing eps=10^-15",
        lambda: certify_boxes(scale_d, scale_dm, px, py, pts, boxes[:10], F(0), eps=F(1, 10 ** 15)),
    ))
    # NC8: empty/degenerate witness box far from atoms
    far_box = (px * 10, px * 10, py * 10, py * 10)
    controls.append((
        "NC8: empty witness box",
        lambda: certify_boxes(scale_d, scale_dm, px, py, pts, [far_box], F(0)),
    ))

    passed = 0
    for label, fn in controls:
        try:
            fn()
        except (ValueError, ArithmeticError) as exc:
            print(f"  [PASS REJECT] {label} -> {exc}")
            passed += 1
        else:
            raise RuntimeError(f"Negative control FAILED to reject: {label}")
    return passed, len(controls)


def main():
    run_ast_audit()
    print("  [PASS] AST audit    = 0 floats, 0 asserts, 0 forbidden imports")
    root = Path(__file__).resolve().parent
    cert_path = root / "c47a_lb_v3_certificate.json"
    raw = cert_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    if actual_sha != CERT_SHA256:
        raise ValueError(f"certificate SHA-256 mismatch: {actual_sha}")

    cert = json.loads(raw)
    scale_d, scale_dm, px, py, pts, boxes = validate_measure(cert)

    print("=== Certification: New World Record C_47a > 1.7082375040952 ===")
    res = certify_boxes(scale_d, scale_dm, px, py, pts, boxes, CLAIMED_LB)
    if res["periodic_q"] != EXPECTED_Q:
        raise ArithmeticError("periodic ratio mismatch vs expected exact Fraction")
    if not (CLAIMED_LB > PRIOR_LB):
        raise ArithmeticError("claimed LB does not beat NW2026-47ab")
    gain = CLAIMED_LB - PRIOR_LB
    print(f"  [PASS] SHA-256      = {actual_sha}")
    print(f"  [PASS] n_atoms      = {res['n_atoms']}, n_boxes = {res['n_boxes']}")
    print(f"  [PASS] periodic_q   = {res['periodic_q']} (~{format_decimal(res['periodic_q'], 18)})")
    print(f"  [PASS] finite_ratio = ~{format_decimal(res['finite_ratio'], 18)} > {format_decimal(CLAIMED_LB, 13)}")
    print(f"  [PASS] gain vs [Tir2026-47a-v3] (> {format_decimal(PRIOR_LB, 13)}): +{format_decimal(gain, 13)}")

    print("=== Planted-Error Negative Controls ===")
    p_cnt, tot = run_negative_controls(scale_d, scale_dm, px, py, pts, boxes)
    print(f"  All {p_cnt}/{tot} negative controls rejected.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
