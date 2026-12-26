#!/usr/bin/env python3
"""
Standalone zero-float, zero-assert exact integer verifier for the centered 2D
square Hardy-Littlewood maximal constant lower bound:
    C_47 > 1709129039799311237 / 10^18 = 1.709129039799311237

Strictly improves:
  - [Col2026-47a] (> 1.708561680189499838*) by +0.000567359609811399 (+5.674e-4)
  - [Tir2026-47a-v5] (> 1.7085241729946*)   by +0.000604866804711237 (+6.049e-4)
  - [Du2026-47a-LB] (1.7080333, Palomar)    by +0.001095739799311237 (+1.096e-3)

Certificate data (certificate.json):
  - 5,176 exact integer periodic atoms on fundamental cell [0, Px/D) x [0, Py/D)
  - 18,847 distinct exact integer witness boxes (explicitly torus-wrapped)
  - Exact two-direction (x-sweep and y-sweep) integer union area
  - Exact rational finite truncation and smearing via Tomar (2026) Lemma 6.2
    (following Lin 2026, re-derived in [Can2026]) with N = 10^16, h = 2, eps = 10^-30.

Pure Python 3 standard library only (arbitrary-precision ints and fractions.Fraction).
Zero float literals, zero float names, zero assert statements, zero forbidden imports.
Safe under `python3 -W error -I -O`.
"""

import ast
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys

CERT_FILENAME = "certificate.json"
CERT_SHA256 = "c94a3d2c641e0c2b37b132a7f0d7beb28c32ecfc092e292aab0316d8d7b40a30"
EXPECTED_FORMAT = "c47a-periodic-witness-int-v6"
EXPECTED_D = 10 ** 14
EXPECTED_DM = 10 ** 12
EXPECTED_AREA = 90310908021212315924397313688
EXPECTED_MTOT = 5284030984098
EXPECTED_Q = F(11288863502651539490549664211, 6605038730122500000000000000)
CLAIMED_LB = F(1709129039799311237, 10 ** 18)
COL_LB = F(1708561680189499838, 10 ** 18)
TIR_V5_LB = F(17085241729946, 10 ** 13)
DU_PALOMAR_LB = F(17080333, 10 ** 7)

BANNED_MODULES = frozenset({
    "math",
    "cmath",
    "decimal",
    "numpy",
    "scipy",
    "mpmath",
    "statistics",
    "random",
    "torch",
    "jax",
})
BANNED_NAMES = frozenset({"float", "complex", "round"})
BANNED_LITERAL_TYPES = frozenset({"float", "complex"})


def run_ast_audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in BANNED_LITERAL_TYPES:
                raise ValueError("non-exact numeric literal found in verifier AST")
        elif isinstance(node, ast.Assert):
            raise ValueError("assert statement found in verifier AST")
        elif isinstance(node, ast.Name):
            if node.id in BANNED_NAMES:
                raise ValueError(f"forbidden identifier '{node.id}' found in verifier AST")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise ValueError("raw '/' division found in verifier AST; use Fraction or '//'")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".", 1)[0]
                if root_mod in BANNED_MODULES:
                    raise ValueError(f"forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom) and node.module is not None:
            root_mod = node.module.split(".", 1)[0]
            if root_mod in BANNED_MODULES:
                raise ValueError(f"forbidden import from '{node.module}'")


def check_exact_int(val, label):
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"non-integer {label}")
    return val


def exact_isqrt(n):
    check_exact_int(n, "isqrt arg")
    if n < 0:
        raise ValueError("negative isqrt argument")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            if not (x * x <= n < (x + 1) * (x + 1)):
                raise ArithmeticError("exact_isqrt postcondition violated")
            return x
        x = y


def validate_measure(cert):
    if not isinstance(cert, dict):
        raise ValueError("certificate payload must be a JSON object")
    if cert.get("format") != EXPECTED_FORMAT:
        raise ValueError("unexpected certificate format")
    scale_d = check_exact_int(cert.get("D"), "D")
    scale_dm = check_exact_int(cert.get("DM"), "DM")
    if scale_d != EXPECTED_D or scale_dm != EXPECTED_DM:
        raise ValueError("unexpected grid scales")
    if scale_d <= 0 or scale_dm <= 0 or (scale_d * scale_d) % scale_dm != 0:
        raise ValueError("invalid or non-integer Q_SCALE")
    px = check_exact_int(cert.get("Px"), "Px")
    py = check_exact_int(cert.get("Py"), "Py")
    lam = check_exact_int(cert.get("lam"), "lam")
    if px <= 0 or py <= 0 or lam != 1:
        raise ValueError("invalid period or threshold level")

    raw_atoms = cert.get("atoms")
    if not isinstance(raw_atoms, list) or len(raw_atoms) == 0:
        raise ValueError("empty or invalid atoms list")
    pts = []
    seen_atoms = set()
    for entry in raw_atoms:
        if not isinstance(entry, list) or len(entry) != 3:
            raise ValueError("malformed atom entry")
        a = check_exact_int(entry[0], "atom x")
        b = check_exact_int(entry[1], "atom y")
        m = check_exact_int(entry[2], "atom mass")
        if not (0 <= a < px and 0 <= b < py and m > 0):
            raise ValueError("atom out of fundamental cell or non-positive mass")
        key = (a, b)
        if key in seen_atoms:
            raise ValueError("duplicate atom coordinate")
        seen_atoms.add(key)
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
        if a > b or c > d:
            raise ValueError("inverted witness box")
        boxes.append((a, b, c, d))
    return scale_d, scale_dm, px, py, pts, boxes


def compute_box_masses(boxes, pts, px, py):
    if len(boxes) == 0:
        raise ValueError("empty boxes list")
    if len(pts) == 0:
        raise ValueError("empty atoms list")
    seen_atoms = set()
    for a, b, m in pts:
        check_exact_int(a, "atom a")
        check_exact_int(b, "atom b")
        check_exact_int(m, "atom m")
        if not (0 <= a < px and 0 <= b < py and m > 0):
            raise ValueError("atom out of fundamental cell or non-positive mass")
        if (a, b) in seen_atoms:
            raise ValueError("duplicate atom coordinate")
        seen_atoms.add((a, b))
    del seen_atoms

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

    tiled = []
    for a, b, m in pts:
        ix_lo = -((a - xmin) // px)
        ix_hi = (xmax - a) // px
        iy_lo = -((b - ymin) // py)
        iy_hi = (ymax - b) // py
        for ix in range(ix_lo, ix_hi + 1):
            tx = a + ix * px
            for iy in range(iy_lo, iy_hi + 1):
                tiled.append((tx, b + iy * py, m))
    tiled.sort()

    ys = sorted({t[1] for t in tiled})
    yi = {y: idx + 1 for idx, y in enumerate(ys)}
    n_bit = len(ys) + 1
    bit = [0] * n_bit

    events = []
    for k, (a, b, c, d) in enumerate(boxes):
        lo = bisect_left(ys, c)
        hi = bisect_right(ys, d)
        events.append((b, k, lo, hi, 1))
        events.append((a - 1, k, lo, hi, -1))
    events.sort()

    res = [0] * len(boxes)
    ai = 0
    n_tiled = len(tiled)
    for x, k, lo, hi, sgn in events:
        while ai < n_tiled and tiled[ai][0] <= x:
            idx = yi[tiled[ai][1]]
            m = tiled[ai][2]
            while idx < n_bit:
                bit[idx] += m
                idx += idx & -idx
            ai += 1
        s_hi = 0
        idx = hi
        while idx > 0:
            s_hi += bit[idx]
            idx -= idx & -idx
        s_lo = 0
        idx = lo
        while idx > 0:
            s_lo += bit[idx]
            idx -= idx & -idx
        res[k] += sgn * (s_hi - s_lo)
    return res


def sweep_union_area(rects):
    if len(rects) == 0:
        raise ValueError("empty rectangles list")
    ys = sorted({z for _, _, a, b in rects for z in (a, b)})
    ids = {y: idx for idx, y in enumerate(ys)}
    events = sorted(
        (x, ids[a], ids[b], sgn)
        for u, v, a, b in rects
        for x, sgn in ((u, 1), (v, -1))
    )
    n_seg = len(ys) - 1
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
        if counts[node] > 0:
            covered[node] = ys[r] - ys[l]
        elif r - l == 1:
            covered[node] = 0
        else:
            covered[node] = covered[2 * node] + covered[2 * node + 1]

    old_x = events[0][0]
    total_area = 0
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
    radius_bumps=None,
    expected_area=None,
):
    check_exact_int(scale_d, "scale_d")
    check_exact_int(scale_dm, "scale_dm")
    check_exact_int(px, "px")
    check_exact_int(py, "py")
    check_exact_int(n_periods, "n_periods")
    check_exact_int(h_margin, "h_margin")
    if scale_d <= 0 or scale_dm <= 0 or (scale_d * scale_d) % scale_dm != 0:
        raise ValueError("invalid scales")
    if px <= 0 or py <= 0:
        raise ValueError("non-positive periods")
    q_scale = (scale_d * scale_d) // scale_dm

    if len(set(boxes)) != len(boxes):
        raise ValueError("duplicate box in witness list")

    masses = compute_box_masses(boxes, pts, px, py)

    rects = []
    max_r = 0
    min_slack = None
    for idx, ((a, b, c, d), mass) in enumerate(zip(boxes, masses)):
        if mass <= 0:
            raise ValueError("empty witness box")
        mq = mass * q_scale
        r = exact_isqrt((mq - 1) // 4)
        if radius_bumps is not None and idx in radius_bumps:
            r += radius_bumps[idx]
        if r <= 0:
            raise ValueError("non-positive witness radius")
        slack = mq - 4 * r * r
        if slack <= 0:
            raise ArithmeticError("witness radius violates strict density inequality 4*r^2 < M*Q")
        u = max(0, b - r)
        v = min(px, a + r)
        s = max(0, d - r)
        t = min(py, c + r)
        if not (0 <= u < v <= px and 0 <= s < t <= py):
            raise ValueError("degenerate clipped witness rectangle")
        rects.append((u, v, s, t))
        if r > max_r:
            max_r = r
        if min_slack is None or slack < min_slack:
            min_slack = slack

    area_x = sweep_union_area(rects)
    area_y = sweep_union_area([(s, t, u, v) for u, v, s, t in rects])
    if area_x != area_y:
        raise ArithmeticError("x-sweep and y-sweep union areas disagree")
    if expected_area is not None and area_x != expected_area:
        raise ArithmeticError("computed union area disagrees with expected_area")

    total_mass = sum(m for _, _, m in pts)
    periodic_q = F(area_x, total_mass * q_scale)

    if h_margin <= 0 or not (h_margin * min(px, py) > max_r):
        raise ArithmeticError("period margin h*min(Px, Py) does not strictly exceed R_max")
    if not (F(0) < eps <= F(1)):
        raise ValueError("smearing radius eps must satisfy 0 < eps <= 1")
    smear_exact = 8 * F(max_r, scale_d) * eps + 4 * eps * eps
    smear_tomar = 4 * (2 * F(max_r, scale_d) + 1) * eps
    smear_rhs = F(min_slack, scale_d * scale_d)
    if not (smear_exact <= smear_tomar and smear_tomar < smear_rhs):
        raise ArithmeticError("smearing perturbation exceeds minimum strict slack")
    if n_periods <= 2 * h_margin:
        raise ValueError("n_periods too small for boundary margin 2*h")

    finite_ratio = periodic_q * F((n_periods - 2 * h_margin) ** 2, n_periods ** 2)
    if not (finite_ratio > claim):
        raise ArithmeticError("finite integrable ratio does not strictly exceed claimed lower bound")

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


def run_negative_controls(scale_d, scale_dm, px, py, pts, boxes, res):
    # Locate the giant atom (largest mass) and a box containing it for realistic mutation tests
    giant_idx = max(range(len(pts)), key=lambda i: pts[i][2])
    gx, gy, gm = pts[giant_idx]

    # Find a small atom for duplicate-atom negative control
    small_idx = min(range(len(pts)), key=lambda i: pts[i][2])
    sx, sy, sm = pts[small_idx]
    b0 = boxes[0]

    controls = [
        (
            "NC01: inflated target bound (+10^-12)",
            lambda: certify_boxes(scale_d, scale_dm, px, py, pts, boxes, CLAIMED_LB + F(1, 10 ** 12)),
        ),
        (
            "NC02: decreased giant atom mass (-0.1% breaks claimed LB on full cert)",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                [(x, y, m - m // 1000 if i == giant_idx else m) for i, (x, y, m) in enumerate(pts)],
                boxes,
                CLAIMED_LB,
            ),
        ),
        (
            "NC03: shifted giant atom outside witness square (drops mass, breaks claimed LB)",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                [((x + px // 5) % px, (y + py // 5) % py, m) if i == giant_idx else (x, y, m) for i, (x, y, m) in enumerate(pts)],
                boxes,
                CLAIMED_LB,
            ),
        ),
        (
            "NC04: enlarged witness radius (+1 breaks strict 4*r^2 < M*Q slack)",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                pts,
                boxes[:10],
                F(0),
                radius_bumps={0: 1},
            ),
        ),
        (
            "NC05: out-of-range atom coordinate (x == Px)",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                [(px, pts[0][1], pts[0][2])] + pts[1:],
                boxes[:10],
                F(0),
            ),
        ),
        (
            "NC06: non-positive atom mass (m == 0)",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                [(pts[0][0], pts[0][1], 0)] + pts[1:],
                boxes[:10],
                F(0),
            ),
        ),
        (
            "NC07: duplicate witness box tampering",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                pts,
                boxes[:20] + [boxes[0]],
                F(0),
            ),
        ),
        (
            "NC08: inverted witness box (a > b)",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                pts,
                [(b0[1] + 1, b0[0], b0[2], b0[3])],
                F(0),
            ),
        ),
        (
            "NC09: broken truncation margin (h=1 violates h*min(Px,Py) > R_max)",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                pts,
                boxes,
                F(0),
                h_margin=1,
            ),
        ),
        (
            "NC10: broken smearing epsilon slack (eps = 10^-15)",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                pts,
                boxes[:20],
                F(0),
                eps=F(1, 10 ** 15),
            ),
        ),
        (
            "NC11: wrong union area claim (+1 grid^2 tampering)",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                pts,
                boxes,
                CLAIMED_LB,
                expected_area=res["area_grid2"] + 1,
            ),
        ),
        (
            "NC12: duplicate atom coordinate tampering",
            lambda: certify_boxes(
                scale_d,
                scale_dm,
                px,
                py,
                pts + [(sx, sy, sm)],
                boxes[:10],
                F(0),
            ),
        ),
    ]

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


def main(argv):
    run_ast_audit()
    print("[PASS] Self-AST audit: 0 floats, 0 float names, 0 asserts, 0 raw '/', 0 forbidden imports")

    root = Path(__file__).resolve().parent
    cert_path = Path(argv[1]) if len(argv) >= 2 else root.joinpath(CERT_FILENAME)
    raw = cert_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    if actual_sha != CERT_SHA256:
        raise ValueError(f"certificate SHA-256 mismatch: {actual_sha}")

    cert = json.loads(raw)
    del raw
    scale_d, scale_dm, px, py, pts, boxes = validate_measure(cert)
    del cert

    print("=== Certification: C_47 > 1709129039799311237 / 10^18 ===")
    res = certify_boxes(
        scale_d,
        scale_dm,
        px,
        py,
        pts,
        boxes,
        CLAIMED_LB,
        expected_area=EXPECTED_AREA,
    )
    if res["total_mass"] != EXPECTED_MTOT:
        raise ArithmeticError("total_mass mismatch vs expected exact integer")
    if res["periodic_q"] != EXPECTED_Q:
        raise ArithmeticError("periodic_q mismatch vs expected exact Fraction")
    if not (CLAIMED_LB > COL_LB and CLAIMED_LB > TIR_V5_LB and CLAIMED_LB > DU_PALOMAR_LB):
        raise ArithmeticError("claimed LB does not strictly beat all baselines")

    gain_col = CLAIMED_LB - COL_LB
    gain_tir = CLAIMED_LB - TIR_V5_LB
    gain_du = CLAIMED_LB - DU_PALOMAR_LB
    print(f"  [PASS] SHA-256      = {actual_sha}")
    print(f"  [PASS] n_atoms      = {res['n_atoms']}, n_boxes = {res['n_boxes']}")
    print(f"  [PASS] Px, Py       = {px}, {py}")
    print(f"  [PASS] Mtot         = {res['total_mass']}, area_grid2 = {res['area_grid2']}")
    print(f"  [PASS] Rmax         = {res['max_r']}, min_slack = {res['min_slack']}")
    print(f"  [PASS] periodic_q   = {res['periodic_q']} (~{format_decimal(res['periodic_q'], 20)})")
    print(f"  [PASS] finite_ratio = ~{format_decimal(res['finite_ratio'], 20)} > {format_decimal(CLAIMED_LB, 18)}")
    print(f"  [PASS] gain vs [Col2026-47a]   : +{format_decimal(gain_col, 18)}")
    print(f"  [PASS] gain vs [Tir2026-47a-v5]: +{format_decimal(gain_tir, 18)}")
    print(f"  [PASS] gain vs [Du2026-47a-LB] : +{format_decimal(gain_du, 18)}")

    print("=== Planted-Error Negative Controls (12/12) ===")
    p_cnt, tot = run_negative_controls(scale_d, scale_dm, px, py, pts, boxes, res)
    print(f"  [PASS] All {p_cnt}/{tot} planted-error negative controls strictly rejected.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
