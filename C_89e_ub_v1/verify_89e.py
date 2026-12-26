#!/usr/bin/env python3
"""Zero-float exact-arithmetic verifier for the 16384-block upper bound on C_89e (Ramsey multiplicity of K_8).

Construction:
  16384 equal-measure blocks indexed by (u, z, t, c) where:
    - u in F_2^4 (16 values)
    - z = (x, h) in F_2^3 x F_2 (16 values, encoded as x + 8*h)
    - t in F_2^5 of even Hamming weight (16 values)
    - c = (c_0, c_1) in F_2^2 (4 values)
  Base colouring (matching [Mit2026-89e] and [Sha2026-89e] in constants/89e.md):
    f = (du . dz mod 2) + [|dt| = 2] + [dz != 0] (mod 2), red if f=0, blue if f=1, pure red on diagonal.
  Two exceptions with exact rational rates q = 66655/971861 and R = 29621/433316:
    (i)  When f=1 and dh=1, let a in F_2^3 be the x-part at the h=0 end and b at the h=1 end.
         If (a_0, a_1) != (b_0, b_1) (equivalently a ^ b not in {0, 4}), and
           dc_0 = L_0(a, b) = a_0*b_2 + a_1*b_1 + a_2*b_0 (mod 2)            [bit-packed matrix 84],
           dc_1 = L_1(a, b) = a_0*(b_0 + b_1) + a_1*b_2 + a_2*b_1 (mod 2)    [bit-packed matrix 163],
         then the red edge density is q (and blue density 1 - q).
         The span {0, L_0, L_1, L_0 ^ L_1} is a 2-dimensional constant-rank-3 subspace of F_2^{3x3}
         with excluded kernel vector v = 4 in ker(L_r + L_r^T) and L_r(4, 4) = 0.
    (ii) When dz=0, |dt|=4, and dc != (0, 0), the blue edge density is R (and red density 1 - R).

Strict hygiene and verification scope:
  - Requires Python 3.10+ (for int.bit_count); pure Python 3 standard library only (no math/numpy/scipy/decimal).
  - Zero floating-point literals, zero float() calls, zero raw int '/', zero assert statements,
    and strict JSON float rejection (parse_float/parse_constant raise RuntimeError).
  - Recomputes all 136 red and 107 blue exact rational coefficients from scratch across all 218 z-orbits,
    verifies exact algebraic graphon properties (diagonal, constant-rank-3 2-plane, kernel property) plus
    sampled symmetry / (u,t,c) shift-invariance regression checks, verifies exhaustive 65,536-z K_4 orbit
    fiber bijection, exhaustive 4,096-z x 256-u x 256-t x 16-c K_3 end-to-end literal (zero-u-elimination)
    vs orbit-averaged + clique-direct equivalence, exhaustive all-14-orbit K_4 brute-force 4096-u x 4096-t
    checks and exact bivariate polynomial K_4 checks, K_8 m=7 clique vs generic engine checks, SIMD vs direct
    differential checks across all 7 possible m_same <= 4 topologies and all b in {4, 5, 6, 7}, concrete K_8
    28-edge branch-coverage check, dual polynomial evaluation arithmetic cross-check, exact match against
    certificate.json and [Sha2026-89e] base constant, exact 15-digit and 10-sig-fig ceiling checks, and
    16 planted-error negative controls (including K_8 generator-level fault injections).
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, reduce
from itertools import combinations, product
import json
from operator import xor
from pathlib import Path
import sys


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def _reject_json_float(token):
    raise RuntimeError(f"Non-exact JSON float/constant forbidden: {token}")


def py_gcd(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def py_lcm(a, b):
    if a == 0 or b == 0:
        return 0
    return (a // py_gcd(a, b)) * b


def py_lcm_many(values):
    res = 1
    for v in values:
        res = py_lcm(res, v)
    return res


def py_comb(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def py_prod(values):
    res = 1
    for v in values:
        res *= v
    return res


def format_decimal_trunc(frac, digits):
    """Exact decimal truncation (floor) for non-negative Fractions (informational display only)."""
    require(frac >= 0, "Expected non-negative Fraction for decimal formatting")
    scale = 10 ** digits
    scaled = frac * scale
    q_int = scaled.numerator // scaled.denominator
    whole = q_int // scale
    rem = q_int % scale
    return f"{whole}.{rem:0{digits}d}"


def format_decimal_ceil(frac, digits):
    """Exact decimal ceiling (rounded up) for non-negative Fractions (safe for upper bounds)."""
    require(frac >= 0, "Expected non-negative Fraction for decimal formatting")
    scale = 10 ** digits
    scaled = frac * scale
    q_int = (scaled.numerator + scaled.denominator - 1) // scaled.denominator
    whole = q_int // scale
    rem = q_int % scale
    return f"{whole}.{rem:0{digits}d}"


# =============================================================================
# Core algebraic definitions for the 16384-block step graphon
# =============================================================================

E8 = list(combinations(range(8), 2))
E4 = list(combinations(range(4), 2))
E3 = list(combinations(range(3), 2))
EVEN5 = tuple(x for x in range(32) if x.bit_count() % 2 == 0)
WT2 = tuple(1 if x.bit_count() == 2 else 0 for x in range(32))
POP16 = tuple(x.bit_count() for x in range(65536))
COMB = tuple(tuple(py_comb(n, k) for k in range(n + 1)) for n in range(17))

# Adjacency bitmasks of the 5-regular weight-4 Hamming graph on the 16 words of EVEN5
NBR16 = tuple(
    sum((1 << j) for j in range(16) if (EVEN5[i] ^ EVEN5[j]).bit_count() == 4)
    for i in range(16)
)

L0_MAT = 84     # packed 3x3 bit matrix for a0*b2 + a1*b1 + a2*b0 mod 2
L1_MAT = 163    # packed 3x3 bit matrix for a0*(b0 + b1) + a1*b2 + a2*b1 mod 2
EXCLUDED_V = 4  # excluded difference subspace {0, 4} = {(a,b) : (a0,a1) == (b0,b1)}

Q_RATE = Fraction(66655, 971861)
R_RATE = Fraction(29621, 433316)

# Exact baseline from [Sha2026-89e] in teorth/optimizationproblems constants/89e.md,
# expressed as monochromatic K_8 density divided by the random-colouring density 2^-27 (= 2^(1 - C(8,2))).
SHA2026_EXACT = Fraction(
    2459404381964300971797368118650741375238395570612389121201221797381313517182689271476877940714690522634678245195185169482114220938798533857113805505280855906331590810461587990719582503736481090733928365077239755916450748873698006404584029442154767142488654156209200357462395718699823471313,
    3897666776004702395878380708703147383939779021281684400244612400544591677944977918407651861543254080330660649232711179312958982402338312195613052926137491403348092980555487147714205473732730380111045895712419335360782827327773477841772483226415114519074754404126863682521668477404309356544,
)

# Exact base graphon (q = R = 0) K_8 density in units of 2^-27, from [Sha2026-89e] counts.json
# (SHA-256 9017e2090c55c915ec2b68c4050f0ea6667a561e93c82dedaa18f410140a3043) evaluated at q=s=R=0:
BASE_RED_EXACT = Fraction(644884569, 2147483648)
BASE_BLUE_EXACT = Fraction(720781425, 2147483648)

# New quoted upper bounds (in units of 2^-27), verified below to be the tightest ceilings of total_val:
NEW_QUOTED_UB_15 = Fraction(630993687503540, 10 ** 15)
NEW_README_UB_10 = Fraction(6309936876, 10 ** 10)


def form(mat, x, y):
    total = 0
    for i in range(3):
        if (x >> i) & 1:
            total += (((mat >> (3 * i)) & y) & 7).bit_count()
    return total & 1


def literal_red_density(v1, v2, q_rate, r_rate, l0=L0_MAT, l1=L1_MAT, off_mask=238, force_diag_red=True, asym_bug=False):
    """Exact prose definition of W_red(v1, v2) on the 16384 blocks v = (u, z, t_idx, c).

    Note: force_diag_red=False and asym_bug=True exist solely to drive planted-error negative controls NC01/NC02.
    """
    u1, z1, ti1, c1 = v1
    u2, z2, ti2, c2 = v2
    if v1 == v2 and not force_diag_red:
        return Fraction(0)
    du = u1 ^ u2
    dz = z1 ^ z2
    dt = EVEN5[ti1] ^ EVEN5[ti2]
    dc = c1 ^ c2
    wt_dt = dt.bit_count()
    f = ((du & dz).bit_count() + (1 if wt_dt == 2 else 0) + (1 if dz != 0 else 0)) & 1
    if dz == 0 and wt_dt == 4 and dc != 0:
        return Fraction(1) - r_rate
    if f == 1 and (dz & 8) != 0:
        if asym_bug:
            a = z1 & 7
            b = z2 & 7
        elif (z1 & 8) == 0:
            a = z1 & 7
            b = z2 & 7
        else:
            a = z2 & 7
            b = z1 & 7
        if (off_mask >> (a ^ b)) & 1:
            if (dc & 1) == form(l0, a, b) and ((dc >> 1) & 1) == form(l1, a, b):
                return q_rate
        return Fraction(0)
    return Fraction(1) if f == 0 else Fraction(0)


def validate_rates(q_rate, r_rate):
    require(isinstance(q_rate, Fraction) and isinstance(r_rate, Fraction), "Rates must be exact Fractions")
    require(Fraction(0) <= q_rate <= Fraction(1), "Cut rate q out of [0, 1]")
    require(Fraction(0) <= r_rate <= Fraction(1), "Rule (ii) rate R out of [0, 1]")


def verify_literal_graphon_axioms(q_rate, r_rate, l0=L0_MAT, l1=L1_MAT, off_mask=238, force_diag_red=True, asym_bug=False):
    """Verify exact algebraic graphon properties and sampled symmetry / XOR-shift invariance checks.

    Exact algebraic checks: rates in [0, 1], WT2[0] == 0, diagonal W(v, v) = 1, constant-rank-3 2-plane
    span(L0, L1), and v_excl = 4 in ker(L_r + L_r^T) with L_r(4, 4) = 0.
    Sampled regression checks: symmetry across all (z1, z2, c2) with test vectors u2 in {0,1,2,4,8,15}
    (covering both du.dz parities for every dz != 0) and (u, t, c) XOR-translation invariance.
    (Exact symmetry and shift invariance follow structurally from literal_red_density depending only on
    du, dz, dt, dc with Rule (i) ordered by the h bit.)
    """
    validate_rates(q_rate, r_rate)
    require(len(EVEN5) == 16 and EVEN5[0] == 0 and WT2[0] == 0, "EVEN5/WT2 table invariant failed")
    for z in range(16):
        for c in range(4):
            v = (0, z, 0, c)
            val = literal_red_density(v, v, q_rate, r_rate, l0, l1, off_mask, force_diag_red, asym_bug)
            require(val == Fraction(1), "Diagonal block density must equal 1 (pure red)")
    # Sample u2 across test vectors {0, 1, 2, 4, 8, 15} so every dz != 0 exercises both du.dz parities
    for z1 in range(16):
        for z2 in range(16):
            for c2 in range(4):
                for ti2 in (0, 1, 15):
                    for u2 in (0, 1, 2, 4, 8, 15):
                        v1 = (0, z1, 0, 0)
                        v2 = (u2, z2, ti2, c2)
                        w12 = literal_red_density(v1, v2, q_rate, r_rate, l0, l1, off_mask, force_diag_red, asym_bug)
                        w21 = literal_red_density(v2, v1, q_rate, r_rate, l0, l1, off_mask, force_diag_red, asym_bug)
                        require(w12 == w21, f"Graphon symmetry failed at {v1}, {v2}")
                        require(Fraction(0) <= w12 <= Fraction(1), "Graphon edge density out of [0, 1]")
    # Sampled regression check of (u, t, c) XOR-translation invariance (justifies fixing u_0 = t_0 = c_0 = 0)
    ti_of = {val: idx for idx, val in enumerate(EVEN5)}
    for u0, t0_idx, c0 in ((7, 3, 1), (13, 11, 2), (15, 15, 3)):
        t0_val = EVEN5[t0_idx]
        for z1, z2 in ((0, 0), (0, 8), (3, 11), (5, 14), (7, 15)):
            for u2, ti2, c2 in ((5, 1, 2), (10, 15, 3)):
                w_base = literal_red_density((0, z1, 0, 0), (u2, z2, ti2, c2), q_rate, r_rate, l0, l1, off_mask)
                ti2_sh = ti_of[EVEN5[ti2] ^ t0_val]
                w_shift = literal_red_density(
                    (u0, z1, t0_idx, c0),
                    (u2 ^ u0, z2, ti2_sh, c2 ^ c0),
                    q_rate,
                    r_rate,
                    l0,
                    l1,
                    off_mask,
                )
                require(w_base == w_shift, "Graphon failed (u, t, c) XOR-translation invariance")
    # Verify span(L0, L1) is a 2-dimensional constant-rank-3 subspace of F_2^{3x3}
    for mat in (l0, l1, l0 ^ l1):
        rows = [(mat >> (3 * i)) & 7 for i in range(3)]
        require(rows[0] != 0 and rows[1] != 0 and rows[2] != 0, "Matrix row zero")
        require(rows[0] != rows[1] and rows[0] != rows[2] and rows[1] != rows[2], "Matrix rank < 3")
        require((rows[0] ^ rows[1] ^ rows[2]) != 0, "Matrix rank < 3")
    for mat in (l0, l1):
        require(form(mat, EXCLUDED_V, EXCLUDED_V) == 0, "Excluded vector must satisfy L(v, v) == 0")
        for y in range(8):
            require(form(mat, EXCLUDED_V, y) == form(mat, y, EXCLUDED_V), "Excluded vector must lie in ker(L + L^T)")


# =============================================================================
# Symmetry-reduction engine for K_8 (and K_3 / K_4 exhaustive cross-checks)
# =============================================================================

GL3 = tuple(
    (a, b, c)
    for a, b, c in product(range(1, 8), repeat=3)
    if a != b and b != c and c != a and (a ^ b ^ c) != 0
)


def gl_image(basis_triple):
    s = [0]
    for x in basis_triple:
        s += [u ^ x for u in s]
    return tuple(s)


def build_phase_maps(l0_mat=L0_MAT, l1_mat=L1_MAT, v_excl=EXCLUDED_V):
    """Build exact GL(3,2) x {transpose} orbit of (span(L0, L1), v_excl) modulo GL(2,2) on c."""
    require(len(GL3) == 168, "GL(3, 2) must have order 168")
    maps = Counter()
    for triple in GL3:
        img = gl_image(triple)
        inv = [0] * 8
        for idx, val in enumerate(img):
            inv[val] = idx
        v_img = inv[v_excl]
        for tr in (0, 1):
            l0 = 0
            l1 = 0
            for i in range(3):
                for j in range(3):
                    x = img[1 << (j if tr else i)]
                    y = img[1 << (i if tr else j)]
                    if form(l0_mat, x, y):
                        l0 |= 1 << (3 * i + j)
                    if form(l1_mat, x, y):
                        l1 |= 1 << (3 * i + j)
            arr = sorted((l0, l1, l0 ^ l1))
            maps[(arr[0], arr[1], v_img)] += 1
    require(sum(maps.values()) == 336, "GL(3,2) x {transpose} map count must equal 336")
    return maps


def kernel_functionals(v):
    """Return two linearly independent linear functionals m1, m2 in 1..7 vanishing on v."""
    ms = [m for m in range(1, 8) if (m & v).bit_count() % 2 == 0]
    require(len(ms) == 3, "Nonzero vector in F_2^3 must have 3 orthogonal functionals")
    return ms[0], ms[1]


def extend_z(z, b, k_vert):
    """Recursively enumerate echelon-canonical z-tuples with b vertices on h=0 and k_vert-b on h=1."""
    if len(z) == k_vert:
        yield z
    elif len(z) == b:
        yield from extend_z(z + (8,), b, k_vert)
    else:
        r = max(x % 8 for x in z).bit_length()
        for x in range(min(8, (1 << r) + 1)):
            yield from extend_z(z + (x + 8 * (len(z) > b),), b, k_vert)


def canonical_z(z, b):
    """Canonicalize z modulo (F_2^3)^2 side shifts and GL(3,2) basis relabeling."""
    require(1 <= b <= len(z), f"canonical_z requires 1 <= b <= len(z), got b={b}, len={len(z)}")
    tr = {0: 0}
    out = []
    for i, x in enumerate(z):
        v = x ^ z[0 if i < b else b]
        if v not in tr:
            cur_len = len(tr)
            # Dict comprehension snapshots tr.items() before update extends the linear subspace map
            tr.update({a ^ v: t + cur_len for a, t in tr.items()})
        out.append(tr[v] + 8 * (i >= b))
    return tuple(out)


def orbits_k(k_vert):
    """Generate GL(3,2) x (F_2^3)^2 x S_b x S_{k-b} x {swap} orbits on (F_2^4)^k."""
    require(k_vert >= 1, f"orbits_k requires k_vert >= 1, got {k_vert}")
    b_min = (k_vert + 1) // 2
    for b in range(b_min, k_vert + 1):
        seen = set()
        for z in extend_z((0,), b, k_vert):
            if z in seen:
                continue
            orbit = [z]
            seen.add(z)
            for u in orbit:
                for i in range(1, k_vert):
                    if i == b:
                        continue
                    y = canonical_z(u[: i - 1] + (u[i], u[i - 1]) + u[i + 1 :], b)
                    if y not in seen:
                        seen.add(y)
                        orbit.append(y)
            r = max(x % 8 for x in z).bit_length()
            swap_mult = 2 if (2 * b > k_vert) else 1
            shift_mult = 64 if b < k_vert else 8
            gl_mult = py_prod(8 - (1 << i) for i in range(r))
            weight = len(orbit) * py_comb(k_vert, b) * swap_mult * shift_mult * gl_mult
            yield z, b, weight


@cache
def steps_s5(blocks):
    cnt = Counter()
    for x in EVEN5:
        code = tuple((x & v).bit_count() for v in blocks)
        cnt[code] += 1
    out = []
    for code, w in cnt.items():
        y = 0
        for v, m in zip(blocks, code):
            vv = v
            for _ in range(m):
                lsb = vv & -vv
                y |= lsb
                vv ^= lsb
        parts = tuple(t for v in blocks for t in (v & y, v ^ (v & y)) if t)
        out.append((y, w, parts))
    return tuple(out)


# Cut space of K_8 (2^7 = 128 elements, fixing vertex 7 on side 0; closed under XOR)
FLAGS128 = tuple(
    sum(1 << e for e, (i, j) in enumerate(E8) if ((h >> i) ^ (h >> j)) & 1)
    for h in range(128)
)


def verify_flags128_cut_space():
    """Verify FLAGS128 has 128 distinct elements forming an XOR-closed 7-dimensional linear subspace."""
    require(len(FLAGS128) == 128 and len(set(FLAGS128)) == 128, "FLAGS128 must have 128 distinct elements")
    require(FLAGS128[0] == 0, "FLAGS128[0] must be 0")
    gens = [FLAGS128[1 << k] for k in range(7)]
    for h in range(128):
        acc = 0
        for k in range(7):
            if (h >> k) & 1:
                acc ^= gens[k]
        require(FLAGS128[h] == acc, "FLAGS128 failed XOR-linearity check")


# =============================================================================
# Exact symmetric-clique helpers (for all-zero-z / K_7-clique orbits)
# =============================================================================

def count_4_colorings_fixed0(m, adj):
    """Exact count of proper 4-colorings of an m-vertex graph (lower-triangular adj) with c[0]=0."""
    colors = [0] * m
    prev_nbrs = [[j for j in range(i) if (adj[i] >> j) & 1] for i in range(m)]

    def bt(i, used_max):
        if i == m:
            return 1
        forb = 0
        for j in prev_nbrs[i]:
            forb |= 1 << colors[j]
        total = 0
        for col in range(used_max + 1):
            if not ((forb >> col) & 1):
                colors[i] = col
                total += bt(i + 1, used_max)
        if used_max < 3:
            colors[i] = used_max + 1
            total += (3 - used_max) * bt(i + 1, used_max + 1)
        return total

    return bt(1, 0)


def count_4_colorings_class_hist_fixed0(m, adj):
    """Exact sum over proper 4-colorings (c[0]=0) of the 4 color-class sizes histogram."""
    colors = [0] * m
    counts = [1, 0, 0, 0]
    hist = [0] * (m + 1)
    prev_nbrs = [[j for j in range(i) if (adj[i] >> j) & 1] for i in range(m)]

    def bt(i, used_max, mult):
        if i == m:
            hist[counts[0]] += mult
            hist[counts[1]] += mult
            hist[counts[2]] += mult
            hist[counts[3]] += mult
            return
        forb = 0
        for j in prev_nbrs[i]:
            forb |= 1 << colors[j]
        for col in range(used_max + 1):
            if not ((forb >> col) & 1):
                colors[i] = col
                counts[col] += 1
                bt(i + 1, used_max, mult)
                counts[col] -= 1
        if used_max < 3:
            col = used_max + 1
            colors[i] = col
            counts[col] += 1
            bt(i + 1, col, mult * (3 - used_max))
            counts[col] -= 1

    bt(1, 0, 1)
    return tuple(hist)


def color_count_hist(s, fix0):
    """Distribution of 4-color class size tuples (n0, n1, n2, n3) on s vertices (fixing v0->0 if fix0)."""
    h = Counter()
    if fix0:
        for c0 in range(s):
            for c1 in range(s - c0):
                for c2 in range(s - c0 - c1):
                    c3 = s - 1 - c0 - c1 - c2
                    if c3 >= 0:
                        w_val = (
                            py_comb(s - 1, c0)
                            * py_comb(s - 1 - c0, c1)
                            * py_comb(s - 1 - c0 - c1, c2)
                        )
                        h[(c0 + 1, c1, c2, c3)] += w_val
    else:
        for c0 in range(s + 1):
            for c1 in range(s + 1 - c0):
                for c2 in range(s + 1 - c0 - c1):
                    c3 = s - c0 - c1 - c2
                    w_val = py_comb(s, c0) * py_comb(s - c0, c1) * py_comb(s - c0 - c1, c2)
                    h[(c0, c1, c2, c3)] += w_val
    return h


def exact_clique_direct_counts(k_vert, b, m, has_cut_singleton=False):
    """Exact (red_by_ik, blue_by_iy, pm_mult) for a clique z[0..m-1]==0 with all other rv==0.

    Preconditions enforced via require():
      - If has_cut_singleton is False: b == k_vert and m in {k_vert - 1, k_vert} (no cut edges, no other same-z pairs).
      - If has_cut_singleton is True:  b == m == k_vert - 1 (single h=1 vertex z[k_vert-1] == 8).
    """
    require(1 <= m <= k_vert <= 8, "Invalid clique parameters (m, k_vert)")
    if has_cut_singleton:
        require(b == m and m == k_vert - 1, "Cut-singleton clique requires b == m == k_vert - 1")
    else:
        require(b == k_vert and m in (k_vert - 1, k_vert), "No-cut clique requires b == k_vert and m in {k-1, k}")

    free_c_mult = 1 << (2 * (k_vert - m))
    fact = 1
    for kk in range(2, m):
        fact *= kk

    if not has_cut_singleton:
        red_by_ik = Counter()
        red_by_ik[(0, 0)] += 1 << (2 * (k_vert - 1))
        for k in range(1, m):
            t_mult = 5 * py_comb(m - 1, k)
            hl = color_count_hist(m - k, True)
            hr = color_count_hist(k, False)
            ak = (m - k) * k
            for (l0, l1, l2, l3), wl in hl.items():
                for (r0, r1, r2, r3), wr in hr.items():
                    diff_e = ak - (l0 * r0 + l1 * r1 + l2 * r2 + l3 * r3)
                    red_by_ik[(0, diff_e)] += t_mult * wl * wr * free_c_mult

        blue_by_iy = Counter()
        cache_adj = {}
        for comb in combinations(range(1, 16), m - 1):
            verts = (0,) + comb
            adj = [0] * m
            edges = 0
            for i in range(m):
                ni = NBR16[verts[i]]
                ai = 0
                for j in range(i):
                    if (ni >> verts[j]) & 1:
                        ai |= 1 << j
                        edges += 1
                adj[i] = ai
            key = tuple(adj)
            c4 = cache_adj.get(key)
            if c4 is None:
                c4 = count_4_colorings_fixed0(m, adj)
                cache_adj[key] = c4
            blue_by_iy[(0, edges)] += c4 * fact * free_c_mult
        return red_by_ik, blue_by_iy, 336 * 4

    # Cut-singleton case (b == m == k_vert - 1, z[k_vert - 1] == 8):
    # All m cut edges (i, m) have (x, y) = (0, 0) -> o0 = o1 = 0 always,
    # am = 0 for 1/4 of shifts (mult 336) and am = (1<<m)-1 for 3/4 of shifts (mult 336*3),
    # and all cut_rem == 0 so sub_tags == 0 identically.
    red_by_ik = Counter()
    hm = color_count_hist(m, True)
    for cnts, wm in hm.items():
        red_by_ik[(0, 0)] += 336 * 4 * wm
        for col_n in cnts:
            for d in range(col_n + 1):
                red_by_ik[(d, 0)] += 336 * 3 * wm * COMB[col_n][d]
    for k in range(1, m):
        t_mult = 5 * py_comb(m - 1, k)
        hl = color_count_hist(m - k, True)
        hr = color_count_hist(k, False)
        ak = (m - k) * k
        for (l0, l1, l2, l3), wl in hl.items():
            for (r0, r1, r2, r3), wr in hr.items():
                diff_e = ak - (l0 * r0 + l1 * r1 + l2 * r2 + l3 * r3)
                w_lr = t_mult * wl * wr
                red_by_ik[(0, diff_e)] += 336 * 4 * w_lr
                for col_n in (l0 + r0, l1 + r1, l2 + r2, l3 + r3):
                    for d in range(col_n + 1):
                        red_by_ik[(d, diff_e)] += 336 * 3 * w_lr * COMB[col_n][d]

    blue_by_iy = Counter()
    cache_adj = {}
    for comb in combinations(range(1, 16), m - 1):
        verts = (0,) + comb
        adj = [0] * m
        edges = 0
        for i in range(m):
            ni = NBR16[verts[i]]
            ai = 0
            for j in range(i):
                if (ni >> verts[j]) & 1:
                    ai |= 1 << j
                    edges += 1
            adj[i] = ai
        key = tuple(adj)
        hist = cache_adj.get(key)
        if hist is None:
            hist = count_4_colorings_class_hist_fixed0(m, adj)
            cache_adj[key] = hist
        tot4 = sum(hist)
        blue_by_iy[(0, edges)] += 336 * tot4 * fact
        for na, hcnt in enumerate(hist):
            if hcnt:
                blue_by_iy[(na, edges)] += 336 * 3 * hcnt * fact
    return red_by_ik, blue_by_iy, 1


def count_orbit_u_t(z, b, edges=E8, k_vert=8, drop_basis_vec=False, drop_free_idx=False, allow_test_fault=False):
    """Eliminate u via F_2 Gaussian basis and sum over affine-reduced S_5 t-tuples in place.

    Base parity: f(p_i, p_j) = (du . dz) + [|dt| = 2] + [dz != 0] (mod 2).
    Affine t-reduction proof: on E_5, q(t) = (|t|/2) mod 2 = [|t| = 2] is a quadratic form over F_2 with
    polar form q(x ^ y) ^ q(x) ^ q(y) = x . y. For any rank-1 linear shift t_i' = t_i ^ (lam . z_i) w_0
    (lam in F_2^4, w_0 in E_5), same-z edges satisfy dz = 0 so dt' = dt is unchanged, while on other edges
    the change in [|dt| = 2] is (alpha_i ^ alpha_j) * (lam . dz) with alpha_i = [|w_0|=2]*(lam . z_i) ^ (t_i . w_0).
    Thus the triangular bijection (u_i, t_i) -> (u_i ^ alpha_i * lam, t_i ^ (lam . z_i) * w_0) preserves f on
    all edges and dt on all same-z edges (leaving Rules (i) and (ii) invariant). Composing rank-1 bijections
    absorbs any affine map t_i -> t_i ^ t_0 ^ M(z_i). Under the canonical z preconditions enforced below
    (z_i < 8 for i < b, z_i >= 8 for i >= b, z_0 = 0, and z_b = 8 if b < k_vert), the fixed vertices
    {0} U ({b} if b < k_vert else {}) U {i : (z_i % 8).bit_length() > max_{j<i} (z_j % 8).bit_length()}
    have affinely independent z-values in F_2^4, so t_i = 0 may be fixed on all of them with exact measure.
    """
    if drop_basis_vec or drop_free_idx:
        require(allow_test_fault, "Planted-error hooks require allow_test_fault=True")
    require(WT2[0] == 0, "WT2[0] must be 0")
    require(1 <= b <= k_vert and len(z) == k_vert, "Invalid orbit size or side count b")
    require(all(0 <= a < c < k_vert for a, c in edges), "Edges must satisfy 0 <= a < c < k_vert")
    require(
        all(0 <= z[i] < 8 for i in range(b)) and all(8 <= z[i] < 16 for i in range(b, k_vert)),
        "Orbit z must have h=0 on 0..b-1 and h=1 on b..k-1",
    )
    require(z[0] == 0 and (b == k_vert or z[b] == 8), "Orbit z must be canonically shifted (z[0]=0, z[b]=8)")
    basis = {}

    def rem(v):
        for bit_pos in sorted(basis, reverse=True):
            if (v >> bit_pos) & 1:
                v ^= basis[bit_pos]
        return v

    for i in range(k_vert):
        for j in range(4):
            v = 0
            for e, (a, c) in enumerate(edges):
                if (i == a or i == c) and (((z[a] ^ z[c]) >> j) & 1):
                    v |= 1 << e
            v = rem(v)
            if v:
                piv = v.bit_length() - 1
                require(piv not in basis, "Gaussian pivot collision after rem()")
                basis[piv] = v

    if drop_basis_vec and basis:
        del basis[max(basis)]

    free = [
        i
        for i in range(1, k_vert)
        if i != b and (z[i] % 8).bit_length() <= max(x % 8 for x in z[:i]).bit_length()
    ]
    if drop_free_idx and free:
        free = free[:-1]

    same = []
    other = []
    cut_edges = []
    cut_rem = []
    cut_xy = []
    same_mask = 0
    for e, (i, j) in enumerate(edges):
        bit = 1 << e
        if z[i] == z[j]:
            same.append((i, j, bit))
            same_mask |= bit
        else:
            rv = rem(bit)
            other.append((i, j, rv))
            if i < b <= j:
                cut_edges.append(e)
                cut_rem.append(rv)
                cut_xy.append((z[i], z[j] % 8))

    nc = len(cut_edges)
    sub_tags = [0] * (1 << nc)
    for k in range(nc):
        step = 1 << k
        rv = cut_rem[k]
        for m in range(step):
            sub_tags[m | step] = sub_tags[m] ^ rv

    alltag = reduce(xor, (rv for _, _, rv in other), 0)
    n_free = len(free)
    den_pow = 4 * n_free + len(basis)
    den = 1 << den_pow

    stage = [-1] * k_vert
    for si, vert in enumerate(free):
        stage[vert] = si
    same_at = [[] for _ in range(n_free)]
    other_at = [[] for _ in range(n_free)]
    init_eq = 0
    for i, j, bit in same:
        si = stage[i]
        sj = stage[j]
        if si < 0 and sj < 0:
            init_eq = 1
        elif si >= sj:
            same_at[si].append((j, bit))
        else:
            same_at[sj].append((i, bit))
    for i, j, rv in other:
        if rv == 0:
            continue
        si = stage[i]
        sj = stage[j]
        if si >= 0 or sj >= 0:
            if si >= sj:
                other_at[si].append((j, rv))
            else:
                other_at[sj].append((i, rv))

    b_cnt = Counter()
    r_cnt = Counter()
    t_arr = [0] * k_vert

    def dfs_t(ii, blocks, w_cur, eq, diff, sm, code):
        if ii == n_free:
            # Blue clique: every other-edge must have f(e) = 1 (f(e) = 0 forces blue density 0 on all
            # other-edges), uniquely fixing A_z(u)_e = [|dt(e)| = 2] independently of T; hence feasibility
            # is code == 0 (no sub_tags/cut_rem constraint) and each active cut edge contributes (1 - q).
            if not eq and code == 0:
                b_cnt[sm] += w_cur
            # Red clique: f|_{other} = 1_T for T subset A(z, c) requires rem(T) == alltag ^ code.
            if not diff:
                r_cnt[(alltag ^ code, sm)] += w_cur
            return
        vert = free[ii]
        s_edges = same_at[ii]
        o_edges = other_at[ii]
        for y, sw, parts in steps_s5(blocks):
            t_arr[vert] = y
            neq = eq
            ndiff = diff
            nsm = sm
            for nb, bit in s_edges:
                x = y ^ t_arr[nb]
                if x == 0:
                    neq = 1
                elif WT2[x]:
                    ndiff = 1
                else:
                    nsm |= bit
            if neq and ndiff:
                continue
            ncode = code
            for nb, rv in o_edges:
                if WT2[y ^ t_arr[nb]]:
                    ncode ^= rv
            dfs_t(ii + 1, parts, w_cur * sw, neq, ndiff, nsm, ncode)

    dfs_t(0, (31,), 1, init_eq, 0, 0, 0)
    return sub_tags, same_mask, same, cut_edges, cut_rem, cut_xy, r_cnt, b_cnt, den, other, free


def _compact_r_b(same, r_cnt, b_cnt):
    r_slots_c = defaultdict(list)
    for (tg, sm), cnt in r_cnt.items():
        csm = 0
        for si, (_, _, sbit) in enumerate(same):
            if sm & sbit:
                csm |= 1 << si
        r_slots_c[tg].append((csm, cnt))
    b_compact = []
    for sm, cnt in b_cnt.items():
        csm = 0
        for si, (_, _, sbit) in enumerate(same):
            if sm & sbit:
                csm |= 1 << si
        b_compact.append((csm, sm.bit_count(), cnt))
    return r_slots_c, b_compact


def _make_red_lookup(r_slots_c):
    cache_r = {}

    def get_red(tg, cs):
        key = (tg, cs)
        res = cache_r.get(key)
        if res is None:
            slots = r_slots_c.get(tg)
            if not slots:
                res = ()
            else:
                d_map = {}
                for h_csm, cnt in slots:
                    kc = (cs & h_csm).bit_count()
                    d_map[kc] = d_map.get(kc, 0) + cnt
                res = tuple(d_map.items())
            cache_r[key] = res
        return res

    return get_red


def _contract_orbit_direct(
    same,
    same_mask,
    cut_edges,
    cut_rem,
    cut_xy,
    sub_tags,
    r_slots_c,
    b_compact,
    phase_maps,
    kfuncs,
):
    """Direct c-assignment contraction over (f1_items x f1_items) with Z/NZ cut-edge factorization.

    Returns (local_r, local_b) where local_b is already in the (1 - q)^na basis.
    """
    nc = len(cut_edges)
    require(nc <= 16, f"Cut edge count nc={nc} exceeds POP16/COMB table limit 16")
    require(len(cut_rem) == nc and len(cut_xy) == nc, "Cut metadata length mismatch")
    require(len(sub_tags) == (1 << nc), "sub_tags table size mismatch")
    full_sub = (1 << nc) - 1
    m_same = len(same)
    has_b = bool(b_compact)
    get_red = _make_red_lookup(r_slots_c)

    f1_counter = Counter()
    hb = {}

    def rem_cut(val):
        for bp in sorted(hb, reverse=True):
            if (val >> bp) & 1:
                val ^= hb[bp]
        return val

    for h in range(128):
        f = FLAGS128[h]
        fc = 0
        for ci, ei in enumerate(cut_edges):
            if (f >> ei) & 1:
                fc |= 1 << ci
        fs = 0
        if same_mask:
            for si, (_, _, sbit) in enumerate(same):
                if f & sbit:
                    fs |= 1 << si
        f1_counter[(fc, fs)] += 1
        if fs == 0 and fc != 0:
            rv = rem_cut(fc)
            if rv:
                piv = rv.bit_length() - 1
                require(piv not in hb, "Free-c basis pivot collision after rem_cut()")
                hb[piv] = rv

    by_o01 = defaultdict(Counter)
    for (l0, l1, vi), mult in phase_maps.items():
        require(mult > 0, "Phase-map multiplicity must be positive")
        require(0 < vi < 8, f"Excluded vector vi={vi} must be nonzero in F_2^3")
        m1, m2 = kfuncs[vi]
        require(
            0 < m1 < 8 and 0 < m2 < 8 and m1 != m2 and ((m1 & vi).bit_count() & 1) == 0 and ((m2 & vi).bit_count() & 1) == 0,
            f"kfuncs[{vi}] must supply two linearly independent functionals orthogonal to {vi}",
        )
        o0 = 0
        o1 = 0
        v1 = 0
        v2 = 0
        for ci, (x, y) in enumerate(cut_xy):
            bit = 1 << ci
            if form(l0, x, y):
                o0 |= bit
            if form(l1, x, y):
                o1 |= bit
            d = x ^ y
            if (m1 & d).bit_count() & 1:
                v1 |= bit
            if (m2 & d).bit_count() & 1:
                v2 |= bit
        am_map = by_o01[(rem_cut(o0), rem_cut(o1))]
        nv1 = full_sub ^ v1
        nv2 = full_sub ^ v2
        # Active-coset derivation: edge e with d = x ^ y is EXCLUDED iff d ^ delta' in {0, v_img}, where
        # delta' = A^-1(s_0 ^ s_1) ranges uniformly over F_2^3. Since ker(m1) cap ker(m2) = {0, v_img},
        # edge e is excluded iff BOTH m1.d == m1.delta' AND m2.d == m2.delta', so edge e is ACTIVE iff
        # (m1.d != m1.delta') OR (m2.d != m2.delta'). Letting (a0, a1) = (m1.delta', m2.delta') vary over
        # F_2^2 (each attained by 2 of 8 values of delta'), the 4 union masks below carry equal weight mult
        # (normalized by dividing by 4 in denom_n).
        am_map[v1 | v2] += mult
        am_map[v1 | nv2] += mult
        am_map[nv1 | v2] += mult
        am_map[nv1 | nv2] += mult

    f1_list = [(fc, fs, k) for (fc, fs), k in f1_counter.items()]
    all_unit = all(k == 1 for _, _, k in f1_list)
    s_mask_bits = m_same
    s_mask_mod = (1 << s_mask_bits) - 1

    weights = defaultdict(int)
    for (o0, o1), am_map in by_o01.items():
        m0 = full_sub ^ o0
        m1_cut = full_sub ^ o1
        as_cnt = defaultdict(int)
        if all_unit:
            l1 = [(m1_cut ^ fc1, s1) for fc1, s1, _ in f1_list]
            for fc0, s0, _ in f1_list:
                a0 = m0 ^ fc0
                for a1, s1 in l1:
                    as_cnt[((a0 & a1) << s_mask_bits) | (s0 | s1)] += 1
        else:
            l1 = [(m1_cut ^ fc1, s1, k1) for fc1, s1, k1 in f1_list]
            for fc0, s0, k0 in f1_list:
                a0 = m0 ^ fc0
                for a1, s1, k1 in l1:
                    as_cnt[((a0 & a1) << s_mask_bits) | (s0 | s1)] += k0 * k1
        am_items = list(am_map.items())
        for key, k01 in as_cnt.items():
            a_mask = key >> s_mask_bits
            cs = key & s_mask_mod
            for am, am_mult in am_items:
                weights[((a_mask & am) << s_mask_bits) | cs] += k01 * am_mult

    z_mask = 0
    nz_mask = 0
    for ci in range(nc):
        if cut_rem[ci] == 0:
            z_mask |= 1 << ci
        else:
            nz_mask |= 1 << ci

    local_r = Counter()
    local_b = Counter()
    blue_cache = {}
    by_anz = defaultdict(list)

    for key, wt in weights.items():
        a_mask = key >> s_mask_bits
        cs = key & s_mask_mod
        if has_b:
            bc = blue_cache.get(cs)
            if bc is None:
                d_map = {}
                for csm, yc, cnt in b_compact:
                    if (csm & cs) == csm:
                        d_map[yc] = d_map.get(yc, 0) + cnt
                bc = tuple(d_map.items())
                blue_cache[cs] = bc
            if bc:
                n_act = POP16[a_mask]
                for yc, ucnt in bc:
                    local_b[(n_act, yc)] += wt * ucnt
        a_nz = a_mask & nz_mask
        kz = POP16[a_mask & z_mask]
        by_anz[a_nz].append((kz, cs, wt))

    tg_cs_d = defaultdict(int)
    if z_mask == 0:
        for a_nz, item_list in by_anz.items():
            td = defaultdict(int)
            t_sub = a_nz
            while True:
                tg = sub_tags[t_sub]
                if tg in r_slots_c:
                    td[(tg, POP16[t_sub])] += 1
                if t_sub == 0:
                    break
                t_sub = (t_sub - 1) & a_nz
            if td:
                for (tg, dc), tcnt in td.items():
                    for _, cs, wt in item_list:
                        tg_cs_d[(tg, cs, dc)] += tcnt * wt
    else:
        for a_nz, item_list in by_anz.items():
            kz_cs = defaultdict(int)
            for kz, cs, wt in item_list:
                kz_cs[(kz, cs)] += wt
            td = defaultdict(int)
            t_sub = a_nz
            while True:
                tg = sub_tags[t_sub]
                if tg in r_slots_c:
                    td[(tg, POP16[t_sub])] += 1
                if t_sub == 0:
                    break
                t_sub = (t_sub - 1) & a_nz
            if td:
                for (tg, d_nz), tcnt in td.items():
                    for (kz, cs), wt in kz_cs.items():
                        base_w = tcnt * wt
                        c_row = COMB[kz]
                        for dz in range(kz + 1):
                            tg_cs_d[(tg, cs, d_nz + dz)] += base_w * c_row[dz]

    for (tg, cs, dc), mass_w in tg_cs_d.items():
        for kc, rcnt in get_red(tg, cs):
            local_r[(dc, kc)] += mass_w * rcnt

    return local_r, local_b


def _contract_orbit_simd_t_dfs(
    same,
    cut_edges,
    cut_xy,
    sub_tags,
    r_slots_c,
    b_compact,
    phase_maps,
    kfuncs,
):
    """Exact bit-parallel T-subset DFS across all compressed (o0, o1, am) phase triples simultaneously.

    Preconditions enforced via require():
      - nc <= 16 (maximum bipartite cut of K_8) and sub_tags is XOR-linear on cut singletons.
      - m_same <= 4 (required for 4-bit cs packing in r_acc_tds keys).
    Returns (local_r, local_bq):
      - local_r[(d, kc)] is in the q^d (1-R)^kc basis.
      - local_bq[(d, yc)] is in the (-q)^d R^yc basis; caller converts to (1-q)^na via _convert_blue_q_to_one_minus_q.
    """
    nc = len(cut_edges)
    m_same = len(same)
    require(nc <= 16, f"SIMD T-DFS requires nc <= 16, got {nc}")
    require(m_same <= 4, f"SIMD T-DFS 4-bit cs packing requires m_same <= 4, got {m_same}")
    require(len(cut_xy) == nc and len(sub_tags) == (1 << nc), "Cut metadata size mismatch")
    # Verify XOR-linearity of sub_tags on all 2^nc masks (ensures tag ^= cut_rv[e] equals sub_tags[T])
    require(sub_tags[0] == 0, "sub_tags[0] must be 0")
    for k in range(nc):
        step = 1 << k
        rv_k = sub_tags[step]
        for m in range(step):
            require(sub_tags[m | step] == (sub_tags[m] ^ rv_k), "sub_tags failed XOR-linearity check")

    full_sub = (1 << nc) - 1
    has_b = bool(b_compact)
    get_red = _make_red_lookup(r_slots_c)

    col_cnt = Counter()
    for (l0, l1, vi), mult in phase_maps.items():
        require(mult > 0, "Phase-map multiplicity must be positive")
        require(0 < vi < 8, f"Excluded vector vi={vi} must be nonzero in F_2^3")
        m1, m2 = kfuncs[vi]
        require(
            0 < m1 < 8 and 0 < m2 < 8 and m1 != m2 and ((m1 & vi).bit_count() & 1) == 0 and ((m2 & vi).bit_count() & 1) == 0,
            f"kfuncs[{vi}] must supply two linearly independent functionals orthogonal to {vi}",
        )
        o0 = 0
        o1 = 0
        v1 = 0
        v2 = 0
        for ci, (x, y) in enumerate(cut_xy):
            bit = 1 << ci
            if form(l0, x, y):
                o0 |= bit
            if form(l1, x, y):
                o1 |= bit
            d = x ^ y
            if (m1 & d).bit_count() & 1:
                v1 |= bit
            if (m2 & d).bit_count() & 1:
                v2 |= bit
        nv1 = full_sub ^ v1
        nv2 = full_sub ^ v2
        # Exact 4 active-coset union masks for (m1.delta', m2.delta') in F_2^2 (normalized by 4 in denom_n)
        for am in (v1 | v2, v1 | nv2, nv1 | v2, nv1 | nv2):
            col_cnt[(o0, o1, am)] += mult

    require(bool(col_cnt), "SIMD T-DFS received empty phase_maps")
    g_mult = 0
    for cm in col_cnt.values():
        g_mult = py_gcd(g_mult, cm)
    am_bit = [0] * nc
    o0_bit = [0] * nc
    o1_bit = [0] * nc
    p_idx = 0
    for (o0, o1, am), cm in col_cnt.items():
        rep = cm // g_mult
        pmask = ((1 << rep) - 1) << p_idx
        for ci in range(nc):
            if (am >> ci) & 1:
                am_bit[ci] |= pmask
            if (o0 >> ci) & 1:
                o0_bit[ci] |= pmask
            if (o1 >> ci) & 1:
                o1_bit[ci] |= pmask
        p_idx += rep
    all_valid = (1 << p_idx) - 1
    cmult = g_mult

    cut_uv = [E8[ei] for ei in cut_edges]
    cut_rv = [sub_tags[1 << e] for e in range(nc)]
    full_s = (1 << m_same) - 1
    b_acc_ds = [0] * (17 << m_same)
    r_acc_tds = defaultdict(int)
    comp = list(range(8))
    members = [[i] for i in range(8)]
    pot0 = [0] * 8
    pot1 = [0] * 8

    # Classify same-edge topology explicitly by exact edge membership (not degree sequence alone)
    e_map = {(min(same[si][0], same[si][1]), max(same[si][0], same[si][1])): 1 << si for si in range(m_same)}
    is_k3 = False
    is_k3_pair = False
    if m_same == 3:
        vs = sorted({same[0][0], same[0][1], same[1][0], same[1][1], same[2][0], same[2][1]})
        if len(vs) == 3 and (vs[0], vs[1]) in e_map and (vs[0], vs[2]) in e_map and (vs[1], vs[2]) in e_map:
            is_k3 = True
            k3_v0, k3_v1, k3_v2 = vs
            b01 = e_map[(k3_v0, k3_v1)]
            b02 = e_map[(k3_v0, k3_v2)]
            b12 = e_map[(k3_v1, k3_v2)]
            c_e01 = b02 | b12
            c_e02 = b01 | b12
            c_e12 = b01 | b02
    elif m_same == 4:
        deg = Counter()
        for u, wv, _ in same:
            deg[u] += 1
            deg[wv] += 1
        tri_vs = sorted(v for v, dg in deg.items() if dg == 2)
        pair_vs = sorted(v for v, dg in deg.items() if dg == 1)
        if (
            len(tri_vs) == 3
            and len(pair_vs) == 2
            and (tri_vs[0], tri_vs[1]) in e_map
            and (tri_vs[0], tri_vs[2]) in e_map
            and (tri_vs[1], tri_vs[2]) in e_map
            and (pair_vs[0], pair_vs[1]) in e_map
        ):
            is_k3_pair = True
            k3_v0, k3_v1, k3_v2 = tri_vs
            p_u, p_w = pair_vs
            b01 = e_map[(k3_v0, k3_v1)]
            b02 = e_map[(k3_v0, k3_v2)]
            b12 = e_map[(k3_v1, k3_v2)]
            bp = e_map[(p_u, p_w)]
            c_e01 = b02 | b12
            c_e02 = b01 | b12
            c_e12 = b01 | b02
            c_k3_all = b01 | b02 | b12

    if m_same == 0:
        def emit(k_comp, valid, tag, d):
            has_r = tag in r_slots_c
            if not has_r and not has_b:
                return
            wt = (valid.bit_count() << (2 * (k_comp - 1))) * cmult
            if has_b:
                b_acc_ds[d] += wt
            if has_r:
                r_acc_tds[(tag << 5) | d] += wt
    elif m_same == 1:
        u0_, w0_, _ = same[0]

        def emit(k_comp, valid, tag, d):
            has_r = tag in r_slots_c
            if not has_r and not has_b:
                return
            if comp[u0_] == comp[w0_]:
                sh = 2 * (k_comp - 1)
                eq_w = ((valid & (~(pot0[u0_] ^ pot0[w0_])) & (~(pot1[u0_] ^ pot1[w0_]))).bit_count() << sh) * cmult
                ne_w = ((valid.bit_count() << sh) * cmult) - eq_w
            else:
                eq_w = (valid.bit_count() << (2 * (k_comp - 2))) * cmult
                ne_w = eq_w * 3
            if has_b:
                d2 = d << 1
                b_acc_ds[d2] += eq_w
                b_acc_ds[d2 | 1] += ne_w
            if has_r:
                bk = (tag << 9) | (d << 4)
                if eq_w:
                    r_acc_tds[bk] += eq_w
                if ne_w:
                    r_acc_tds[bk | 1] += ne_w
    elif m_same == 2:
        u0_, w0_, _ = same[0]
        u1_, w1_, _ = same[1]

        def emit(k_comp, valid, tag, d):
            has_r = tag in r_slots_c
            if not has_r and not has_b:
                return
            cu0 = comp[u0_]
            cw0 = comp[w0_]
            cu1 = comp[u1_]
            cw1 = comp[w1_]
            if cu0 == cw0 and cu1 == cw1:
                sh = 2 * (k_comp - 1)
                e0 = valid & (~(pot0[u0_] ^ pot0[w0_])) & (~(pot1[u0_] ^ pot1[w0_]))
                e1 = valid & (~(pot0[u1_] ^ pot0[w1_])) & (~(pot1[u1_] ^ pot1[w1_]))
                e01 = e0 & e1
                w0 = (e01.bit_count() << sh) * cmult
                w2 = ((e0 ^ e01).bit_count() << sh) * cmult
                w1 = ((e1 ^ e01).bit_count() << sh) * cmult
                w3 = ((valid.bit_count() << sh) * cmult) - w0 - w1 - w2
            elif cu0 == cw0:
                sh = 2 * (k_comp - 2)
                eq0 = ((valid & (~(pot0[u0_] ^ pot0[w0_])) & (~(pot1[u0_] ^ pot1[w0_]))).bit_count() << sh) * cmult
                ne0 = ((valid.bit_count() << sh) * cmult) - eq0
                w0 = eq0
                w2 = eq0 * 3
                w1 = ne0
                w3 = ne0 * 3
            elif cu1 == cw1:
                sh = 2 * (k_comp - 2)
                eq1 = ((valid & (~(pot0[u1_] ^ pot0[w1_])) & (~(pot1[u1_] ^ pot1[w1_]))).bit_count() << sh) * cmult
                ne1 = ((valid.bit_count() << sh) * cmult) - eq1
                w0 = eq1
                w1 = eq1 * 3
                w2 = ne1
                w3 = ne1 * 3
            elif (cu0 == cu1 and cw0 == cw1) or (cu0 == cw1 and cw0 == cu1):
                sh = 2 * (k_comp - 2)
                ss = (
                    valid
                    & (~(pot0[u0_] ^ pot0[w0_] ^ pot0[u1_] ^ pot0[w1_]))
                    & (~(pot1[u0_] ^ pot1[w0_] ^ pot1[u1_] ^ pot1[w1_]))
                )
                ns = (ss.bit_count() << sh) * cmult
                nd = ((valid.bit_count() << sh) * cmult) - ns
                w0 = ns
                w1 = nd
                w2 = nd
                w3 = ns * 3 + nd * 2
            else:
                base = (valid.bit_count() << (2 * (k_comp - 3))) * cmult
                w0 = base
                w1 = base * 3
                w2 = base * 3
                w3 = base * 9
            if has_b:
                d4 = d << 2
                b_acc_ds[d4] += w0
                b_acc_ds[d4 | 1] += w1
                b_acc_ds[d4 | 2] += w2
                b_acc_ds[d4 | 3] += w3
            if has_r:
                bk = (tag << 9) | (d << 4)
                if w0:
                    r_acc_tds[bk] += w0
                if w1:
                    r_acc_tds[bk | 1] += w1
                if w2:
                    r_acc_tds[bk | 2] += w2
                if w3:
                    r_acc_tds[bk | 3] += w3
    elif is_k3:
        def emit(k_comp, valid, tag, d):
            has_r = tag in r_slots_c
            if not has_r and not has_b:
                return
            c0 = comp[k3_v0]
            c1 = comp[k3_v1]
            c2 = comp[k3_v2]
            bk = (tag << 9) | (d << 4)
            d8 = d << 3
            if c0 != c1 and c0 != c2 and c1 != c2:
                base = (valid.bit_count() << (2 * (k_comp - 3))) * cmult
                b3 = base * 3
                b6 = base * 6
                if has_b:
                    b_acc_ds[d8] += base
                    b_acc_ds[d8 | c_e01] += b3
                    b_acc_ds[d8 | c_e02] += b3
                    b_acc_ds[d8 | c_e12] += b3
                    b_acc_ds[d8 | 7] += b6
                if has_r:
                    r_acc_tds[bk] += base
                    r_acc_tds[bk | c_e01] += b3
                    r_acc_tds[bk | c_e02] += b3
                    r_acc_tds[bk | c_e12] += b3
                    r_acc_tds[bk | 7] += b6
            elif c0 == c1 and c1 == c2:
                sh = 2 * (k_comp - 1)
                e01 = valid & (~(pot0[k3_v0] ^ pot0[k3_v1])) & (~(pot1[k3_v0] ^ pot1[k3_v1]))
                e02 = valid & (~(pot0[k3_v0] ^ pot0[k3_v2])) & (~(pot1[k3_v0] ^ pot1[k3_v2]))
                e12 = valid & (~(pot0[k3_v1] ^ pot0[k3_v2])) & (~(pot1[k3_v1] ^ pot1[k3_v2]))
                eall = e01 & e02
                w0 = (eall.bit_count() << sh) * cmult
                w01 = ((e01 ^ eall).bit_count() << sh) * cmult
                w02 = ((e02 ^ eall).bit_count() << sh) * cmult
                w12 = ((e12 ^ eall).bit_count() << sh) * cmult
                w7 = ((valid.bit_count() << sh) * cmult) - w0 - w01 - w02 - w12
                if has_b:
                    b_acc_ds[d8] += w0
                    b_acc_ds[d8 | c_e01] += w01
                    b_acc_ds[d8 | c_e02] += w02
                    b_acc_ds[d8 | c_e12] += w12
                    b_acc_ds[d8 | 7] += w7
                if has_r:
                    if w0:
                        r_acc_tds[bk] += w0
                    if w01:
                        r_acc_tds[bk | c_e01] += w01
                    if w02:
                        r_acc_tds[bk | c_e02] += w02
                    if w12:
                        r_acc_tds[bk | c_e12] += w12
                    if w7:
                        r_acc_tds[bk | 7] += w7
            else:
                sh = 2 * (k_comp - 2)
                if c0 == c1:
                    eq = ((valid & (~(pot0[k3_v0] ^ pot0[k3_v1])) & (~(pot1[k3_v0] ^ pot1[k3_v1]))).bit_count() << sh) * cmult
                    ne = ((valid.bit_count() << sh) * cmult) - eq
                    ca, cb, cc = c_e01, c_e02, c_e12
                elif c0 == c2:
                    eq = ((valid & (~(pot0[k3_v0] ^ pot0[k3_v2])) & (~(pot1[k3_v0] ^ pot1[k3_v2]))).bit_count() << sh) * cmult
                    ne = ((valid.bit_count() << sh) * cmult) - eq
                    ca, cb, cc = c_e02, c_e01, c_e12
                else:
                    eq = ((valid & (~(pot0[k3_v1] ^ pot0[k3_v2])) & (~(pot1[k3_v1] ^ pot1[k3_v2]))).bit_count() << sh) * cmult
                    ne = ((valid.bit_count() << sh) * cmult) - eq
                    ca, cb, cc = c_e12, c_e01, c_e02
                if has_b:
                    b_acc_ds[d8] += eq
                    b_acc_ds[d8 | ca] += eq * 3
                    b_acc_ds[d8 | cb] += ne
                    b_acc_ds[d8 | cc] += ne
                    b_acc_ds[d8 | 7] += ne * 2
                if has_r:
                    if eq:
                        r_acc_tds[bk] += eq
                        r_acc_tds[bk | ca] += eq * 3
                    if ne:
                        r_acc_tds[bk | cb] += ne
                        r_acc_tds[bk | cc] += ne
                        r_acc_tds[bk | 7] += ne * 2
    elif is_k3_pair:
        def _k3_weights(k_c, val):
            c0 = comp[k3_v0]
            c1 = comp[k3_v1]
            c2 = comp[k3_v2]
            if c0 != c1 and c0 != c2 and c1 != c2:
                base = (val.bit_count() << (2 * (k_c - 3))) * cmult
                b3 = base * 3
                return (base, b3, b3, b3, base * 6)
            if c0 == c1 and c1 == c2:
                sh = 2 * (k_c - 1)
                e01 = val & (~(pot0[k3_v0] ^ pot0[k3_v1])) & (~(pot1[k3_v0] ^ pot1[k3_v1]))
                e02 = val & (~(pot0[k3_v0] ^ pot0[k3_v2])) & (~(pot1[k3_v0] ^ pot1[k3_v2]))
                e12 = val & (~(pot0[k3_v1] ^ pot0[k3_v2])) & (~(pot1[k3_v1] ^ pot1[k3_v2]))
                eall = e01 & e02
                w0 = (eall.bit_count() << sh) * cmult
                w01 = ((e01 ^ eall).bit_count() << sh) * cmult
                w02 = ((e02 ^ eall).bit_count() << sh) * cmult
                w12 = ((e12 ^ eall).bit_count() << sh) * cmult
                w7 = ((val.bit_count() << sh) * cmult) - w0 - w01 - w02 - w12
                return (w0, w01, w02, w12, w7)
            sh = 2 * (k_c - 2)
            if c0 == c1:
                eq = ((val & (~(pot0[k3_v0] ^ pot0[k3_v1])) & (~(pot1[k3_v0] ^ pot1[k3_v1]))).bit_count() << sh) * cmult
                ne = ((val.bit_count() << sh) * cmult) - eq
                return (eq, eq * 3, ne, ne, ne * 2)
            if c0 == c2:
                eq = ((val & (~(pot0[k3_v0] ^ pot0[k3_v2])) & (~(pot1[k3_v0] ^ pot1[k3_v2]))).bit_count() << sh) * cmult
                ne = ((val.bit_count() << sh) * cmult) - eq
                return (eq, ne, eq * 3, ne, ne * 2)
            eq = ((val & (~(pot0[k3_v1] ^ pot0[k3_v2])) & (~(pot1[k3_v1] ^ pot1[k3_v2]))).bit_count() << sh) * cmult
            ne = ((val.bit_count() << sh) * cmult) - eq
            return (eq, ne, ne, eq * 3, ne * 2)

        k3_masks = (0, c_e01, c_e02, c_e12, c_k3_all)

        def emit(k_comp, valid, tag, d):
            has_r = tag in r_slots_c
            if not has_r and not has_b:
                return
            cu = comp[p_u]
            cw = comp[p_w]
            c0 = comp[k3_v0]
            c1 = comp[k3_v1]
            c2 = comp[k3_v2]
            bk = (tag << 9) | (d << 4)
            d16 = d << 4
            if cu != cw and cu != c0 and cu != c1 and cu != c2 and cw != c0 and cw != c1 and cw != c2:
                w_all = _k3_weights(k_comp - 1, valid)
                for km, wv in zip(k3_masks, w_all):
                    if wv:
                        w_ne = wv * 3
                        if has_b:
                            b_acc_ds[d16 | km] += wv
                            b_acc_ds[d16 | km | bp] += w_ne
                        if has_r:
                            r_acc_tds[bk | km] += wv
                            r_acc_tds[bk | km | bp] += w_ne
                return
            w_all = _k3_weights(k_comp, valid)
            if cu == cw:
                nv = valid & (~(pot0[p_u] ^ pot0[p_w])) & (~(pot1[p_u] ^ pot1[p_w]))
                w_eq = _k3_weights(k_comp, nv) if nv else (0, 0, 0, 0, 0)
            else:
                mu = members[cu]
                mw = members[cw]
                if len(mu) < len(mw):
                    cu, cw = cw, cu
                    mu, mw = mw, mu
                d0 = pot0[p_u] ^ pot0[p_w]
                d1 = pot1[p_u] ^ pot1[p_w]
                old_len = len(mu)
                for x in mw:
                    comp[x] = cu
                    pot0[x] ^= d0
                    pot1[x] ^= d1
                mu.extend(mw)
                w_eq = _k3_weights(k_comp - 1, valid)
                del mu[old_len:]
                for x in mw:
                    comp[x] = cw
                    pot0[x] ^= d0
                    pot1[x] ^= d1
            for km, wa, we in zip(k3_masks, w_all, w_eq):
                wn = wa - we
                if we:
                    if has_b:
                        b_acc_ds[d16 | km] += we
                    if has_r:
                        r_acc_tds[bk | km] += we
                if wn:
                    kmp = km | bp
                    if has_b:
                        b_acc_ds[d16 | kmp] += wn
                    if has_r:
                        r_acc_tds[bk | kmp] += wn
    else:
        def emit(k_comp, valid, tag, d):
            has_r = tag in r_slots_c
            if not has_r and not has_b:
                return
            f_arr = [0] * (1 << m_same)

            def dfs_same(si, s_eq, c_comp, ck, cp0, cp1, cv):
                if si == m_same:
                    f_arr[s_eq] = (cv.bit_count() << (2 * (ck - 1))) * cmult
                    return
                dfs_same(si + 1, s_eq, c_comp, ck, cp0, cp1, cv)
                u, wv, _ = same[si]
                cu = c_comp[u]
                cw = c_comp[wv]
                if cu == cw:
                    nv = cv & (~(cp0[u] ^ cp0[wv])) & (~(cp1[u] ^ cp1[wv]))
                    if nv:
                        dfs_same(si + 1, s_eq | (1 << si), c_comp, ck, cp0, cp1, nv)
                else:
                    nc_comp = list(c_comp)
                    np0 = list(cp0)
                    np1 = list(cp1)
                    d0 = cp0[u] ^ cp0[wv]
                    d1 = cp1[u] ^ cp1[wv]
                    for x in range(8):
                        if nc_comp[x] == cw:
                            nc_comp[x] = cu
                            np0[x] ^= d0
                            np1[x] ^= d1
                    dfs_same(si + 1, s_eq | (1 << si), nc_comp, ck - 1, np0, np1, cv)

            dfs_same(0, 0, comp, k_comp, pot0, pot1, valid)
            for si in range(m_same):
                step = 1 << si
                for mask in range(1 << m_same):
                    if not (mask & step):
                        f_arr[mask] -= f_arr[mask | step]
            bk = (tag << 9) | (d << 4)
            dsh = d << m_same
            for s_eq, wt in enumerate(f_arr):
                if wt:
                    cs = full_s ^ s_eq
                    if has_b:
                        b_acc_ds[dsh | cs] += wt
                    if has_r:
                        r_acc_tds[bk | cs] += wt

    def dfs_edges(e_idx, k_comp, valid, tag, d):
        emit(k_comp, valid, tag, d)
        for e in range(e_idx, nc):
            nv = valid & am_bit[e]
            if not nv:
                continue
            u, wv = cut_uv[e]
            cu = comp[u]
            cw = comp[wv]
            if cu == cw:
                nv &= (~(pot0[u] ^ pot0[wv] ^ o0_bit[e])) & (~(pot1[u] ^ pot1[wv] ^ o1_bit[e]))
                if nv:
                    dfs_edges(e + 1, k_comp, nv, tag ^ cut_rv[e], d + 1)
            else:
                mu = members[cu]
                mw = members[cw]
                if len(mu) < len(mw):
                    cu, cw = cw, cu
                    mu, mw = mw, mu
                d0 = pot0[u] ^ pot0[wv] ^ o0_bit[e]
                d1 = pot1[u] ^ pot1[wv] ^ o1_bit[e]
                old_len = len(mu)
                for x in mw:
                    comp[x] = cu
                    pot0[x] ^= d0
                    pot1[x] ^= d1
                mu.extend(mw)
                dfs_edges(e + 1, k_comp - 1, nv, tag ^ cut_rv[e], d + 1)
                del mu[old_len:]
                for x in mw:
                    comp[x] = cw
                    pot0[x] ^= d0
                    pot1[x] ^= d1

    dfs_edges(0, 8, all_valid, 0, 0)

    local_r = Counter()
    local_bq = Counter()
    if has_b:
        blue_by_s = []
        for cs in range(1 << m_same):
            d_map = {}
            for csm, yc, cnt in b_compact:
                if (csm & cs) == csm:
                    d_map[yc] = d_map.get(yc, 0) + cnt
            blue_by_s.append(tuple(d_map.items()))
        for idx_b, wt in enumerate(b_acc_ds):
            if wt:
                d = idx_b >> m_same
                cs = idx_b & full_s
                for yc, ucnt in blue_by_s[cs]:
                    local_bq[(d, yc)] += wt * ucnt
    if m_same == 0:
        for key, wt in r_acc_tds.items():
            tg = key >> 5
            d = key & 31
            for kc, rcnt in get_red(tg, 0):
                local_r[(d, kc)] += wt * rcnt
    else:
        for key, wt in r_acc_tds.items():
            tg = key >> 9
            d = (key >> 4) & 31
            cs = key & 15
            for kc, rcnt in get_red(tg, cs):
                local_r[(d, kc)] += wt * rcnt

    return local_r, local_bq


def _convert_blue_q_to_one_minus_q(blue_q):
    """Convert blue counts from (-q)^d basis to (1 - q)^na basis using (-q)^d = ((1-q) - 1)^d."""
    out = Counter()
    for (d, yc), val in blue_q.items():
        for n_act in range(d + 1):
            sign = 1 if ((d + n_act) & 1) == 0 else -1
            out[(n_act, yc)] += sign * COMB[d][n_act] * val
    return Counter({k: v for k, v in out.items() if v != 0})


def validate_k8_orbits(orbit_list):
    """Production gate verifying K_8 orbit count == 218 and total weight == 16^8."""
    require(len(orbit_list) == 218, f"Expected 218 orbits, got {len(orbit_list)}")
    total_w = sum(w for _, _, w in orbit_list)
    require(total_w == (16 ** 8), f"Orbit weight sum mismatch: {total_w} != {16 ** 8}")
    return total_w


def generate_k8_polynomial(l0_mat=L0_MAT, l1_mat=L1_MAT, v_excl=EXCLUDED_V):
    """Recompute all exact K_8 polynomial coefficients from scratch in pure zero-float Python."""
    phase_maps = build_phase_maps(l0_mat, l1_mat, v_excl)
    pm_total = sum(phase_maps.values())
    require(pm_total == 336, f"Expected total phase-map multiplicity 336, got {pm_total}")
    kfuncs = {v: kernel_functionals(v) for v in range(1, 8)}
    orbit_list = list(orbits_k(8))
    validate_k8_orbits(orbit_list)

    red_acc = Counter()
    blue_acc = Counter()
    blue_q_global = Counter()
    n_clq_checked = 0

    for z, b, w in orbit_list:

        # Only the single all-zero orbit z=(0,...,0) uses exact_clique_direct_counts directly:
        # every pair has dz=0 (other is empty, cut_edges is empty, rank=0, free=[1..7], den_pow=4*7+0=28).
        if z == (0, 0, 0, 0, 0, 0, 0, 0):
            require(b == 8, "All-zero z orbit must have b == 8")
            require(all(z[i] == z[j] for i, j in E8), "All-zero z orbit must have no other-edges")
            free_all0 = [i for i in range(1, 8) if i != b]
            den_pow = 4 * len(free_all0)
            require(den_pow == 28, f"Expected den_pow=28 on all-zero orbit, got {den_pow}")
            red_ik, blue_iy, pm_mult = exact_clique_direct_counts(8, 8, 8, has_cut_singleton=False)
            require(pm_mult == 4 * pm_total, f"All-zero orbit pm_mult={pm_mult} != 4*{pm_total}")
            # Closed-form invariants on z=0^8 (no cut edges -> i=0, so (1-q)^0 = 1 needs no basis conversion;
            # at R=0, red t-tuples lie in {0, w}^8 for one of 5 weight-4 words w, giving (1 + 5*(2^7-1))*4^7):
            require(all(i == 0 for i, _ in red_ik) and all(i == 0 for i, _ in blue_iy), "All-zero orbit must have i=0")
            require(sum(red_ik.values()) == (1 + 5 * ((1 << 7) - 1)) * 16384, "All-zero m=8 red closed-form total mismatch")
            require(blue_iy.get((0, 0), 0) == 0, "Clebsch graph NBR16 has no independent set of size 8")
            scale = (w << (61 - den_pow)) * pm_mult
            for k_key, cnt in red_ik.items():
                red_acc[k_key] += cnt * scale
            for k_key, cnt in blue_iy.items():
                blue_acc[k_key] += cnt * scale
            continue

        sub_tags, same_mask, same, cut_edges, cut_rem, cut_xy, r_cnt, b_cnt, den, _, _ = count_orbit_u_t(z, b)
        require(den > 0, "Orbit denominator must be positive")
        den_pow = den.bit_length() - 1
        require(den == (1 << den_pow), "Orbit denominator must be an exact power of 2")
        require(den_pow <= 61, f"Orbit den_pow={den_pow} exceeds shift bound 61")
        scale = w << (61 - den_pow)
        nc = len(cut_edges)
        m_same = len(same)
        r_slots_c, b_compact = _compact_r_b(same, r_cnt, b_cnt)

        use_simd = nc > 0 and (
            m_same <= 2
            or (m_same == 3 and len(set(z[:b])) + len(set(z[b:])) >= 5)
            or (m_same == 4 and len(set(z[:b])) * len(set(z[b:])) >= 6)
        )
        if use_simd:
            local_r, local_bq = _contract_orbit_simd_t_dfs(
                same, cut_edges, cut_xy, sub_tags, r_slots_c, b_compact, phase_maps, kfuncs
            )
            for k_key, val in local_r.items():
                red_acc[k_key] += val * scale
            for k_key, val in local_bq.items():
                blue_q_global[k_key] += val * scale
        else:
            local_r, local_b = _contract_orbit_direct(
                same, same_mask, cut_edges, cut_rem, cut_xy, sub_tags, r_slots_c, b_compact, phase_maps, kfuncs
            )
            # On both K_8 m=7 clique orbits, cross-check exact_clique_direct_counts against generic engine
            if z == (0, 0, 0, 0, 0, 0, 0, 1) or z == (0, 0, 0, 0, 0, 0, 0, 8):
                is_cut7 = z == (0, 0, 0, 0, 0, 0, 0, 8)
                require(den_pow == 31, f"Expected den_pow=31 on K_8 m=7 clique orbit, got {den_pow}")
                clq_r, clq_b, clq_pm = exact_clique_direct_counts(8, b, 7, has_cut_singleton=is_cut7)
                clq_r_nz = Counter({k: val * clq_pm for k, val in clq_r.items() if val != 0})
                clq_b_nz = Counter({k: val * clq_pm for k, val in clq_b.items() if val != 0})
                dir_r_nz = Counter({k: val for k, val in local_r.items() if val != 0})
                dir_b_nz = Counter({k: val for k, val in local_b.items() if val != 0})
                require(clq_r_nz == dir_r_nz, f"K_8 m=7 clique vs generic red mismatch on {z}")
                require(clq_b_nz == dir_b_nz, f"K_8 m=7 clique vs generic blue mismatch on {z}")
                n_clq_checked += 1
            for k_key, val in local_r.items():
                red_acc[k_key] += val * scale
            for k_key, val in local_b.items():
                blue_acc[k_key] += val * scale

    require(n_clq_checked == 2, f"Expected both K_8 m=7 clique orbits to be cross-checked, got {n_clq_checked}")
    for k_key, val in _convert_blue_q_to_one_minus_q(blue_q_global).items():
        blue_acc[k_key] += val

    # Unified normalization derivation for F_8 = 2^27 * (t(K_8, W) + t(K_8, 1-W)), where 2^-27 = 2^(1 - C(8,2)):
    # Each orbit contributes (w / 2^32) * (cnt / den) * (1 / 4^7) * (1 / pm_total) * (1 / 4) to t(K_8),
    # and we scaled each orbit by 2^61 / den, so:
    #   F_8 = 2^27 * sum / (pm_total * 4 * 4^7 * 2^32 * 2^61) = sum / (pm_total * 4 * 16384 * 2^66).
    denom_n = pm_total * 4 * 16384 * (1 << 66)
    red_table = [
        [i, k, Fraction(val, denom_n)]
        for (i, k), val in sorted(red_acc.items())
        if val != 0
    ]
    blue_table = [
        [i, k, Fraction(val, denom_n)]
        for (i, k), val in sorted(blue_acc.items())
        if val != 0
    ]
    return red_table, blue_table


# =============================================================================
# Dual exact evaluation (Fraction sum AND single common-denominator integer sum)
# =============================================================================

def eval_poly_fraction(red_table, blue_table, q_rate, r_rate):
    validate_rates(q_rate, r_rate)
    one_m_q = Fraction(1) - q_rate
    one_m_r = Fraction(1) - r_rate
    red_val = sum((c * (q_rate ** i) * (one_m_r ** k) for i, k, c in red_table), Fraction(0))
    blue_val = sum((c * (one_m_q ** i) * (r_rate ** k) for i, k, c in blue_table), Fraction(0))
    return red_val, blue_val


def eval_poly_common_int(red_table, blue_table, q_rate, r_rate):
    validate_rates(q_rate, r_rate)
    require(bool(red_table) and bool(blue_table), "Polynomial tables must be non-empty")
    m_den = py_lcm_many(c.denominator for table in (red_table, blue_table) for _, _, c in table)
    dq = q_rate.denominator
    nq = q_rate.numerator
    dr = r_rate.denominator
    nr = r_rate.numerator
    d_common = py_lcm(dq, dr)
    xq = nq * (d_common // dq)
    xr = nr * (d_common // dr)
    ymq = d_common - xq
    ymr = d_common - xr

    # Max cut edges in K_8 is max_{0<=b<=8} b*(8-b) = 16, and cut / same edges are disjoint (i + k <= 28).
    red_num = 0
    for i, k, c in red_table:
        require(0 <= i <= 16 and 0 <= k <= 28 and i + k <= 28, "Invalid red monomial exponent")
        red_num += c.numerator * (m_den // c.denominator) * (d_common ** (28 - i - k)) * (xq ** i) * (ymr ** k)

    blue_num = 0
    for i, k, c in blue_table:
        require(0 <= i <= 16 and 0 <= k <= 28 and i + k <= 28, "Invalid blue monomial exponent")
        blue_num += c.numerator * (m_den // c.denominator) * (d_common ** (28 - i - k)) * (ymq ** i) * (xr ** k)

    common_den = m_den * (d_common ** 28)
    return red_num, blue_num, common_den


# =============================================================================
# Exhaustive K_4 orbit bijection, exhaustive K_3 end-to-end, K_4 links, & K_8 checks
# =============================================================================

def verify_edge_rule_exhaustive():
    """Exhaustively certify literal_red_density == derived per-edge classifier on all 262,144 gauge-reduced pairs.

    Fixes only global XOR-shift gauge (u_1, t_1, c_1) = (0, 0, 0) (which depends on differences du, dt, dc
    by construction and is regression-checked in verify_literal_graphon_axioms) and checks EVERY single
    combination of (z1 in 0..15, z2 in 0..15, u2 in 0..15, ti2 in 0..15, c2 in 0..3): 16^4 * 4 = 262,144 pairs.
    """
    q_s = Fraction(1, 997)
    r_s = Fraction(1, 991)
    one_m_r = Fraction(1) - r_s
    checked = 0
    for z1 in range(16):
        for z2 in range(16):
            dz = z1 ^ z2
            a = z1 & 7 if (z1 & 8) == 0 else z2 & 7
            bv = z2 & 7 if (z1 & 8) == 0 else z1 & 7
            l0v = form(L0_MAT, a, bv)
            l1v = form(L1_MAT, a, bv)
            ok_diff = (a ^ bv) not in (0, EXCLUDED_V)
            for u2 in range(16):
                du_dz = (u2 & dz).bit_count() & 1
                for ti2 in range(16):
                    wt = EVEN5[ti2].bit_count()
                    f_val = (du_dz + (1 if wt == 2 else 0) + (1 if dz != 0 else 0)) & 1
                    for c2 in range(4):
                        w = literal_red_density((0, z1, 0, 0), (u2, z2, ti2, c2), q_s, r_s)
                        if dz == 0:
                            w_a = one_m_r if (wt == 4 and c2 != 0) else (Fraction(0) if wt == 2 else Fraction(1))
                        elif f_val == 0:
                            w_a = Fraction(1)
                        elif (dz & 8) != 0 and ok_diff and (c2 & 1) == l0v and ((c2 >> 1) & 1) == l1v:
                            w_a = q_s
                        else:
                            w_a = Fraction(0)
                        require(w == w_a, f"Exhaustive edge-rule mismatch at {(z1, z2, u2, ti2, c2)}")
                        checked += 1
    require(checked == 262144, f"Expected 262144 edge-rule checks, got {checked}")


def verify_k4_orbit_bijection():
    """Exhaustively map all 16^4 = 65,536 tuples in (F_2^4)^4 to orbits_k(4) and verify exact fiber sizes.

    Convention for b = 2 (len(s0) == len(s1) == 2): keeps the un-flipped orientation, matching orbits_k(4)
    which sets swap_mult = 1 when 2*b == k_vert and handles side-swap symmetry via transpose averaging.
    """
    orb4 = list(orbits_k(4))
    require(len(orb4) == 14, f"Expected 14 K_4 orbits, got {len(orb4)}")
    canon_to_rep = {}
    for z, b, _ in orb4:
        seen = {z}
        queue = [z]
        for u in queue:
            for i in range(1, 4):
                if i == b:
                    continue
                y = canonical_z(u[: i - 1] + (u[i], u[i - 1]) + u[i + 1 :], b)
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        for u in seen:
            require(
                (u, b) not in canon_to_rep or canon_to_rep[(u, b)] == z,
                f"K_4 orbit canonicalization collision at {(u, b)}",
            )
            canon_to_rep[(u, b)] = z

    fiber = Counter()
    for z in product(range(16), repeat=4):
        s0 = [x for x in z if x < 8]
        s1 = [x for x in z if x >= 8]
        if len(s0) >= 2:
            b = len(s0)
            cz = canonical_z(tuple(s0 + s1), b)
            require((cz, b) in canon_to_rep, f"Missing K_4 orbit key {(cz, b)}")
            fiber[canon_to_rep[(cz, b)]] += 1
        else:
            s0p = [x ^ 8 for x in s1]
            s1p = [x ^ 8 for x in s0]
            b = len(s0p)
            cz = canonical_z(tuple(s0p + s1p), b)
            require((cz, b) in canon_to_rep, f"Missing K_4 flipped orbit key {(cz, b)}")
            fiber[canon_to_rep[(cz, b)]] += 1

    require(sum(fiber.values()) == (16 ** 4), "K_4 exhaustive z-tuple count mismatch")
    for z, _, w in orb4:
        require(fiber[z] == w, f"K_4 orbit fiber size mismatch on {z}: {fiber[z]} != {w}")


def verify_k4_orbit_symmetry_and_cliques():
    """Verify K_4 phase-map transpose closure, regression spot-checks on all 14 orbits, and all 3 K_4 clique orbits.

    Note on proof vs runtime check: full invariance under GL(3,2) x (F_2^3)^2 x S_k x {swap} for all k is
    proved analytically in Lemmas 3-4 of audit_packet_89e.md. This routine provides runtime regression checks:
    1. Exact closure of build_phase_maps() under matrix transpose (required by the b in {0,1} -> {4,3} flip).
    2. Regression spot-check on all 14 K_4 orbits: applies one nontrivial composite group element
       g = (A=(3,5,7), s0=2, s1=5, perm=(2,0,3,1), side-swap) per orbit and verifies bit-for-bit equality
       between count_orbit_u_t and zero-basis brute-force 4096-u x 4096-t (sharing the phase/coset/c layer).
    3. Exact bit-for-bit cross-check of exact_clique_direct_counts on all 3 K_4 clique orbits
       ((0,0,0,0), (0,0,0,1), (0,0,0,8)) against the generic count_orbit_u_t + 336-phase + 4-cosets + 64-c path.
    """
    pm = build_phase_maps(L0_MAT, L1_MAT, EXCLUDED_V)
    require(sum(pm.values()) == 336, "Expected 336 phase maps in K_4 symmetry check")

    def transpose_mat(m):
        out = 0
        for r in range(3):
            for col in range(3):
                if (m >> (3 * r + col)) & 1:
                    out |= 1 << (3 * col + r)
        return out

    pm_tr = Counter()
    for (l0, l1, vi), mult in pm.items():
        tl0 = transpose_mat(l0)
        tl1 = transpose_mat(l1)
        arr = sorted((tl0, tl1, tl0 ^ tl1))
        pm_tr[(arr[0], arr[1], vi)] += mult
    require(pm == pm_tr, "build_phase_maps() failed transpose-closure check")

    kfuncs = {x: kernel_functionals(x) for x in range(1, 8)}
    # Non-identity GL(3,2) bijection A with basis (3, 5, 7) (3^5^7 = 1 != 0), shifts s0=2, s1=5, perm (2,0,3,1)
    a_basis = (3, 5, 7)
    require(a_basis in GL3, "Test matrix basis must lie in GL(3, 2)")
    a_img = gl_image(a_basis)
    perm4 = (2, 0, 3, 1)

    def eval_k4_orbit_generic(z_rep, b_rep):
        sub_tags, _, same, cut_edges, _, cut_xy, r_cnt, b_cnt, den, _, _ = count_orbit_u_t(
            z_rep, b_rep, edges=E4, k_vert=4
        )
        require(den > 0 and (den & (den - 1)) == 0, "K_4 generic den must be power of 2")
        den_pow = den.bit_length() - 1
        require(den_pow <= 24, "K_4 generic den_pow out of range")
        mult_ut = 1 << (24 - den_pow)
        nc = len(cut_edges)
        full_sub = (1 << nc) - 1
        triple_cnt = Counter()
        for (l0, l1, vi), pm_m in pm.items():
            m1, m2 = kfuncs[vi]
            o0 = 0
            o1 = 0
            v1 = 0
            v2 = 0
            for ci, (x, y) in enumerate(cut_xy):
                bit = 1 << ci
                if form(l0, x, y):
                    o0 |= bit
                if form(l1, x, y):
                    o1 |= bit
                d = x ^ y
                if (m1 & d).bit_count() & 1:
                    v1 |= bit
                if (m2 & d).bit_count() & 1:
                    v2 |= bit
            nv1 = full_sub ^ v1
            nv2 = full_sub ^ v2
            for am in (v1 | v2, v1 | nv2, nv1 | v2, nv1 | nv2):
                triple_cnt[(o0, o1, am)] += pm_m
        r_out = Counter()
        b_out = Counter()
        for (o0, o1, am), t_mult in triple_cnt.items():
            for c1 in range(4):
                for c2 in range(4):
                    for c3 in range(4):
                        ca = (0, c1, c2, c3)
                        sm_c = 0
                        for i, j, sbit in same:
                            if ca[i] != ca[j]:
                                sm_c |= sbit
                        act = 0
                        for ci, ei in enumerate(cut_edges):
                            i, j = E4[ei]
                            dc_e = ca[i] ^ ca[j]
                            if (
                                ((am >> ci) & 1)
                                and ((dc_e & 1) == ((o0 >> ci) & 1))
                                and (((dc_e >> 1) & 1) == ((o1 >> ci) & 1))
                            ):
                                act |= 1 << ci
                        n_act = act.bit_count()
                        for vm, cnt in b_cnt.items():
                            if (vm & sm_c) == vm:
                                b_out[(n_act, vm.bit_count())] += cnt * mult_ut * t_mult
                        t_sub = act
                        while True:
                            tg = sub_tags[t_sub]
                            t_deg = t_sub.bit_count()
                            for (rtg, hm), cnt in r_cnt.items():
                                if rtg == tg:
                                    r_out[(t_deg, (sm_c & hm).bit_count())] += cnt * mult_ut * t_mult
                            if t_sub == 0:
                                break
                            t_sub = (t_sub - 1) & act
        return (
            Counter({k: val for k, val in r_out.items() if val != 0}),
            Counter({k: val for k, val in b_out.items() if val != 0}),
        )

    def eval_k4_raw_bf_u_t(z_raw):
        """Evaluate G-averaged K_4 polynomial on arbitrary uncanonicalized z_raw using brute-force 4096-u x 4096-t."""
        dzs = [z_raw[i] ^ z_raw[j] for i, j in E4]
        other_e = [e for e in range(6) if dzs[e] != 0]
        same_e = [(i, j, 1 << e) for e, (i, j) in enumerate(E4) if dzs[e] == 0]
        other_mask = sum(1 << e for e in other_e)
        uf = Counter()
        for u1 in range(16):
            p0 = (u1 & dzs[0]).bit_count() & 1
            for u2 in range(16):
                p1 = (u2 & dzs[1]).bit_count() & 1
                p3 = ((u1 ^ u2) & dzs[3]).bit_count() & 1
                m_base = p0 | (p1 << 1) | (p3 << 3)
                for u3 in range(16):
                    p2 = (u3 & dzs[2]).bit_count() & 1
                    p4 = ((u1 ^ u3) & dzs[4]).bit_count() & 1
                    p5 = ((u2 ^ u3) & dzs[5]).bit_count() & 1
                    uf[m_base | (p2 << 2) | (p4 << 4) | (p5 << 5)] += 1
        u_mult = next(iter(uf.values()))
        uf_list = tuple(uf)
        uf_set = set(uf_list)
        coset_min = [min(mask ^ u_m for u_m in uf_list) for mask in range(64)]

        b_cnt = Counter()
        r_cnt = Counter()
        for t1 in EVEN5:
            for t2 in EVEN5:
                for t3 in EVEN5:
                    ta = (0, t1, t2, t3)
                    eq = 0
                    diff = 0
                    sm = 0
                    for i, j, bit in same_e:
                        x = ta[i] ^ ta[j]
                        if x == 0:
                            eq = 1
                        elif x.bit_count() == 2:
                            diff = 1
                        else:
                            sm |= bit
                    if eq and diff:
                        continue
                    wt2_o = 0
                    for e in other_e:
                        i, j = E4[e]
                        if (ta[i] ^ ta[j]).bit_count() == 2:
                            wt2_o |= 1 << e
                    if not eq and wt2_o in uf_set:
                        b_cnt[sm] += u_mult
                    if not diff:
                        r_cnt[(coset_min[other_mask ^ wt2_o], sm)] += u_mult

        cut_e = [e for e in range(6) if (dzs[e] & 8) != 0]
        nc = len(cut_e)
        full_sub = (1 << nc) - 1
        cut_xy = []
        for e in cut_e:
            i, j = E4[e]
            a = z_raw[i] & 7 if (z_raw[i] & 8) == 0 else z_raw[j] & 7
            bv = z_raw[j] & 7 if (z_raw[i] & 8) == 0 else z_raw[i] & 7
            cut_xy.append((a, bv))
        sub_coset = []
        for mask in range(1 << nc):
            em = 0
            for ci, e in enumerate(cut_e):
                if (mask >> ci) & 1:
                    em |= 1 << e
            sub_coset.append(coset_min[em])

        triple_cnt = Counter()
        for (l0, l1, vi), pm_m in pm.items():
            m1, m2 = kfuncs[vi]
            o0 = 0
            o1 = 0
            v1 = 0
            v2 = 0
            for ci, (x, y) in enumerate(cut_xy):
                bit = 1 << ci
                if form(l0, x, y):
                    o0 |= bit
                if form(l1, x, y):
                    o1 |= bit
                d = x ^ y
                if (m1 & d).bit_count() & 1:
                    v1 |= bit
                if (m2 & d).bit_count() & 1:
                    v2 |= bit
            nv1 = full_sub ^ v1
            nv2 = full_sub ^ v2
            for am in (v1 | v2, v1 | nv2, nv1 | v2, nv1 | nv2):
                triple_cnt[(o0, o1, am)] += pm_m

        r_out = Counter()
        b_out = Counter()
        for (o0, o1, am), t_mult in triple_cnt.items():
            for c1 in range(4):
                for c2 in range(4):
                    for c3 in range(4):
                        ca = (0, c1, c2, c3)
                        sm_c = 0
                        for i, j, sbit in same_e:
                            if ca[i] != ca[j]:
                                sm_c |= sbit
                        act = 0
                        for ci, e in enumerate(cut_e):
                            i, j = E4[e]
                            dc_e = ca[i] ^ ca[j]
                            if (
                                ((am >> ci) & 1)
                                and ((dc_e & 1) == ((o0 >> ci) & 1))
                                and (((dc_e >> 1) & 1) == ((o1 >> ci) & 1))
                            ):
                                act |= 1 << ci
                        n_act = act.bit_count()
                        for vm, cnt in b_cnt.items():
                            if (vm & sm_c) == vm:
                                b_out[(n_act, vm.bit_count())] += cnt * t_mult
                        t_sub = act
                        while True:
                            tg = sub_coset[t_sub]
                            t_deg = t_sub.bit_count()
                            for (rtg, hm), cnt in r_cnt.items():
                                if rtg == tg:
                                    r_out[(t_deg, (sm_c & hm).bit_count())] += cnt * t_mult
                            if t_sub == 0:
                                break
                            t_sub = (t_sub - 1) & act
        return (
            Counter({k: val for k, val in r_out.items() if val != 0}),
            Counter({k: val for k, val in b_out.items() if val != 0}),
        )

    orb4 = list(orbits_k(4))
    require(len(orb4) == 14, f"Expected 14 K_4 orbits, got {len(orb4)}")
    n_k4_clq = 0
    for z, b, _ in orb4:
        r_gen, b_gen = eval_k4_orbit_generic(z, b)
        # Apply GL(3,2) matrix A, shifts s0=2 / s1=5, side-swap z->z^8, and vertex perm (2,0,3,1)
        z_tr = tuple(
            ((a_img[z[p] & 7] ^ (2 if z[p] < 8 else 5)) | (z[p] & 8)) ^ 8
            for p in perm4
        )
        r_tr, b_tr = eval_k4_raw_bf_u_t(z_tr)
        require(r_gen == r_tr and b_gen == b_tr, f"K_4 orbit fiber invariance failed on {z} -> {z_tr}")
        if z in ((0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 8)):
            m_clq = 4 if z == (0, 0, 0, 0) else 3
            is_cut4 = z == (0, 0, 0, 8)
            _, _, _, _, _, _, _, _, den_c, _, _ = count_orbit_u_t(z, b, edges=E4, k_vert=4)
            mult_ut = 1 << (24 - (den_c.bit_length() - 1))
            clq_r, clq_b, clq_pm = exact_clique_direct_counts(4, b, m_clq, has_cut_singleton=is_cut4)
            clq_r_s = Counter({k: val * mult_ut * clq_pm for k, val in clq_r.items() if val != 0})
            clq_b_s = Counter({k: val * mult_ut * clq_pm for k, val in clq_b.items() if val != 0})
            require(r_gen == clq_r_s and b_gen == clq_b_s, f"K_4 clique vs generic mismatch on {z}")
            n_k4_clq += 1
    require(n_k4_clq == 3, f"Expected all 3 K_4 clique orbits checked, got {n_k4_clq}")


def verify_k3_end_to_end_literal(corrupt_cosets=False, cached_lit=None):
    """Exhaustive 4,096-z x 256-u x 256-t x 16-c K_3 end-to-end cross-check (zero u-elimination on direct side).

    Direct side fixes only global XOR-shift gauge u_0=t_0=c_0=0 (verified separately) and uses the derived
    per-edge rule certified identically equal to literal_red_density across all 262,144 gauge-reduced edge
    pairs by verify_edge_rule_exhaustive(), plus exact z-shift reuse ut3[(z1^z0, z2^z0)] for (u,t)-data.
    It enumerates ALL 16^3 z-tuples, ALL 16^2 (u1, u2), ALL 16^2 (t1, t2), and ALL 4^2 (c1, c2) with no
    basis, no rem, no orbits_k, no GL(3,2), no GL(2,2), and no 4-coset shortcut, scaling by 336 * 4 = 1344
    to compare exact exponent-keyed polynomial tables against the full orbit-averaged + clique pipeline.
    """
    pm = build_phase_maps(L0_MAT, L1_MAT, EXCLUDED_V)
    pm_total = sum(pm.values())
    require(pm_total == 336, f"Expected 336 phase maps, got {pm_total}")

    if cached_lit is not None:
        require(corrupt_cosets, "cached_lit may only be passed by negative control NC13 with corrupt_cosets=True")
        red_lit_s, blue_lit_s = cached_lit
    else:
        # Brute-force all 256 (u1, u2) for every (z1, z2) with z0=0: zero Gaussian elimination
        ut3 = {}
        for z1 in range(16):
            for z2 in range(16):
                z = (0, z1, z2)
                dz0 = z[0] ^ z[1]
                dz1 = z[0] ^ z[2]
                dz2 = z[1] ^ z[2]
                u_freq = Counter()
                for u1 in range(16):
                    p0 = (u1 & dz0).bit_count() & 1
                    for u2 in range(16):
                        p1 = (u2 & dz1).bit_count() & 1
                        p2 = ((u1 ^ u2) & dz2).bit_count() & 1
                        u_freq[p0 | (p1 << 1) | (p2 << 2)] += 1
                require(sum(u_freq.values()) == 256, "K_3 u-enumeration total mismatch")

                same = [(i, j, 1 << e) for e, (i, j) in enumerate(E3) if z[i] == z[j]]
                other_mask = sum(1 << e for e, (i, j) in enumerate(E3) if z[i] != z[j])
                other_e = [(e, i, j) for e, (i, j) in enumerate(E3) if z[i] != z[j]]
                rc_fmask = Counter()
                bc_sm = Counter()
                for t1_val in EVEN5:
                    for t2_val in EVEN5:
                        ta = (0, t1_val, t2_val)
                        eq = 0
                        diff = 0
                        sm = 0
                        for i, j, bit in same:
                            x = ta[i] ^ ta[j]
                            if x == 0:
                                eq = 1
                            elif x.bit_count() == 2:
                                diff = 1
                            else:
                                sm |= bit
                        if eq and diff:
                            continue
                        wt2_other = 0
                        for e, i, j in other_e:
                            if (ta[i] ^ ta[j]).bit_count() == 2:
                                wt2_other |= 1 << e
                        # Directly iterate over all realized 3-bit u-parity vectors u_m from brute-force u_freq
                        for u_m, u_cnt in u_freq.items():
                            f_other = u_m ^ wt2_other ^ other_mask
                            if not eq and f_other == other_mask:
                                bc_sm[sm] += u_cnt
                            if not diff:
                                rc_fmask[(f_other, sm)] += u_cnt
                ut3[(z1, z2)] = (rc_fmask, bc_sm)

        red_lit = Counter()
        blue_lit = Counter()
        for z0 in range(16):
            for z1 in range(16):
                for z2 in range(16):
                    z = (z0, z1, z2)
                    rc_fmask, bc_sm = ut3[(z1 ^ z0, z2 ^ z0)]
                    same_e = [e for e, (i, j) in enumerate(E3) if z[i] == z[j]]
                    cut_info = []
                    for e, (i, j) in enumerate(E3):
                        if (z[i] ^ z[j]) & 8:
                            a = z[i] & 7 if (z[i] & 8) == 0 else z[j] & 7
                            bv = z[j] & 7 if (z[i] & 8) == 0 else z[i] & 7
                            if (a ^ bv) not in (0, EXCLUDED_V):
                                req_dc = form(L0_MAT, a, bv) | (form(L1_MAT, a, bv) << 1)
                                cut_info.append((e, i, j, req_dc))
                    for c1 in range(4):
                        for c2 in range(4):
                            ca = (0, c1, c2)
                            sm_c = 0
                            for e in same_e:
                                i, j = E3[e]
                                if ca[i] != ca[j]:
                                    sm_c |= 1 << e
                            act = 0
                            for e, i, j, req_dc in cut_info:
                                if (ca[i] ^ ca[j]) == req_dc:
                                    act |= 1 << e
                            n_act = act.bit_count()
                            for vm, cnt in bc_sm.items():
                                if (vm & sm_c) == vm:
                                    blue_lit[(n_act, vm.bit_count())] += cnt
                            for (f_other, hm), cnt in rc_fmask.items():
                                # Red survives iff every f=1 other-edge lies inside active cut set act
                                if (f_other & act) == f_other:
                                    red_lit[(f_other.bit_count(), (sm_c & hm).bit_count())] += cnt

        scale_avg = pm_total * 4
        red_lit_s = Counter({k: val * scale_avg for k, val in red_lit.items() if val != 0})
        blue_lit_s = Counter({k: val * scale_avg for k, val in blue_lit.items() if val != 0})

    kfuncs = {x: kernel_functionals(x) for x in range(1, 8)}
    red_orb = Counter()
    blue_orb = Counter()
    for z, b, w in orbits_k(3):
        is_clq_b3 = b == 3 and z[0] == 0 and z[1] == 0
        is_clq_b2 = b == 2 and z == (0, 0, 8)
        if is_clq_b3 or is_clq_b2:
            m = 3 if (is_clq_b3 and z[2] == 0) else 2
            _, _, _, _, _, _, _, _, den_c, _, _ = count_orbit_u_t(z, b, edges=E3, k_vert=3)
            require(den_c > 0 and (den_c & (den_c - 1)) == 0, "K_3 clique den must be power of 2")
            den_pow = den_c.bit_length() - 1
            require(den_pow <= 16, "K_3 clique den_pow out of range")
            # 2^16 = 2^8 (u1,u2) * 2^8 (t1,t2) matches the literal enumeration gauge
            mult_ut = w << (16 - den_pow)
            r_ik, b_iy, clq_pm_m = exact_clique_direct_counts(3, b, m, has_cut_singleton=is_clq_b2)
            for k_key, cnt in r_ik.items():
                red_orb[k_key] += cnt * mult_ut * clq_pm_m
            for k_key, cnt in b_iy.items():
                blue_orb[k_key] += cnt * mult_ut * clq_pm_m
            continue

        sub_tags, _, same, cut_edges, _, cut_xy, r_cnt, b_cnt, den, _, _ = count_orbit_u_t(
            z, b, edges=E3, k_vert=3
        )
        nc = len(cut_edges)
        full_sub = (1 << nc) - 1
        require(den > 0 and (den & (den - 1)) == 0, "K_3 orbit den must be power of 2")
        den_pow = den.bit_length() - 1
        require(den_pow <= 16, "K_3 orbit den_pow out of range")
        mult_ut = w << (16 - den_pow)
        for (l0, l1, vi), pm_m in pm.items():
            m1, m2 = kfuncs[vi]
            o0 = 0
            o1 = 0
            v1 = 0
            v2 = 0
            for ci, (x, y) in enumerate(cut_xy):
                bit = 1 << ci
                if form(l0, x, y):
                    o0 |= bit
                if form(l1, x, y):
                    o1 |= bit
                d = x ^ y
                if (m1 & d).bit_count() & 1:
                    v1 |= bit
                if (m2 & d).bit_count() & 1:
                    v2 |= bit
            nv1 = full_sub ^ v1
            nv2 = full_sub ^ v2
            coset_masks = (
                (full_sub, full_sub, full_sub, full_sub)
                if corrupt_cosets
                else (v1 | v2, v1 | nv2, nv1 | v2, nv1 | nv2)
            )
            for am in coset_masks:
                for c1 in range(4):
                    for c2 in range(4):
                        ca = (0, c1, c2)
                        sm_c = 0
                        for i, j, sbit in same:
                            if ca[i] != ca[j]:
                                sm_c |= sbit
                        act = 0
                        for ci, ei in enumerate(cut_edges):
                            i, j = E3[ei]
                            dc_e = ca[i] ^ ca[j]
                            if (
                                ((am >> ci) & 1)
                                and ((dc_e & 1) == ((o0 >> ci) & 1))
                                and (((dc_e >> 1) & 1) == ((o1 >> ci) & 1))
                            ):
                                act |= 1 << ci
                        n_act = act.bit_count()
                        for vm, cnt in b_cnt.items():
                            if (vm & sm_c) == vm:
                                blue_orb[(n_act, vm.bit_count())] += cnt * mult_ut * pm_m
                        t_sub = act
                        while True:
                            tg = sub_tags[t_sub]
                            t_deg = t_sub.bit_count()
                            for (rtg, hm), cnt in r_cnt.items():
                                if rtg == tg:
                                    red_orb[(t_deg, (sm_c & hm).bit_count())] += cnt * mult_ut * pm_m
                            if t_sub == 0:
                                break
                            t_sub = (t_sub - 1) & act

    red_orb_nz = Counter({k: val for k, val in red_orb.items() if val != 0})
    blue_orb_nz = Counter({k: val for k, val in blue_orb.items() if val != 0})
    require(red_lit_s == red_orb_nz, "K_3 exhaustive 4096-z red polynomial mismatch")
    require(blue_lit_s == blue_orb_nz, "K_3 exhaustive 4096-z blue polynomial mismatch")
    return red_lit_s, blue_lit_s


def verify_k4_zero_symmetry(
    l0_alg=L0_MAT,
    l1_alg=L1_MAT,
    off_mask_lit=None,
    drop_basis_vec=False,
    drop_free_idx=False,
):
    """Runtime regression cross-checks of Lemmas 1-2 on K_4 (not a standalone exhaustive K_4 assembly proof).

    Note on proof vs runtime check: Lemmas 1-4 are proved analytically for all k (including K_4 and K_8) in
    audit_packet_89e.md; end-to-end exhaustive z x u x t x c assembly is checked on K_3 above, and all 14 K_4
    orbits' transpose closure / spot-check invariance / clique identities are checked in Slice 5A. Here:
    - Link 1 (sampled regression on 9 K_4 tuples, including non-zero z_0): enumerates all 4,096 u-tuples
      through literal_red_density (taking t indices into EVEN5 internally) and compares exact exponent-keyed
      bivariate polynomials against Gaussian u-elimination (also drives NC06/NC07/NC08).
    - Link 2 (exhaustive u x t marginal check across ALL 14 orbits_k(4) representatives): enumerates all
      4,096 (u1, u2, u3) and all 4,096 (t1, t2, t3) with ZERO shared Gaussian basis/rem (canonicalizing cosets
      directly via the brute-force image U_z) against count_orbit_u_t's S_5 + affine free-reduction (NC09).
    """
    if off_mask_lit is None:
        off_mask_lit = 255 ^ (1 | (1 << EXCLUDED_V))

    # Link 1: Exact bivariate polynomial comparison over all 4,096 u-tuples (u_0=0) on 9 diverse K_4 tuples
    test_tuples = [
        ((0, 0, 8, 8), (0, 15, 0, 15), (0, 1, 2, 3)),
        ((0, 1, 8, 9), (0, 3, 5, 6), (0, 2, 1, 3)),
        ((0, 2, 10, 14), (0, 7, 9, 12), (0, 3, 0, 2)),
        ((0, 4, 8, 12), (0, 1, 2, 4), (0, 1, 1, 0)),
        ((0, 3, 5, 11), (0, 15, 10, 5), (0, 0, 2, 1)),
        ((0, 0, 0, 8), (0, 15, 15, 3), (0, 1, 2, 3)),
        ((0, 1, 2, 3), (0, 3, 5, 6), (0, 1, 2, 3)),
        ((0, 5, 9, 15), (0, 6, 9, 15), (0, 2, 3, 1)),
        ((2, 3, 10, 14), (1, 5, 9, 13), (1, 3, 0, 2)),  # non-zero z_0, t_0, c_0
    ]
    q_sent = Fraction(1, 997)
    r_sent = Fraction(1, 991)
    one_m_r_sent = Fraction(1) - r_sent

    for z, ti, c in test_tuples:
        r_poly_bf = Counter()
        b_poly_bf = Counter()
        for u1 in range(16):
            for u2 in range(16):
                for u3 in range(16):
                    u = (0, u1, u2, u3)
                    r_ok = True
                    b_ok = True
                    r_q = 0
                    r_mr = 0
                    b_mq = 0
                    b_r = 0
                    for i, j in E4:
                        w = literal_red_density(
                            (u[i], z[i], ti[i], c[i]),
                            (u[j], z[j], ti[j], c[j]),
                            q_sent,
                            r_sent,
                            L0_MAT,
                            L1_MAT,
                            off_mask_lit,
                        )
                        if w == Fraction(1):
                            b_ok = False
                        elif w == Fraction(0):
                            r_ok = False
                        elif w == q_sent:
                            r_q += 1
                            b_mq += 1
                        elif w == one_m_r_sent:
                            r_mr += 1
                            b_r += 1
                        else:
                            raise RuntimeError(f"Unexpected density value {w}")
                        if not r_ok and not b_ok:
                            break
                    if r_ok:
                        r_poly_bf[(r_q, r_mr)] += 1
                    if b_ok:
                        b_poly_bf[(b_mq, b_r)] += 1

        basis = {}

        def rem(v):
            for bp_bit in sorted(basis, reverse=True):
                if (v >> bp_bit) & 1:
                    v ^= basis[bp_bit]
            return v

        for i in range(4):
            for j in range(4):
                v = 0
                for e, (e_a, e_b) in enumerate(E4):
                    if (i == e_a or i == e_b) and (((z[e_a] ^ z[e_b]) >> j) & 1):
                        v |= 1 << e
                v = rem(v)
                if v:
                    basis[v.bit_length() - 1] = v
        if drop_basis_vec and basis:
            del basis[max(basis)]

        has_eq = False
        has_d2 = False
        s4 = 0
        s_dc = 0
        other_m = 0
        other_d2 = 0
        act_cut = 0
        for e, (i, j) in enumerate(E4):
            bit = 1 << e
            dz = z[i] ^ z[j]
            dt = EVEN5[ti[i]] ^ EVEN5[ti[j]]
            dc = c[i] ^ c[j]
            if dc != 0:
                s_dc |= bit
            if dz == 0:
                wt = dt.bit_count()
                if wt == 0:
                    has_eq = True
                elif wt == 2:
                    has_d2 = True
                else:
                    s4 |= bit
            else:
                other_m |= bit
                if dt.bit_count() == 2:
                    other_d2 |= bit
                if (dz & 8) != 0:
                    a = z[i] & 7 if (z[i] & 8) == 0 else z[j] & 7
                    b_v = z[j] & 7 if (z[i] & 8) == 0 else z[i] & 7
                    if (a ^ b_v) not in (0, EXCLUDED_V):
                        if (dc & 1) == form(l0_alg, a, b_v) and ((dc >> 1) & 1) == form(l1_alg, a, b_v):
                            act_cut |= bit

        u_mult = 1 << (12 - len(basis))
        b_poly_alg = Counter()
        if not has_eq and rem(other_d2) == 0 and (s4 & s_dc) == s4:
            b_poly_alg[(act_cut.bit_count(), s4.bit_count())] = u_mult
        r_poly_alg = Counter()
        if not has_d2:
            target = rem(other_m ^ other_d2)
            mr_deg = (s4 & s_dc).bit_count()
            sub = act_cut
            while True:
                if rem(sub) == target:
                    r_poly_alg[(sub.bit_count(), mr_deg)] += u_mult
                if sub == 0:
                    break
                sub = (sub - 1) & act_cut
        if l0_alg != L0_MAT or l1_alg != L1_MAT:
            err_tag = f"K_4 phase mismatch on z={z}"
        elif off_mask_lit != (255 ^ (1 | (1 << EXCLUDED_V))):
            err_tag = f"K_4 excluded-subspace mismatch on z={z}"
        else:
            err_tag = f"K_4 u-basis elimination mismatch on z={z}"
        require(r_poly_bf == r_poly_alg and b_poly_bf == b_poly_alg, err_tag)

    # Link 2: Exhaustive over ALL 14 orbits_k(4): brute-force 4,096 u x 4,096 t (zero shared Gaussian basis)
    # cross-checked against count_orbit_u_t's S_5 + affine free-reduction.
    orb4 = list(orbits_k(4))
    require(len(orb4) == 14, f"Expected 14 K_4 orbits, got {len(orb4)}")
    for z, b, _ in orb4:
        _, _, _, _, _, _, r_cnt, b_cnt, den, _, _ = count_orbit_u_t(
            z, b, edges=E4, k_vert=4, drop_free_idx=drop_free_idx, allow_test_fault=drop_free_idx
        )
        dzs = [z[i] ^ z[j] for i, j in E4]
        other_e = [e for e in range(6) if dzs[e] != 0]
        same_e = [(i, j, 1 << e) for e, (i, j) in enumerate(E4) if dzs[e] == 0]
        other_mask = sum(1 << e for e in other_e)

        # Brute-force all 4,096 (u1, u2, u3) -> exact linear subspace U_z and multiplicity (zero basis/rem)
        uf = Counter()
        for u1 in range(16):
            p0 = (u1 & dzs[0]).bit_count() & 1
            for u2 in range(16):
                p1 = (u2 & dzs[1]).bit_count() & 1
                p3 = ((u1 ^ u2) & dzs[3]).bit_count() & 1
                m_base = p0 | (p1 << 1) | (p3 << 3)
                for u3 in range(16):
                    p2 = (u3 & dzs[2]).bit_count() & 1
                    p4 = ((u1 ^ u3) & dzs[4]).bit_count() & 1
                    p5 = ((u2 ^ u3) & dzs[5]).bit_count() & 1
                    uf[m_base | (p2 << 2) | (p4 << 4) | (p5 << 5)] += 1
        u_vals = set(uf.values())
        require(len(u_vals) == 1, f"Non-uniform u-image on K_4 orbit {z}")
        u_mult = next(iter(u_vals))
        uf_list = tuple(uf)
        uf_set = set(uf_list)
        # Canonicalize every 6-bit mask modulo brute-force U_z without relying on any basis/pivot order
        coset_min = [min(mask ^ u_m for u_m in uf_list) for mask in range(64)]

        b_full = Counter()
        r_full = Counter()
        for t1 in EVEN5:
            for t2 in EVEN5:
                for t3 in EVEN5:
                    ta = (0, t1, t2, t3)
                    eq = 0
                    diff = 0
                    sm = 0
                    for i, j, bit in same_e:
                        x = ta[i] ^ ta[j]
                        if x == 0:
                            eq = 1
                        elif x.bit_count() == 2:
                            diff = 1
                        else:
                            sm |= bit
                    if eq and diff:
                        continue
                    wt2_other = 0
                    for e in other_e:
                        i, j = E4[e]
                        if (ta[i] ^ ta[j]).bit_count() == 2:
                            wt2_other |= 1 << e
                    if not eq and wt2_other in uf_set:
                        b_full[sm] += u_mult
                    if not diff:
                        r_full[(coset_min[other_mask ^ wt2_other], sm)] += u_mult

        # Map count_orbit_u_t's r_cnt keys into the same basis-free canonical coset representatives
        r_orb_canon = Counter()
        for (tg, sm), cnt in r_cnt.items():
            r_orb_canon[(coset_min[tg], sm)] += cnt
        # den_full = 4096 (u) * 4096 (t) = 2^24 matches count_orbit_u_t's den = 2^(4*n_free + rank)
        den_full = 4096 * 4096
        for k_key in set(b_cnt) | set(b_full):
            require(
                Fraction(b_cnt.get(k_key, 0), den) == Fraction(b_full.get(k_key, 0), den_full),
                f"K_4 blue t-reduction mismatch on {z}",
            )
        for k_key in set(r_orb_canon) | set(r_full):
            require(
                Fraction(r_orb_canon.get(k_key, 0), den) == Fraction(r_full.get(k_key, 0), den_full),
                f"K_4 red t-reduction mismatch on {z}",
            )


def verify_fast_engine_equivalences(corrupt_simd_l1=None):
    """Differential sampling of SIMD vs direct contraction across all 7 m_same<=4 topologies and b in {4,5,6,7}.

    Routing domain (proved in Lemma 5): in generate_k8_polynomial, use_simd fires ONLY when nc > 0 (so
    b in {4, 5, 6, 7}; every b=8 non-clique orbit has nc=0 and runs on _contract_orbit_direct) AND m_same <= 4
    (every same-z class of size r >= 4 has C(r, 2) >= 6 > 4 edges and runs on _contract_orbit_direct). Every
    same-class graph with m_same <= 4 is a disjoint union of cliques of sizes <= 3, giving EXACTLY 7 possible
    partition topologies: 1^8, 2 1^6, 2^2 1^4, 3 1^5, 2^3 1^2, 3 2 1^3, and 2^4. Algebraic equivalence of the
    SIMD and direct engines is proved in Lemma 5 and differentially sampled across all 7 topologies and all 4
    values of b below (while K_8 m=7 cliques are cross-checked inside generate_k8_polynomial and all 136/107
    coefficients were independently reproduced by a zero-shortcut C++17 recount). Setting corrupt_simd_l1 != None
    drives negative control NC16.
    """
    phase_maps = build_phase_maps()
    phase_maps_simd = build_phase_maps(L0_MAT, corrupt_simd_l1, EXCLUDED_V) if corrupt_simd_l1 is not None else phase_maps
    kfuncs = {v: kernel_functionals(v) for v in range(1, 8)}

    # Differential check covering all 7 possible m_same <= 4 topologies and all b in {4, 5, 6, 7}
    test_k8_orbits = [
        ((0, 0, 1, 1, 2, 2, 8, 9), 6),     # b=6, m_same = 3 (2^3 1^2, nc=12) [first so NC16 fails fast]
        ((0, 1, 2, 3, 4, 5, 6, 8), 7),     # b=7, m_same = 0 (1^8)
        ((0, 0, 1, 2, 3, 4, 5, 8), 7),     # b=7, m_same = 1 (2 1^6)
        ((0, 0, 1, 1, 2, 3, 4, 8), 7),     # b=7, m_same = 2 (2^2 1^4)
        ((0, 0, 0, 1, 2, 3, 4, 8), 7),     # b=7, m_same = 3 (3 1^5 = K_3)
        ((0, 0, 1, 1, 2, 2, 3, 8), 7),     # b=7, m_same = 3 (2^3 1^2 = 3 pairs -> Mobius branch)
        ((0, 0, 0, 1, 1, 2, 3, 8), 7),     # b=7, m_same = 4 (3 2 1^3 = K_3 + pair)
        ((0, 0, 0, 1, 2, 8, 8, 9), 5),     # b=5, m_same = 4 (3 2 1^3, nc=15)
        ((0, 0, 1, 1, 8, 8, 9, 9), 4),     # b=4, m_same = 4 (2^4 = 4 pairs -> Mobius branch, nc=16)
    ]
    for z, b in test_k8_orbits:
        sub_tags, same_mask, same, cut_edges, cut_rem, cut_xy, r_cnt, b_cnt, _, _, _ = count_orbit_u_t(z, b)
        r_slots_c, b_compact = _compact_r_b(same, r_cnt, b_cnt)
        r_dir, b_dir = _contract_orbit_direct(
            same, same_mask, cut_edges, cut_rem, cut_xy, sub_tags, r_slots_c, b_compact, phase_maps, kfuncs
        )
        r_sim, bq_sim = _contract_orbit_simd_t_dfs(
            same, cut_edges, cut_xy, sub_tags, r_slots_c, b_compact, phase_maps_simd, kfuncs
        )
        b_sim = _convert_blue_q_to_one_minus_q(bq_sim)
        r_dir_nz = Counter({k: v for k, v in r_dir.items() if v != 0})
        b_dir_nz = Counter({k: v for k, v in b_dir.items() if v != 0})
        r_sim_nz = Counter({k: v for k, v in r_sim.items() if v != 0})
        b_sim_nz = Counter({k: v for k, v in b_sim.items() if v != 0})
        require(r_dir_nz == r_sim_nz, f"SIMD vs direct red mismatch on {z}")
        require(b_dir_nz == b_sim_nz, f"SIMD vs direct blue mismatch on {z}")

    # Direct concrete K_8 28-edge branch-coverage check calling literal_red_density across all 4 edge densities
    k8_samples = [
        ((3, 5, 7, 1, 9, 11, 2, 14), (0, 0, 1, 2, 8, 9, 10, 13), (2, 15, 4, 7, 1, 8, 12, 5), (1, 2, 0, 3, 2, 1, 3, 0)),
        ((6, 6, 6, 6, 6, 6, 6, 6), (0, 0, 0, 0, 0, 0, 0, 8), (0, 15, 0, 15, 0, 15, 0, 3), (3, 1, 2, 0, 3, 2, 1, 3)),
        ((1, 0, 3, 2, 4, 5, 6, 7), (1, 1, 2, 3, 10, 11, 12, 14), (0, 15, 1, 2, 3, 4, 5, 6), (0, 1, 2, 3, 3, 2, 1, 0)),
    ]
    branch_hits = Counter()
    for u_s, z_s, ti_s, c_s in k8_samples:
        r_lit = Fraction(1)
        b_lit = Fraction(1)
        r_alg = Fraction(1)
        b_alg = Fraction(1)
        for i, j in E8:
            w = literal_red_density(
                (u_s[i], z_s[i], ti_s[i], c_s[i]),
                (u_s[j], z_s[j], ti_s[j], c_s[j]),
                Q_RATE,
                R_RATE,
            )
            r_lit *= w
            b_lit *= Fraction(1) - w
            dz = z_s[i] ^ z_s[j]
            dt = EVEN5[ti_s[i]] ^ EVEN5[ti_s[j]]
            dc = c_s[i] ^ c_s[j]
            du = u_s[i] ^ u_s[j]
            f = ((du & dz).bit_count() + (1 if dt.bit_count() == 2 else 0) + (1 if dz != 0 else 0)) & 1
            if dz == 0:
                if dt.bit_count() == 0:
                    w_a = Fraction(1)
                    b_lbl = "red=1"
                elif dt.bit_count() == 2:
                    w_a = Fraction(0)
                    b_lbl = "blue=0"
                else:
                    if dc != 0:
                        w_a = Fraction(1) - R_RATE
                        b_lbl = "rule_ii_1mR"
                    else:
                        w_a = Fraction(1)
                        b_lbl = "red=1"
            else:
                if f == 0:
                    w_a = Fraction(1)
                    b_lbl = "red=1"
                elif (dz & 8) != 0:
                    a = z_s[i] & 7 if (z_s[i] & 8) == 0 else z_s[j] & 7
                    bv = z_s[j] & 7 if (z_s[i] & 8) == 0 else z_s[i] & 7
                    if (a ^ bv) not in (0, EXCLUDED_V) and (dc & 1) == form(L0_MAT, a, bv) and ((dc >> 1) & 1) == form(L1_MAT, a, bv):
                        w_a = Q_RATE
                        b_lbl = "rule_i_q"
                    else:
                        w_a = Fraction(0)
                        b_lbl = "blue=0"
                else:
                    w_a = Fraction(0)
                    b_lbl = "blue=0"
            require(w == w_a, f"Concrete K_8 edge ({i}, {j}) mismatch: {w} != {w_a}")
            branch_hits[b_lbl] += 1
            r_alg *= w_a
            b_alg *= Fraction(1) - w_a
        require(r_lit == r_alg and b_lit == b_alg, "Concrete K_8 28-edge literal check mismatch")
    for b_lbl in ("red=1", "blue=0", "rule_i_q", "rule_ii_1mR"):
        require(branch_hits[b_lbl] > 0, f"Concrete K_8 check failed to exercise {b_lbl} branch")


def check_certificate_match(red_table, blue_table, red_val, blue_val, cert_data):
    require(cert_data["blocks"] == 16384, "Certificate block count mismatch")
    require(cert_data["phase_matrices"]["L0"] == L0_MAT and cert_data["phase_matrices"]["L1"] == L1_MAT, "Certificate phase matrix mismatch")
    require(cert_data["excluded_diff_subspace"] == [0, EXCLUDED_V], "Certificate excluded subspace mismatch")
    require(type(cert_data["rates"]["q"]) is str and type(cert_data["rates"]["R"]) is str, "Certificate rates must be strings")
    require(Fraction(cert_data["rates"]["q"]) == Q_RATE and Fraction(cert_data["rates"]["R"]) == R_RATE, "Certificate rates mismatch")
    poly = cert_data["polynomial"]
    require(type(poly["red_term_count"]) is int and type(poly["blue_term_count"]) is int, "Term counts must be ints")
    require(len(red_table) == poly["red_term_count"] == 136, "Red term count mismatch")
    require(len(blue_table) == poly["blue_term_count"] == 107, "Blue term count mismatch")
    cert_red = []
    for entry in poly["red"]:
        require(isinstance(entry, list) and len(entry) == 3, "Certificate red entry shape error")
        i, k, w = entry
        require(type(i) is int and type(k) is int and type(w) is str, "Certificate red entry type error")
        cert_red.append([i, k, Fraction(w)])
    cert_blue = []
    for entry in poly["blue"]:
        require(isinstance(entry, list) and len(entry) == 3, "Certificate blue entry shape error")
        i, k, w = entry
        require(type(i) is int and type(k) is int and type(w) is str, "Certificate blue entry type error")
        cert_blue.append([i, k, Fraction(w)])
    require(red_table == cert_red, "Recomputed red polynomial differs from certificate.json")
    require(blue_table == cert_blue, "Recomputed blue polynomial differs from certificate.json")
    res = cert_data["exact_results_times_2_pow_27"]
    for key in ("red_numerator", "red_denominator", "blue_numerator", "blue_denominator", "total_numerator", "total_denominator"):
        val_s = res[key]
        require(type(val_s) is str and len(val_s) > 0 and all(ch in "0123456789" for ch in val_s), f"Certificate field {key} must be strict decimal digit string")
    for key in ("red_denominator", "blue_denominator", "total_denominator"):
        require(int(res[key]) > 0, f"Certificate field {key} must be positive")
    require(red_val == Fraction(int(res["red_numerator"]), int(res["red_denominator"])), "Red exact value mismatch")
    require(blue_val == Fraction(int(res["blue_numerator"]), int(res["blue_denominator"])), "Blue exact value mismatch")
    require(red_val + blue_val == Fraction(int(res["total_numerator"]), int(res["total_denominator"])), "Total exact value mismatch")


def check_record_gate(total_val, red_table, blue_table):
    # Exact match at q = R = 0 against the base dyadic values derived from [Sha2026-89e] counts.json
    # (SHA-256 9017e2090c55c915ec2b68c4050f0ea6667a561e93c82dedaa18f410140a3043) via value.py moments(0, 0, 0).
    r0, b0 = eval_poly_fraction(red_table, blue_table, Fraction(0), Fraction(0))
    require(r0 == BASE_RED_EXACT, "Base (q=0, R=0) red K_8 density mismatch vs [Sha2026-89e] counts.json")
    require(b0 == BASE_BLUE_EXACT, "Base (q=0, R=0) blue K_8 density mismatch vs [Sha2026-89e] counts.json")
    # Strict improvement over [Sha2026-89e]* baseline (self-hosted, unrefereed)
    require(total_val < SHA2026_EXACT, "Candidate bound does NOT strictly beat [Sha2026-89e]")
    # Exact tightest 15-digit and 10-sig-fig upward roundings: UB - 10^-d < total_val <= UB
    require(
        NEW_QUOTED_UB_15 - Fraction(1, 10 ** 15) < total_val <= NEW_QUOTED_UB_15,
        "NEW_QUOTED_UB_15 is not the exact 15-digit ceiling of total_val",
    )
    require(
        NEW_README_UB_10 - Fraction(1, 10 ** 10) < total_val <= NEW_README_UB_10,
        "NEW_README_UB_10 is not the exact 10-sig-fig ceiling of total_val",
    )


# =============================================================================
# 16 Planted-Error Negative Controls (every single one MUST be rejected!)
# =============================================================================

def run_negative_controls(red_table, blue_table, red_val, blue_val, cert_data, cached_k3_lit):
    controls = []

    def expect_reject(name, expected_substr, fn):
        rejected = False
        reason = ""
        try:
            fn()
        except RuntimeError as exc:
            rejected = True
            reason = str(exc)
        require(rejected, f"NEGATIVE CONTROL FAILED TO REJECT: {name}")
        require(
            expected_substr in reason,
            f"NEGATIVE CONTROL {name} rejected for wrong reason: got {reason!r}, expected {expected_substr!r}",
        )
        controls.append((name, reason))

    expect_reject(
        "NC01_diagonal_non_red",
        "Diagonal block density",
        lambda: verify_literal_graphon_axioms(Q_RATE, R_RATE, force_diag_red=False),
    )
    expect_reject(
        "NC02_asymmetric_graphon",
        "Graphon symmetry failed",
        lambda: verify_literal_graphon_axioms(Q_RATE, R_RATE, asym_bug=True),
    )
    expect_reject(
        "NC03_negative_rate",
        "Cut rate q out of [0, 1]",
        lambda: validate_rates(Fraction(-1, 100), R_RATE),
    )
    expect_reject(
        "NC04_rate_above_one",
        "Rule (ii) rate R out of [0, 1]",
        lambda: validate_rates(Q_RATE, Fraction(101, 100)),
    )
    expect_reject(
        "NC05_rank_deficient_L1",
        "Matrix row zero",
        lambda: verify_literal_graphon_axioms(Q_RATE, R_RATE, l1=0),
    )
    expect_reject(
        "NC06_wrong_phase_L1_k4",
        "K_4 phase mismatch",
        lambda: verify_k4_zero_symmetry(l1_alg=177),
    )
    expect_reject(
        "NC07_missing_excluded_subspace_k4",
        "K_4 excluded-subspace mismatch",
        lambda: verify_k4_zero_symmetry(off_mask_lit=255),
    )
    expect_reject(
        "NC08_broken_u_basis_k4",
        "K_4 u-basis elimination mismatch",
        lambda: verify_k4_zero_symmetry(drop_basis_vec=True),
    )
    expect_reject(
        "NC09_broken_free_t_reduction_k4",
        "t-reduction mismatch",
        lambda: verify_k4_zero_symmetry(drop_free_idx=True),
    )

    def nc10():
        bad_red = [row[:] for row in red_table]
        bad_red[0] = [bad_red[0][0], bad_red[0][1], bad_red[0][2] + Fraction(1, 10 ** 20)]
        check_certificate_match(bad_red, blue_table, red_val, blue_val, cert_data)

    expect_reject("NC10_corrupted_red_coefficient", "Recomputed red polynomial differs", nc10)

    def nc11_gate():
        require(blue_table[0][0] == 0 and blue_table[0][1] == 0 and blue_table[0][2] != 0, "NC11 expects blue_table[0] to be nonzero (0,0) term")
        bad_blue = blue_table[1:]
        r_bad, b_bad = eval_poly_fraction(red_table, bad_blue, Q_RATE, R_RATE)
        check_record_gate(r_bad + b_bad, red_table, bad_blue)

    expect_reject("NC11_dropped_blue_term", "Base (q=0, R=0) blue K_8 density mismatch", nc11_gate)

    expect_reject(
        "NC12_stale_sha2026_bound",
        "does NOT strictly beat",
        lambda: check_record_gate(SHA2026_EXACT, red_table, blue_table),
    )
    expect_reject(
        "NC13_corrupted_cosets_k3_end_to_end",
        "K_3 exhaustive 4096-z",
        lambda: verify_k3_end_to_end_literal(corrupt_cosets=True, cached_lit=cached_k3_lit),
    )
    expect_reject(
        "NC14_json_float_rejected",
        "Non-exact JSON float/constant forbidden",
        lambda: json.loads('{"x": 0.5}', parse_float=_reject_json_float, parse_constant=_reject_json_float),
    )

    def nc15_k8_orbit_weight():
        bad_orbits = list(orbits_k(8))
        z0, b0, w0 = bad_orbits[0]
        bad_orbits[0] = (z0, b0, w0 + 1)
        validate_k8_orbits(bad_orbits)

    expect_reject("NC15_corrupted_k8_orbit_weight", "Orbit weight sum mismatch", nc15_k8_orbit_weight)

    expect_reject(
        "NC16_corrupted_k8_phase_simd_vs_direct",
        "SIMD vs direct",
        lambda: verify_fast_engine_equivalences(corrupt_simd_l1=1),
    )

    return controls


def main():
    require(sys.version_info >= (3, 10), "Python 3.10+ is required for int.bit_count()")
    cert_path = Path(__file__).with_name("certificate.json")
    require(cert_path.is_file(), f"Missing certificate file: {cert_path}")
    cert_data = json.loads(
        cert_path.read_text(encoding="utf-8"),
        parse_float=_reject_json_float,
        parse_constant=_reject_json_float,
    )

    # Step 1: Validate rates, exact algebraic graphon properties, exhaustive 262,144-pair edge bridge, FLAGS128
    validate_rates(Q_RATE, R_RATE)
    verify_literal_graphon_axioms(Q_RATE, R_RATE)
    verify_edge_rule_exhaustive()
    verify_flags128_cut_space()

    # Step 2: Exhaustive K_4 orbit bijection, K_4 transpose/fiber/clique checks, and exhaustive K_3 end-to-end
    verify_k4_orbit_bijection()
    verify_k4_orbit_symmetry_and_cliques()
    cached_k3_lit = verify_k3_end_to_end_literal()

    # Step 3: K_4 exact polynomial u-link, exhaustive all-14-orbit K_4 t-link, K_8 SIMD vs direct & 28-edge checks
    verify_k4_zero_symmetry()
    verify_fast_engine_equivalences()

    # Step 4: Recompute ALL 136 red and 107 blue exact K_8 polynomial coefficients from scratch
    #         (includes bit-for-bit K_8 m=7 clique vs generic engine cross-checks on both m=7 orbits)
    red_table, blue_table = generate_k8_polynomial()

    # Step 5: Dual polynomial evaluation arithmetic cross-check (Fraction sum vs common-denominator integer sum)
    red_val, blue_val = eval_poly_fraction(red_table, blue_table, Q_RATE, R_RATE)
    red_num, blue_num, common_den = eval_poly_common_int(red_table, blue_table, Q_RATE, R_RATE)
    require(Fraction(red_num, common_den) == red_val, "Dual red evaluation mismatch")
    require(Fraction(blue_num, common_den) == blue_val, "Dual blue evaluation mismatch")
    total_val = red_val + blue_val
    require(Fraction(red_num + blue_num, common_den) == total_val, "Dual total evaluation mismatch")

    # Step 6: Exact match against certificate.json & strict record/ceiling gates vs [Sha2026-89e]*
    check_certificate_match(red_table, blue_table, red_val, blue_val, cert_data)
    check_record_gate(total_val, red_table, blue_table)

    # Step 7: Verify printed ceiling strings match exact ceiling constants
    ub15_str = format_decimal_ceil(total_val, 15)
    ub10_str = format_decimal_ceil(total_val, 10)
    require(ub15_str == format_decimal_trunc(NEW_QUOTED_UB_15, 15), "Printed 15-digit ceiling mismatch")
    require(ub10_str == format_decimal_trunc(NEW_README_UB_10, 10), "Printed 10-sig-fig ceiling mismatch")

    # Step 8: Run all 16 planted-error negative controls
    controls = run_negative_controls(red_table, blue_table, red_val, blue_val, cert_data, cached_k3_lit)
    require(len(controls) == 16, "Expected 16 negative controls")

    margin = SHA2026_EXACT - total_val
    print("PASS: 89e K_8 Ramsey multiplicity upper bound verified (100% zero-float)")
    print(f"  Construction: 16384 blocks (2-bit c in F_2^2), constant-rank-3 2-plane (L0={L0_MAT}, L1={L1_MAT}), off={{0,{EXCLUDED_V}}}")
    print(f"  Exact rates : q = {Q_RATE}, R = {R_RATE}")
    print(f"  Polynomial  : {len(red_table)} red terms, {len(blue_table)} blue terms (recomputed from scratch)")
    print(f"  Red part    : {format_decimal_trunc(red_val, 24)}... * 2^-27")
    print(f"  Blue part   : {format_decimal_trunc(blue_val, 24)}... * 2^-27")
    print(f"  Total F_8   : {format_decimal_trunc(total_val, 24)}... * 2^-27")
    print(f"  Quoted UB15 : {ub15_str} * 2^-27  (exact ceiling == {NEW_QUOTED_UB_15})")
    print(f"  README UB10 : {ub10_str} * 2^-27  (exact ceiling == {NEW_README_UB_10})")
    print(f"  [Sha2026-89e]* (self-hosted, unrefereed): {format_decimal_trunc(SHA2026_EXACT, 24)}... * 2^-27")
    print(f"  Improvement : -{format_decimal_trunc(margin, 24)}... * 2^-27")
    print(f"  Exact frac  : {total_val.numerator} / {total_val.denominator}")
    print(f"  Neg controls: {len(controls)} / 16 planted-error controls REJECTED")
    for name, _ in controls:
        print(f"    [REJECTED OK] {name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
