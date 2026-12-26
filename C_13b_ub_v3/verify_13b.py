"""Zero-float outward-rounded interval verifier for the C_13b v3 upper bound.

Certifies an explicit compact convex universal cover Omega in R^2 with
    area(Omega) < 844081119070893 / 10^15 = 0.844081119070893
strictly beating:
  - Live main [Tir2026-13b-v2] (< 844081119339 / 10^12, enclosure 0.844081119338221...)
  - Unstarred Lean 4 [Du2026-13b-v2] (< 16881627 / 20000000 = 0.84408135)
  - Prior [NW2026-13bR2] (< 0.844082245085) and [Tir2026-13b] (< 0.844082344224)
  - Prior [NW2026-13bC] (< 0.844083153299407) and original [Gu2026] (< 0.84408618768656634)

Construction and mathematical structure:
  Uses the 4-parameter convex cover family Omega(a, b0, c0, delta) in the
  regular hexagon H = {z in R^2 : |z . u| <= 1/2, |z . v| <= 1/2, |z . w| <= 1/2}
  from Alex Gu (2026, MIT license), bounded by straight segments, six
  unit-radius circular arcs, and the reflected algebraic curve Gamma(s) on
  [-1, 1], combined with the (-w, H0) hexagon-face dual Chord Lemma upgrade
  and exact 15-digit KKT-optimal parameters where both val(U) > 0 and corner
  convexity det(T - Q, nu(R, U)) > 0 approach their sharp variational limits
  (within ~8e-18 of the exact infinite-precision KKT minimum of the family).

  Every geometric identity, dual vector decomposition, boundary tangency,
  cyclic normal ordering, Sprague arc support projection, lower-left chord
  separation inequality, top monotonicity check, dihedral symmetry preimage,
  degree-24 Taylor-Jet curve regularity/convexity/branch bound, and exact
  Green's-theorem area enclosure is verified with outward-rounded integer
  interval arithmetic.

Arithmetic hygiene:
  - Pure Python 3 standard library only (fractions, json, pathlib, time).
  - ZERO math import (pure-Python integer int_isqrt and int_comb).
  - ZERO floating-point literals, names, or operations (0 AST violations).
  - ZERO assert statements (explicit require() raising ArithmeticError).
  - Integer interval scale SCALE = 10**60, Taylor model order ORDER = 24.
  - 14 planted-error negative controls, all strictly rejected.
"""

from fractions import Fraction
import json
from pathlib import Path
import time


SCALE = 10**60
ORDER = 24
ARCSIN_TERMS = 15
CERT_PATH = Path(__file__).resolve().with_name("certificate.json")


def require(cond, msg="required inequality not verified"):
    if not cond:
        raise ArithmeticError(msg)


def ceildiv(a, b):
    require(type(a) is int and type(b) is int and b > 0, "ceildiv expects int and positive int")
    return -((-a) // b)


def int_isqrt(n):
    """Exact integer floor square root via pure-Python Newton iteration."""
    require(type(n) is int and n >= 0, "int_isqrt requires non-negative int")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            require(x * x <= n < (x + 1) * (x + 1), "int_isqrt postcondition failed")
            return x
        x = y


def int_comb(n, k):
    """Exact binomial coefficient C(n, k) via pure-Python integer arithmetic."""
    require(type(n) is int and type(k) is int and 0 <= k <= n, "invalid int_comb arguments")
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    require(num % den == 0, "int_comb divisibility failed")
    return num // den


def fixed(a, places=20):
    b = 10**places
    return ("-" if a < 0 else "") + f"{abs(a) // b}.{abs(a) % b:0{places}d}"


class I:
    """Closed interval [lo / SCALE, hi / SCALE] with exact integer endpoints."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, "invalid interval")
        self.lo = lo
        self.hi = hi

    def __repr__(self):
        m = SCALE // (10**20)
        return f"[{fixed(self.lo // m)}, {fixed(ceildiv(self.hi, m))}]"

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, y):
        if not isinstance(y, (int, I)):
            return NotImplemented
        y = iv(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if not isinstance(y, (int, I)):
            return NotImplemented
        y = iv(y)
        p = (self.lo * y.lo, self.lo * y.hi, self.hi * y.lo, self.hi * y.hi)
        return I(min(p) // SCALE, ceildiv(max(p), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, y):
        if not isinstance(y, (int, I)):
            return NotImplemented
        y = iv(y)
        require(y.lo > 0, "interval division by non-positive interval")
        return self * I((SCALE * SCALE) // y.hi, ceildiv(SCALE * SCALE, y.lo))

    def __rtruediv__(self, y):
        return iv(y) / self

    def root2(self):
        require(self.lo >= 0, "root2 of negative interval")
        lo_prod = self.lo * SCALE
        hi_prod = self.hi * SCALE
        lo_root = int_isqrt(lo_prod)
        hi_root = int_isqrt(hi_prod)
        if hi_root * hi_root < hi_prod:
            hi_root += 1
        require(lo_root * lo_root <= lo_prod and hi_root * hi_root >= hi_prod, "root2 enclosure failed")
        return I(lo_root, hi_root)


def iv(a):
    if isinstance(a, I):
        return a
    require(isinstance(a, (int, str, Fraction)), "iv expects int, str, or Fraction")
    q = Fraction(a) * SCALE
    return I(q.numerator // q.denominator, ceildiv(q.numerator, q.denominator))


def pos(*xs):
    for x in xs:
        val = iv(x)
        if val.lo <= 0:
            raise ArithmeticError(f"positivity not established: {val}")


def contains_zero(x, msg="exact identity interval does not contain zero"):
    val = iv(x)
    if not (val.lo <= 0 <= val.hi):
        raise ArithmeticError(f"{msg}: {val}")


ZERO = iv(0)
ONE = iv(1)
NEG_ONE = iv(-1)
TWO = iv(2)
THREE = iv(3)
HALF = iv(Fraction(1, 2))
THREE_QUARTERS = iv(Fraction(3, 4))
UNIT = I(-SCALE, SCALE)
NONNEG = I(0, SCALE)


class Taylor:
    """f(s) = a[0] + ... + a[ORDER-1] s^(ORDER-1) + r(s) s^ORDER on [-1, 1], r(s) in a[ORDER]."""

    __slots__ = ("a",)

    def __init__(self, a):
        require(len(a) == ORDER + 1 and all(isinstance(b, I) for b in a), "bad Taylor")
        self.a = a

    def __neg__(self):
        return Taylor([-x for x in self.a])

    def __add__(self, y):
        if not isinstance(y, (int, I, Taylor)):
            return NotImplemented
        return Taylor([a + b for a, b in zip(self.a, series(y).a)])

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if isinstance(y, (int, I)):
            return Taylor([x * y for x in self.a])
        if not isinstance(y, Taylor):
            return NotImplemented
        c = [ZERO] * (ORDER + 1)
        for i, ai in enumerate(self.a):
            for j, bj in enumerate(y.a):
                k = i + j
                if k <= ORDER:
                    c[k] += ai * bj
                else:
                    c[ORDER] += ai * bj * (UNIT if (k - ORDER) % 2 else NONNEG)
        return Taylor(c)

    __rmul__ = __mul__

    def value(self):
        def horner(cs):
            v = ZERO
            for x in reversed(cs):
                v = x + v * NONNEG
            return v

        return horner(self.a[::2]) + UNIT * horner(self.a[1::2])

    def __truediv__(self, y):
        if not isinstance(y, (int, I, Taylor)):
            return NotImplemented
        y = series(y)
        q = [ZERO] * (ORDER + 1)
        for i in range(ORDER):
            q[i] = (self.a[i] - sum((y.a[i - j] * q[j] for j in range(i)), ZERO)) / y.a[0]
        r = self - y * Taylor(q)
        for i in range(ORDER):
            require(r.a[i].lo <= 0 <= r.a[i].hi, "Taylor division residual nonzero")
        q[ORDER] = r.a[ORDER] / y.value()
        return Taylor(q)

    def __rtruediv__(self, y):
        return series(y) / self

    def root2(self):
        q = [ZERO] * (ORDER + 1)
        q[0] = self.a[0].root2()
        for i in range(1, ORDER):
            s = sum((q[j] * q[i - j] for j in range(1, i)), ZERO)
            q[i] = (self.a[i] - s) / (TWO * q[0])
        qt = Taylor(q)
        r = self - qt * qt
        for i in range(ORDER):
            require(r.a[i].lo <= 0 <= r.a[i].hi, "Taylor root2 residual nonzero")
        q[ORDER] = r.a[ORDER] / (self.value().root2() + qt.value())
        return Taylor(q)

    def mean(self):
        s = ZERO
        for i in range(0, ORDER, 2):
            s += self.a[i] / iv(i + 1)
        return s + self.a[ORDER] / iv(ORDER + 1)


def series(x):
    if isinstance(x, Taylor):
        return x
    return Taylor([iv(x)] + [ZERO] * ORDER)


class Jet:
    """Value, first derivative, and second derivative along s in [-1, 1]."""

    __slots__ = ("x", "d", "e")

    def __init__(self, x, d=ZERO, e=ZERO):
        self.x = series(x)
        self.d = series(d)
        self.e = series(e)

    def __neg__(self):
        return Jet(-self.x, -self.d, -self.e)

    def __add__(self, y):
        if not isinstance(y, (int, I, Taylor, Jet)):
            return NotImplemented
        y = jet(y)
        return Jet(self.x + y.x, self.d + y.d, self.e + y.e)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if not isinstance(y, (int, I, Taylor, Jet)):
            return NotImplemented
        y = jet(y)
        return Jet(
            self.x * y.x,
            self.d * y.x + self.x * y.d,
            self.e * y.x + TWO * self.d * y.d + self.x * y.e,
        )

    __rmul__ = __mul__

    def __truediv__(self, y):
        if not isinstance(y, (int, I, Taylor, Jet)):
            return NotImplemented
        y = jet(y)
        q = self.x / y.x
        qd = (self.d - q * y.d) / y.x
        qe = (self.e - TWO * qd * y.d - q * y.e) / y.x
        return Jet(q, qd, qe)

    def __rtruediv__(self, y):
        return jet(y) / self

    def root2(self):
        r = self.x.root2()
        rd = self.d / (TWO * r)
        re = (self.e - TWO * rd * rd) / (TWO * r)
        return Jet(r, rd, re)


def jet(x):
    return x if isinstance(x, Jet) else Jet(x)


def sq(x):
    return x * x


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def mul(t, a):
    return (t * a[0], t * a[1])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def J(a):
    return (-a[1], a[0])


def rot(c, a):
    return (c[0] * a[0] - c[1] * a[1], c[1] * a[0] + c[0] * a[1])


def half_angle(m):
    d = ONE + m * m
    return ((ONE - m * m) / d, (TWO * m) / d)


# Fixed regular hexagon frame (width 1, circumradius 1/sqrt(3))
R_HEX = THREE.root2() / TWO
U_VEC = (ONE, ZERO)
V_VEC = (HALF, R_HEX)
W_VEC = (-HALF, R_HEX)
NEG_W_VEC = (HALF, -R_HEX)
J_VEC = J(V_VEC)
K_VEC = mul(NEG_ONE, J(W_VEC))
F_VEC = (-R_HEX, HALF)
E0_VEC = (-R_HEX, -HALF)


def S(a):
    return sub(mul(TWO * dot(V_VEC, a), V_VEC), a)


def M_pt(d):
    return (-HALF, d)


def N_pt(b):
    return add(mul(-HALF, V_VEC), mul(b, J_VEC))


def L_pt(c):
    return add(mul(-HALF, W_VEC), mul(c, K_VEC))


def D_map(c):
    return (c - R_HEX) * HALF + (ONE - sq(THREE_QUARTERS + R_HEX * c)).root2()


def Bfun(x):
    return dot(J_VEC, x) - (ONE - sq(dot(V_VEC, x) + HALF)).root2()


def Cfun(x):
    return dot(K_VEC, x) - (ONE - sq(dot(W_VEC, x) + HALF)).root2()


def meet(m, l):
    h = sub(l, m)
    return add(mul(HALF, add(m, l)), mul((ONE / dot(h, h) - HALF * HALF).root2(), J(h)))


def X(b, c):
    return meet(N_pt(b), L_pt(c))


def rightturn_normal(x, y):
    return mul(NEG_ONE, J(sub(y, x)))


def ordered(*vectors):
    for n in vectors[1:-1]:
        pos(det(vectors[0], n), det(n, vectors[-1]))
    for x, y in zip(vectors, vectors[1:]):
        pos(det(x, y), dot(x, y))


def arc_excess(x, y, center):
    u0, u1 = sub(x, center), sub(y, center)
    si = det(u0, u1)
    pos(dot(u0, u1), si, ONE - si)
    t = si
    excess = ZERO
    for m in range(1, ARCSIN_TERMS + 1):
        t = t * si * si
        coeff = iv(int_comb(2 * m, m)) / iv((4**m) * (2 * m + 1))
        excess += t * coeff
    return excess + NONNEG * t * si * si / (ONE - si * si)


def load_cert_params(path=CERT_PATH):
    data = json.loads(path.read_text(encoding="utf-8"))
    raw = data["parameters"]

    def to_frac(pair):
        require(
            isinstance(pair, list)
            and len(pair) == 2
            and type(pair[0]) is int
            and type(pair[1]) is int
            and pair[1] > 0,
            "certificate entry must be [int, positive_int]",
        )
        return Fraction(pair[0], pair[1])

    return {
        "a": to_frac(raw["a"]),
        "b0": to_frac(raw["b0"]),
        "c0": to_frac(raw["c0"]),
        "tan_half_delta": to_frac(raw["tan_half_delta"]),
        "claim_ub": to_frac(data["claimed_upper_bound"]),
    }


DEFAULT_SYMMETRIES = (
    (300, -1, (("C+", "C-"), ("E+", "A-"), ("F+", "F-"), ("C-", "C+"))),
    (120, 1, (("C+", "E+"), ("E+", "A+"), ("C-", "E-"), ("A-", "C-"))),
    (240, -1, (("C+", "D-"), ("E+", "B-"), ("E0", "B0"), ("C-", "D+"))),
    (120, -1, (("C+", "F-"), ("E+", "D-"), ("C-", "F+"), ("B+", "A-"))),
)


def verify_all(params, verbose=False, use_gu_A0_H0=False, symmetries=DEFAULT_SYMMETRIES):
    """Run all geometric, dual, convexity, symmetry, curve, and area verifications."""
    a = iv(params["a"])
    b0 = iv(params["b0"])
    c0 = iv(params["c0"])
    thd = iv(params["tan_half_delta"])
    claim_ub = iv(params["claim_ub"])

    d0 = D_map(c0)
    R, U = X(b0, c0), X(-b0, d0)
    Q, G, I0 = L_pt(a), L_pt(D_map(a)), X(a, a)
    h = sub(R, Q)
    h2 = dot(h, h)
    pos(h2 - ONE)
    T = add(Q, mul(ONE / h2, sub(h, mul((h2 - ONE).root2(), J(h)))))

    # Exact circle & tangency identities at T
    contains_zero(dot(sub(T, Q), sub(T, Q)) - ONE, "|T - Q|^2 != 1")
    contains_zero(dot(sub(R, T), sub(T, Q)), "(R - T) . (T - Q) != 0")

    def reflected_curve(s):
        x = add(R, mul((s + ONE) * HALF, sub(T, R)))
        return X(-Bfun(x), D_map(Cfun(x)))

    def components(pt, name):
        return tuple(getattr(c, name) for c in pt)

    # 1. Dual / Chord Lemma check (Section 2 with (-w, H0) hexagon-face dual)
    turn = half_angle(thd)
    contains_zero(dot(turn, turn) - ONE, "|turn|^2 != 1")
    n0, n1, n2 = (rot(turn, z) for z in (U_VEC, V_VEC, W_VEC))
    neg_n2 = mul(NEG_ONE, n2)
    pos(turn[1], turn[0] - R_HEX)  # 0 < delta < pi/6

    H0 = sub(L_pt(c0), M_pt(d0))
    H0_sq = dot(H0, H0)
    contains_zero(H0_sq - ONE, "|H0|^2 != 1")
    H0_norm = H0_sq.root2()

    Pb = sub(U, N_pt(-b0))
    Pc = sub(U, L_pt(d0))
    Pb_sq, Pc_sq = dot(Pb, Pb), dot(Pc, Pc)
    contains_zero(Pb_sq - ONE, "|Pb|^2 != 1")
    contains_zero(Pc_sq - ONE, "|Pc|^2 != 1")
    Pb_norm, Pc_norm = Pb_sq.root2(), Pc_sq.root2()
    pos(dot(Pb, J_VEC), dot(Pc, K_VEC))
    Gb = mul(ONE / dot(Pb, J_VEC), Pb)
    Gc = mul(ONE / dot(Pc, K_VEC), Pc)
    # Rigorous Cauchy-Schwarz norm-defect intervals (zero in exact reals)
    b_slack = (Pb_sq - Pb_norm) / dot(Pb, J_VEC)
    c_slack = (Pc_sq - Pc_norm) / dot(Pc, K_VEC)

    if use_gu_A0_H0:
        # Original Gu (2026) two-disk dual (A0, H0) for negative-control comparison
        A0 = sub(L_pt(c0), R)
        A0_norm = dot(A0, A0).root2()
        denom = det(A0, H0)
        pos(denom)
        lam = det(neg_n2, H0) / denom
        mu = det(A0, neg_n2) / denom
        pos(lam, mu, -H0[1])
        recon = add(mul(lam, A0), mul(mu, H0))
        contains_zero(neg_n2[0] - recon[0], "A0,H0 x-reconstruction failed")
        contains_zero(neg_n2[1] - recon[1], "A0,H0 y-reconstruction failed")
        gx = mul(-lam, A0)
        gy = add(S(n0), sub(mul(turn[1], Gb), mul(mu * H0[1], Gc)))
        m0 = (
            dot(S(U), n0)
            - dot(N_pt(b0), n1)
            - HALF
            - lam * (A0_norm + dot(A0, R))
            - mu * (H0_norm + dot(H0, M_pt(d0)))
            + turn[1] * b_slack
            - (mu * H0[1]) * c_slack
        )
        val_U = m0
        val_R = m0 + dot(gy, sub(R, U))
        dx = dot(gx, sub(U, R))
        pos(val_U, val_R, val_U + dx, val_R + dx, dx)
        pos(dot(gx, R), dot(gx, U), dot(gy, R), dot(gy, U))
        alpha = ZERO
    else:
        # Hexagon-face + unit-disk dual: -n2 = alpha * (-w) + mu * H0
        denom = det(NEG_W_VEC, H0)
        pos(denom)
        alpha = det(neg_n2, H0) / denom
        mu = det(NEG_W_VEC, neg_n2) / denom
        pos(alpha, mu, -H0[1])
        recon = add(mul(alpha, NEG_W_VEC), mul(mu, H0))
        contains_zero(neg_n2[0] - recon[0], "(-w, H0) x-reconstruction failed")
        contains_zero(neg_n2[1] - recon[1], "(-w, H0) y-reconstruction failed")
        gy = add(S(n0), sub(mul(turn[1], Gb), mul(mu * H0[1], Gc)))
        m0 = (
            dot(S(U), n0)
            - dot(N_pt(b0), n1)
            - HALF
            - alpha * HALF
            - mu * (H0_norm + dot(H0, M_pt(d0)))
            + turn[1] * b_slack
            - (mu * H0[1]) * c_slack
        )
        val_U = m0
        val_R = m0 + dot(gy, sub(R, U))
        pos(val_U, val_R)
        # Ray extension positivity on RU (covers outer ray cone {t*p : t >= 1, p in RU})
        pos(dot(gy, R), dot(gy, U))

    # 2. Lower part and cover vertices
    p = half_angle(-TWO * a)
    q = rot(V_VEC, p)
    Eminus = (-p[0], p[1])
    Aminus = S(q)
    B_pt, F_pt, D0_pt = (HALF, R_HEX / THREE), (-HALF, R_HEX / THREE), (ZERO, -TWO * R_HEX / THREE)
    Z, Zb = (HALF, -a), add(N_pt(-a), V_VEC)
    H_pt = sub(Z, U_VEC)
    R0 = mul(HALF / dot(mul(NEG_ONE, p), F_VEC), F_VEC)
    s0 = (ONE - sq(HALF - R0[0])).root2() - R0[1]
    Zs = (HALF, -s0)
    proj = HALF - dot(E0_VEC, Z)
    Ue = add(Z, sub(mul(proj, E0_VEC), mul((ONE - proj * proj).root2(), J(E0_VEC))))
    Te = meet(Zs, Zb)
    Ie, Ic = sub(Zb, q), add(M_pt(a), p)
    Pr, Pl = add(N_pt(a), V_VEC), add(G, W_VEC)
    V_pt = reflected_curve(ONE)

    # Exact incidence identities on lower & upper parts
    contains_zero(dot(p, Z) - HALF, "p . Z != 1/2")
    contains_zero(dot(mul(NEG_ONE, q), N_pt(a)) - HALF, "(-q) . N(a) != 1/2")
    contains_zero(dot(sub(G, M_pt(a)), sub(G, M_pt(a))) - ONE, "|G - M(a)|^2 != 1")
    contains_zero(dot(sub(R0, Zs), sub(R0, Zs)) - ONE, "|R0 - Zs|^2 != 1")
    contains_zero(dot(sub(Ue, Z), sub(Ue, Z)) - ONE, "|Ue - Z|^2 != 1")
    contains_zero(dot(E0_VEC, Ue) - HALF, "e0 . Ue != 1/2")
    contains_zero(dot(sub(Te, Zs), sub(Te, Zs)) - ONE, "|Te - Zs|^2 != 1")
    contains_zero(dot(sub(Te, Zb), sub(Te, Zb)) - ONE, "|Te - Zb|^2 != 1")
    u_chk = reflected_curve(NEG_ONE)
    contains_zero(u_chk[0] - U[0], "Gamma(-1).x != U.x")
    contains_zero(u_chk[1] - U[1], "Gamma(-1).y != U.y")
    contains_zero(dot(sub(V_pt, G), sub(V_pt, G)) - ONE, "|V - G|^2 != 1")

    # Origin strictly interior to triangle F - D0 - B
    pos(det(F_pt, D0_pt), det(D0_pt, B_pt), det(B_pt, F_pt))

    # 3. Boundary convexity and normal ordering
    ordered(mul(NEG_ONE, U_VEC), sub(Ue, Z), rightturn_normal(Ue, Te), sub(Te, Zb), mul(NEG_ONE, q), mul(NEG_ONE, V_VEC))
    ordered(mul(NEG_ONE, V_VEC), mul(NEG_ONE, W_VEC))
    ordered(mul(NEG_ONE, W_VEC), sub(G, M_pt(a)), p, U_VEC)
    ordered(U_VEC, V_VEC)
    d_start = components(reflected_curve(Jet(NEG_ONE, ONE)), "d")
    d_start = tuple(t.value() for t in d_start)
    g0 = mul(NEG_ONE, J(d_start))
    d_end = components(reflected_curve(Jet(ONE, ONE)), "d")
    d_end = tuple(t.value() for t in d_end)
    contains_zero(dot(d_end, sub(V_pt, G)), "Gamma'(1) not orthogonal to V - G")
    pos(dot(d_end, J(sub(V_pt, G))))
    ordered(V_VEC, sub(I0, N_pt(a)), sub(I0, Q), sub(T, Q), rightturn_normal(R, U), g0, sub(V_pt, G), W_VEC)
    ordered(W_VEC, mul(NEG_ONE, U_VEC))
    pos(dot(sub(R, T), J(sub(T, Q))))
    edges = [
        (F_pt, H_pt), (Ue, Te), (Ie, N_pt(a)), (N_pt(a), D0_pt), (D0_pt, G),
        (Ic, Z), (Z, B_pt), (B_pt, Pr), (T, R), (R, U), (Pl, F_pt),
    ]
    for x_e, y_e in edges:
        pos(det(x_e, y_e))

    # 4. Sprague arc support conditions
    pos(-p[1], dot(mul(NEG_ONE, q), J_VEC), dot(V_VEC, J(q)), dot(U_VEC, J(p)))
    pos(
        -sub(Ue, Z)[1],
        dot(sub(Te, Zb), J(q)),
        -dot(sub(G, M_pt(a)), J(p)),
        dot(sub(I0, N_pt(a)), J_VEC),
        dot(sub(V_pt, G), K_VEC),
    )
    pos(dot(sub(G, M_pt(a)), K_VEC))

    # 5. Lower-left chord inequalities (Section 4.3)
    pos(dot(E0_VEC, Te) - HALF, dot(Eminus, Ue) - HALF, dot(Eminus, Te) - HALF)
    pos(-dot(p, J(F_VEC)), -dot(p, F_VEC) - R_HEX, -p[1], p[0])
    pos(a - s0, s0, -s0 - Ue[1], -s0 - Te[1], dot(sub(Te, Zs), sub(Ue, Te)))
    l_vec = sub(R0, Zs)
    wedge = dot(l_vec, J(F_VEC)) * dot(mul(NEG_ONE, p), F_VEC) - dot(l_vec, F_VEC) * dot(mul(NEG_ONE, p), J(F_VEC))
    pos(l_vec[1], dot(l_vec, F_VEC), wedge)

    # 6. Top monotonicity and parameter ordering
    pos(a, b0, c0 - a, d0 - c0, D_map(a) - d0, R_HEX / THREE - D_map(a), R_HEX + TWO * a - R_HEX / THREE)
    pos(
        Aminus[0], Aminus[1],
        -sub(I0, Q)[0], sub(I0, Q)[1],
        -sub(T, Q)[0], sub(T, Q)[1],
        -sub(V_pt, G)[0], sub(V_pt, G)[1],
    )
    pos(*sub(T, R), *sub(R, U))
    for pt in (I0, T, R, U, V_pt):
        pos(dot(pt, Aminus) - HALF)
    pos(
        -V_pt[0], V_pt[1], dot(V_VEC, V_pt) + HALF - R_HEX, dot(K_VEC, V_pt),
        dot(V_VEC, I0) + HALF - R_HEX, HALF - dot(V_VEC, I0), dot(W_VEC, I0), dot(J_VEC, I0),
    )
    pos(
        dot(sub(I0, N_pt(a)), J_VEC), dot(sub(I0, Q), K_VEC), dot(sub(T, Q), K_VEC),
        dot(sub(R, L_pt(c0)), K_VEC), dot(sub(R, N_pt(b0)), J_VEC),
        dot(sub(U, L_pt(d0)), K_VEC), dot(sub(U, N_pt(-b0)), J_VEC),
    )
    pos(
        dot(sub(R, N_pt(b0)), sub(T, R)),
        dot(sub(R, L_pt(c0)), sub(U, R)),
        dot(sub(U, N_pt(-b0)), sub(R, U)),
    )
    pos(Bfun(T) - b0, a - Bfun(T))
    for pt in (I0, T, R, U):
        pos(ONE - sq(dot(V_VEC, pt) + HALF), ONE - sq(dot(W_VEC, pt) + HALF))

    # 7. Exact dihedral symmetry preimage checks
    angle = {"A": 90, "B": 30, "C": 330, "D": 270, "E": 210, "F": 150}
    sign_map = {"+": 1, "0": 0, "-": -1}

    for theta, sgn, pairs in symmetries:
        require(theta % 60 == 0 and sgn in (1, -1), "invalid dihedral symmetry spec")
        for new, old in pairs:
            nx, ns = angle[new[0]], sign_map[new[1]]
            ox, os = angle[old[0]], sign_map[old[1]]
            require(((sgn * (nx - theta)) % 360, sgn * ns) == (ox, os), "dihedral symmetry mismatch")

    # 8. Curve Gamma(s) regularity, convexity, branch signs, and area on [-1, 1]
    s_jet = Jet(Taylor([ZERO, ONE] + [ZERO] * (ORDER - 1)), ONE)
    y_jet = reflected_curve(s_jet)
    z_t, d_t, e_t = (components(y_jet, name) for name in ("x", "d", "e"))
    cross = det(d_t, e_t).value()
    x_t = add(R, mul((s_jet.x + ONE) * HALF, sub(T, R)))
    yn = sub(z_t, N_pt(-Bfun(x_t)))
    yl = sub(z_t, L_pt(D_map(Cfun(x_t))))
    pos(-d_t[0].value(), -d_t[1].value(), cross, dot(yn, J_VEC).value(), dot(yl, K_VEC).value())

    # 9. Total area via polygon + 6 circular segments + Green's theorem on Gamma
    chain = [
        F_pt, H_pt, Ue, Te, Ie, N_pt(a), D0_pt, G, Ic, Z, B_pt, Pr,
        I0, T, R, U, V_pt, Pl, F_pt,
    ]
    polygon = sum((det(x_e, y_e) for x_e, y_e in zip(chain, chain[1:])), ZERO) / TWO
    arcs = [
        (H_pt, Ue, Z), (Te, Ie, Zb), (G, Ic, M_pt(a)),
        (Pr, I0, N_pt(a)), (I0, T, Q), (V_pt, Pl, G),
    ]
    circles = sum((arc_excess(*arc) for arc in arcs), ZERO) / TWO
    curved = det(z_t, d_t).mean() - det(U, V_pt) / TWO
    area = polygon + circles + curved
    pos(claim_ub - area)

    if verbose:
        print(f"Dual (-w, H0) coeffs: alpha={alpha}, mu={mu}")
        print(f"Dual chord bounds:    val(U)={val_U}, val(R)={val_R}")
        print(f"Ray extension bounds: gy.R={dot(gy, R)}, gy.U={dot(gy, U)}")
        print(f"Convexity at R:       det(T-Q, nu(R,U))={det(sub(T, Q), rightturn_normal(R, U))}")
        print(f"Convexity at U:       det(nu(R,U), g0)={det(rightturn_normal(R, U), g0)}")
        print(f"Curve curvature num:  {cross}")
        print(f"Area parts:           polygon={polygon}, arcs={circles}, curve={curved}")
        print(f"Certified area:       {area}")
        print(f"Claimed upper bound:  {params['claim_ub']} (= {fixed(claim_ub.hi // (SCALE // (10**20)))})")

    return area


def run_negative_controls(record_params):
    """Verify that 14 planted defects are each strictly rejected."""
    v2_params = {
        "a": Fraction(12531426, 10**8),
        "b0": Fraction(3683328, 10**8),
        "c0": Fraction(12569503, 10**8),
        "tan_half_delta": Fraction(4944907, 10**8),
        "claim_ub": record_params["claim_ub"],
    }
    pr1073_params = {
        "a": Fraction(12616682, 10**8),
        "b0": Fraction(3486604, 10**8),
        "c0": Fraction(12656072, 10**8),
        "tan_half_delta": Fraction(5797250, 10**8),
        "claim_ub": record_params["claim_ub"],
    }
    nw_params = {
        "a": Fraction(1262525626187626, 10**16),
        "b0": Fraction(338598786618164, 10**16),
        "c0": Fraction(1267253818731593, 10**16),
        "tan_half_delta": Fraction(67238848628481, 10**15),
        "claim_ub": record_params["claim_ub"],
    }
    bad_symmetries = (
        (300, -1, (("C+", "C+"), ("E+", "A-"), ("F+", "F-"), ("C-", "C+"))),
    ) + DEFAULT_SYMMETRIES[1:]

    controls = [
        ("NC01: Area claim tightened below certified enclosure (844081119070892/10^15)",
         {**record_params, "claim_ub": Fraction(844081119070892, 10**15)}, False, DEFAULT_SYMMETRIES),
        ("NC02: c0 raised by 10^-9 (violates (-w, H0) dual val(U) > 0)",
         {**record_params, "c0": record_params["c0"] + Fraction(1, 10**9)}, False, DEFAULT_SYMMETRIES),
        ("NC03: b0 raised by 10^-9 (violates (-w, H0) dual val(U) > 0)",
         {**record_params, "b0": record_params["b0"] + Fraction(1, 10**9)}, False, DEFAULT_SYMMETRIES),
        ("NC04: a raised by 10^-9 (violates convexity at corner R)",
         {**record_params, "a": record_params["a"] + Fraction(1, 10**9)}, False, DEFAULT_SYMMETRIES),
        ("NC05: tan(delta/2) raised by 10^-3 (violates val(U) > 0)",
         {**record_params, "tan_half_delta": record_params["tan_half_delta"] + Fraction(1, 10**3)}, False, DEFAULT_SYMMETRIES),
        ("NC06: tan(delta/2) lowered by 10^-3 (violates val(R) > 0)",
         {**record_params, "tan_half_delta": record_params["tan_half_delta"] - Fraction(1, 10**3)}, False, DEFAULT_SYMMETRIES),
        ("NC07: Gu (A0, H0) two-disk dual fails at record parameters (proves (-w, H0) is essential)",
         dict(record_params), True, DEFAULT_SYMMETRIES),
        ("NC08: Prior live record [Tir2026-13b-v2] fails against new area claim",
         v2_params, False, DEFAULT_SYMMETRIES),
        ("NC09: Prior [Tir2026-13b] (PR #1073) fails against new area claim",
         pr1073_params, False, DEFAULT_SYMMETRIES),
        ("NC10: Prior [NW2026-13bC] fails against new area claim",
         nw_params, False, DEFAULT_SYMMETRIES),
        ("NC11: Inverted parameter ordering a > c0 (violates |R - Q| > 1 and c0 - a > 0)",
         {**record_params, "a": record_params["c0"] + Fraction(1, 10**4)}, False, DEFAULT_SYMMETRIES),
        ("NC12: Angle out of range tan(delta/2) = 1/3 (delta > pi/6)",
         {**record_params, "tan_half_delta": Fraction(1, 3)}, False, DEFAULT_SYMMETRIES),
        ("NC13: Negative b0 = -1/1000 (violates parameter positivity b0 > 0)",
         {**record_params, "b0": Fraction(-1, 1000)}, False, DEFAULT_SYMMETRIES),
        ("NC14: Corrupted dihedral symmetry table (violates exact preimage verification)",
         dict(record_params), False, bad_symmetries),
    ]

    passed = 0
    for label, p, use_gu, syms in controls:
        try:
            verify_all(p, verbose=False, use_gu_A0_H0=use_gu, symmetries=syms)
        except ArithmeticError as exc:
            print(f"  REFUSED  {label} :: {exc}")
            passed += 1
        else:
            raise RuntimeError(f"Negative control unexpectedly passed: {label}")
    print(f"Negative controls rejected: {passed}/{len(controls)}")
    return passed, len(controls)


def main():
    t0 = time.monotonic_ns()
    print("=== C_13b v3 Certified Upper Bound Verification (Zero-Float Interval) ===")
    record_params = load_cert_params()
    verify_all(record_params, verbose=True)
    print("\n=== Planted Negative Controls ===")
    run_negative_controls(record_params)
    dt_ms = (time.monotonic_ns() - t0) // (10**6)
    print(f"\nALL CHECKS PASSED in {dt_ms // 1000}.{dt_ms % 1000:03d}s")


if __name__ == "__main__":
    main()
