"""Zero-float outward-rounded interval verifier for the C_13b v2 upper bound.

Certifies an explicit compact convex universal cover Omega in R^2 with
    area(Omega) < 844081119339 / 10^12 = 0.844081119339
strictly beating:
  - Live [NW2026-13bC] (< 0.844083153299407) by > 2.03396e-6
  - Prior PR #1073     (< 0.844082344224)    by > 1.22488e-6
  - PR #1082           (< 0.844082245)       by > 1.12566e-6
  - Original [Gu2026]  (< 0.844086187686566) by > 5.06834e-6

Construction and mathematical upgrade:
  Uses the exact 4-parameter convex cover family Omega(a, b0, c0, delta) of
  Alex Gu (2026, MIT license): straight segments, six unit-radius circular
  arcs, and the reflected algebraic curve Gamma(s) on [-1, 1]. Sections 1, 3,
  4, 5, and 6 of Gu's proof remain unchanged verbatim.

  Section 2 (Chord Lemma) upgrade:
  For a constant-width-1 body K inscribed in the regular hexagon
      H = {z in R^2 : |z . u| <= 1/2, |z . v| <= 1/2, |z . w| <= 1/2},
  suppose SK meets RU (or its outer ray cone {t p : t >= 1, p in RU}) at y.
  Then S(y) in K, N(b) in K with -b >= beta(y), and M(d) in K with d >= chi(y).
  Instead of upper-bounding h_K(-n_2) from the two unit disks B(x, 1) and
  B(M(d), 1) via -n_2 = lambda A_0 + mu H_0 (Gu 2026), we use the exact
  hexagon support-line inequality h_K(-w) <= 1/2 together with B(M(d), 1):
      -n_2 = alpha (-w) + mu H_0,   alpha > 0, mu > 0, (H_0)_2 < 0,
  where H_0 = L(c_0) - M(d_0) is a unit vector. By sublinearity of h_K and
  diam(K) <= 1:
      h_K(-n_2) <= alpha / 2 + mu (1 + H_0 . M(d)).
  At y = U (where d = d_0), L(c_0) satisfies both L(c_0) . (-w) = 1/2 and
  L(c_0) - M(d_0) = H_0, so this matches Gu's bound at y = U while reducing
  mu by ~40% and eliminating the x-dependence entirely. Thus SK meeting RU
  alone implies g_K(delta) > 0; by reflection symmetry S, K meeting RU alone
  implies g_K(-delta) = g_{SK}(delta) > 0; hence both cannot meet RU when
  g_K(-delta) g_K(delta) <= 0.

Arithmetic:
  Pure Python 3 standard library only, zero floating-point literals or
  operations anywhere (AST-auditable), zero assert statements. All interval
  endpoints are Python integers scaled by SCALE = 10**55 with outward
  rounding, and degree-24 Taylor models with rigorous remainder intervals
  enclose the algebraic boundary curve Gamma(s) on [-1, 1].
"""

from fractions import Fraction
import json
from math import comb, isqrt
from pathlib import Path
import time


SCALE = 10**55
ORDER = 24
CERT_PATH = Path(__file__).resolve().with_name("cert_c13b_v2.json")


def require(cond, msg="required inequality not verified"):
    if not cond:
        raise ArithmeticError(msg)


def ceildiv(a, b):
    return -((-a) // b)


def fixed(a, places=20):
    b = 10**places
    return ("-" if a < 0 else "") + f"{abs(a) // b}.{abs(a) % b:0{places}d}"


class I:
    """Closed interval [lo/SCALE, hi/SCALE] with exact integer endpoints."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, "invalid interval")
        self.lo = lo
        self.hi = hi

    def __repr__(self):
        m = SCALE // 10**20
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
        return self * I(SCALE**2 // y.hi, ceildiv(SCALE**2, y.lo))

    def __rtruediv__(self, y):
        return iv(y) / self

    def sqrt(self):
        require(self.lo >= 0, "sqrt of negative interval")
        hi_root = isqrt(self.hi * SCALE)
        if hi_root * hi_root < self.hi * SCALE:
            hi_root += 1
        return I(isqrt(self.lo * SCALE), hi_root)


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


ZERO = iv(0)
ONE = iv(1)
HALF = ONE / 2
UNIT = I(-SCALE, SCALE)
NONNEG = I(0, SCALE)


class Taylor:
    """f(s) = a[0] + ... + a[ORDER-1] s^(ORDER-1) + r(s) s^ORDER, r(s) in a[ORDER]."""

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
            q[i] = (self.a[i] - sum(y.a[i - j] * q[j] for j in range(i))) / y.a[0]
        r = self - y * Taylor(q)
        for i in range(ORDER):
            require(r.a[i].lo <= 0 <= r.a[i].hi, "Taylor division residual nonzero")
        q[ORDER] = r.a[ORDER] / y.value()
        return Taylor(q)

    def __rtruediv__(self, y):
        return series(y) / self

    def sqrt(self):
        q = [ZERO] * (ORDER + 1)
        q[0] = self.a[0].sqrt()
        for i in range(1, ORDER):
            s = sum(q[j] * q[i - j] for j in range(1, i))
            q[i] = (self.a[i] - s) / (2 * q[0])
        qt = Taylor(q)
        r = self - qt * qt
        for i in range(ORDER):
            require(r.a[i].lo <= 0 <= r.a[i].hi, "Taylor sqrt residual nonzero")
        q[ORDER] = r.a[ORDER] / (self.value().sqrt() + qt.value())
        return Taylor(q)

    def mean(self):
        s = ZERO
        for i in range(0, ORDER, 2):
            s += self.a[i] / (i + 1)
        return s + self.a[ORDER] / (ORDER + 1)


def series(x):
    if isinstance(x, Taylor):
        return x
    return Taylor([iv(x)] + [ZERO] * ORDER)


class Jet:
    """Value, first derivative, and second derivative along s."""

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
            self.e * y.x + 2 * self.d * y.d + self.x * y.e,
        )

    __rmul__ = __mul__

    def __truediv__(self, y):
        if not isinstance(y, (int, I, Taylor, Jet)):
            return NotImplemented
        y = jet(y)
        q = self.x / y.x
        qd = (self.d - q * y.d) / y.x
        qe = (self.e - 2 * qd * y.d - q * y.e) / y.x
        return Jet(q, qd, qe)

    def __rtruediv__(self, y):
        return jet(y) / self

    def sqrt(self):
        r = self.x.sqrt()
        rd = self.d / (2 * r)
        re = (self.e - 2 * rd * rd) / (2 * r)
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
    return ((ONE - m * m) / d, (2 * m) / d)


# Fixed regular hexagon frame
R_HEX = iv(3).sqrt() / 2
U_VEC = (ONE, ZERO)
V_VEC = (HALF, R_HEX)
W_VEC = (-HALF, R_HEX)
NEG_W_VEC = (HALF, -R_HEX)
J_VEC = J(V_VEC)
K_VEC = mul(-1, J(W_VEC))
F_VEC = (-R_HEX, HALF)
E0_VEC = (-R_HEX, -HALF)


def S(a):
    return sub(mul(2 * dot(V_VEC, a), V_VEC), a)


def M(d):
    return (-HALF, d)


def N(b):
    return add(mul(-HALF, V_VEC), mul(b, J_VEC))


def L(c):
    return add(mul(-HALF, W_VEC), mul(c, K_VEC))


def D_map(c):
    return (c - R_HEX) * HALF + (ONE - sq(iv("3/4") + R_HEX * c)).sqrt()


def Bfun(x):
    return dot(J_VEC, x) - (ONE - sq(dot(V_VEC, x) + HALF)).sqrt()


def Cfun(x):
    return dot(K_VEC, x) - (ONE - sq(dot(W_VEC, x) + HALF)).sqrt()


def meet(m, l):
    h = sub(l, m)
    return add(mul(HALF, add(m, l)), mul((ONE / dot(h, h) - HALF * HALF).sqrt(), J(h)))


def X(b, c):
    return meet(N(b), L(c))


def rightturn_normal(x, y):
    return mul(-1, J(sub(y, x)))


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
    for m in range(1, 13):
        t = t * si * si
        excess += t * comb(2 * m, m) / (4**m * (2 * m + 1))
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


def verify_all(params, verbose=False, use_gu_A0_H0=False):
    """Run all geometric, dual, convexity, symmetry, and area verifications."""
    a = iv(params["a"])
    b0 = iv(params["b0"])
    c0 = iv(params["c0"])
    thd = iv(params["tan_half_delta"])
    claim_ub = iv(params["claim_ub"])

    d0 = D_map(c0)
    R, U = X(b0, c0), X(-b0, d0)
    Q, G, I0 = L(a), L(D_map(a)), X(a, a)
    h = sub(R, Q)
    h2 = dot(h, h)
    pos(h2 - ONE)
    T = add(Q, mul(ONE / h2, sub(h, mul((h2 - ONE).sqrt(), J(h)))))

    def reflected_curve(s):
        x = add(R, mul((s + ONE) * HALF, sub(T, R)))
        return X(-Bfun(x), D_map(Cfun(x)))

    def components(pt, name):
        return tuple(getattr(c, name) for c in pt)

    # 1. Dual / Chord Lemma check (upgraded Section 2 with (-w, H0) dual)
    turn = half_angle(thd)
    n0, n1, n2 = (rot(turn, z) for z in (U_VEC, V_VEC, W_VEC))
    neg_n2 = mul(-1, n2)
    pos(turn[1], turn[0] - R_HEX)  # 0 < delta < pi/6

    H0 = sub(L(c0), M(d0))
    H0_norm = dot(H0, H0).sqrt()

    Pb = sub(U, N(-b0))
    Pc = sub(U, L(d0))
    Pb_sq, Pc_sq = dot(Pb, Pb), dot(Pc, Pc)
    Pb_norm, Pc_norm = Pb_sq.sqrt(), Pc_sq.sqrt()
    pos(dot(Pb, J_VEC), dot(Pc, K_VEC))
    Gb = mul(ONE / dot(Pb, J_VEC), Pb)
    Gc = mul(ONE / dot(Pc, K_VEC), Pc)
    # Rigorous Cauchy-Schwarz norm-defect intervals (zero in exact reals)
    b_slack = (Pb_sq - Pb_norm) / dot(Pb, J_VEC)
    c_slack = (Pc_sq - Pc_norm) / dot(Pc, K_VEC)

    if use_gu_A0_H0:
        # Original Gu (2026) two-disk dual (A0, H0) for negative-control comparison
        A0 = sub(L(c0), R)
        A0_norm = dot(A0, A0).sqrt()
        denom = det(A0, H0)
        pos(denom)
        lam = det(neg_n2, H0) / denom
        mu = det(A0, neg_n2) / denom
        pos(lam, mu, -H0[1])
        gx = mul(-lam, A0)
        gy = add(S(n0), sub(mul(turn[1], Gb), mul(mu * H0[1], Gc)))
        m0 = (
            dot(S(U), n0)
            - dot(N(b0), n1)
            - HALF
            - lam * (A0_norm + dot(A0, R))
            - mu * (H0_norm + dot(H0, M(d0)))
        )
        val_U = m0
        val_R = m0 + dot(gy, sub(R, U))
        dx = dot(gx, sub(U, R))
        pos(val_U, val_R, val_U + dx, val_R + dx, dx)
        pos(dot(gx, R), dot(gx, U), dot(gy, R), dot(gy, U))
        alpha = ZERO
    else:
        # Upgraded hexagon-face + disk dual: -n2 = alpha * (-w) + mu * H0
        denom = det(NEG_W_VEC, H0)
        pos(denom)
        alpha = det(neg_n2, H0) / denom
        mu = det(NEG_W_VEC, neg_n2) / denom
        pos(alpha, mu, -H0[1])
        gy = add(S(n0), sub(mul(turn[1], Gb), mul(mu * H0[1], Gc)))
        m0 = (
            dot(S(U), n0)
            - dot(N(b0), n1)
            - HALF
            - alpha * HALF
            - mu * (H0_norm + dot(H0, M(d0)))
            + turn[1] * b_slack
            - (mu * H0[1]) * c_slack
        )
        val_U = m0
        val_R = m0 + dot(gy, sub(R, U))
        pos(val_U, val_R)
        # Ray extension positivity on RU (covers outer ray cone {t*p : t >= 1, p in RU})
        pos(dot(gy, R), dot(gy, U))

    # 2. Lower part and cover vertices
    p = half_angle(-2 * a)
    q = rot(V_VEC, p)
    Eminus = (-p[0], p[1])
    Aminus = S(q)
    B_pt, F_pt, D0_pt = (HALF, R_HEX / 3), (-HALF, R_HEX / 3), (ZERO, -2 * R_HEX / 3)
    Z, Zb = (HALF, -a), add(N(-a), V_VEC)
    H_pt = sub(Z, U_VEC)
    R0 = mul(HALF / dot(mul(-1, p), F_VEC), F_VEC)
    s0 = (ONE - sq(HALF - R0[0])).sqrt() - R0[1]
    Zs = (HALF, -s0)
    proj = HALF - dot(E0_VEC, Z)
    Ue = add(Z, sub(mul(proj, E0_VEC), mul((ONE - proj * proj).sqrt(), J(E0_VEC))))
    Te = meet(Zs, Zb)
    Ie, Ic = sub(Zb, q), add(M(a), p)
    Pr, Pl = add(N(a), V_VEC), add(G, W_VEC)
    V_pt = reflected_curve(ONE)

    # 3. Boundary convexity and normal ordering
    ordered(mul(-1, U_VEC), sub(Ue, Z), rightturn_normal(Ue, Te), sub(Te, Zb), mul(-1, q), mul(-1, V_VEC))
    ordered(mul(-1, V_VEC), mul(-1, W_VEC))
    ordered(mul(-1, W_VEC), sub(G, M(a)), p, U_VEC)
    ordered(U_VEC, V_VEC)
    d_start = components(reflected_curve(Jet(-ONE, ONE)), "d")
    d_start = tuple(t.value() for t in d_start)
    g0 = mul(-1, J(d_start))
    ordered(V_VEC, sub(I0, N(a)), sub(I0, Q), sub(T, Q), rightturn_normal(R, U), g0, sub(V_pt, G), W_VEC)
    ordered(W_VEC, mul(-1, U_VEC))
    pos(dot(sub(R, T), J(sub(T, Q))))
    edges = [
        (F_pt, H_pt), (Ue, Te), (Ie, N(a)), (N(a), D0_pt), (D0_pt, G),
        (Ic, Z), (Z, B_pt), (B_pt, Pr), (T, R), (R, U), (Pl, F_pt),
    ]
    for x_e, y_e in edges:
        pos(det(x_e, y_e))

    # 4. Sprague arc support conditions
    pos(-p[1], dot(mul(-1, q), J_VEC), dot(V_VEC, J(q)), dot(U_VEC, J(p)))
    pos(
        -sub(Ue, Z)[1],
        dot(sub(Te, Zb), J(q)),
        -dot(sub(G, M(a)), J(p)),
        dot(sub(I0, N(a)), J_VEC),
        dot(sub(V_pt, G), K_VEC),
    )
    pos(dot(sub(G, M(a)), K_VEC))

    # 5. Lower-left chord inequalities (9)
    pos(dot(E0_VEC, Te) - HALF, dot(Eminus, Ue) - HALF, dot(Eminus, Te) - HALF)
    pos(-dot(p, J(F_VEC)), -dot(p, F_VEC) - R_HEX, -p[1], p[0])
    pos(a - s0, s0, -s0 - Ue[1], -s0 - Te[1], dot(sub(Te, Zs), sub(Ue, Te)))
    l_vec = sub(R0, Zs)
    wedge = dot(l_vec, J(F_VEC)) * dot(mul(-1, p), F_VEC) - dot(l_vec, F_VEC) * dot(mul(-1, p), J(F_VEC))
    pos(l_vec[1], dot(l_vec, F_VEC), wedge)

    # 6. Top monotonicity and parameter ordering
    pos(a, b0, c0 - a, d0 - c0, D_map(a) - d0, R_HEX / 3 - D_map(a), R_HEX + 2 * a - R_HEX / 3)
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
        dot(sub(I0, N(a)), J_VEC), dot(sub(I0, Q), K_VEC), dot(sub(T, Q), K_VEC),
        dot(sub(R, L(c0)), K_VEC), dot(sub(R, N(b0)), J_VEC),
        dot(sub(U, L(d0)), K_VEC), dot(sub(U, N(-b0)), J_VEC),
    )
    pos(
        dot(sub(R, N(b0)), sub(T, R)),
        dot(sub(R, L(c0)), sub(U, R)),
        dot(sub(U, N(-b0)), sub(R, U)),
    )
    pos(Bfun(T) - b0, a - Bfun(T))
    for pt in (I0, T, R, U):
        pos(ONE - sq(dot(V_VEC, pt) + HALF), ONE - sq(dot(W_VEC, pt) + HALF))

    # 7. Exact dihedral symmetry preimage checks
    angle = {"A": 90, "B": 30, "C": 330, "D": 270, "E": 210, "F": 150}
    sign_map = {"+": 1, "0": 0, "-": -1}

    def check_sym(theta, sgn, pairs):
        require(theta % 60 == 0 and sgn in (1, -1))
        for new, old in pairs:
            nx, ns = angle[new[0]], sign_map[new[1]]
            ox, os = angle[old[0]], sign_map[old[1]]
            require(((sgn * (nx - theta)) % 360, sgn * ns) == (ox, os))

    check_sym(300, -1, (("C+", "C-"), ("E+", "A-"), ("F+", "F-"), ("C-", "C+")))
    check_sym(120, 1, (("C+", "E+"), ("E+", "A+"), ("C-", "E-"), ("A-", "C-")))
    check_sym(240, -1, (("C+", "D-"), ("E+", "B-"), ("E0", "B0"), ("C-", "D+")))
    check_sym(120, -1, (("C+", "F-"), ("E+", "D-"), ("C-", "F+"), ("B+", "A-")))

    # 8. Curve Gamma(s) regularity, convexity, branch signs, and area
    s_jet = Jet(Taylor([ZERO, ONE] + [ZERO] * (ORDER - 1)), ONE)
    y_jet = reflected_curve(s_jet)
    z_t, d_t, e_t = (components(y_jet, name) for name in ("x", "d", "e"))
    cross = det(d_t, e_t).value()
    x_t = add(R, mul((s_jet.x + ONE) * HALF, sub(T, R)))
    yn = sub(z_t, N(-Bfun(x_t)))
    yl = sub(z_t, L(D_map(Cfun(x_t))))
    pos(-d_t[0].value(), -d_t[1].value(), cross, dot(yn, J_VEC).value(), dot(yl, K_VEC).value())

    # 9. Total area via polygon + 6 circular segments + Green's theorem on Gamma
    chain = [
        F_pt, H_pt, Ue, Te, Ie, N(a), D0_pt, G, Ic, Z, B_pt, Pr,
        I0, T, R, U, V_pt, Pl, F_pt,
    ]
    polygon = sum((det(x_e, y_e) for x_e, y_e in zip(chain, chain[1:])), ZERO) / 2
    arcs = [
        (H_pt, Ue, Z), (Te, Ie, Zb), (G, Ic, M(a)),
        (Pr, I0, N(a)), (I0, T, Q), (V_pt, Pl, G),
    ]
    circles = sum((arc_excess(*arc) for arc in arcs), ZERO) / 2
    curved = det(z_t, d_t).mean() - det(U, V_pt) / 2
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
        print(f"Claimed upper bound:  {params['claim_ub']} (= {fixed(claim_ub.hi // (SCALE // 10**20))})")

    return area


def run_negative_controls(record_params):
    """Verify that 8 planted defects are each strictly rejected."""
    nw_params = {
        "a": Fraction(1262525626187626, 10**16),
        "b0": Fraction(338598786618164, 10**16),
        "c0": Fraction(1267253818731593, 10**16),
        "tan_half_delta": Fraction(67238848628481, 10**15),
        "claim_ub": record_params["claim_ub"],
    }
    pr1073_params = {
        "a": Fraction(12616682, 10**8),
        "b0": Fraction(3486604, 10**8),
        "c0": Fraction(12656072, 10**8),
        "tan_half_delta": Fraction(5797250, 10**8),
        "claim_ub": record_params["claim_ub"],
    }

    controls = [
        ("NC1: Area claim tightened below certified enclosure (0.844081119338)",
         {**record_params, "claim_ub": Fraction(844081119338, 10**12)}, False),
        ("NC2: c0 raised by 1e-6 (violates (-w, H0) dual Chord Lemma)",
         {**record_params, "c0": record_params["c0"] + Fraction(1, 10**6)}, False),
        ("NC3: b0 raised by 1e-6 (violates (-w, H0) dual Chord Lemma)",
         {**record_params, "b0": record_params["b0"] + Fraction(1, 10**6)}, False),
        ("NC4: a raised by 1e-6 (violates convexity at corner R)",
         {**record_params, "a": record_params["a"] + Fraction(1, 10**6)}, False),
        ("NC5: tan(delta/2) raised by 1e-3 (violates val(U) > 0)",
         {**record_params, "tan_half_delta": record_params["tan_half_delta"] + Fraction(1, 10**3)}, False),
        ("NC6: tan(delta/2) lowered by 1e-3 (violates val(R) > 0)",
         {**record_params, "tan_half_delta": record_params["tan_half_delta"] - Fraction(1, 10**3)}, False),
        ("NC7: Gu (A0, H0) two-disk dual fails at new parameters (proves (-w, H0) is essential)",
         dict(record_params), True),
        ("NC8: Prior live record NW2026-13bC fails against new area claim",
         nw_params, False),
        ("NC9: Prior PR #1073 parameters fail against new area claim",
         pr1073_params, False),
    ]

    passed = 0
    for label, p, use_gu in controls:
        try:
            verify_all(p, verbose=False, use_gu_A0_H0=use_gu)
        except ArithmeticError as exc:
            print(f"  REFUSED  {label} :: {exc}")
            passed += 1
        else:
            raise RuntimeError(f"Negative control unexpectedly passed: {label}")
    print(f"Negative controls rejected: {passed}/{len(controls)}")
    return passed, len(controls)


def main():
    t0 = time.monotonic_ns()
    print("=== C_13b v2 Certified Upper Bound Verification (Zero-Float Interval) ===")
    record_params = load_cert_params()
    verify_all(record_params, verbose=True)
    print("\n=== Planted Negative Controls ===")
    run_negative_controls(record_params)
    dt_ms = (time.monotonic_ns() - t0) // 10**6
    print(f"\nALL CHECKS PASSED in {dt_ms // 1000}.{dt_ms % 1000:03d}s")


if __name__ == "__main__":
    main()
