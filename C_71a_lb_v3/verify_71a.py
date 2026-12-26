"""Zero-float pure-stdlib integer-interval verifier for C_71a (FEI lower bound).

Certifies C_71 >= C_mon > 65218511676897 / 10^13 = 6.5218511676897 via a
12-stage dependent positive-bias round architecture on the 9-variable AG(2,3)
core with 4-level biased corner gates on arm levels 0 and 2 and a rigorously
certified 1-level-unrolled base PlainBound, using 160-bit outward-rounded
integer interval arithmetic with exact 3rd-order Lagrange entropy remainder and
exact 2-jet derivative tracking.

Properties:
- Pure Python 3.10+ standard library only (NO math import, NO external deps).
- Zero float literals, zero float() calls, zero raw '/' with int literals.
- Zero assert statements anywhere in the AST.
- Passes ast-zero-float-check.py with 0 violations.
- Runs cleanly under `python3 -W error verify_71a.py`.
- Includes 10/10 planted-error negative controls targeting distinct checks.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
from typing import NamedTuple
import ast
import json
import sys
import time


class VerificationError(Exception):
    """Raised whenever any certificate check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def ceil_div(a: int, b: int) -> int:
    require(b > 0, "ceil_div denominator must be positive")
    return -((-a) // b)


def iprod(seq, start=1):
    acc = start
    for item in seq:
        acc = acc * item
    return acc


def igcd(a: int, b: int) -> int:
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


class IntervalContext:
    """Outward-rounded fixed-point integer interval arithmetic in units of 2^-bits."""

    def __init__(self, bits: int, terms: int) -> None:
        self.bits = bits
        self.M = 1 << bits
        self.terms = terms
        require(
            9 * self.M < 4 * (2 * terms + 1) * (3 ** (2 * terms + 1)),
            "log series truncation bound insufficient for precision",
        )
        M = self.M
        M2 = M * M

        class I(NamedTuple):
            lo: int
            hi: int

            def __neg__(self):
                return I(-self.hi, -self.lo)

            def __add__(self, other):
                if type(other) is I:
                    return I(self.lo + other.lo, self.hi + other.hi)
                if type(other) is int:
                    k = other * M
                    return I(self.lo + k, self.hi + k)
                return NotImplemented

            __radd__ = __add__

            def __sub__(self, other):
                if type(other) is I:
                    return I(self.lo - other.hi, self.hi - other.lo)
                if type(other) is int:
                    k = other * M
                    return I(self.lo - k, self.hi - k)
                return NotImplemented

            def __rsub__(self, other):
                if type(other) is int:
                    k = other * M
                    return I(k - self.hi, k - self.lo)
                return NotImplemented

            def __mul__(self, other):
                if type(other) is I:
                    a = self.lo
                    b = self.hi
                    c = other.lo
                    d = other.hi
                    if a >= 0 and c >= 0:
                        return I((a * c) >> bits, -((-(b * d)) >> bits))
                    if b <= 0 and d <= 0:
                        return I((b * d) >> bits, -((-(a * c)) >> bits))
                    if a >= 0 and d <= 0:
                        return I((b * c) >> bits, -((-(a * d)) >> bits))
                    if b <= 0 and c >= 0:
                        return I((a * d) >> bits, -((-(b * c)) >> bits))
                    p1 = a * c
                    p2 = a * d
                    p3 = b * c
                    p4 = b * d
                    lo_p = p1 if p1 < p2 else p2
                    if p3 < lo_p:
                        lo_p = p3
                    if p4 < lo_p:
                        lo_p = p4
                    hi_p = p1 if p1 > p2 else p2
                    if p3 > hi_p:
                        hi_p = p3
                    if p4 > hi_p:
                        hi_p = p4
                    return I(lo_p >> bits, -((-hi_p) >> bits))
                if type(other) is int:
                    if other >= 0:
                        return I(self.lo * other, self.hi * other)
                    return I(self.hi * other, self.lo * other)
                return NotImplemented

            __rmul__ = __mul__

            def div_int(self, n: int):
                require(n > 0, "interval int division requires positive divisor")
                return I(self.lo // n, -((-self.hi) // n))

            def __truediv__(self, other):
                if type(other) is int:
                    return self.div_int(other)
                require(other.lo > 0, "interval division requires strictly positive divisor")
                return self * I(M2 // other.hi, -((-M2) // other.lo))

            def __rtruediv__(self, other):
                return I(other * M, other * M) / self

            def __abs__(self):
                a = self.lo
                b = self.hi
                if a >= 0:
                    return self
                if b <= 0:
                    return I(-b, -a)
                return I(0, b if b >= -a else -a)

            def __pow__(self, k):
                require(k >= 1, "interval power requires k >= 1")
                if k == 2:
                    a = self.lo
                    b = self.hi
                    if a >= 0:
                        return I((a * a) >> bits, -((-(b * b)) >> bits))
                    if b <= 0:
                        return I((b * b) >> bits, -((-(a * a)) >> bits))
                    m = b if b >= -a else -a
                    return I(0, -((-(m * m)) >> bits))
                if k == 1:
                    return self
                if k % 2:
                    return self * (self ** (k - 1))
                half_p = abs(self ** (k // 2))
                return I((half_p.lo * half_p.lo) >> bits, -((-(half_p.hi * half_p.hi)) >> bits))

            def fmt(self, digits: int = 15) -> str:
                scale = 10 ** digits

                def dec(n: int) -> str:
                    sign = "-" if n < 0 else ""
                    an = abs(n)
                    return f"{sign}{an // scale}.{str(an % scale).zfill(digits)}"

                return "[" + dec((self.lo * scale) >> bits) + ", " + dec(-((-(self.hi * scale)) >> bits)) + "]"

        self.I = I
        self.Z = I(0, 0)
        self.ONE = I(M, M)
        self.q = self.ONE.div_int(256)
        self.ln2 = self.ln_unit(2, 1)
        require(2 * self.ln2.lo > M, "ln(4) = 2*ln(2) must exceed 1 (proving 1/2 < e^(-1/2))")
        self.iv = self.ONE / self.ln2

        @cache
        def log_at(n: int):
            require(n > 0, "log_at requires positive integer")
            t = n.bit_length() - 1
            return (self.ln_unit(n, 1 << t) / self.ln2) + (t - bits)

        self._log_at = log_at

    def exact(self, n: int):
        return self.I(n * self.M, n * self.M)

    def rat(self, s: str):
        f = Fraction(s)
        return self.exact(f.numerator).div_int(f.denominator)

    def ln_unit(self, a: int, b: int):
        require(0 < b <= a <= 2 * b, "ln_unit requires 0 < b <= a <= 2*b")
        if a == b:
            return self.Z
        u, v = a - b, a + b
        x = (self.M * u) // v
        w = 0
        u2 = u * u
        v2 = v * v
        for j in range(self.terms):
            w += (2 * x) // (2 * j + 1)
            x = (x * u2) // v2
        return self.I(w, w + 4 * self.terms + 1)

    def lg(self, x):
        require(x.lo > 0, "lg requires strictly positive interval")
        return self.I(self._log_at(x.lo).lo, self._log_at(x.hi).hi)

    def h(self, x):
        if x == self.Z:
            return self.Z
        return -2 * (x ** 2) * self.lg(abs(x))


def build_ag23_geometry(corrupt_bit: int | None = None):
    """Build and exhaustively certify the 9-variable AG(2,3) 2-vs-2 line partition core
    together with its exact self-derived D_4 (102 orbits) and G_72 (26 orbits) symmetry tables.
    """
    rows = [7 << (3 * i) for i in range(3)]
    cols = [73 << j for j in range(3)]
    lines = [
        sum(1 << (3 * i + (s * i + j) % 3) for i in range(3))
        for s in (-1, 1)
        for j in range(3)
    ]
    w = [
        int(any((x & p) == p for p in rows + cols)) - int(any((x & p) == 0 for p in lines))
        for x in range(512)
    ]
    if corrupt_bit is not None:
        w[corrupt_bit] = -w[corrupt_bit]

    require(Counter(w) == {-1: 247, 0: 18, 1: 247}, "AG(2,3) value split must be 247/18/247")
    for x in range(512):
        for i in range(9):
            if not (x & (1 << i)):
                require(w[x] <= w[x | (1 << i)], "AG(2,3) partial core violates monotonicity")

    low = [511 ^ (rows[i // 3] | cols[i % 3]) for i in range(9)]
    high = [x | (1 << i) for i, x in enumerate(low)]
    require(set(low + high) == {x for x in range(512) if w[x] == 0}, "gap vertices mismatch")
    require(
        all((x ^ y).bit_count() != 1 for i, x in enumerate(low) for j, y in enumerate(high) if i != j),
        "gap edges are not isolated",
    )
    signs = [[1 if (x & (1 << j)) else -1 for j in range(9)] for x in low]

    wht = list(w)
    for i in range(9):
        k = 1 << i
        for s in range(512):
            if not (s & k):
                a, b = wht[s], wht[s + k]
                wht[s], wht[s + k] = a + b, b - a
    require(all(x % 2 == 0 for x in wht), "WHT coefficients must be even")
    require(all(wht[1 << j] == 114 for j in range(9)), "degree-1 WHT coefficients must equal 114")
    L = [x // 2 for x in wht]
    require(L[0] == 0 and L[1] == 57, "exact AG(2,3) integer identities L[0]=0, L[1]=57 failed")
    for i in range(9):
        require(all(signs[i][j] in (-1, 1) for j in range(9)), "signs must be +/-1")
        require(sum(signs[i][j] for j in range(9) if j != i) == 0, "each gap-edge sign row must have 4 plus and 4 minus off-diagonal signs")

    perm = [((i // 3 + i % 3) % 3) * 3 + ((i // 3 - i % 3) % 3) for i in range(9)]
    require(perm[0] == 0, "anti-automorphism must fix coordinate 0")
    require({perm[i] for i in (1, 2, 3, 6)} == {4, 5, 7, 8}, "anti-automorphism must map axes to corners")
    for x in range(512):
        nx = 511 ^ x
        px = 0
        for i in range(9):
            if nx & (1 << i):
                px |= 1 << perm[i]
        require(w[px] == -w[x], "AG(2,3) anti-automorphism duality failed")

    def build_shapes(cells):
        def char(i: int, s: int) -> int:
            return iprod((signs[i][j] for j in range(9) if j != i and (s & (1 << j))), 1)

        E_arr = [sum(char(i, s) for i in cells if not (s & (1 << i))) for s in range(512)]
        D_arr = [sum(char(i, s) for i in cells if (s & (1 << i))) for s in range(512)]
        return E_arr, D_arr

    axes = (1, 2, 3, 6)
    corners = (4, 5, 7, 8)
    E_all, D_all = build_shapes(range(9))
    Ec, Dc = build_shapes(corners)
    require(D_all[0] == 0 and D_all[1] == 1 and E_all[0] == 9, "exact gap-shape integer identities failed")

    # Exhaustively verify sigma anti-automorphism parity on (L, D_all) for all 512 subsets:
    # Since w(sigma(~x)) = -w(x), every subset S satisfies L[sigma(S)] = (-1)^(|S|+1) L[S]
    # and D_all[sigma(S)] = (-1)^(|S|+1) D_all[S].
    def apply_perm_mask(s: int, p: list[int]) -> int:
        res = 0
        for i in range(9):
            if s & (1 << i):
                res |= 1 << p[i]
        return res

    for s in range(512):
        sp = apply_perm_mask(s, perm)
        sgn_s = -1 if (s.bit_count() % 2 == 0) else 1
        require(
            L[sp] == sgn_s * L[s] and D_all[sp] == sgn_s * D_all[s],
            "sigma anti-automorphism Fourier parity failed on (L, D_all)",
        )

    d4_perms = []
    for swap in (False, True):
        for a in (1, 2):
            for b in (1, 2):
                p = []
                for idx in range(9):
                    r, c = idx // 3, idx % 3
                    if swap:
                        r, c = c, r
                    r, c = (a * r) % 3, (b * c) % 3
                    p.append(3 * r + c)
                require(p[0] == 0, "D_4 perm must fix 0")
                require({p[i] for i in axes} == set(axes), "D_4 perm must preserve axes")
                require({p[i] for i in corners} == set(corners), "D_4 perm must preserve corners")
                d4_perms.append(p)
    require(len(d4_perms) == 8 and len({tuple(p) for p in d4_perms}) == 8, "D_4 must have 8 distinct permutations")
    for p in d4_perms:
        for s in range(512):
            ps = apply_perm_mask(s, p)
            require(
                L[ps] == L[s] and D_all[ps] == D_all[s] and E_all[ps] == E_all[s]
                and Ec[ps] == Ec[s] and Dc[ps] == Dc[s],
                "D_4 invariance failed on Fourier tables",
            )

    g72_perms = []
    for tr in range(3):
        for tc in range(3):
            for p_base in d4_perms:
                p = []
                for idx in range(9):
                    q = p_base[idx]
                    r, c = (q // 3 + tr) % 3, (q % 3 + tc) % 3
                    p.append(3 * r + c)
                g72_perms.append(p)
    require(len(g72_perms) == 72 and len({tuple(p) for p in g72_perms}) == 72, "G_72 must have 72 distinct permutations")
    for p in g72_perms:
        for s in range(512):
            ps = apply_perm_mask(s, p)
            require(
                L[ps] == L[s] and D_all[ps] == D_all[s] and E_all[ps] == E_all[s],
                "G_72 invariance failed on Fourier tables",
            )

    seen = [False] * 512
    d4_tbl = []
    for s in range(512):
        if seen[s]:
            continue
        orb = {apply_perm_mask(s, p) for p in d4_perms}
        for t in orb:
            seen[t] = True
        rep = min(orb)
        h0 = 1 if (rep & 1) else 0
        nA = sum(1 for i in axes if (rep & (1 << i)))
        nC = sum(1 for i in corners if (rep & (1 << i)))
        mon = {}
        for t in range(512):
            if (t & rep) != rep:
                continue
            diff = t ^ rep
            p0 = 1 if (diff & 1) else 0
            pA = sum(1 for i in axes if (diff & (1 << i)))
            pC = sum(1 for i in corners if (diff & (1 << i)))
            key = (p0, pA, pC)
            if key not in mon:
                mon[key] = [0, 0, 0, 0, 0]
            v = mon[key]
            v[0] += L[t]
            v[1] += D_all[t]
            v[2] += Ec[t]
            v[3] += Dc[t]
            v[4] += E_all[t]
        entries = tuple((k, tuple(v)) for k, v in sorted(mon.items()) if any(v))
        d4_tbl.append((rep, len(orb), h0, nA, nC, entries))
    require(sum(x[1] for x in d4_tbl) == 512 and len(d4_tbl) == 102, "D_4 orbit count mismatch")

    seen_g = [False] * 512
    g72_tbl = []
    for s in range(512):
        if seen_g[s]:
            continue
        orb = {apply_perm_mask(s, p) for p in g72_perms}
        for t in orb:
            seen_g[t] = True
        rep = min(orb)
        sz = rep.bit_count()
        mon = {}
        for t in range(512):
            if (t & rep) != rep:
                continue
            deg = (t ^ rep).bit_count()
            if deg not in mon:
                mon[deg] = [0, 0, 0]
            v = mon[deg]
            v[0] += L[t]
            v[1] += D_all[t]
            v[2] += E_all[t]
        entries = tuple((k, tuple(v)) for k, v in sorted(mon.items()) if any(v))
        g72_tbl.append((rep, len(orb), sz, entries))
    require(sum(x[1] for x in g72_tbl) == 512 and len(g72_tbl) == 26, f"G_72 orbit count mismatch: {len(g72_tbl)}")

    return {
        "L": L,
        "E_all": E_all,
        "D_all": D_all,
        "Ec": Ec,
        "Dc": Dc,
        "signs": signs,
        "sigma": perm,
        "d4_perms": d4_perms,
        "d4_tbl": d4_tbl,
        "g72_tbl": g72_tbl,
    }


def verify_seed_gate(
    ctx: IntervalContext,
    C_iv,
    bottom,
    top,
    A_curv,
    delta,
    seed_cfg: dict,
    corrupt_seed: bool = False,
):
    """Exhaustively verify the 7-variable monotone inner function h of the 19-variable
    monotone seed gate G_0(z, y_1..y_11, u_1..u_7) = z OR (y_1 AND ... AND y_11 AND h(u))
    and certify rho(G_0) = Psi(G_0)/b_0 + A*b_0 - delta lower bound.

    Exact +-1 Boolean convention (f: {-1,1}^n -> {-1,1}, E[f] = f_hat(empty)):
      Pr[G_0 = +1] = 1/2 + (1/2) * 2^(-L) * (ones / 2^k) = 1/2 + ones / 2^(L+k+1)
      E[G_0] = 2*Pr[G_0 = +1] - 1 = ones / 2^(L+k)
      Inf_z(G_0) = 1 - ones / 2^(L+k)
      Inf_{y_j}(G_0) = (1/2) * 2^(-(L-1)) * (ones / 2^k) = ones / 2^(L+k)  (j=1..L)
      sum_r Inf_{u_r}(G_0) = (1/2) * 2^(-L) * I(h) = I(h) / 2^(L+1)
    Potential definition: Psi(f) = H(f) - eta(E[f]) - C*(I(f) - 1 + E[f]^2).
    Since H(G_0) = sum_S h(f_hat(S)) >= 0, Psi(G_0) >= -eta(b_0) - C*(I(G_0) - 1 + b_0^2).
    """
    and_len = seed_cfg["and_chain_len"]
    h_vars = seed_cfg["h_vars"]
    require(and_len == 11 and h_vars == 7, "seed gate dimensions must be and_chain_len=11, h_vars=7")
    require(seed_cfg["total_vars"] == 1 + and_len + h_vars, "seed total_vars mismatch")

    h_tt = [
        1 if ((x & 112) != 0 or (x & 15).bit_count() >= 3) else -1
        for x in range(128)
    ]
    if corrupt_seed:
        h_tt[127] = -1
        h_tt[0] = 1

    for x in range(128):
        for i in range(7):
            if not (x & (1 << i)):
                require(h_tt[x] <= h_tt[x | (1 << i)], "seed inner function h violates monotonicity")

    ones = sum(1 for v in h_tt if v == 1)
    require(ones == seed_cfg["expected_h_ones"], f"seed h ones mismatch: got {ones}")

    inf_h_num = 0
    for x in range(128):
        for i in range(7):
            if not (x & (1 << i)) and h_tt[x] != h_tt[x | (1 << i)]:
                inf_h_num += 1
    inf_h = Fraction(inf_h_num, 64)
    require(inf_h == Fraction(seed_cfg["expected_h_influence"]), f"seed I(h) mismatch: {inf_h}")

    mean_g0 = Fraction(ones, 1 << (and_len + h_vars))
    require(mean_g0 == Fraction(seed_cfg["expected_mean"]), f"seed mean mismatch: {mean_g0}")

    inf_g0 = (1 - mean_g0) + and_len * mean_g0 + Fraction(1, 1 << (and_len + 1)) * inf_h
    require(inf_g0 == Fraction(seed_cfg["expected_influence"]), f"seed influence mismatch: {inf_g0}")

    b0 = ctx.rat(str(mean_g0))
    require(b0.lo >= bottom.hi and b0.hi <= top.lo, "seed mean b_0 outside invariant interval [bottom, top]")

    one_minus_b02 = ctx.ONE - (b0 ** 2)
    eta_b0 = ctx.h(b0) - one_minus_b02 * ctx.lg(one_minus_b02)
    inf_excess = ctx.rat(str(inf_g0 - 1)) + (b0 ** 2)
    psi_g0_lb = -eta_b0 - C_iv * inf_excess
    rho_g0_lb = (psi_g0_lb / b0) + A_curv * b0 - delta
    return b0, inf_g0, psi_g0_lb, rho_g0_lb


def make_jet_engine(ctx: IntervalContext, B_lo, B_hi):
    """Build exact 2-jet arithmetic J(c, a, e) representing f(b) = c + a*b + e*b^2 on b in B."""
    I = ctx.I
    Z = ctx.Z
    ONE = ctx.ONE
    iv = ctx.iv
    lg = ctx.lg
    h = ctx.h
    two_iv_div_3 = (2 * iv).div_int(3)
    three_iv = 3 * iv

    B = I(B_lo.lo, B_hi.hi)
    B0 = I(0, B_hi.hi)
    lg_B = lg(B) if B.lo > 0 else None

    class J(NamedTuple):
        c: object
        a: object = Z
        e: object = Z

        def value(self, b=B):
            return self.c + b * (self.a + b * self.e)

        def __add__(x, y):
            if type(y) is J:
                return J(x.c + y.c, x.a + y.a, x.e + y.e)
            return J(x.c + y, x.a, x.e)

        __radd__ = __add__

        def __neg__(x):
            return J(-x.c, -x.a, -x.e)

        def __sub__(x, y):
            if type(y) is J:
                return J(x.c - y.c, x.a - y.a, x.e - y.e)
            return J(x.c - y, x.a, x.e)

        def __rsub__(x, y):
            return J(y - x.c, -x.a, -x.e)

        def __mul__(x, y):
            if type(y) is not J:
                if x.a == Z and x.e == Z:
                    return J(x.c * y, Z, Z)
                if x.c == Z:
                    return J(Z, x.a * y, x.e * y)
                return J(x.c * y, x.a * y, x.e * y)
            xc, xa, xe = x
            yc, ya, ye = y
            if xc == Z:
                tx = xa if xe == Z else (xa + B * xe)
                if yc == Z:
                    ty = ya if ye == Z else (ya + B * ye)
                    return J(Z, Z, tx * ty)
                if ya == Z and ye == Z:
                    return J(Z, yc * xa, yc * xe)
                ty = ya if ye == Z else (ya + B * ye)
                return J(Z, yc * xa, yc * xe + tx * ty)
            if yc == Z:
                ty = ya if ye == Z else (ya + B * ye)
                if xa == Z and xe == Z:
                    return J(Z, xc * ya, xc * ye)
                tx = xa if xe == Z else (xa + B * xe)
                return J(Z, xc * ya, xc * ye + tx * ty)
            if xa == Z and xe == Z:
                return J(xc * yc, xc * ya, xc * ye)
            if ya == Z and ye == Z:
                return J(xc * yc, yc * xa, yc * xe)
            tx = xa if xe == Z else (xa + B * xe)
            ty = ya if ye == Z else (ya + B * ye)
            return J(xc * yc, xc * ya + yc * xa, xc * ye + yc * xe + tx * ty)

        __rmul__ = __mul__

        def div_int(x, n: int):
            return J(x.c.div_int(n), x.a.div_int(n), x.e.div_int(n))

        def __pow__(x, k):
            require(k == 2, "J power only supports k == 2")
            xc, xa, xe = x
            tx = xa if xe == Z else (xa + B * xe)
            if xc == Z:
                return J(Z, Z, tx ** 2)
            return J(xc ** 2, (xc * xa) * 2, (xc * xe) * 2 + (tx ** 2))

    zero, one, var = J(Z), J(ONE), J(Z, ONE)

    @cache
    def logj(x):
        v = x.value(B0)
        require(v.lo > 0, "logj domain must be strictly positive on B0")
        denom = (v ** 2) * 2
        tx = x.a if x.e == Z else (x.a + B * x.e)
        return J(lg(x.c), (x.a * iv) / x.c, iv * ((x.e / x.c) - (tx ** 2) / denom))

    @cache
    def h_center_data(xc):
        lg_ac = lg(abs(xc))
        hc = -2 * (xc ** 2) * lg_ac
        hp = -2 * xc * (2 * lg_ac + iv)
        h2 = -2 * lg_ac - three_iv
        return hc, hp, h2

    def hj_tuple(xc, xa, xe, hcd=None):
        t_v = xa if xe == Z else (xa + B * xe)
        if xc == Z:
            if t_v == Z:
                return Z, Z, Z
            require(lg_B is not None, "hj zero-center requires strictly positive B.lo")
            abs_tv = abs(t_v)
            if abs_tv.lo > 0:
                ent = h(t_v)
            else:
                z_hi = abs_tv.hi
                require(z_hi <= ctx.M // 2, "hj zero-center derivative exceeds 1/2")
                ent = I(0, h(I(z_hi, z_hi)).hi)
            return Z, Z, ent - 2 * (t_v ** 2) * lg_B
        hc, hp, h2 = h_center_data(xc) if hcd is None else hcd
        if xa == Z and xe == Z:
            return hc, Z, Z
        v0 = xc + B0 * t_v
        require(v0.lo > 0 or v0.hi < 0, "hj non-zero center crosses zero on B0")
        inv_v0 = (ONE / v0) if v0.lo > 0 else -(ONE / (-v0))
        t_v2 = t_v ** 2
        rem3 = -two_iv_div_3 * inv_v0 * B * (t_v2 * t_v)
        return hc, hp * xa, hp * xe + h2 * t_v2 + rem3

    def hj(x):
        hc, ha, he = hj_tuple(x.c, x.a, x.e)
        return J(hc, ha, he)

    def one_minus_x2_e(x):
        """Return exact pure-e components (v_e, lv_e) of 1 - x^2 and log_2(1 - x^2) for zero-center x."""
        if x == zero:
            return Z, Z
        require(x.c == Z, "one_minus_x2_e requires zero-center x")
        tx = x.a if x.e == Z else (x.a + B * x.e)
        ve = -(tx ** 2)
        v0 = ONE + B0 * (B0 * ve)
        require(v0.lo > 0, "logj domain must be strictly positive on B0")
        denom = (v0 ** 2) * 2
        lve = iv * (ve - ((B * ve) ** 2) / denom)
        return ve, lve

    def combine_1pe(e1, e2):
        """Exact pure-e product of (1 + e1*b^2) and (1 + e2*b^2)."""
        if e1 == Z:
            return e2
        if e2 == Z:
            return e1
        return e1 + e2 + (B * e1) * (B * e2)

    return J, B, B0, zero, one, var, logj, hj, h_center_data, hj_tuple, one_minus_x2_e, combine_1pe


def certify_unrolled_plain_bound(
    ctx: IntervalContext,
    geom: dict,
    C_iv,
    bases: list,
    depth: int,
    base_pen,
    target_pen,
    x_max,
):
    """Rigorously certify the 1-level-unrolled quadratic PlainBound for baseR(depth) on |x| <= x_max."""
    Z = ctx.Z
    ONE = ctx.ONE
    q = ctx.q
    L = geom["L"]
    D_all = geom["D_all"]
    signs = geom["signs"]
    d4_tbl = geom["d4_tbl"]

    prev_b = bases[depth - 1]
    cur_b = bases[depth]
    m_prev = prev_b["m"]
    m_cur = cur_b["m"]
    fr_prev = prev_b["fr"]
    fr_cur = cur_b["fr"]

    J, B, B0, zero, one, var, logj, hj, _, _, _, _ = make_jet_engine(ctx, Z, x_max)
    half = ctx.rat("1/2")
    lg_xmax = ctx.lg(x_max)
    require(lg_xmax.hi < 0, "unrolled plain bound requires x_max < 1")

    # Verify ALL four hypotheses of SelfDualMarked.eq4_bound (Du 2026 BaseEq.lean L318-323)
    # on baseR(depth - 1) before invoking plain_std(-x^2/30):
    eq4_xmax = ctx.rat("1/1000")
    require(base_pen == ctx.rat("1/30"), "base_pen must equal 1/30 for eq4_bound")
    require(x_max.hi < eq4_xmax.lo, "unrolled domain x_max must be strictly below 1/1000 for eq4_bound")
    require(
        ctx.rat("24/10000").hi <= m_prev.lo and m_prev.hi < ctx.ONE.lo,
        f"base({depth - 1}).m violates eq4_bound domain [24/10000, 1)",
    )
    require(
        (m_prev * (3 * ctx.iv + 2 * ctx.lg(ctx.exact(21)))).hi < base_pen.lo,
        f"base({depth - 1}) fails standard PlainBound precondition",
    )

    tbl_1var = []
    tbl_1var_int = {}
    for rep, mult, h0, _, _, entries in d4_tbl:
        c0 = Z
        c1 = Z
        l0_i, d0_i, l1_i, d1_i = 0, 0, 0, 0
        for (d0, dA, dC), (l_c, d_c, _, _, _) in entries:
            if dA != 0 or dC != 0:
                continue
            coef = (ctx.exact(l_c) + m_prev * d_c).div_int(256)
            if d0:
                c1 = c1 + coef
                l1_i += l_c
                d1_i += d_c
            else:
                c0 = c0 + coef
                l0_i += l_c
                d0_i += d_c
        tbl_1var.append((rep, mult, h0, c0, c1))
        tbl_1var_int[rep] = (mult, h0, l0_i, d0_i, l1_i, d1_i)

    # Exact integer proof of u_new(x) = p_prev * x, p0 = p_prev (hence u(x) = m_cur * x and mark = m_cur
    # identically as real numbers, so (1 - u^2) - (1 - x^2)*mark^2 == 1 - m_cur^2 with zero x-dependence):
    require(tbl_1var_int[0] == (1, 0, 0, 0, 57, 1), "rep=0 exact linear identity (57 + m_prev)/256 failed")
    require(tbl_1var_int[1] == (1, 1, 57, 1, 0, 0), "rep=1 exact constant identity (57 + m_prev)/256 failed")

    # Machine-check that sigma normalizes D_4 at the orbit-table level and flips (c0, c1) -> (sgn*c0, -sgn*c1)
    # on EVERY orbit of tbl_1var. Combined with signs[1][0] == -signs[4][0], this proves exact real evenness
    # priv_smooth(-x) == priv_smooth(x) and priv_sing(-x) == priv_sing(x) on [-x_max, x_max], hence exact
    # real derivative priv_smooth'(0) == 0 and valid transfer from [0, x_max] to [-x_max, x_max].
    sigma_perm = geom["sigma"]
    d4_perms = geom["d4_perms"]

    def perm_mask(s: int, p: list[int]) -> int:
        res = 0
        for i in range(9):
            if s & (1 << i):
                res |= 1 << p[i]
        return res

    mask_to_rep = {}
    for rep, _, _, _, _, _ in d4_tbl:
        for p in d4_perms:
            mask_to_rep[perm_mask(rep, p)] = rep
    require(len(mask_to_rep) == 512, "D_4 orbit map must cover all 512 masks")

    for rep, mult, h0, _, _ in tbl_1var:
        s_rep = perm_mask(rep, sigma_perm)
        rep2 = mask_to_rep[s_rep]
        mult2, h0_2, l0_2, d0_2, l1_2, d1_2 = tbl_1var_int[rep2]
        _, _, l0_1, d0_1, l1_1, d1_1 = tbl_1var_int[rep]
        require(mult2 == mult and h0_2 == h0, "sigma must preserve D_4 orbit size and h0")
        sgn = -1 if (rep.bit_count() % 2 == 0) else 1
        require(
            l0_2 == sgn * l0_1 and d0_2 == sgn * d0_1 and l1_2 == -sgn * l1_1 and d1_2 == -sgn * d1_1,
            "sigma evenness parity failed directly on tbl_1var integer coefficients",
        )

    def edge_1var(u_j, i: int):
        if i == 0:
            return J(q), J(ctx.exact(16))
        t = u_j * signs[i][0]
        Q = J(q) * (one + t)
        require(Q.value().lo > 0, "edge_1var probability Q must be strictly positive")
        e = ctx.exact(16) - (logj(one + t) + ((one + t) * logj(one + t) + (one - t) * logj(one - t)) * half)
        return Q, e

    def core_1var(u_j):
        """Evaluate 1-variable baseW core, splitting smooth c0 != 0 orbits (two-sided 2-jet)
        from singular c0 == 0, c1 != 0 orbits (pure lower bound via h(t*x)/x^2 >= h(t) - 2*t^2*log2(x_max)).
        """
        v0 = one - (u_j ** 2)
        lv0 = logj(v0)
        u_out = zero
        p0 = zero
        p1 = zero
        p4 = zero
        psi_smooth = zero
        sing_lb = 0
        for rep, mult, h0, c0, c1 in tbl_1var:
            if rep == 0:
                u_out = J(c0) + (u_j * c1 if c1 != Z else zero)
                continue
            if h0:
                require(c1 == Z, "h0 == 1 orbit must have c1 == 0")
                val = J(c0)
                if rep == 1:
                    p0 = val
                if c0 != Z:
                    psi_smooth = psi_smooth + (v0 * (hj(val) - (val ** 2) * lv0)) * mult
            else:
                val = J(c0) + (u_j * c1 if c1 != Z else zero)
                if rep == 2:
                    p1 = val
                elif rep == 16:
                    p4 = val
                if c0 != Z:
                    psi_smooth = psi_smooth + hj(val) * mult
                elif c1 != Z:
                    require(u_j.c == Z and u_j.e == Z, "singular orbit requires purely linear u_j")
                    t_val = u_j.a * c1
                    abs_tv = abs(t_val)
                    require(abs_tv.lo > 0 and (abs_tv * x_max).hi < ctx.M, "singular orbit coefficient out of (0, 1/x_max)")
                    term_lb = ctx.h(t_val) - 2 * (t_val ** 2) * lg_xmax
                    require(term_lb.lo > 0, "singular orbit entropy lower bound must be positive")
                    sing_lb += mult * term_lb.lo
        require(p0 != zero and p1 != zero and p4 != zero, "core_1var failed to locate pivotal orbits 1, 2, 16")
        mass = one - (u_out ** 2)
        piv_sum = p0 * v0 + (p1 * 4) + (p4 * 4)
        psi_s = mass * (logj(mass) + C_iv) - piv_sum * C_iv + psi_smooth
        return u_out, p0, psi_s, sing_lb

    plain_const = fr_prev - C_iv * (ONE - m_prev) - ctx.h(m_prev)
    one_m_prev2 = ONE - (m_prev ** 2)

    def plain_std(x_j, e_j):
        require(abs(x_j.value()).hi <= eq4_xmax.lo, "unrolled plain_std input exceeds 1/1000")
        return J(plain_const) - (x_j ** 2) * base_pen + e_j * one_m_prev2

    for ax_i in (1, 2, 3, 6):
        require(signs[ax_i][0] == signs[1][0], "axis signs[i][0] symmetry mismatch")
    for cn_i in (4, 5, 7, 8):
        require(signs[cn_i][0] == signs[4][0], "corner signs[i][0] symmetry mismatch")

    u = var
    psi_R_smooth = zero
    sing_R_lb = 0
    mark = one
    for _ in range(4):
        u_new, p0, psi_w_s, sing_w_lb = core_1var(u)
        require(p0.c.lo > 0 and p0.a == Z and p0.e == Z, "baseW p0 must be a strictly positive constant")
        q0, e0 = edge_1var(u, 0)
        q1, e1 = edge_1var(u, 1)
        q4, e4 = edge_1var(u, 4)
        psi_w_s = psi_w_s + q0 * plain_std(u, e0) + (q1 * plain_std(zero, e1)) * 4 + (q4 * plain_std(zero, e4)) * 4
        psi_R_smooth = psi_w_s + p0 * psi_R_smooth
        sing_R_lb = sing_w_lb + ((p0.c.lo * sing_R_lb) >> ctx.bits)
        mark = p0 * mark
        u = u_new

    require(u.c == Z and u.e == Z, "baseR(depth) chained mean must be purely linear in x")
    require(u.a.lo <= m_cur.hi and m_cur.lo <= u.a.hi, "baseR(depth) linear mean coeff mismatch with m_cur")
    require(mark.c.lo <= m_cur.hi and m_cur.lo <= mark.c.hi and mark.a == Z and mark.e == Z, "baseR(depth) mark mismatch")

    v_x = one - (var ** 2)
    g_u = one - (u ** 2)
    priv_smooth = psi_R_smooth - g_u * logj(g_u) - v_x * (hj(mark) - (mark ** 2) * logj(v_x)) - (g_u - v_x * mark) * C_iv
    priv_0 = fr_cur - C_iv * (ONE - m_cur) - ctx.h(m_cur)

    require(signs[1][0] == -signs[4][0], "axis/corner signs[i][0] must be exact negatives")
    require(priv_smooth.c.lo <= priv_0.hi and priv_0.lo <= priv_smooth.c.hi, "unrolled plain center mismatch with priv_0")
    require(
        priv_smooth.a.lo <= 0 <= priv_smooth.a.hi and abs(priv_smooth.a).hi < ctx.rat("1/1000000000000").lo,
        f"unrolled plain linear term must enclose 0 tightly, got {priv_smooth.a.fmt()}",
    )
    total_quad_lb = priv_smooth.e.lo + sing_R_lb
    quad_lb_only = ctx.I(total_quad_lb, total_quad_lb)
    require(
        total_quad_lb >= -target_pen.lo,
        f"unrolled plain bound failed for base({depth}): quad_lb={quad_lb_only.fmt(8)} < -{target_pen.fmt(8)}",
    )
    return quad_lb_only


def verify_certificate(cert: dict, mutations: dict | None = None, verbose: bool = True) -> dict:
    """Run full zero-float integer-interval verification of the C_71a certificate."""
    mut = mutations or {}
    if verbose:
        require(not mut, "certifying run must not carry any negative-control mutations")
    bits = cert["precision"]["bits"]
    terms = cert["precision"]["log_series_terms"]
    ctx = IntervalContext(bits, terms)
    require(ctx.q == ctx.ONE.div_int(256), "ctx.q must equal 1/256 exactly")

    C_str = mut.get("C", cert["C"])
    b_lo_str = mut.get("bottom", cert["invariant_interval"]["bottom"])
    b_mid_str = mut.get("middle", cert["invariant_interval"]["middle"])
    b_hi_str = mut.get("top", cert["invariant_interval"]["top"])
    A_str = mut.get("A_curv", cert["lyapunov"]["A_curv"])
    delta_str = mut.get("delta", cert["lyapunov"]["delta"])
    pen_base_str = mut.get("plain_base_penalty", cert["base_fixed_point"]["plain_base_penalty"])
    pen_tight_str = mut.get("plain_unrolled_penalty", cert["base_fixed_point"]["plain_unrolled_penalty"])
    xmax_str = cert["base_fixed_point"]["plain_domain_bound"]

    C_iv = ctx.rat(C_str)
    bottom = ctx.rat(b_lo_str)
    middle = ctx.rat(b_mid_str)
    top = ctx.rat(b_hi_str)
    A_curv = ctx.rat(A_str)
    delta = ctx.rat(delta_str)
    pen_base = ctx.rat(pen_base_str)
    pen_tight = ctx.rat(pen_tight_str)
    x_max = ctx.rat(xmax_str)

    require(bottom.lo > 0 and bottom.hi < middle.lo and middle.hi < top.lo, "invalid interval ordering")
    require(A_curv.lo >= 0, "Lyapunov curvature weight A_curv must be non-negative")
    require((delta - A_curv * top).lo > 0, "Lyapunov shift delta <= A_curv * top")

    # 1. Exhaustive AG(2,3) geometry + D_4 & G_72 orbit verification
    geom = build_ag23_geometry(corrupt_bit=mut.get("corrupt_ag23_bit"))
    L = geom["L"]
    D_all = geom["D_all"]
    signs = geom["signs"]
    d4_tbl = geom["d4_tbl"]
    g72_tbl = geom["g72_tbl"]

    # 2. Compute coupled balanced base tower base(0..17) (Vat2026 / Du2026 BaseEq.lean):
    # At x = 0, each AG(2,3) core with baseR(j-1) in all 9 disjoint gap edges has:
    #   p = (L[1] + m*D_all[1])/256 = (57 + m)/256
    #   edge conditioning sum = 9 * 16 / 256 = 144/256
    #   influence-C coeff = (256 - 9*57 - 9*m - 9*(1-m))/256 = -266/256
    #   fw = sum_s h(k_s) + 144/256 - (266/256)*C + (9/256)*(fr - h(m) - 16*m^2)
    #   m_next = p^4,  fr_next = (1 + p + p^2 + p^3)*fw  (4-step chain4).
    depth_A = cert["base_fixed_point"]["depth_A"]
    depth_F = cert["base_fixed_point"]["depth_F"]
    require(depth_A == 16 and depth_F == 17, "base depths must be 16 and 17")
    require(9 * 16 == 144 and 9 * 57 - 256 + 9 == 266, "base tower algebraic constants mismatch")

    bases = []
    m = ctx.Z
    fr = ctx.Z
    for _ in range(depth_F + 1):
        k_vec = [ctx.q * (l_c + m * d_c) for l_c, d_c in zip(L, D_all)]
        p = ctx.q * (57 + m)
        fw = (
            sum(map(ctx.h, k_vec), ctx.Z)
            + 144 * ctx.q
            - C_iv * (266 * ctx.q)
            + 9 * ctx.q * (fr - ctx.h(m) - 16 * (m ** 2))
        )
        bases.append({"m": m, "p": p, "fr": fr, "fw": fw, "k": tuple(k_vec)})
        m = p ** 4
        fr = (1 + p + (p ** 2) + (p ** 3)) * fw

    A_base = bases[depth_A]
    F_base = bases[depth_F]
    for d_chk in (depth_A - 1, depth_A, depth_F):
        mb = bases[d_chk]["m"]
        require(
            ctx.rat("24/10000").hi < mb.lo and mb.hi < ctx.rat("25/10000").lo,
            f"base({d_chk}).m out of (0.0024, 0.0025)",
        )
    require((A_base["p"] ** 4) == F_base["m"], "A.p^4 != F.m")

    # 3. Rigorously certify 1-level-unrolled PlainBound (pen_tight = 7/500) for base(16) and base(17)
    q16_lb = certify_unrolled_plain_bound(ctx, geom, C_iv, bases, depth_A, pen_base, pen_tight, x_max)
    q17_lb = certify_unrolled_plain_bound(ctx, geom, C_iv, bases, depth_F, pen_base, pen_tight, x_max)

    # 4. Verify explicit 19-variable finite monotone seed gate G_0
    b0_iv, inf_g0, psi_g0_lb, rho_g0_lb = verify_seed_gate(
        ctx, C_iv, bottom, top, A_curv, delta, cert["seed_gate"], corrupt_seed=mut.get("corrupt_seed", False)
    )

    # 5. Build 2-jet engine on B = [bottom, top] and precompute exact orbit tables
    J, B, B0, zero, one, var, logj, hj, h_center_data, hj_tuple, one_minus_x2_e, combine_1pe = make_jet_engine(
        ctx, bottom, top
    )
    Z = ctx.Z
    I = ctx.I
    ONE = ctx.ONE
    q = ctx.q
    exact = ctx.exact
    half = ctx.rat("1/2")
    axes = (1, 2, 3, 6)
    corners = (4, 5, 7, 8)

    # Precompute D_4 tables:
    # - full_tbl (for arbitrary x0, xA, xC with plain base)
    # - v0_plain_tbl (for xC=0, no corner gate, split into const + linear + pure-e entries!)
    # - v0_raw_tbl (for building a per-stage prefolded corner-gate table ONCE per stage!)
    def precomp_d4(m_iv):
        full_tbl = []
        v0_plain = []
        v0_raw = []
        for rep, mult, h0, nA, nC, entries in d4_tbl:
            e_full = []
            e_v0_p = []
            e_v0_r = []
            for (d0, dA, dC), (l_c, d_c, ec_c, dc_c, _) in entries:
                base_c = (exact(l_c) + m_iv * d_c).div_int(256) if (l_c or d_c) else Z
                if base_c != Z:
                    e_full.append((d0, dA, dC, base_c))
                if dC == 0:
                    if base_c != Z:
                        e_v0_p.append((d0, dA, base_c))
                    if base_c != Z or ec_c or dc_c:
                        e_v0_r.append((d0, dA, base_c, ec_c, dc_c))
            full_tbl.append((rep, mult, h0, nA, nC, tuple(e_full)))
            v0_plain.append((rep, mult, h0, nA, tuple(e_v0_p)))
            v0_raw.append((rep, mult, h0, nA, tuple(e_v0_r)))
        return tuple(full_tbl), tuple(v0_plain), tuple(v0_raw)

    d4_A_full, d4_A_v0_plain, _ = precomp_d4(A_base["m"])
    _, d4_F_v0_plain, d4_F_v0_raw = precomp_d4(F_base["m"])

    def prefold_cg_v0(zc_q, sh_q):
        """Fold a stage's fixed corner gate (zc_q, sh_q) into the 102-orbit D_4 table ONCE per stage.

        Exact affine folding: the 9 gap-edge gates act on pairwise disjoint gap edges {low_i, high_i}
        (keeping the composed core Boolean) with independent private inputs, so by linearity of
        expectation the core Fourier spectrum k[S] is strictly affine in (z_c, mark_c - m_F).
        """
        require(zc_q.c == Z and sh_q.c == Z, "prefold_cg_v0 requires zero-center zc_q and sh_q")
        tbl = []
        for rep, mult, h0, nA, entries in d4_F_v0_raw:
            e_folded = []
            for d0, dA, base_c, ec_c, dc_c in entries:
                # coef = base_c + zc_q * ec_c + sh_q * dc_c (note zc_q.c == Z and sh_q.c == Z!)
                cc = base_c
                ca = Z
                ce = Z
                if ec_c:
                    ca = ca + zc_q.a * ec_c
                    ce = ce + zc_q.e * ec_c
                if dc_c:
                    ca = ca + sh_q.a * dc_c
                    ce = ce + sh_q.e * dc_c
                coef_v = cc + B * (ca + B * ce)
                e_folded.append((d0, dA, cc, ca, ce, coef_v))
            tbl.append((rep, mult, h0, nA, tuple(e_folded)))
        return tuple(tbl)

    g72_A_tbl = []
    for rep, mult, sz, entries in g72_tbl:
        e_list = []
        for deg, (l_c, d_c, _) in entries:
            if l_c or d_c:
                e_list.append((deg, (exact(l_c) + A_base["m"] * d_c).div_int(256)))
        g72_A_tbl.append((rep, mult, sz, tuple(e_list)))
    g72_A_tbl = tuple(g72_A_tbl)

    plain_const_A = A_base["fr"] - C_iv * (ONE - A_base["m"]) - ctx.h(A_base["m"])
    one_mA2 = ONE - (A_base["m"] ** 2)
    plain_const_F = F_base["fr"] - C_iv * (ONE - F_base["m"]) - ctx.h(F_base["m"])
    one_mF2 = ONE - (F_base["m"] ** 2)

    def edge_term(tv):
        lp = logj(one + tv)
        lm = logj(one - tv)
        return lp + ((one + tv) * lp + (one - tv) * lm) * half

    def edge_d4(x0, xA, xC, i: int):
        factors = []
        for j_idx in range(9):
            if j_idx == i:
                continue
            xj = x0 if j_idx == 0 else (xA if j_idx in axes else xC)
            if xj == zero:
                continue
            factors.append(xj * signs[i][j_idx])
        Q = iprod((one + tv for tv in factors), J(q))
        e = exact(16) - sum((edge_term(tv) for tv in factors), zero)
        return Q, e

    def edge_g72(x):
        if x == zero:
            return J(q), J(exact(16))
        p_plus = one + x
        p_minus = one - x
        omx2 = one - (x ** 2)
        Q = J(q) * ((omx2 ** 2) ** 2)
        lp = logj(p_plus)
        lm = logj(p_minus)
        e = exact(16) - (lp + lm + p_plus * lp + p_minus * lm) * 4
        return Q, e

    def pow_1pe_list(ve, max_k: int):
        res = [Z]
        for _ in range(max_k):
            res.append(combine_1pe(res[-1], ve))
        return res

    def core_d4_full(tbl_full, x0, xA, xC):
        """Exact D_4 core for arbitrary zero-center (x0, xA, xC) with plain base table."""
        require(x0.c == Z and xA.c == Z and xC.c == Z, "core_d4_full requires zero-center inputs")
        has0 = x0 != zero
        hasA = xA != zero
        hasC = xC != zero
        t0 = (x0.a + B * x0.e) if has0 else Z
        tA = (xA.a + B * xA.e) if hasA else Z
        tC = (xC.a + B * xC.e) if hasC else Z
        tAp = [ONE, tA, tA ** 2, (tA ** 2) * tA, (tA ** 2) ** 2] if hasA else [ONE, Z, Z, Z, Z]
        tCp = [ONE, tC, tC ** 2, (tC ** 2) * tC, (tC ** 2) ** 2] if hasC else [ONE, Z, Z, Z, Z]
        Bp = [ONE, ONE, ONE, B, B ** 2, (B ** 2) * B, (B ** 2) ** 2, ((B ** 2) ** 2) * B, ((B ** 2) ** 2) * (B ** 2), ((B ** 2) ** 2) * ((B ** 2) * B)]

        v0_e, lv0_e = one_minus_x2_e(x0)
        vA_e, lvA_e = one_minus_x2_e(xA)
        vC_e, lvC_e = one_minus_x2_e(xC)
        vAp_e = pow_1pe_list(vA_e, 4) if hasA else [Z] * 5
        vCp_e = pow_1pe_list(vC_e, 4) if hasC else [Z] * 5

        u = zero
        p0 = zero
        p1 = zero
        p4 = zero
        psic = Z
        psia = Z
        psie = Z
        for rep, mult, h0, nA, nC, entries in tbl_full:
            vc = Z
            va = Z
            ve = Z
            for d0, dA, dC, base_c in entries:
                if d0 and not has0:
                    continue
                if dA and not hasA:
                    continue
                if dC and not hasC:
                    continue
                deg = d0 + dA + dC
                if deg == 0:
                    vc = vc + base_c
                elif deg == 1:
                    if d0:
                        va = va + base_c * x0.a
                        ve = ve + base_c * x0.e
                    elif dA:
                        va = va + base_c * xA.a
                        ve = ve + base_c * xA.e
                    else:
                        va = va + base_c * xC.a
                        ve = ve + base_c * xC.e
                else:
                    me = tAp[dA] if dC == 0 else (tCp[dC] if dA == 0 else tAp[dA] * tCp[dC])
                    if d0:
                        me = me * t0
                    if deg > 2:
                        me = me * Bp[deg]
                    ve = ve + base_c * me
            if rep == 0:
                u = J(vc, va, ve)
                continue
            if rep == 1:
                p0 = J(vc, va, ve)
            elif rep == 2:
                p1 = J(vc, va, ve)
            elif rep == 16:
                p4 = J(vc, va, ve)
            hc, ha, he = hj_tuple(vc, va, ve)
            tv_e = combine_1pe(v0_e if h0 else Z, combine_1pe(vAp_e[nA], vCp_e[nC]))
            ltv_e = (lv0_e if h0 else Z) + lvA_e * nA + lvC_e * nC
            de = he
            if ltv_e != Z:
                v_val = vc + B * (va + B * ve)
                de = de - (v_val ** 2) * ltv_e
            if tv_e != Z:
                d_val = hc + B * (ha + B * de)
                de = de + tv_e * d_val
            psic = psic + hc * mult
            psia = psia + ha * mult
            psie = psie + de * mult

        mass = one - (u ** 2)
        v0 = J(ONE, Z, v0_e)
        vA = J(ONE, Z, vA_e)
        vC = J(ONE, Z, vC_e)
        piv_sum = p0 * v0 + (p1 * vA) * 4 + (p4 * vC) * 4
        psi = mass * (logj(mass) + C_iv) - piv_sum * C_iv + J(psic, psia, psie)
        return u, p0, p1, p4, psi

    def build_stage_level(tbl_v0_plain, xA, cg):
        """Prefold a stage-level's fixed (xA, cg) ONCE across all 7-8 steps of the stage.

        Since x0 only appears to degree d0 in {0, 1}, every orbit rep reduces to an exact
        linear function val(x0) = (ac, aa, ae) + (bc, bt) * x0, with fixed center hc_data,
        fixed vA^nA pure-e factors, and fixed xA edge factors.
        """
        require(xA.c == Z, "build_stage_level requires zero-center xA")
        hasA = xA != zero
        tA = (xA.a + B * xA.e) if hasA else Z
        mA_e = [Z, Z, Z, Z, Z]
        if hasA:
            tA2 = tA ** 2
            mA_e[2] = tA2
            mA_e[3] = (tA2 * tA) * B
            mA_e[4] = (tA2 ** 2) * (B ** 2)
        vA_e, lvA_e = one_minus_x2_e(xA)
        vAp_e = pow_1pe_list(vA_e, 4) if hasA else [Z] * 5

        orbits = []
        if cg is None:
            for rep, mult, h0, nA, entries in tbl_v0_plain:
                ac = Z
                aa = Z
                ae = Z
                bc = Z
                bt = Z
                for d0, dA, base_c in entries:
                    if dA and not hasA:
                        continue
                    if d0 == 0:
                        if dA == 0:
                            ac = ac + base_c
                        elif dA == 1:
                            aa = aa + base_c * xA.a
                            ae = ae + base_c * xA.e
                        else:
                            ae = ae + base_c * mA_e[dA]
                    else:
                        if dA == 0:
                            bc = bc + base_c
                        elif dA == 1:
                            bt = bt + base_c * tA
                        else:
                            bt = bt + base_c * (mA_e[dA] * B)
                hcd = None if ac == Z else h_center_data(ac)
                orbits.append((rep, mult, h0, nA, ac, aa, ae, bc, bt, hcd, vAp_e[nA], lvA_e * nA))
        else:
            tbl_cg = cg[2]
            for rep, mult, h0, nA, entries in tbl_cg:
                ac = Z
                aa = Z
                ae = Z
                bc = Z
                bt = Z
                for d0, dA, cc, ca, ce, coef_v in entries:
                    if dA and not hasA:
                        continue
                    if d0 == 0:
                        if dA == 0:
                            ac = ac + cc
                            aa = aa + ca
                            ae = ae + ce
                        elif dA == 1:
                            if cc != Z:
                                aa = aa + cc * xA.a
                                ae = ae + cc * xA.e
                            if ca != Z or ce != Z:
                                ae = ae + (ca + B * ce) * tA
                        else:
                            ae = ae + coef_v * mA_e[dA]
                    else:
                        if dA == 0:
                            bc = bc + cc
                            if ca != Z or ce != Z:
                                bt = bt + (ca + B * ce)
                        elif dA == 1:
                            bt = bt + coef_v * tA
                        else:
                            bt = bt + coef_v * (mA_e[dA] * B)
                hcd = None if ac == Z else h_center_data(ac)
                orbits.append((rep, mult, h0, nA, ac, aa, ae, bc, bt, hcd, vAp_e[nA], lvA_e * nA))

        # Prefold edge_d4 factors that depend only on xA
        q0_fixed, e0_fixed = edge_d4(zero, xA, zero, 0)
        q1_ax, e1_ax = edge_d4(zero, xA, zero, 1)
        q4_ax, e4_ax = edge_d4(zero, xA, zero, 4)
        return (
            tuple(orbits),
            vA_e,
            lvA_e,
            vAp_e,
            q0_fixed,
            e0_fixed,
            q1_ax,
            e1_ax,
            q4_ax,
            e4_ax,
        )

    def eval_stage_level(lvl, x0):
        """Evaluate prefolded D_4 stage level at step input x0 (with x0.c == Z)."""
        orbits, vA_e, lvA_e, vAp_e, _, _, _, _, _, _ = lvl
        require(x0.c == Z, "eval_stage_level requires zero-center x0")
        has0 = x0 != zero
        x0a = x0.a
        x0e = x0.e
        t0 = (x0a + B * x0e) if has0 else Z
        v0_e, lv0_e = one_minus_x2_e(x0)
        tv1_e = [combine_1pe(v0_e, vAp_e[nA]) for nA in range(5)] if has0 else vAp_e
        ltv1_e = [lv0_e + lvA_e * nA for nA in range(5)] if has0 else [lvA_e * nA for nA in range(5)]

        u = zero
        p0 = zero
        p1 = zero
        p4 = zero
        psic = Z
        psia = Z
        psie = Z
        for rep, mult, h0, nA, ac, aa, ae, bc, bt, hcd, tvA_e, ltvA_e in orbits:
            va = aa
            ve = ae
            if has0:
                if bc != Z:
                    va = va + bc * x0a
                    ve = ve + bc * x0e
                if bt != Z:
                    ve = ve + bt * t0
            if rep == 0:
                u = J(ac, va, ve)
                continue
            if rep == 1:
                p0 = J(ac, va, ve)
            elif rep == 2:
                p1 = J(ac, va, ve)
            elif rep == 16:
                p4 = J(ac, va, ve)
            hc, ha, he = hj_tuple(ac, va, ve, hcd)
            if h0:
                tv_e = tv1_e[nA]
                ltv_e = ltv1_e[nA]
            else:
                tv_e = tvA_e
                ltv_e = ltvA_e
            de = he
            if ltv_e != Z:
                v_val = ac + B * (va + B * ve)
                de = de - (v_val ** 2) * ltv_e
            if tv_e != Z:
                d_val = hc + B * (ha + B * de)
                de = de + tv_e * d_val
            psic = psic + hc * mult
            psia = psia + ha * mult
            psie = psie + de * mult

        mass = one - (u ** 2)
        v0 = J(ONE, Z, v0_e)
        vA = J(ONE, Z, vA_e)
        piv_sum = p0 * v0 + (p1 * vA) * 4 + p4 * 4
        psi = mass * (logj(mass) + C_iv) - piv_sum * C_iv + J(psic, psia, psie)
        return u, p0, p1, p4, psi

    def eval_stage_edges(lvl, u):
        """Return (q0, e0, q1, e1, q4, e4) from stage-prefolded xA edge factors and step input u."""
        _, _, _, _, q0_f, e0_f, q1_ax, e1_ax, q4_ax, e4_ax = lvl
        if u == zero:
            return q0_f, e0_f, q1_ax, e1_ax, q4_ax, e4_ax
        p_plus = one + u
        p_minus = one - u
        lp = logj(p_plus)
        lm = logj(p_minus)
        sym = (p_plus * lp + p_minus * lm) * half
        et_pos = lp + sym
        et_neg = lm + sym
        if signs[1][0] == 1:
            q1 = q1_ax * p_plus
            e1 = e1_ax - et_pos
        else:
            q1 = q1_ax * p_minus
            e1 = e1_ax - et_neg
        if signs[4][0] == 1:
            q4 = q4_ax * p_plus
            e4 = e4_ax - et_pos
        else:
            q4 = q4_ax * p_minus
            e4 = e4_ax - et_neg
        return q0_f, e0_f, q1, e1, q4, e4

    def core_g72_baseA(x):
        """Fast exact G_72 core for expand9 with precomputed A_base coefficients."""
        require(x.c == Z, "core_g72_baseA requires zero-center input")
        hasx = x != zero
        tx = (x.a + B * x.e) if hasx else Z
        me = [Z] * 10
        if hasx:
            me[2] = tx ** 2
            cur = me[2]
            for d in range(3, 10):
                cur = (cur * tx) * B
                me[d] = cur
        vx_e, lvx_e = one_minus_x2_e(x)
        vxp_e = pow_1pe_list(vx_e, 9) if hasx else [Z] * 10

        u = zero
        p0 = zero
        psic = Z
        psia = Z
        psie = Z
        for rep, mult, sz, entries in g72_A_tbl:
            vc = Z
            va = Z
            ve = Z
            for deg, base_c in entries:
                if deg == 0:
                    vc = vc + base_c
                elif not hasx:
                    continue
                elif deg == 1:
                    va = va + base_c * x.a
                    ve = ve + base_c * x.e
                else:
                    ve = ve + base_c * me[deg]
            if rep == 0:
                u = J(vc, va, ve)
                continue
            if rep == 1:
                p0 = J(vc, va, ve)
            hc, ha, he = hj_tuple(vc, va, ve)
            tv_e = vxp_e[sz]
            ltv_e = lvx_e * sz
            de = he
            if ltv_e != Z:
                v_val = vc + B * (va + B * ve)
                de = de - (v_val ** 2) * ltv_e
            if tv_e != Z:
                d_val = hc + B * (ha + B * de)
                de = de + tv_e * d_val
            psic = psic + hc * mult
            psia = psia + ha * mult
            psie = psie + de * mult

        mass = one - (u ** 2)
        vx = J(ONE, Z, vx_e)
        psi = mass * (logj(mass) + C_iv) - ((p0 * vx) * 9) * C_iv + J(psic, psia, psie)
        return u, p0, psi

    def core_g72_joint(cD_q, cE_q, x):
        """Fast exact G_72 core for outer joint step with dynamic (mark/256, tv/256)."""
        require(x.c == Z and cE_q.c == Z, "core_g72_joint requires zero-center x and cE_q")
        hasx = x != zero
        tx = (x.a + B * x.e) if hasx else Z
        me = [Z] * 10
        if hasx:
            me[2] = tx ** 2
            cur = me[2]
            for d in range(3, 10):
                cur = (cur * tx) * B
                me[d] = cur
        vx_e, lvx_e = one_minus_x2_e(x)
        vxp_e = pow_1pe_list(vx_e, 9) if hasx else [Z] * 10
        cD_t = cD_q.a + B * cD_q.e
        cE_t = cE_q.a + B * cE_q.e
        cD_v = cD_q.c + B * cD_t
        cE_v = B * cE_t

        u = zero
        p0 = zero
        psic = Z
        psia = Z
        psie = Z
        for rep, mult, sz, entries in g72_tbl:
            vc = Z
            va = Z
            ve = Z
            for deg, (l_c, d_c, e_c) in entries:
                if deg and not hasx:
                    continue
                if deg == 0:
                    if l_c:
                        vc = vc + q * l_c
                    if d_c:
                        vc = vc + cD_q.c * d_c
                        va = va + cD_q.a * d_c
                        ve = ve + cD_q.e * d_c
                    if e_c:
                        va = va + cE_q.a * e_c
                        ve = ve + cE_q.e * e_c
                elif deg == 1:
                    cc = (q * l_c if l_c else Z) + (cD_q.c * d_c if d_c else Z)
                    if cc != Z:
                        va = va + cc * x.a
                        ve = ve + cc * x.e
                    ct = (cD_t * d_c if d_c else Z) + (cE_t * e_c if e_c else Z)
                    if ct != Z:
                        ve = ve + ct * tx
                else:
                    cv = (q * l_c if l_c else Z) + (cD_v * d_c if d_c else Z) + (cE_v * e_c if e_c else Z)
                    if cv != Z:
                        ve = ve + cv * me[deg]
            if rep == 0:
                u = J(vc, va, ve)
                continue
            if rep == 1:
                p0 = J(vc, va, ve)
            hc, ha, he = hj_tuple(vc, va, ve)
            tv_e = vxp_e[sz]
            ltv_e = lvx_e * sz
            de = he
            if ltv_e != Z:
                v_val = vc + B * (va + B * ve)
                de = de - (v_val ** 2) * ltv_e
            if tv_e != Z:
                d_val = hc + B * (ha + B * de)
                de = de + tv_e * d_val
            psic = psic + hc * mult
            psia = psia + ha * mult
            psie = psie + de * mult

        mass = one - (u ** 2)
        vx = J(ONE, Z, vx_e)
        psi = mass * (logj(mass) + C_iv) - ((p0 * vx) * 9) * C_iv + J(psic, psia, psie)
        return u, p0, psi

    # Cross-check ALL fast orbit/stage evaluators (D_4 full, D_4 plain stage-level, D_4 corner-gate
    # stage-level, G_72 baseA, G_72 dynamic joint, and stage-prefolded edges) against an independent
    # unreduced 512-entry Fourier evaluator!
    def eval_raw_512(k_vec_j, x_vec_j):
        f512 = list(k_vec_j)
        v512 = [one - (tv ** 2) for tv in x_vec_j]
        lv512 = [logj(tv) if tv != one else zero for tv in v512]
        w512 = [one] * 512
        lw512 = [zero] * 512
        for i, tv in enumerate(x_vec_j):
            if tv == zero:
                continue
            mask = 1 << i
            vi = v512[i]
            lvi = lv512[i]
            for s in range(512):
                if not (s & mask):
                    f512[s] = f512[s] + f512[s + mask] * tv
                    w512[s + mask] = w512[s] * vi
                    lw512[s + mask] = lw512[s] + lvi
        u512 = f512[0]
        p0_512 = f512[1]
        p1_512 = f512[2]
        p4_512 = f512[16]
        psi_sum = zero
        for s in range(1, 512):
            psi_sum = psi_sum + w512[s] * (hj(f512[s]) - (f512[s] ** 2) * lw512[s])
        mass = one - (u512 ** 2)
        piv_sum = sum((f512[1 << i] * v512[i] for i in range(9)), zero)
        psi512 = mass * (logj(mass) + C_iv) - piv_sum * C_iv + psi_sum
        return u512, p0_512, p1_512, p4_512, psi512

    def iv_overlap(j1, j2) -> bool:
        return (
            j1.c.lo <= j2.c.hi and j2.c.lo <= j1.c.hi
            and j1.a.lo <= j2.a.hi and j2.a.lo <= j1.a.hi
            and j1.e.lo <= j2.e.hi and j2.e.lo <= j1.e.hi
            and j1.value().lo <= j2.value().hi and j2.value().lo <= j1.value().hi
        )

    def cross_check_orbits():
        # (a) D_4 full on A_base with BOTH x0 = 0 and x0 != 0: check all 5 outputs (c, a, e, value) vs raw 512-entry core
        kA_ref = [J(A_base["k"][s]) for s in range(512)]
        for x0_t in (zero, var):
            u5, p0_5, p1_5, p4_5, psi5 = eval_raw_512(kA_ref, (x0_t, var, var, var, -var, -var, var, -var, -var))
            u_d4, p0_d4, p1_d4, p4_d4, psi_d4 = core_d4_full(d4_A_full, x0_t, var, -var)
            require(
                iv_overlap(u_d4, u5) and iv_overlap(p0_d4, p0_5) and iv_overlap(p1_d4, p1_5)
                and iv_overlap(p4_d4, p4_5) and iv_overlap(psi_d4, psi5),
                "D_4 full cross-check against raw 512-entry core failed",
            )
        # (a2) edge_g72 vs generic edge_d4(var, var, var, 0)
        qg_chk, eg_chk = edge_g72(var)
        qd_chk, ed_chk = edge_d4(var, var, var, 0)
        require(iv_overlap(qg_chk, qd_chk) and iv_overlap(eg_chk, ed_chk), "edge_g72 cross-check against edge_d4 failed")
        # (b) Stage-prefolded plain D_4 on F_base with (var, var, 0) + edges against raw 512-entry core
        kF_ref = [J(F_base["k"][s]) for s in range(512)]
        u5f, p0_5f, p1_5f, p4_5f, psi5f = eval_raw_512(kF_ref, (var, var, var, var, zero, zero, var, zero, zero))
        lvl_plain = build_stage_level(d4_F_v0_plain, var, None)
        u_lv, p0_lv, p1_lv, p4_lv, psi_lv = eval_stage_level(lvl_plain, var)
        require(
            iv_overlap(u_lv, u5f) and iv_overlap(p0_lv, p0_5f) and iv_overlap(p1_lv, p1_5f)
            and iv_overlap(p4_lv, p4_5f) and iv_overlap(psi_lv, psi5f),
            "stage-prefolded plain D_4 (F_base) cross-check against raw 512-entry core failed",
        )
        q0_s, e0_s, q1_s, e1_s, q4_s, e4_s = eval_stage_edges(lvl_plain, var)
        for q_a, e_a, idx in ((q0_s, e0_s, 0), (q1_s, e1_s, 1), (q4_s, e4_s, 4)):
            q_ref, e_ref = edge_d4(var, var, zero, idx)
            require(iv_overlap(q_a, q_ref) and iv_overlap(e_a, e_ref), f"stage-prefolded edge_d4({idx}) cross-check failed")
        # (c) Corner-gate prefolded D_4 on F_base with synthetic nontrivial (zc, shift_c) against raw 512-entry core
        zc_test = var * ctx.rat("1/2")
        sh_test = J(Z, ctx.rat("1/100"), ctx.rat("1/10"))
        tbl_cg_test = prefold_cg_v0(zc_test.div_int(256), sh_test.div_int(256))
        lvl_cg = build_stage_level(d4_F_v0_plain, var, (zc_test, J(F_base["m"]) + sh_test, tbl_cg_test, zero, zero))
        u_cg, p0_cg, p1_cg, p4_cg, psi_cg = eval_stage_level(lvl_cg, var)
        k_cg_512 = [
            J(F_base["k"][s]) + zc_test.div_int(256) * geom["Ec"][s] + sh_test.div_int(256) * geom["Dc"][s]
            for s in range(512)
        ]
        u5c, p0_5c, p1_5c, p4_5c, psi5c = eval_raw_512(k_cg_512, (var, var, var, var, zero, zero, var, zero, zero))
        require(
            iv_overlap(u_cg, u5c) and iv_overlap(p0_cg, p0_5c) and iv_overlap(p1_cg, p1_5c)
            and iv_overlap(p4_cg, p4_5c) and iv_overlap(psi_cg, psi5c),
            "stage-prefolded corner-gate D_4 cross-check against raw 512-entry core failed",
        )
        # (d) G_72 baseA evaluator against raw 512-entry core
        u_g, p_g, psi_g = core_g72_baseA(var)
        u5g, p0_5g, _, _, psi5g = eval_raw_512(kA_ref, (var,) * 9)
        require(
            iv_overlap(u_g, u5g) and iv_overlap(p_g, p0_5g) and iv_overlap(psi_g, psi5g),
            "G_72 baseA cross-check against raw 512-entry core failed",
        )
        # (e) G_72 dynamic joint evaluator (with nontrivial mark and tv) against raw 512-entry core
        mark_t = J(F_base["m"]) + sh_test
        tv_t = var * ctx.rat("1/3")
        u_gj, p_gj, psi_gj = core_g72_joint(mark_t.div_int(256), tv_t.div_int(256), var)
        k_gj_512 = [
            J(q * L[s]) + mark_t.div_int(256) * D_all[s] + tv_t.div_int(256) * geom["E_all"][s]
            for s in range(512)
        ]
        u5j, p0_5j, _, _, psi5j = eval_raw_512(k_gj_512, (var,) * 9)
        require(
            iv_overlap(u_gj, u5j) and iv_overlap(p_gj, p0_5j) and iv_overlap(psi_gj, psi5j),
            "G_72 dynamic joint cross-check against raw 512-entry core failed",
        )

    if not mut:
        cross_check_orbits()

    def plain_A(x_j, e_j):
        require(abs(x_j.value()).hi < x_max.lo, f"plain_A input |x| exceeds x_max: {abs(x_j.value()).fmt()}")
        return J(plain_const_A) - (x_j ** 2) * pen_tight + e_j * one_mA2

    def plain_F(x_j, e_j):
        require(abs(x_j.value()).hi < x_max.lo, f"plain_F input |x| exceeds x_max: {abs(x_j.value()).fmt()}")
        return J(plain_const_F) - (x_j ** 2) * pen_tight + e_j * one_mF2

    def private(z_j, a_j, psi_j, x_j, e_j):
        v = one - (x_j ** 2)
        g = one - (z_j ** 2)
        return psi_j - g * logj(g) - v * (hj(a_j) - (a_j ** 2) * logj(v)) - (g - v * a_j) * C_iv + (g - v * (a_j ** 2)) * e_j

    def simple_A(x0, xA, xC):
        u, p0, p1, p4, psi = core_d4_full(d4_A_full, x0, xA, xC)
        q0, e0 = edge_d4(x0, xA, xC, 0)
        q1, e1 = edge_d4(x0, xA, xC, 1)
        q4, e4 = edge_d4(x0, xA, xC, 4)
        psi = psi + q0 * plain_A(x0, e0) + (q1 * plain_A(xA, e1)) * 4 + (q4 * plain_A(xC, e4)) * 4
        return u, p0, p1, p4, psi

    class State(NamedTuple):
        u: object
        deriv: object
        psi: object

    def expand9(prev):
        u, p0, psi = core_g72_baseA(prev.u)
        tot = p0 * 9
        q0, e0 = edge_g72(prev.u)
        psi = psi + (q0 * plain_A(prev.u, e0)) * 9 + tot * prev.psi
        return State(u, tot * prev.deriv, psi)

    def make_corner_1lvl(stA, stC):
        xA = zero if stA is None else stA.u
        xC = zero if stC is None else stC.u
        require(xA.c == Z and xC.c == Z, "1-lvl corner gate inputs must be zero-centered")
        z_c, p0, p1, p4, psi_c = simple_A(zero, xA, xC)
        require(z_c.c == Z, "1-lvl corner gate output z_c must have exact zero center (L[0]=D_all[0]=0)")
        pA = A_base["p"]
        # Inner 3 levels of the 4-level corner-gate chain are unbiased baseW(16) blocks (with the biased
        # simple_A block outermost), giving psi_c + p0*(1 + pA + pA^2)*fwA and mark = p0*pA^3.
        psi_c = psi_c + p0 * (A_base["fw"] * (1 + pA + (pA ** 2)))
        dz_c = zero
        if stA is not None:
            psi_c = psi_c + (p1 * 4) * stA.psi
            dz_c = dz_c + (p1 * 4) * stA.deriv
        if stC is not None:
            psi_c = psi_c + (p4 * 4) * stC.psi
            dz_c = dz_c + (p4 * 4) * stC.deriv
        mark_c = p0 * (pA ** 3)
        require(
            p0.c.lo <= pA.hi and pA.lo <= p0.c.hi and mark_c.c.lo <= F_base["m"].hi and F_base["m"].lo <= mark_c.c.hi,
            "1-lvl corner gate degree-0 marked influence mismatch",
        )
        # Exact real identity at b=0: L[1]=57, D_all[1]=1 and x0=xA=xC=0 => p0(0)=pA => mark_c(0)=pA^4=m_F.
        shift_c = J(Z, mark_c.a, mark_c.e)
        tbl_cg = prefold_cg_v0(z_c.div_int(256), shift_c.div_int(256))
        return (z_c, mark_c, tbl_cg, psi_c, dz_c)

    def make_corner_4lvl(layers4):
        u = zero
        psi = zero
        mark = one
        du = zero
        for stA, stC in layers4:
            xA = zero if stA is None else stA.u
            xC = zero if stC is None else stC.u
            require(xA.c == Z and xC.c == Z, "4-lvl corner gate inputs must be zero-centered")
            u_new, p0, p1, p4, h_j = simple_A(u, xA, xC)
            require(u_new.c == Z, "4-lvl corner gate intermediate u must have exact zero center")
            psi = h_j + p0 * psi
            du = p0 * du
            if stA is not None:
                psi = psi + (p1 * 4) * stA.psi
                du = du + (p1 * 4) * stA.deriv
            if stC is not None:
                psi = psi + (p4 * 4) * stC.psi
                du = du + (p4 * 4) * stC.deriv
            mark = p0 * mark
            u = u_new
        require(
            mark.c.lo <= F_base["m"].hi and F_base["m"].lo <= mark.c.hi,
            "4-lvl corner gate degree-0 mark must enclose F_base.m",
        )
        # Exact real identity at b=0: all 4 layers have p0(0)=pA => mark(0)=pA^4=m_F identically.
        shift_c = J(Z, mark.a, mark.e)
        tbl_cg = prefold_cg_v0(u.div_int(256), shift_c.div_int(256))
        return (u, mark, tbl_cg, psi, du)

    def build_stage_levels(cg0, ax0, ax1, ax2, ax3, cg1=None, cg2=None):
        levels = []
        for ax_st, cg in ((ax0, cg0), (ax1, cg1), (ax2, cg2), (ax3, None)):
            xA = zero if ax_st is None else ax_st.u
            lvl = build_stage_level(d4_F_v0_plain, xA, cg)
            levels.append((ax_st, xA, cg, lvl))
        return tuple(levels)

    def joint(prev, stage_levels):
        x = prev.u
        u = x
        psi = zero
        mark = one
        du = zero
        # In each arm level of joint, the 9 outer AG(2,3) core inputs have means (u, xA..xA, 0..0):
        # the 4 corner core inputs are fresh unbiased variables (xC = 0), while cg (when present)
        # replaces baseR(17) INSIDE the 4 disjoint corner gap-edge slots with marked input xC = 0.
        # Hence edge conditioning probabilities (q0, q1, q4) and entropies (e0, e1, e4) depend only
        # on the core inputs (u, xA, 0), and private(z_c, mark_c, psi_c, zero, e4) takes x = 0.
        for ax_st, xA, cg, lvl in stage_levels:
            u_new, p0, p1, p4, h_j = eval_stage_level(lvl, u)
            psi = h_j + p0 * psi
            du = p0 * du
            if ax_st is not None:
                t_ax = p1 * 4
                psi = psi + t_ax * ax_st.psi
                du = du + t_ax * ax_st.deriv
            q0, e0, q1, e1, q4, e4 = eval_stage_edges(lvl, u)
            psi = psi + q0 * plain_F(u, e0) + (q1 * plain_F(xA, e1)) * 4
            if cg is not None:
                z_c, mark_c, _, psi_c, dz_c = cg
                psi = psi + (q4 * private(z_c, mark_c, psi_c, zero, e4)) * 4
                du = du + (q4 * dz_c) * 4
            else:
                psi = psi + (q4 * plain_F(zero, e4)) * 4
            mark = p0 * mark
            u = u_new
        tv = u - x * mark
        u_out, p0_out, psi_out = core_g72_joint(mark.div_int(256), tv.div_int(256), x)
        tot = p0_out * 9
        q0, e0 = edge_g72(x)
        psi_out = psi_out + (q0 * private(u, mark, psi, x, e0)) * 9 + tot * prev.psi
        du_out = tot * prev.deriv + (q0 * du) * 9
        return State(u_out, du_out, psi_out)

    # Execute the 12-stage schedule
    G = State(var, one, zero)
    S_ZERO = State(zero, zero, zero)
    T = []
    stages_cfg = cert["stage_schedule"]["stages"]
    inject_cg1_idx = mut.get("inject_cg1_final")

    for k, sc in enumerate(stages_cfg):
        prev = T[-1] if k > 0 else None
        e0 = None if sc["e0"] is None else prev[sc["e0"]]
        e1 = None if sc["e1"] is None else prev[sc["e1"]]
        e2 = None if sc["e2"] is None else prev[sc["e2"]]

        cg0_mode = sc["cg0_mode"]
        if cg0_mode == "init_G_0":
            cg0 = make_corner_1lvl(G, None)
        elif cg0_mode == "half_half_1lvl_prev8":
            qtr = prev[8]
            half_st = expand9(qtr)
            cg0 = make_corner_1lvl(half_st, half_st)
        elif cg0_mode == "cg0_5q_prev8":
            qtr = prev[8]
            half_st = expand9(qtr)
            cg0 = make_corner_4lvl(((prev[5], prev[5]), (prev[7], prev[7]), (qtr, qtr), (half_st, half_st)))
        elif cg0_mode == "cg0_5q_exp7":
            qtr = expand9(prev[7])
            half_st = expand9(qtr)
            cg0 = make_corner_4lvl(((prev[5], prev[5]), (prev[7], prev[7]), (qtr, qtr), (half_st, half_st)))
        else:
            raise VerificationError(f"Unknown cg0_mode: {cg0_mode}")

        cg2_mode = sc["cg2_mode"]
        if cg2_mode is None:
            cg2 = None
        elif cg2_mode == "cg2_d4":
            cg2 = make_corner_4lvl(((prev[1], prev[1]), (prev[2], prev[2]), (prev[3], prev[3]), (prev[4], prev[4])))
        else:
            raise VerificationError(f"Unknown cg2_mode: {cg2_mode}")

        cg1 = None
        if inject_cg1_idx is not None and k == len(stages_cfg) - 1:
            cg1 = make_corner_1lvl(prev[inject_cg1_idx], prev[inject_cg1_idx])

        stage_levels = build_stage_levels(cg0, G, e0, e1, e2, cg1=cg1, cg2=cg2)
        row = [S_ZERO]
        for _ in range(sc["steps"]):
            row.append(joint(row[-1], stage_levels))
        T.append(row)

    lb_cfg = cert["stage_schedule"]["low_branch"]
    hb_cfg = cert["stage_schedule"]["high_branch"]
    st_low = T[lb_cfg["stage"]][lb_cfg["step"]]
    for _ in range(lb_cfg["expand9_count"]):
        st_low = expand9(st_low)
    st_high = T[hb_cfg["stage"]][hb_cfg["step"]]
    for _ in range(hb_cfg["expand9_count"]):
        st_high = expand9(st_high)

    # 6. Verify balanced closing gate on B = [bottom, top]
    # Exact real balance E[F_closing] == 0 follows algebraically from AG(2,3) anti-automorphism sigma
    # (already exhaustively certified on w, L, D_all in build_ag23_geometry): sigma(0) = 0, sigma(axes) =
    # corners, w(sigma(~x)) = -w(x), and every baseR(16) block is self-dual, so feeding 0 at coord 0,
    # G (mean +b) at the 4 axes, and monotone dual G^*(x) = -G(-x) (mean -b) at the 4 corners satisfies
    # F_closing(sigma(~x)) = -F_closing(x) pointwise -> E[F_closing] = 0 identically as a real number.
    sigma_cl = geom["sigma"]
    require(
        sigma_cl[0] == 0 and {sigma_cl[i] for i in axes} == set(corners) and {sigma_cl[i] for i in corners} == set(axes),
        "closing gate sigma axis/corner swap check failed",
    )
    u_cl, _, p1_cl, p4_cl, psi_cl = simple_A(zero, var, -var)
    require(
        u_cl.c == Z and u_cl.a.lo <= 0 <= u_cl.a.hi and u_cl.value().lo <= 0 <= u_cl.value().hi,
        "closing gate mean enclosure must contain 0",
    )
    require(p1_cl.value().lo > 0 and p4_cl.value().lo > 0, "closing gate pivotal probabilities must be strictly positive")
    closing_val = psi_cl.value()
    require(closing_val.lo > 0, f"closing gate Psi <= 0: {closing_val.fmt()}")

    # 7. Check Lyapunov invariance, concavity, curvature, and strict per-round drift on BOTH branches
    def check_branch(branch_name: str, st, l_iv, r_iv):
        u, w_jet, g = st
        require(
            l_iv.lo >= bottom.lo and r_iv.hi <= top.hi and l_iv.hi <= r_iv.lo,
            f"{branch_name} sub-interval [l, r] not contained in [bottom, top]",
        )
        B_sub = I(l_iv.lo, r_iv.hi)
        require(u.c == Z, f"{branch_name} output mean constant term must be 0")
        a = u.a + B_sub * u.e
        require(a.lo > 0, f"{branch_name} M/b must be positive")
        m_lo = l_iv * a
        m_hi = r_iv * a
        require(
            m_lo.lo >= bottom.hi and m_hi.hi <= top.lo,
            f"{branch_name} fails invariance: M(l)={m_lo.fmt()}, M(r)={m_hi.fmt()}",
        )
        require(
            w_jet.c.lo <= u.a.hi and u.a.lo <= w_jet.c.hi,
            f"{branch_name} derivative intercept W(0) does not overlap M'(0)",
        )
        diff_aw = (u.a - w_jet.c) + B_sub * (u.e - w_jet.a - B_sub * w_jet.e)
        require(diff_aw.lo >= 0, f"{branch_name} fails concavity a(b) - W(b) >= 0: diff={diff_aw.fmt()}")
        one_minus_ratio = I(0, (diff_aw / a).hi)
        ratio_lb = ONE - one_minus_ratio
        require(ratio_lb.lo >= ctx.rat("9999/10000").hi, f"{branch_name} derivative ratio below 0.9999: {ratio_lb.fmt()}")

        k_curv = g.e + A_curv * a * (a - 1)
        require(k_curv.hi < 0, f"{branch_name} curvature k >= 0: {k_curv.fmt()}")

        e_l = g.c + l_iv * (g.a + l_iv * k_curv)
        e_r = g.c + r_iv * (g.a + r_iv * k_curv)
        min_e = I(min(e_l.lo, e_r.lo), min(e_l.hi, e_r.hi))
        require(min_e.lo > 0, f"{branch_name} endpoint quadratic lower bound <= 0: {min_e.fmt()}")

        drift = (min_e / m_hi) - one_minus_ratio * (delta - A_curv * l_iv)
        require(drift.lo > 0, f"{branch_name} Lyapunov drift <= 0: {drift.fmt()}")

        return {
            "branch": branch_name,
            "M_over_b": a,
            "diff_aw": diff_aw,
            "one_minus_ratio": one_minus_ratio,
            "k_curv": k_curv,
            "min_e": min_e,
            "drift": drift,
        }

    res_lo = check_branch("low", st_low, bottom, middle)
    res_hi = check_branch("high", st_high, middle, top)
    require(bottom.lo < middle.lo and middle.hi < top.hi, "branches [bottom, middle] U [middle, top] must cover [bottom, top]")

    min_drift_lo = min(res_lo["drift"].lo, res_hi["drift"].lo)
    require(min_drift_lo > 0, "global minimum drift must be strictly positive")
    max_rounds = ceil_div(-rho_g0_lb.lo, min_drift_lo) if rho_g0_lb.lo < 0 else 0

    if verbose:
        print(f"Target bound       : C_71 >= C_mon > {C_str} (= {cert['C_decimal']})")
        print(f"Precision          : {bits}-bit outward-rounded integer intervals ({terms} log terms)")
        print(f"Unrolled PlainBound: base(16) quad_lb={q16_lb.fmt(8)}, base(17) quad_lb={q17_lb.fmt(8)} >= -{pen_tight_str}")
        print(f"Invariant interval : [{b_lo_str}, {b_hi_str}], split at {b_mid_str}")
        print(f"Lyapunov params    : A = {A_str}, delta = {delta_str}, delta - A*top = {(delta - A_curv * top).fmt(12)}")
        print(f"Seed G_0 (19 vars) : mean = {cert['seed_gate']['expected_mean']}, I(G_0) = {inf_g0}, rho_lb = {rho_g0_lb.fmt(6)}")
        for r in (res_lo, res_hi):
            print(
                f"Branch {r['branch']:4s}        : M/b={r['M_over_b'].fmt(9)}, "
                f"a-W={r['diff_aw'].fmt(10)}, drift={r['drift'].fmt(10)}"
            )
        print(f"Closing gate Psi   : {closing_val.fmt(12)} (exact balance via AG(2,3) anti-automorphism)")
        print(f"Certified rounds N : <= {max_rounds:,}")

    return {
        "C": C_str,
        "low": res_lo,
        "high": res_hi,
        "closing": closing_val,
        "max_rounds": max_rounds,
    }


def verify_ast_hygiene(script_path: Path) -> None:
    """Self-audit AST for zero float/complex literals, zero banned imports, zero raw int '/', zero assert."""
    banned_mods = frozenset({"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics", "random"})
    banned_calls = frozenset({"float", "complex", "round", "N"})

    def is_int_lit(node) -> bool:
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return True
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
            return is_int_lit(node.operand)
        return False

    tree = ast.parse(script_path.read_text(encoding="utf-8"), filename=str(script_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError(f"AST hygiene violation: assert statement at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise VerificationError(f"AST hygiene violation: float/complex literal at line {node.lineno}")
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".", 1)[0] in banned_mods:
                    raise VerificationError(f"AST hygiene violation: banned import {al.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".", 1)[0] in banned_mods:
                raise VerificationError(f"AST hygiene violation: banned import {node.module} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in banned_calls:
            raise VerificationError(f"AST hygiene violation: banned call {node.func.id}() at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if is_int_lit(node.left) or is_int_lit(node.right):
                raise VerificationError(f"AST hygiene violation: raw '/' with int literal at line {node.lineno}")


def reject_json_float(token: str):
    raise VerificationError(f"JSON float/non-finite literal forbidden: {token}")


def run_negative_controls(cert: dict) -> int:
    """Run 12 planted-error negative controls; every control MUST trigger its exact target check."""
    controls = [
        ("NC-1 inflated target C (+2e-13)", {"C": "65218511676899/10000000000000"}, "endpoint quadratic lower bound <= 0"),
        ("NC-2 broken invariance split", {"middle": "4475/10000000", "top": "448/1000000"}, "fails invariance"),
        ("NC-3 zero curvature weight A", {"A_curv": "0"}, "endpoint quadratic lower bound <= 0"),
        ("NC-4 over-tightened unrolled PlainBound", {"plain_unrolled_penalty": "1/100"}, "unrolled plain bound failed"),
        ("NC-5 corrupted AG(2,3) truth table", {"corrupt_ag23_bit": 0}, "AG(2,3) value split"),
        ("NC-6 plain() domain violation", {"top": "1/1000", "delta": "1/100"}, "exceeds x_max"),
        ("NC-7 seed mean outside invariant interval", {"bottom": "4465/10000000", "middle": "447/1000000", "top": "449/1000000", "delta": "24/10000"}, "seed mean b_0 outside invariant interval"),
        ("NC-8 insufficient Lyapunov shift delta", {"delta": "23/10000"}, "Lyapunov shift delta <= A_curv * top"),
        ("NC-9 corrupted 7-var seed inner gate h", {"corrupt_seed": True}, "seed inner function h violates monotonicity"),
        ("NC-10 concavity violation (excess cg1=7)", {"inject_cg1_final": 7, "top": "455/1000000", "delta": "25/10000"}, "fails concavity"),
        ("NC-11 negative curvature weight A", {"A_curv": "-1"}, "A_curv must be non-negative"),
    ]
    passed = 0
    for name, mut, expected_substr in controls:
        try:
            verify_certificate(cert, mutations=mut, verbose=False)
        except VerificationError as exc:
            msg = str(exc)
            require(
                expected_substr in msg,
                f"Negative control {name} failed for wrong reason: expected '{expected_substr}', got '{msg}'",
            )
            passed += 1
            print(f"  [PASS] {name:44s} -> rejected ({msg})")
        else:
            raise VerificationError(f"Negative control FAILED to reject: {name}")

    # NC-12: JSON float literal must be rejected by strict loader
    try:
        json.loads('{"C": 6.5218511676897}', parse_float=reject_json_float, parse_constant=reject_json_float)
    except VerificationError as exc:
        msg = str(exc)
        require("JSON float/non-finite literal forbidden" in msg, f"NC-12 wrong error: {msg}")
        passed += 1
        print(f"  [PASS] {'NC-12 JSON float literal rejected':44s} -> rejected ({msg})")
    else:
        raise VerificationError("Negative control FAILED to reject: NC-12 JSON float")
    return passed


def main() -> int:
    t0_ns = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    script_path = Path(__file__).resolve()
    cert_path = here / "certificate.json"

    print("=== Step 1: AST Zero-Float & Zero-Assert Hygiene Gate ===")
    verify_ast_hygiene(script_path)
    print("  [PASS] Zero float/complex literals, zero banned imports, zero raw int '/', zero assert.")

    print("\n=== Step 2: Main Certificate Verification ===")
    cert = json.loads(
        cert_path.read_text(encoding="utf-8"),
        parse_float=reject_json_float,
        parse_constant=reject_json_float,
    )
    verify_certificate(cert, verbose=True)

    print("\n=== Step 3: Planted-Error Negative Controls (12/12) ===")
    nc_passed = run_negative_controls(cert)
    require(nc_passed == 12, f"Expected 12/12 negative controls, got {nc_passed}")

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    print(f"\nALL CHECKS PASSED (NC: {nc_passed}/12, runtime: {elapsed_ms} ms)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
