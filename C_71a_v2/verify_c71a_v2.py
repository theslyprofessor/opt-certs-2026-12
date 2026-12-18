"""Zero-float pure-stdlib integer-interval verifier for C_71a (FEI lower bound).

Certifies C_71 >= C_mon > 65218511676824 / 10^13 = 6.5218511676824 via a
bottom-state multi-scale positive-bias round architecture on the 9-variable
AG(2,3) core, using 224-bit outward-rounded integer interval arithmetic.

Properties:
- Pure Python 3.10+ standard library only.
- Zero float literals and zero float() calls anywhere in the AST.
- Zero assert statements anywhere in the AST.
- Runs cleanly under `python3 -W error verify_c71a_v2.py`.
- Includes 8/8 planted-error negative controls.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod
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

        class I(NamedTuple):
            lo: int
            hi: int

            def __neg__(self):
                return I(-self.hi, -self.lo)

            def __add__(self, other):
                if isinstance(other, int):
                    other = I(other * M, other * M)
                if not isinstance(other, I):
                    return NotImplemented
                return I(self.lo + other.lo, self.hi + other.hi)

            __radd__ = __add__

            def __sub__(self, other):
                return self + (-other)

            def __rsub__(self, other):
                return -self + other

            def __mul__(self, other):
                if isinstance(other, int):
                    a, b = self.lo * other, self.hi * other
                    return I(min(a, b), max(a, b))
                if not isinstance(other, I):
                    return NotImplemented
                a, b = self
                c, d = other
                t = (a * c, a * d, b * c, b * d)
                return I(min(t) // M, ceil_div(max(t), M))

            __rmul__ = __mul__

            def __truediv__(self, other):
                if isinstance(other, int):
                    require(other > 0, "interval int division requires positive divisor")
                    return I(self.lo // other, ceil_div(self.hi, other))
                require(other.lo > 0, "interval division requires strictly positive divisor")
                return self * I(M * M // other.hi, ceil_div(M * M, other.lo))

            def __rtruediv__(self, other):
                return I(other * M, other * M) / self

            def __abs__(self):
                return I(max(0, self.lo, -self.hi), max(-self.lo, self.hi))

            def __pow__(self, k):
                require(k >= 1, "interval power requires k >= 1")
                if k == 1:
                    return self
                if k % 2:
                    return self * (self ** (k - 1))
                a, b = abs(self ** (k // 2))
                return I(a * a // M, ceil_div(b * b, M))

            def fmt(self, digits: int = 15) -> str:
                scale = 10 ** digits

                def dec(n: int) -> str:
                    sign = "-" if n < 0 else ""
                    an = abs(n)
                    return f"{sign}{an // scale}.{str(an % scale).zfill(digits)}"

                return "[" + dec(self.lo * scale // M) + ", " + dec(ceil_div(self.hi * scale, M)) + "]"

        self.I = I
        self.Z = I(0, 0)
        self.ONE = I(M, M)
        self.q = self.exact(1) / 256
        self.ln2 = self.ln_unit(2, 1)
        self.iv = self.ONE / self.ln2

        @cache
        def log_at(n: int):
            require(n > 0, "log_at requires positive integer")
            t = n.bit_length() - 1
            return self.ln_unit(n, 1 << t) / self.ln2 + (t - bits)

        self._log_at = log_at

    def exact(self, n: int):
        return self.I(n * self.M, n * self.M)

    def rat(self, s: str):
        f = Fraction(s)
        return self.exact(f.numerator) / f.denominator

    def ln_unit(self, a: int, b: int):
        require(0 < b <= a <= 2 * b, "ln_unit requires 0 < b <= a <= 2*b")
        u, v = a - b, a + b
        x = self.M * u // v
        w = 0
        for j in range(self.terms):
            w += 2 * x // (2 * j + 1)
            x = x * (u * u) // (v * v)
        return self.I(w, w + 4 * self.terms + 1)

    def lg(self, x):
        require(x.lo > 0, "lg requires strictly positive interval")
        return self.I(self._log_at(x.lo).lo, self._log_at(x.hi).hi)

    def h(self, x):
        if x == self.Z:
            return self.Z
        return -2 * (x ** 2) * self.lg(abs(x))


def build_ag23_geometry(corrupt_bit: int | None = None):
    """Build and exhaustively certify the 9-variable AG(2,3) 2-vs-2 line partition core."""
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
    # Verify monotonicity of the partial core w on all 9*256 directed cube edges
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

    # Exact integer Walsh-Hadamard transform of w
    wht = list(w)
    for i in range(9):
        k = 1 << i
        for s in range(512):
            if not (s & k):
                a, b = wht[s], wht[s + k]
                wht[s], wht[s + k] = a + b, b - a
    require(all(x % 2 == 0 for x in wht), "WHT coefficients must be even")
    require(all(wht[1 << j] == 114 for j in range(9)), "degree-1 WHT coefficients must equal 114")

    # Exhaustively verify the AG(2,3) anti-automorphism sigma: (r, c) -> ((r+c)%3, (r-c)%3)
    # fixing 0, mapping axes {1,2,3,6} <-> corners {4,5,7,8}, and satisfying w(sigma(~x)) == -w(x),
    # which proves exact balance E[F_closing] = 0 for the balanced closing gate.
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

    return [x // 2 for x in wht], signs


def build_shapes(signs, cells):
    def char(i: int, s: int) -> int:
        return prod(signs[i][j] for j in range(9) if j != i and (s & (1 << j)))

    E = [sum(char(i, s) for i in cells if not (s & (1 << i))) for s in range(512)]
    D = [sum(char(i, s) for i in cells if (s & (1 << i))) for s in range(512)]
    return E, D


def verify_seed_gate(ctx: IntervalContext, C_iv, bottom, top, A_curv, delta, seed_cfg: dict, corrupt_h_ones: bool = False):
    """Exhaustively verify the 5-variable monotone core h of G_0 and bound rho(G_0)."""
    and_len = seed_cfg["and_chain_len"]
    require(and_len == 14, "seed and_chain_len must be 14")
    # h(u1, u2, u3, u4, u5) = u1 OR u2 OR u3 OR (u4 AND u5) on {0,1}^5 -> {-1, +1}
    h_tt = [
        1 if ((x & 1) or (x & 2) or (x & 4) or ((x & 24) == 24)) else -1
        for x in range(32)
    ]
    if corrupt_h_ones:
        # Flip one +1 entry (u1=1, rest 0) to -1 so h has 28 ones instead of 29
        h_tt[1] = -1

    # Check monotonicity of h exhaustively on {0,1}^5
    for x in range(32):
        for i in range(5):
            if not (x & (1 << i)):
                require(h_tt[x] <= h_tt[x | (1 << i)], "seed inner function h is not monotone")

    ones = sum(1 for v in h_tt if v == 1)
    require(ones == seed_cfg["expected_h_ones"], f"seed h ones mismatch: got {ones}")

    # Exact total influence of h on {0,1}^5
    inf_h_num = 0
    for x in range(32):
        for i in range(5):
            if not (x & (1 << i)) and h_tt[x] != h_tt[x | (1 << i)]:
                inf_h_num += 1
    # Each pivotal edge has probability 1/16 in {0,1}^5
    inf_h = Fraction(inf_h_num, 16)
    require(inf_h == Fraction(11, 16), f"seed I(h) mismatch: {inf_h}")

    # Exact mean and total influence of G_0 = z OR (y_1 AND ... AND y_14 AND h(u_1..u_5))
    # Pr[G_0 = 1] = 1/2 + (1/2) * 2^-14 * (ones / 32) = 1/2 + ones / 2^21
    # E[G_0] = 2 * Pr[G_0 = 1] - 1 = ones / 2^20
    mean_g0 = Fraction(ones, 1 << (and_len + 6))
    require(mean_g0 == Fraction(seed_cfg["expected_mean"]), f"seed mean mismatch: {mean_g0}")

    # Influence of z: 1 - (ones / 2^19)
    # Influence of each y_j (14 of them): (1/2) * 2^-13 * (ones / 32) = ones / 2^19
    # Influence of h vars: (1/2) * 2^-14 * inf_h
    inf_g0 = (1 - Fraction(ones, 1 << (and_len + 5))) + and_len * Fraction(ones, 1 << (and_len + 5)) + Fraction(1, 1 << (and_len + 1)) * inf_h
    require(inf_g0 == Fraction(seed_cfg["expected_influence"]), f"seed influence mismatch: {inf_g0}")

    b0 = ctx.rat(str(mean_g0))
    require(b0.lo >= bottom.hi and b0.hi <= top.lo, "seed mean b_0 outside invariant interval [bottom, top]")

    # Rigorous lower bound on Psi(G_0) = H(G_0) - eta(b_0) - C*(I(G_0) - 1 + b_0^2), using H(G_0) >= 0
    one_minus_b02 = ctx.ONE - (b0 ** 2)
    eta_b0 = ctx.h(b0) - one_minus_b02 * ctx.lg(one_minus_b02)
    inf_excess = ctx.rat(str(inf_g0 - 1)) + (b0 ** 2)
    psi_g0_lb = -eta_b0 - C_iv * inf_excess
    rho_g0_lb = psi_g0_lb / b0 + A_curv * b0 - delta
    return b0, inf_g0, psi_g0_lb, rho_g0_lb


def verify_certificate(cert: dict, mutations: dict | None = None, verbose: bool = True) -> dict:
    """Run full zero-float integer-interval verification of the C_71a certificate."""
    mut = mutations or {}
    bits = cert["precision"]["bits"]
    terms = cert["precision"]["log_series_terms"]
    ctx = IntervalContext(bits, terms)

    C_str = mut.get("C", cert["C"])
    b_lo_str = mut.get("bottom", cert["invariant_interval"]["bottom"])
    b_mid_str = mut.get("middle", cert["invariant_interval"]["middle"])
    b_hi_str = mut.get("top", cert["invariant_interval"]["top"])
    A_str = mut.get("A_curv", cert["lyapunov"]["A_curv"])
    delta_str = mut.get("delta", cert["lyapunov"]["delta"])

    C = ctx.rat(C_str)
    bottom = ctx.rat(b_lo_str)
    middle = ctx.rat(b_mid_str)
    top = ctx.rat(b_hi_str)
    A_curv = ctx.rat(A_str)
    delta = ctx.rat(delta_str)

    require(bottom.lo > 0 and bottom.hi < middle.lo and middle.hi < top.lo, "invalid interval ordering")
    # Ensure rho(G) >= 0 => Psi(G)/b >= delta - A_curv * top > 0
    require((delta - A_curv * top).lo > 0, "Lyapunov shift delta <= A_curv * top")

    # 1. Exhaustive AG(2,3) geometry check
    L, signs = build_ag23_geometry(corrupt_bit=mut.get("corrupt_ag23_bit"))
    axes = (1, 2, 3, 6)
    corners = (4, 5, 7, 8)
    E, D = build_shapes(signs, range(9))
    Ec, Dc = build_shapes(signs, corners)

    # 2. Check plain() quadratic remainder precondition: 30 * 0.0025 * (3*iv + 2*lg(21)) < 1
    require(
        (ctx.rat("1/400") * (3 * ctx.iv + 2 * ctx.lg(ctx.exact(21))) * 30).hi < ctx.M,
        "plain() quadratic remainder precondition failed",
    )

    # 3. Verify explicit finite monotone seed G_0
    b0_iv, inf_g0, psi_g0_lb, rho_g0_lb = verify_seed_gate(
        ctx, C, bottom, top, A_curv, delta, cert["seed_gate"], corrupt_h_ones=mut.get("corrupt_seed", False)
    )

    # 4. Verify base fixed-point gates A = base(16), F = base(17)
    depth_A = cert["base_fixed_point"]["depth_A"]
    depth_F = cert["base_fixed_point"]["depth_F"]
    arch = cert["round_architecture"]
    n_up = arch["n_up_expand9"]
    cg_level = arch["corner_gate_level"]
    n_joints = arch["n_joints_total"]
    lo_ax2_tail = mut.get("low_branch_ax2_tail_joints", arch["low_branch_ax2_tail_joints"])
    hi_ax2_tail = mut.get("high_branch_ax2_tail_joints", arch["high_branch_ax2_tail_joints"])
    post_arity = arch["post_expand_arity"]

    Z = ctx.Z
    I = ctx.I
    q = ctx.q
    iv = ctx.iv
    exact = ctx.exact
    rat = ctx.rat
    lg = ctx.lg
    h = ctx.h

    def eval_branch(branch_name: str, l_iv, r_iv, ax2_tail: int):
        B = I(l_iv.lo, r_iv.hi)
        B0 = I(0, r_iv.hi)

        class J(NamedTuple):
            c: object
            a: object = Z
            e: object = Z

            def value(self, b=B):
                return self.c + b * (self.a + b * self.e)

            def __add__(x, y):
                if isinstance(y, J):
                    return J(x.c + y.c, x.a + y.a, x.e + y.e)
                return J(x.c + y, x.a, x.e)

            __radd__ = __add__

            def __neg__(x):
                return J(-x.c, -x.a, -x.e)

            def __sub__(x, y):
                return x + (-y)

            def __rsub__(x, y):
                return -x + y

            def __mul__(x, y):
                if not isinstance(y, J):
                    return J(x.c * y, x.a * y, x.e * y)
                return J(
                    x.c * y.c,
                    x.c * y.a + y.c * x.a,
                    x.c * y.e + y.c * x.e + (x.a + B * x.e) * (y.a + B * y.e),
                )

            __rmul__ = __mul__

            def __pow__(x, k):
                require(k == 2, "J power only supports k == 2")
                return J(x.c ** 2, 2 * x.c * x.a, 2 * x.c * x.e + (x.a + B * x.e) ** 2)

        zero, one, var = J(Z), J(exact(1)), J(Z, exact(1))

        @cache
        def logj(x):
            v = x.value(B0)
            require(v.lo > 0, "logj domain must be strictly positive on B0")
            return J(lg(x.c), x.a * iv / x.c, iv * (x.e / x.c - (x.a + B * x.e) ** 2 / (2 * (v ** 2))))

        @cache
        def hj(x):
            t_v = x.a + B * x.e
            if x.c == Z:
                if abs(t_v).lo > 0:
                    ent = h(t_v)
                else:
                    z_hi = abs(t_v).hi
                    require(z_hi <= ctx.M // 2, "hj zero-center derivative exceeds 1/2")
                    ent = I(0, h(I(z_hi, z_hi)).hi)
                return J(Z, Z, ent - 2 * (t_v ** 2) * lg(B))
            # Exact 3rd-order Lagrange Taylor remainder for h(y) = -y^2 log2(y^2):
            # h'''(y) = -4 / (y ln 2), so (1/6) h'''(xi) = -2 iv / (3 xi).
            hp = -2 * x.c * (2 * lg(abs(x.c)) + iv)
            v0 = x.value(B0)
            require(v0.lo > 0 or v0.hi < 0, "hj non-zero center crosses zero on B0")
            inv_v0 = exact(1) / v0 if v0.lo > 0 else -(exact(1) / (-v0))
            rem3 = -(exact(2) * iv / 3) * inv_v0 * B * (t_v * t_v * t_v)
            return J(h(x.c), hp * x.a, hp * x.e + (-2 * lg(abs(x.c)) - 3 * iv) * (t_v ** 2) + rem3)

        class Base(NamedTuple):
            m: object
            p: object
            fr: object
            fw: object
            core: tuple

        def base(j: int):
            m = fr = Z
            data = None
            for _ in range(j + 1):
                k = [q * (l + m * d) for l, d in zip(L, D)]
                p = q * (57 + m)
                fw = sum(map(h, k), Z) + 144 * q - C * 266 * q + 9 * q * (fr - h(m) - 16 * (m ** 2))
                data = Base(m, p, fr, fw, tuple(map(J, k)))
                m, fr = p ** 4, (1 + p + (p ** 2) + (p ** 3)) * fw
            require(rat("24/10000").hi < data.m.lo and data.m.hi < rat("25/10000").lo, "base m out of (0.0024, 0.0025)")
            return data

        A_base, F_base = base(depth_A), base(depth_F)
        require((A_base.p ** 4) == F_base.m, "A.p^4 != F.m")

        @cache
        def edge(x, i: int):
            z = [x[j] * signs[i][j] for j in range(9) if j != i]
            Q = prod((1 + tv for tv in z), start=J(q))
            e = 16 - sum(
                (logj(1 + tv) + ((1 + tv) * logj(1 + tv) + (1 - tv) * logj(1 - tv)) * rat("1/2") for tv in z),
                zero,
            )
            return Q, e

        def core(k, x):
            f = list(k)
            v = [1 - (tv ** 2) for tv in x]
            w = [one] * 512
            for i, tv in enumerate(x):
                if tv == zero:
                    continue
                mask = 1 << i
                for s in range(512):
                    if not (s & mask):
                        f[s] += f[s + mask] * tv
                        w[s + mask] = w[s] * v[i]
            u = f[0]
            piv = [f[1 << i] for i in range(9)]
            mass = 1 - (u ** 2)
            psi = mass * (logj(mass) + C) - sum((a * tv for a, tv in zip(piv, v)), zero) * C
            for (c, tv), n in Counter(zip(f[1:], w[1:])).items():
                psi += tv * (hj(c) - (c ** 2) * logj(tv)) * n
            return u, piv, psi

        def plain(b_obj, x, e):
            require(abs(x.value()).hi < rat("1/1000").lo, f"plain() input |x| exceeds 1/1000: {abs(x.value()).fmt()}")
            return J(b_obj.fr - C * (1 - b_obj.m) - h(b_obj.m)) - (x ** 2) * rat("1/30") + e * (1 - (b_obj.m ** 2))

        def simple(b_obj, x):
            u, piv, psi = core(b_obj.core, x)
            for i, tv in enumerate(x):
                Q, e = edge(x, i)
                psi += Q * plain(b_obj, tv, e)
            return u, piv, psi

        def private(z, a, psi, x, e):
            v = 1 - (x ** 2)
            g = 1 - (z ** 2)
            return psi - g * logj(g) - v * (hj(a) - (a ** 2) * logj(v)) - (g - v * a) * C + (g - v * (a ** 2)) * e

        class State(NamedTuple):
            u: object
            deriv: object
            psi: object

        def expand(prev, n: int):
            v = (prev.u,) * n + (zero,) * (9 - n)
            u, piv, psi = simple(A_base, v)
            tv = sum(piv[:n], zero)
            return State(u, tv.value() * prev.deriv, psi + tv * prev.psi)

        # Build upward expand(9) ladder H[0..n_up] from single input state G (mean b)
        H = [State(var, exact(1), zero)]
        for _ in range(n_up):
            H.append(expand(H[-1], 9))

        # Single corner gate fed by H[cg_level] on all 8 non-marked inputs
        st_cg = H[cg_level]
        z_c, piv_c, psi_c = simple(A_base, (zero,) + (st_cg.u,) * 8)
        dz_c = sum(piv_c[1:], zero)
        psi_c += piv_c[0] * (A_base.fw * (1 + A_base.p + (A_base.p ** 2))) + dz_c * st_cg.psi
        mark_c = piv_c[0] * (A_base.p ** 3)
        require(piv_c[0].c == A_base.p, "corner_gate degree-0 marked influence mismatch")
        shift_c = J(Z, mark_c.a, mark_c.e)
        k_c = tuple(f + (z_c * c + shift_c * d) * q for f, c, d in zip(F_base.core, Ec, Dc))
        dz_c_val = dz_c.value() * st_cg.deriv

        def joint(prev, use_ax2: bool):
            x = prev.u
            u, psi, mark, du = x, zero, one, Z
            ax_tuple = (H[4], H[1], H[0] if use_ax2 else None, None)
            for j, ax_st in enumerate(ax_tuple):
                ax_u = zero if ax_st is None else ax_st.u
                vec = (u,) + tuple(ax_u if i in axes else zero for i in range(1, 9))
                k_use = k_c if j == 0 else F_base.core
                u, piv, h_j = core(k_use, vec)
                psi = h_j + piv[0] * psi
                du = piv[0].value() * du
                if ax_st is not None:
                    t_ax = sum((piv[i] for i in axes), zero)
                    psi += t_ax * ax_st.psi
                    du = du + t_ax.value() * ax_st.deriv
                for i, tv in enumerate(vec):
                    Q, e = edge(vec, i)
                    if j == 0 and i in corners:
                        psi += Q * private(z_c, mark_c, psi_c, zero, e)
                        du = du + Q.value() * dz_c_val
                    else:
                        psi += Q * plain(F_base, tv, e)
                mark = piv[0] * mark
            tv = u - x * mark
            k = tuple((tv * e + mark * d + l) * q for e, d, l in zip(E, D, L))
            u_out, piv_out, psi_out = core(k, (x,) * 9)
            total = sum(piv_out, zero)
            Q, e = edge((x,) * 9, 0)
            psi_out += Q * private(u, mark, psi, x, e) * 9 + total * prev.psi
            du_out = total.value() * prev.deriv + 9 * Q.value() * du
            return State(u_out, du_out, psi_out)

        s = State(zero, Z, zero)
        for idx in range(n_joints):
            use_ax2 = idx >= (n_joints - ax2_tail)
            s = joint(s, use_ax2)
        st = expand(s, post_arity)

        # Also evaluate balanced closing gate on the same interval
        closing_vec = (zero,) + tuple(var if i in axes else -var for i in range(1, 9))
        u_cl, _, psi_cl = simple(A_base, closing_vec)
        require(
            u_cl.c == Z and u_cl.a.lo <= 0 <= u_cl.a.hi and u_cl.value().lo <= 0 <= u_cl.value().hi,
            "closing gate mean enclosure must contain 0",
        )
        closing_val = psi_cl.value()
        require(closing_val.lo > 0, f"closing gate Psi <= 0 on {branch_name}: {closing_val.fmt()}")

        u, w, g = st
        require(u.c == Z, f"{branch_name} output mean constant term must be 0")
        a = u.a + B * u.e
        require(a.lo > 0, f"{branch_name} M/b must be positive")
        m_lo = l_iv * a
        m_hi = r_iv * a
        require(m_lo.lo >= bottom.hi and m_hi.hi <= top.lo, f"{branch_name} fails invariance: M(l)={m_lo.fmt()}, M(h)={m_hi.fmt()}")
        ratio = w / a
        require(w.hi <= a.lo and ratio.hi <= ctx.M, f"{branch_name} fails concavity b*M'(b)/M(b) <= 1: w/a={ratio.fmt()}")
        require(ratio.lo >= rat("9999/10000").hi, f"{branch_name} derivative ratio below 0.9999: {ratio.fmt()}")

        k_curv = g.e + A_curv * a * (a - 1)
        require(k_curv.hi < 0, f"{branch_name} curvature k >= 0: {k_curv.fmt()}")

        e_l = g.c + l_iv * (g.a + l_iv * k_curv)
        e_r = g.c + r_iv * (g.a + r_iv * k_curv)
        min_e = I(min(e_l.lo, e_r.lo), min(e_l.hi, e_r.hi))
        require(min_e.lo > 0, f"{branch_name} endpoint quadratic lower bound <= 0: {min_e.fmt()}")

        # Certified strict per-round Lyapunov drift:
        # rho(T(G)) - rho(G) >= min_e / M(r) - (1 - w/a) * (delta - A_curv * l)
        drift = min_e / m_hi - (exact(1) - ratio) * (delta - A_curv * l_iv)
        require(drift.lo > 0, f"{branch_name} Lyapunov drift <= 0: {drift.fmt()}")

        return {
            "branch": branch_name,
            "M_over_b": a,
            "w_over_a": ratio,
            "k_curv": k_curv,
            "min_e": min_e,
            "drift": drift,
            "closing": closing_val,
        }

    res_lo = eval_branch("low", bottom, middle, lo_ax2_tail)
    res_hi = eval_branch("high", middle, top, hi_ax2_tail)

    min_drift_lo = min(res_lo["drift"].lo, res_hi["drift"].lo)
    require(min_drift_lo > 0, "global minimum drift must be strictly positive")
    # Certified finite round upper bound N = ceil(-rho_g0_lb.lo / min_drift_lo)
    # Note: both rho_g0_lb.lo and min_drift_lo are scaled by M, so their ratio is exact!
    if rho_g0_lb.lo < 0:
        max_rounds = ceil_div(-rho_g0_lb.lo, min_drift_lo)
    else:
        max_rounds = 0

    if verbose:
        print(f"Target bound       : C_71 >= C_mon > {C_str} (= {cert['C_decimal']})")
        print(f"Precision          : {bits}-bit outward-rounded integer intervals ({terms} log terms)")
        print(f"Invariant interval : [{b_lo_str}, {b_hi_str}], split at {b_mid_str}")
        print(f"Lyapunov params    : A = {A_str}, delta = {delta_str}")
        print(f"Seed G_0           : mean = {cert['seed_gate']['expected_mean']}, I(G_0) = {inf_g0}, rho_lb = {rho_g0_lb.fmt(6)}")
        for r in (res_lo, res_hi):
            print(
                f"Branch {r['branch']:4s}        : M/b={r['M_over_b'].fmt(9)}, "
                f"w/a={r['w_over_a'].fmt(9)}, drift={r['drift'].fmt(10)}, closing={r['closing'].fmt(12)}"
            )
        print(f"Certified rounds N : <= {max_rounds:,}")

    return {
        "C": C_str,
        "low": res_lo,
        "high": res_hi,
        "max_rounds": max_rounds,
    }


def verify_ast_hygiene(script_path: Path) -> None:
    """Verify zero float literals, zero float() calls, and zero assert statements in AST."""
    tree = ast.parse(script_path.read_text(encoding="utf-8"), filename=str(script_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError(f"AST hygiene violation: assert statement at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationError(f"AST hygiene violation: float literal at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise VerificationError(f"AST hygiene violation: float() call at line {node.lineno}")


def run_negative_controls(cert: dict) -> int:
    """Run 8 planted-error negative controls; every control MUST fail with VerificationError."""
    controls = [
        ("NC-1 inflated target C", {"C": "65218511676830/10000000000000"}),
        ("NC-2 broken invariance split", {"middle": "278/10000000", "top": "2785/100000000"}),
        ("NC-3 zero curvature weight A", {"A_curv": "0"}),
        ("NC-4 non-concave ax2 on all 6 joints", {"low_branch_ax2_tail_joints": 6, "top": "6/100000", "delta": "1/100"}),
        ("NC-5 corrupted AG(2,3) truth table", {"corrupt_ag23_bit": 0}),
        ("NC-6 plain() domain violation", {"top": "1/1000", "delta": "1/10"}),
        ("NC-7 seed mean outside invariant interval", {"bottom": "277/10000000", "middle": "2775/100000000", "top": "279/10000000"}),
        ("NC-8 insufficient Lyapunov shift delta", {"delta": "1/10000"}),
    ]
    passed = 0
    for name, mut in controls:
        try:
            verify_certificate(cert, mutations=mut, verbose=False)
        except VerificationError as exc:
            passed += 1
            print(f"  [PASS] {name:42s} -> rejected ({exc})")
        else:
            raise VerificationError(f"Negative control FAILED to reject: {name}")
    return passed


def main() -> int:
    t0_ns = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    script_path = Path(__file__).resolve()
    cert_path = here / "certificate.json"

    print("=== Step 1: AST Hygiene Gate ===")
    verify_ast_hygiene(script_path)
    print("  [PASS] Zero float literals, zero float() calls, zero assert statements.")

    print("\n=== Step 2: Main Certificate Verification ===")
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    verify_certificate(cert, verbose=True)

    print("\n=== Step 3: Planted-Error Negative Controls (8/8) ===")
    nc_passed = run_negative_controls(cert)
    require(nc_passed == 8, f"Expected 8/8 negative controls, got {nc_passed}")

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    print(f"\nALL CHECKS PASSED (NC: {nc_passed}/8, runtime: {elapsed_ms} ms)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
