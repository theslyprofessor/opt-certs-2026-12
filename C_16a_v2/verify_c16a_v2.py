#!/usr/bin/env python3
"""Zero-float 120-digit two-sided verifier for Brezis-Gallouet-Wainger C_16a.

Certifies the exact two-sided enclosure:
    2.156225528154212956122778645481081017276197628895305645140199072564676242349878621679492113440099593925460645412571684020
    < C_16a <
    2.156225528154212956122778645481081017276197628895305645140199072564676242349878621679492113440099593925460645412571684021

Width = 10^-120 (120 exact decimal digits), strictly inside both the 50-digit
two-sided bracket [Du2026-16a] and above the 80-digit lower bound [Tir2026-16a].

Proof architecture (100% pure Python stdlib int and Fraction, zero floats, zero asserts):
  1. Peak lower bound & concavity-based upper bound at explicit 65-digit rational mu_0
     in 480-bit outward-rounded integer-interval arithmetic (exact 1D Poisson row sums,
     alternating binomial tails, sign-definite Euler-Maclaurin).
  2. Strict concavity certificate L''(delta(mu)) <= -1/1000 on [mu_a, mu_b] = [118/1000, 130/1000]
     (48 subintervals, finite-sum lower bound on S_3(mu) via 8-fold lattice symmetry),
     covering [delta(mu_b), delta(mu_a)] which strictly contains [3.8, 4.0].
  3. Coarse Cauchy-Schwarz dual cover of [1, 3.8] (11 intervals) and [4.0, 2^18] (28 intervals)
     via convexity of delta -> H(delta, mu) and midpoint-integral row-sum upper bounds.
  4. Elementary analytic tail bound for all delta >= 2^18 using mu = 1/(delta * ln(delta)).
"""
from fractions import Fraction as F

# 65-digit rational approximation to optimal mu* (gives |L'(delta_0)| < 10^-65)
MU0_NUM = 12211047051364752375379767635903839093585732246686806446690613616
MU0_DEN = 10 ** 65

# Certified 120-digit two-sided bracket (width = 10^-120)
LB_STR = (
    "2.15622552815421295612277864548108101727619762889530"
    "56451401990725646762423498786216794921134400995939"
    "25460645412571684020"
)
UB_STR = (
    "2.15622552815421295612277864548108101727619762889530"
    "56451401990725646762423498786216794921134400995939"
    "25460645412571684021"
)
LB_TARGET = F(LB_STR)
UB_TARGET = F(UB_STR)

# Live 16a.md reference records for comparison
LIVE_DU_LB = F("2.15622552815421295612277864548108101727619762889530")
LIVE_DU_UB = F("2.15622552815421295612277864548108101727619762889531")
LIVE_TIR_LB = F(
    "2.15622552815421295612277864548108101727619762889530"
    "564514019907256467624234987862"
)

# Concavity region [mu_a, mu_b] = [118/1000, 130/1000], split into 48 subintervals
CONC_MU_A = F(118, 1000)
CONC_MU_B = F(130, 1000)
CONC_SUBS = 48
CONC_C = F(1, 1000)

# Coarse dual cover of [1, 19/5] (11 intervals)
LEFT_COVER = (
    (1, 1, 14231, 8320, 813197761, 462648753),
    (14231, 8320, 18730, 8231, 374680921, 807098328),
    (18730, 8231, 4199, 1550, 32476584, 115566461),
    (4199, 1550, 17649, 5815, 54420537, 256097066),
    (17649, 5815, 28471, 8688, 168640820, 944891119),
    (28471, 8688, 919, 266, 129790271, 815794861),
    (919, 266, 31835, 8881, 71124647, 483317847),
    (31835, 8881, 36687, 9973, 94132507, 675049874),
    (36687, 9973, 20818, 5557, 130004071, 967930299),
    (20818, 5557, 4762, 1255, 82339803, 629323988),
    (4762, 1255, 19, 5, 94361760, 729907159),
)

# Coarse dual cover of [4, 2^18] (28 intervals)
RIGHT_COVER = (
    (4, 1, 19527, 4858, 87431646, 740656021),
    (19527, 4858, 37919, 9363, 30995707, 265276984),
    (37919, 9363, 26782, 6541, 101063265, 878231002),
    (26782, 6541, 8314, 1999, 96444820, 856637719),
    (8314, 1999, 10072, 2369, 27640713, 253194419),
    (10072, 2369, 12437, 2837, 44940084, 429671731),
    (12437, 2837, 42513, 9296, 87927407, 891626405),
    (42513, 9296, 23653, 4881, 38868780, 426959549),
    (23653, 4881, 3281, 626, 57909819, 708126784),
    (3281, 626, 4121, 708, 12767319, 179868742),
    (4121, 708, 55604, 8321, 57630084, 975589033),
    (55604, 8321, 46696, 5845, 4503407, 96278935),
    (46696, 5845, 89971, 8980, 34956269, 998957338),
    (89971, 8980, 129721, 9776, 20306435, 825717197),
    (129721, 9776, 28179, 1510, 15599397, 964606028),
    (28179, 1510, 78699, 2813, 4638821, 467128988),
    (78699, 2813, 224, 5, 5542207, 973449568),
    (224, 5, 713373, 9308, 1948721, 638504637),
    (713373, 9308, 332055, 2374, 998399, 650864679),
    (332055, 2374, 577682, 2127, 351517, 484505815),
    (577682, 2127, 5082861, 9091, 322969, 995930766),
    (5082861, 9091, 10623302, 8741, 22415, 162897079),
    (10623302, 8741, 2880479, 1037, 44309, 795788561),
    (2880479, 1037, 1003713, 151, 12903, 597941282),
    (1003713, 151, 77614575, 4679, 2003, 249039659),
    (77614575, 4679, 5504739, 128, 1009, 348681439),
    (5504739, 128, 277740959, 2406, 437, 433338394),
    (277740959, 2406, 262144, 1, 157, 406686752),
)

DELTA_TAIL = 262144  # 2^18


def isqrt_exact(n):
    if n < 0:
        raise ValueError("negative sqrt")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    if not (x * x <= n < (x + 1) * (x + 1)):
        raise ValueError("isqrt postcondition failed")
    return x


class IVCtx:
    """Outward-rounded fixed-point integer-interval arithmetic context."""

    def __init__(self, bits):
        self.bits = bits
        self.scale = 1 << bits
        self.one = (self.scale, self.scale)
        self.pi = self._compute_pi()
        self.two_pi = (2 * self.pi[0], 2 * self.pi[1])
        self.ln2 = self._compute_ln2()

    def from_int(self, k):
        v = k << self.bits
        return (v, v)

    def from_frac(self, fr):
        lo = (fr.numerator << self.bits) // fr.denominator
        hi = -(((-fr.numerator) << self.bits) // fr.denominator)
        return (lo, hi)

    def add(self, a, b):
        return (a[0] + b[0], a[1] + b[1])

    def sub(self, a, b):
        return (a[0] - b[1], a[1] - b[0])

    def mul(self, a, b):
        p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        return (min(p) >> self.bits, -((-max(p)) >> self.bits))

    def div(self, a, b):
        if b[0] <= 0 <= b[1]:
            raise ValueError("division by interval containing zero")
        cands = []
        for num in a:
            n_sh = num << self.bits
            for den in b:
                if den > 0:
                    cands.append(n_sh // den)
                    cands.append(-((-n_sh) // den))
                else:
                    cands.append((-n_sh) // (-den))
                    cands.append(-(n_sh // (-den)))
        return (min(cands), max(cands))

    def sqrt(self, a):
        if a[0] < 0:
            raise ValueError("sqrt of negative interval")
        lo = isqrt_exact(a[0] << self.bits)
        hi_in = a[1] << self.bits
        hi = isqrt_exact(hi_in)
        if hi * hi < hi_in:
            hi += 1
        return (lo, hi)

    def _atan_inv(self, m):
        m2 = m * m
        pow_m = m
        lo = 0
        hi = 0
        k = 0
        sc = self.scale
        while True:
            denom = (2 * k + 1) * pow_m
            t_lo = sc // denom
            t_hi = -((-sc) // denom)
            if t_lo == 0:
                if k % 2 == 0:
                    hi += 1
                else:
                    lo -= 1
                break
            if k % 2 == 0:
                lo += t_lo
                hi += t_hi
            else:
                lo -= t_hi
                hi -= t_lo
            pow_m *= m2
            k += 1
        return (lo, hi)

    def _compute_pi(self):
        a5 = self._atan_inv(5)
        a239 = self._atan_inv(239)
        return self.sub((16 * a5[0], 16 * a5[1]), (4 * a239[0], 4 * a239[1]))

    def _compute_ln2(self):
        lo = 0
        hi = 0
        pow3 = 3
        k = 0
        sc2 = 2 * self.scale
        while True:
            denom = (2 * k + 1) * pow3
            t_lo = sc2 // denom
            t_hi = -((-sc2) // denom)
            if t_lo == 0:
                hi += 2
                break
            lo += t_lo
            hi += t_hi
            pow3 *= 9
            k += 1
        return (lo, hi)

    def exp_neg(self, x):
        if x[0] < 0:
            raise ValueError("exp_neg requires nonnegative interval")
        # For x >= (bits + 2), exp(-x) < 2^(-(bits+2)) < 1 / scale
        if x[0] >= (self.bits + 2) * self.scale:
            return (0, 1)
        sc = self.scale
        qtr = sc >> 2
        m = 0
        hi_cur = x[1]
        while hi_cur > qtr:
            hi_cur = (hi_cur + 1) >> 1
            m += 1
        y_lo = x[0] >> m
        y_hi = (x[1] + (1 << m) - 1) >> m

        def exp_pt(yp):
            t_lo = sc
            t_hi = sc
            s_lo = sc
            s_hi = sc
            k = 1
            while True:
                t_lo = (t_lo * yp) // (k * sc)
                t_hi = -((-t_hi * yp) // (k * sc))
                if t_lo == 0:
                    if k % 2 == 0:
                        s_hi += 2
                    else:
                        s_lo -= 2
                    break
                if k % 2 == 0:
                    s_lo += t_lo
                    s_hi += t_hi
                else:
                    s_lo -= t_hi
                    s_hi -= t_lo
                k += 1
            return (s_lo, s_hi)

        res = (exp_pt(y_hi)[0], exp_pt(y_lo)[1])
        for _ in range(m):
            res = self.mul(res, res)
        return res

    def ln(self, x):
        if x[0] <= 0:
            raise ValueError("ln of nonpositive interval")
        sc = self.scale
        three_half = (3 * sc) >> 1
        three_qtr = (3 * sc) >> 2
        ln2_iv = self.ln2
        max_k = self.bits // 3 + 30

        def ln_pt(xp):
            e = 0
            y_lo = xp
            y_hi = xp
            while y_hi > three_half:
                y_lo = y_lo >> 1
                y_hi = (y_hi + 1) >> 1
                e += 1
            while y_lo < three_qtr:
                y_lo = y_lo << 1
                y_hi = y_hi << 1
                e -= 1
            y_iv = (y_lo, y_hi)
            u = self.div(self.sub(y_iv, self.one), self.add(y_iv, self.one))
            u2 = self.mul(u, u)
            pwr = u
            acc = (0, 0)
            for k in range(max_k):
                d = 2 * k + 1
                t = self.div((2 * pwr[0], 2 * pwr[1]), (d << self.bits, d << self.bits))
                acc = self.add(acc, t)
                pwr = self.mul(pwr, u2)
                if max(abs(pwr[0]), abs(pwr[1])) <= 1:
                    break
            tail_mag = 3 * max(abs(pwr[0]), abs(pwr[1])) + 4
            acc = (acc[0] - tail_mag, acc[1] + tail_mag)
            shift = (
                (e * ln2_iv[0], e * ln2_iv[1])
                if e >= 0
                else (e * ln2_iv[1], e * ln2_iv[0])
            )
            return self.add(acc, shift)

        return (ln_pt(x[0])[0], ln_pt(x[1])[1])


def bernoulli_even(max_m):
    B = [F(1)]
    for n in range(1, 2 * max_m + 1):
        s = F(0)
        binom = 1
        for k in range(n):
            s += binom * B[k]
            binom = binom * (n + 1 - k) // (k + 1)
        B.append(-s / F(n + 1))
    return [B[2 * m] for m in range(1, max_m + 1)]


def scaled_zeta_tail_iv(ctx, n0, p, scale_frac, b_even, m_terms):
    n0_pow = n0 ** p
    main = scale_frac * (F(n0, (p - 1) * n0_pow) + F(1, 2 * n0_pow))
    acc = ctx.from_frac(main)
    n0_sq = n0 * n0
    falling = p
    fact_2k = 2
    denom_pow = n0_pow * n0
    for k in range(1, m_terms + 1):
        term_f = scale_frac * b_even[k - 1] * F(falling, fact_2k * denom_pow)
        acc = ctx.add(acc, ctx.from_frac(term_f))
        falling *= (p + 2 * k - 1) * (p + 2 * k)
        fact_2k *= (2 * k + 1) * (2 * k + 2)
        denom_pow *= n0_sq
    next_f = scale_frac * b_even[m_terms] * F(falling, fact_2k * denom_pow)
    next_iv = ctx.from_frac(next_f)
    if next_f > 0:
        return (acc[0], acc[1] + next_iv[1])
    return (acc[0] + next_iv[0], acc[1])


def eval_peak_high_precision(ctx, mu_frac, n0=220, k_exp=62, j_max=44, m_em=38):
    """High-precision enclosure of S0, S1, S2, delta, L(delta), L'(delta) at mu_frac."""
    if mu_frac <= 0:
        raise ValueError("mu must be strictly positive")
    if j_max <= 0 or j_max % 2 != 0:
        raise ValueError("j_max must be positive even integer")
    a2_frac = F(1) / mu_frac
    if a2_frac * F(3) >= F(n0 * n0):
        raise ValueError("n0 too small for alternating binomial convergence")
    if k_exp < 60:
        raise ValueError("k_exp too small for 120-digit exponential tail")

    pi_iv = ctx.pi
    two_pi = ctx.two_pi
    one_iv = ctx.one
    mu_iv = ctx.from_frac(mu_frac)
    a2_iv = ctx.from_frac(a2_frac)
    a_iv = ctx.sqrt(a2_iv)
    b_even = bernoulli_even(m_em + 1)

    def m_for_p(p_exp):
        return 34 if p_exp <= 25 else (24 if p_exp <= 55 else 14)

    # 1. S_0 = G(mu)
    pi_a = ctx.mul(pi_iv, a_iv)
    e2pa = ctx.exp_neg((2 * pi_a[0], 2 * pi_a[1]))
    coth_pa = ctx.div(ctx.add(one_iv, e2pa), ctx.sub(one_iv, e2pa))
    g0 = ctx.sub(
        ctx.add(ctx.div(ctx.mul(pi_iv, pi_iv), ctx.from_int(3)), mu_iv),
        ctx.mul(ctx.div(pi_iv, a_iv), coth_pa),
    )

    s_alg = (0, 0)
    for n in range(1, n0):
        n_iv = ctx.from_int(n)
        rad = ctx.sqrt(ctx.add(ctx.from_int(n * n), a2_iv))
        s_alg = ctx.add(s_alg, ctx.sub(ctx.div(one_iv, n_iv), ctx.div(one_iv, rad)))

    c_j = F(1)
    a2_pow = F(1)
    for j in range(1, j_max + 1):
        c_j = c_j * F(2 * j - 1, 2 * j)
        a2_pow *= a2_frac
        p_exp = 2 * j + 1
        term = scaled_zeta_tail_iv(ctx, n0, p_exp, c_j * a2_pow, b_even, m_for_p(p_exp))
        s_alg = ctx.add(s_alg, term) if j % 2 == 1 else ctx.sub(s_alg, term)
    rem0 = scaled_zeta_tail_iv(
        ctx,
        n0,
        2 * j_max + 3,
        c_j * F(2 * j_max + 1, 2 * j_max + 2) * a2_pow * a2_frac,
        b_even,
        m_for_p(2 * j_max + 3),
    )
    s_alg = (s_alg[0], s_alg[1] + rem0[1])

    s_exp = (0, 0)
    for n in range(1, k_exp + 1):
        n_iv = ctx.from_int(n)
        rad = ctx.sqrt(ctx.add(ctx.from_int(n * n), a2_iv))
        e1 = ctx.exp_neg(ctx.mul(two_pi, n_iv))
        t1 = ctx.div((2 * e1[0], 2 * e1[1]), ctx.mul(n_iv, ctx.sub(one_iv, e1)))
        e2 = ctx.exp_neg(ctx.mul(two_pi, rad))
        t2 = ctx.div((2 * e2[0], 2 * e2[1]), ctx.mul(rad, ctx.sub(one_iv, e2)))
        s_exp = ctx.add(s_exp, ctx.sub(t1, t2))
    tail_e0 = ctx.exp_neg(ctx.mul(two_pi, ctx.from_int(k_exp)))
    s_exp = (s_exp[0], s_exp[1] + 4 * tail_e0[1])
    S0 = ctx.add(g0, ctx.mul(two_pi, ctx.add(s_alg, s_exp)))

    # 2. S_2 = -G'(mu)
    def row2_exp_part(s_iv):
        eu = ctx.exp_neg(ctx.mul(two_pi, s_iv))
        one_m_eu = ctx.sub(one_iv, eu)
        s2 = ctx.mul(s_iv, s_iv)
        s3 = ctx.mul(s2, s_iv)
        p1 = ctx.div(ctx.mul(pi_iv, eu), ctx.mul(s3, one_m_eu))
        p2 = ctx.div(
            ctx.mul((2 * pi_iv[0], 2 * pi_iv[1]), ctx.mul(pi_iv, eu)),
            ctx.mul(s2, ctx.mul(one_m_eu, one_m_eu)),
        )
        return ctx.add(p1, p2)

    a3_iv = ctx.mul(a2_iv, a_iv)
    a4_iv = ctx.mul(a2_iv, a2_iv)
    s2_0 = ctx.sub(
        ctx.add(ctx.div(pi_iv, (2 * a3_iv[0], 2 * a3_iv[1])), row2_exp_part(a_iv)),
        ctx.div(one_iv, a4_iv),
    )

    s2_alg = (0, 0)
    for n in range(1, n0):
        n2_a2 = ctx.add(ctx.from_int(n * n), a2_iv)
        s2_alg = ctx.add(s2_alg, ctx.div(one_iv, ctx.mul(n2_a2, ctx.sqrt(n2_a2))))

    d_j = F(1)
    a2_pow = F(1)
    for j in range(0, j_max):
        if j > 0:
            d_j = d_j * F(2 * j + 1, 2 * j)
            a2_pow *= a2_frac
        p_exp = 2 * j + 3
        term = scaled_zeta_tail_iv(ctx, n0, p_exp, d_j * a2_pow, b_even, m_for_p(p_exp))
        s2_alg = ctx.add(s2_alg, term) if j % 2 == 0 else ctx.sub(s2_alg, term)
    rem2 = scaled_zeta_tail_iv(
        ctx,
        n0,
        2 * j_max + 3,
        d_j * F(2 * j_max + 1, 2 * j_max) * a2_pow * a2_frac,
        b_even,
        m_for_p(2 * j_max + 3),
    )
    s2_alg = (s2_alg[0], s2_alg[1] + rem2[1])

    s2_exp = (0, 0)
    for n in range(1, k_exp + 1):
        rad = ctx.sqrt(ctx.add(ctx.from_int(n * n), a2_iv))
        s2_exp = ctx.add(s2_exp, row2_exp_part(rad))
    s2_exp = (s2_exp[0], s2_exp[1] + 100 * tail_e0[1])

    S2 = ctx.mul(
        a4_iv,
        ctx.add(s2_0, ctx.add(ctx.mul(pi_iv, s2_alg), (2 * s2_exp[0], 2 * s2_exp[1]))),
    )
    S1 = ctx.sub(S0, ctx.mul(mu_iv, S2))
    if S1[0] <= 0:
        raise ValueError("S1 not strictly positive")

    delta = ctx.div(S2, S1)
    if delta[0] <= ctx.scale:
        raise ValueError("delta not strictly > 1")

    ln_d = ctx.ln(delta)
    one_p_lnd = ctx.add(one_iv, ln_d)
    ln_1_lnd = ctx.ln(one_p_lnd)
    L_iv = ctx.sub(ctx.sub(ctx.div(ctx.mul(S0, S0), ctx.mul(pi_iv, S1)), ln_d), ln_1_lnd)
    Lp_iv = ctx.sub(
        ctx.sub(ctx.div(ctx.mul(mu_iv, S0), pi_iv), ctx.div(one_iv, delta)),
        ctx.div(one_iv, ctx.mul(delta, one_p_lnd)),
    )
    if L_iv[0] > L_iv[1]:
        raise ValueError("inverted L interval")
    return {"L": L_iv, "Lp": Lp_iv, "delta": delta, "S0": S0, "S1": S1, "S2": S2}


def eval_G_coarse(ctx, mu_frac, n_rows=120, k_exp=6):
    """Rigorous two-sided enclosure of G(mu) via convex midpoint/integral bounds."""
    if mu_frac <= 0:
        raise ValueError("mu must be positive")
    pi_iv = ctx.pi
    two_pi = ctx.two_pi
    one_iv = ctx.one
    mu_iv = ctx.from_frac(mu_frac)
    a2_frac = F(1) / mu_frac
    a2_iv = ctx.from_frac(a2_frac)
    a_iv = ctx.sqrt(a2_iv)

    pi_a = ctx.mul(pi_iv, a_iv)
    e2pa = ctx.exp_neg((2 * pi_a[0], 2 * pi_a[1]))
    coth_pa = ctx.div(ctx.add(one_iv, e2pa), ctx.sub(one_iv, e2pa))
    g0 = ctx.sub(
        ctx.add(ctx.div(ctx.mul(pi_iv, pi_iv), ctx.from_int(3)), mu_iv),
        ctx.mul(ctx.div(pi_iv, a_iv), coth_pa),
    )

    s_alg = (0, 0)
    for n in range(1, n_rows):
        n_iv = ctx.from_int(n)
        rad = ctx.sqrt(ctx.add(ctx.from_int(n * n), a2_iv))
        s_alg = ctx.add(s_alg, ctx.sub(ctx.div(one_iv, n_iv), ctx.div(one_iv, rad)))

    # Tail n >= n_rows: int_{n_rows}^inf f(x) dx <= sum_{n>=n_rows} f(n) <= int_{n_rows-1/2}^inf f(x) dx
    def int_f0(m_frac):
        m_iv = ctx.from_frac(m_frac)
        m2_iv = ctx.from_frac(m_frac * m_frac)
        num = ctx.add(m_iv, ctx.sqrt(ctx.add(m2_iv, a2_iv)))
        den = (2 * m_iv[0], 2 * m_iv[1])
        return ctx.ln(ctx.div(num, den))

    tail_lo = int_f0(F(n_rows))
    tail_hi = int_f0(F(2 * n_rows - 1, 2))
    s_alg = ctx.add(s_alg, (tail_lo[0], tail_hi[1]))

    s_exp = (0, 0)
    for n in range(1, k_exp + 1):
        n_iv = ctx.from_int(n)
        rad = ctx.sqrt(ctx.add(ctx.from_int(n * n), a2_iv))
        e1 = ctx.exp_neg(ctx.mul(two_pi, n_iv))
        t1 = ctx.div((2 * e1[0], 2 * e1[1]), ctx.mul(n_iv, ctx.sub(one_iv, e1)))
        e2 = ctx.exp_neg(ctx.mul(two_pi, rad))
        t2 = ctx.div((2 * e2[0], 2 * e2[1]), ctx.mul(rad, ctx.sub(one_iv, e2)))
        s_exp = ctx.add(s_exp, ctx.sub(t1, t2))
    tail_e = ctx.exp_neg(ctx.mul(two_pi, ctx.from_int(k_exp)))
    s_exp = (s_exp[0], s_exp[1] + 4 * tail_e[1])

    return ctx.add(g0, ctx.mul(two_pi, ctx.add(s_alg, s_exp)))


def eval_S2_coarse(ctx, mu_frac, n_rows=100, k_exp=6):
    """Rigorous two-sided enclosure of S_2(mu) = -G'(mu) via convex midpoint/integral bounds."""
    pi_iv = ctx.pi
    two_pi = ctx.two_pi
    one_iv = ctx.one
    a2_frac = F(1) / mu_frac
    # Require n_rows - 1/2 > a/2 so f_2(x) = (x^2+a^2)^(-3/2) is strictly convex on [n_rows-1/2, inf)
    if F(4) * F(2 * n_rows - 1, 2) * F(2 * n_rows - 1, 2) <= a2_frac:
        raise ValueError("n_rows too small for convexity of f_2")
    a2_iv = ctx.from_frac(a2_frac)
    a_iv = ctx.sqrt(a2_iv)
    a3_iv = ctx.mul(a2_iv, a_iv)
    a4_iv = ctx.mul(a2_iv, a2_iv)

    def row2_exp(s_iv):
        eu = ctx.exp_neg(ctx.mul(two_pi, s_iv))
        ome = ctx.sub(one_iv, eu)
        s2 = ctx.mul(s_iv, s_iv)
        s3 = ctx.mul(s2, s_iv)
        p1 = ctx.div(ctx.mul(pi_iv, eu), ctx.mul(s3, ome))
        p2 = ctx.div(
            ctx.mul((2 * pi_iv[0], 2 * pi_iv[1]), ctx.mul(pi_iv, eu)),
            ctx.mul(s2, ctx.mul(ome, ome)),
        )
        return ctx.add(p1, p2)

    s2_0 = ctx.sub(
        ctx.add(ctx.div(pi_iv, (2 * a3_iv[0], 2 * a3_iv[1])), row2_exp(a_iv)),
        ctx.div(one_iv, a4_iv),
    )

    s2_alg = (0, 0)
    for n in range(1, n_rows):
        n2_a2 = ctx.add(ctx.from_int(n * n), a2_iv)
        s2_alg = ctx.add(s2_alg, ctx.div(one_iv, ctx.mul(n2_a2, ctx.sqrt(n2_a2))))

    # int_M^inf (x^2+a^2)^(-3/2) dx = (1/a^2) * (1 - M/sqrt(M^2+a^2))
    def int_f2(m_frac):
        m_iv = ctx.from_frac(m_frac)
        m2_iv = ctx.from_frac(m_frac * m_frac)
        rad = ctx.sqrt(ctx.add(m2_iv, a2_iv))
        return ctx.div(ctx.sub(one_iv, ctx.div(m_iv, rad)), a2_iv)

    t_lo = int_f2(F(n_rows))
    t_hi = int_f2(F(2 * n_rows - 1, 2))
    s2_alg = ctx.add(s2_alg, (t_lo[0], t_hi[1]))

    s2_exp = (0, 0)
    for n in range(1, k_exp + 1):
        rad = ctx.sqrt(ctx.add(ctx.from_int(n * n), a2_iv))
        s2_exp = ctx.add(s2_exp, row2_exp(rad))
    tail_e = ctx.exp_neg(ctx.mul(two_pi, ctx.from_int(k_exp)))
    s2_exp = (s2_exp[0], s2_exp[1] + 100 * tail_e[1])

    return ctx.mul(
        a4_iv,
        ctx.add(s2_0, ctx.add(ctx.mul(pi_iv, s2_alg), (2 * s2_exp[0], 2 * s2_exp[1]))),
    )


def eval_S3_lower_bound(ctx, mu_frac, radius=45):
    """Rigorous lower bound on S_3(mu) = sum_{k!=0} (|k|^2 + a^2)^(-3) via finite partial sum."""
    a2_iv = ctx.from_frac(F(1) / mu_frac)
    acc_lo = 0
    for k2 in range(1, radius + 1):
        k2_sq = k2 * k2
        for k1 in range(0, k2 + 1):
            mult = 4 if (k1 == 0 or k1 == k2) else 8
            d = ctx.add(ctx.from_int(k1 * k1 + k2_sq), a2_iv)
            d3 = ctx.mul(ctx.mul(d, d), d)
            term = ctx.div(ctx.from_int(mult), d3)
            acc_lo += term[0]
    return acc_lo


def certify_concavity(ctx, mu_a, mu_b, n_subs, c_bound, d_left_overlap, d_right_overlap):
    """Certify L''(delta(mu)) <= -c_bound on [mu_a, mu_b] and overlap with coarse covers."""
    if not (0 < mu_a < mu_b):
        raise ValueError("invalid concavity mu interval")
    if c_bound <= 0:
        raise ValueError("concavity bound c must be positive")

    step = (mu_b - mu_a) / F(n_subs)
    pts = []
    for i in range(n_subs + 1):
        m = mu_a + i * step
        g_iv = eval_G_coarse(ctx, m, n_rows=100, k_exp=6)
        s2_iv = eval_S2_coarse(ctx, m, n_rows=100, k_exp=6)
        m_iv = ctx.from_frac(m)
        s1_iv = ctx.sub(g_iv, ctx.mul(m_iv, s2_iv))
        if s1_iv[0] <= 0:
            raise ValueError("S1 not positive in concavity region")
        d_iv = ctx.div(s2_iv, s1_iv)
        pts.append((m, g_iv, s1_iv, s2_iv, d_iv))

    # Verify overlap: delta(mu_b) < d_left_overlap and delta(mu_a) > d_right_overlap
    dl_iv = ctx.from_frac(d_left_overlap)
    dr_iv = ctx.from_frac(d_right_overlap)
    if pts[-1][4][1] >= dl_iv[0]:
        raise ValueError("concavity region does not overlap left coarse cover")
    if pts[0][4][0] <= dr_iv[1]:
        raise ValueError("concavity region does not overlap right coarse cover")

    c_iv = ctx.from_frac(c_bound)
    worst_lpp_hi = -(1 << (ctx.bits + 10))
    one_iv = ctx.one

    for i in range(n_subs):
        m_lo, g_hi_pt, s1_hi_pt, s2_hi_pt, d_hi_pt = pts[i]
        m_hi, g_lo_pt, s1_lo_pt, s2_lo_pt, d_lo_pt = pts[i + 1]

        # Monotonicity: G, S1, S2, delta, G'' are strictly decreasing in mu
        g_hi = g_hi_pt[1]
        s1_lo = s1_lo_pt[0]
        s2_lo = s2_lo_pt[0]
        d_lo = d_lo_pt[0]

        # Upper bound on G''(m_lo) = 2*a^2*S2(m_lo) - 2*a^8*S3(m_lo)
        a2_lo = ctx.from_frac(F(1) / m_lo)
        a4_lo = ctx.mul(a2_lo, a2_lo)
        a8_lo = ctx.mul(a4_lo, a4_lo)
        s3_lb = eval_S3_lower_bound(ctx, m_lo, radius=45)
        term1 = ctx.mul((2 * a2_lo[0], 2 * a2_lo[1]), s2_hi_pt)
        term2 = ctx.mul((2 * a8_lo[0], 2 * a8_lo[1]), (s3_lb, s3_lb))
        gpp_hi = term1[1] - term2[0]

        # Positive upper bound on D = pi * (G * G'' - 2 * S2^2)
        ggpp_hi = -((-(g_hi * gpp_hi)) >> ctx.bits)
        two_s2sq_lo = (2 * s2_lo * s2_lo) >> ctx.bits
        inner_hi = ggpp_hi - two_s2sq_lo
        if inner_hi <= 0:
            raise ValueError("nonpositive concavity denominator upper bound")
        denom_hi = -((-(ctx.pi[1] * inner_hi)) >> ctx.bits)

        # Lower bound on S1^3 / D -> upper bound on -S1^3 / D
        s1_sq_lo = (s1_lo * s1_lo) >> ctx.bits
        s1_cu_lo = (s1_sq_lo * s1_lo) >> ctx.bits
        neg_frac_hi = -((s1_cu_lo << ctx.bits) // denom_hi)

        # Upper bound on -p''(delta) at delta_lo (since -p'' is strictly decreasing in delta)
        d_lo_iv = (d_lo, d_lo)
        ln_d = ctx.ln(d_lo_iv)
        one_p_lnd = ctx.add(one_iv, ln_d)
        d2 = ctx.mul(d_lo_iv, d_lo_iv)
        inv_d2 = ctx.div(one_iv, d2)
        inv_op = ctx.div(one_iv, one_p_lnd)
        neg_ppp = ctx.mul(inv_d2, ctx.add(one_iv, ctx.add(inv_op, ctx.mul(inv_op, inv_op))))

        lpp_hi = neg_frac_hi + neg_ppp[1]
        if lpp_hi > worst_lpp_hi:
            worst_lpp_hi = lpp_hi
        if lpp_hi > -c_iv[1]:
            raise ValueError("concavity check L'' <= -c failed on subinterval " + str(i))

    return {
        "worst_lpp_hi": worst_lpp_hi,
        "delta_min_hi": pts[-1][4][1],
        "delta_max_lo": pts[0][4][0],
    }


def certify_coarse_cover(ctx, cover, start_frac, end_frac, lb_iv):
    """Verify contiguous cover of [start_frac, end_frac] with max H(delta, mu) < lb."""
    if not cover:
        raise ValueError("empty coarse cover")
    prev_r = start_frac
    worst_hi = -(1 << (ctx.bits + 10))
    for idx, (dL_n, dL_d, dR_n, dR_d, mu_n, mu_d) in enumerate(cover):
        dL = F(dL_n, dL_d)
        dR = F(dR_n, dR_d)
        mu = F(mu_n, mu_d)
        if dL != prev_r:
            raise ValueError("non-contiguous cover at index " + str(idx))
        if not (dL < dR) or mu <= 0:
            raise ValueError("invalid cover interval at index " + str(idx))
        g_iv = eval_G_coarse(ctx, mu, n_rows=120, k_exp=6)
        mu_iv = ctx.from_frac(mu)
        g_over_pi = ctx.div(g_iv, ctx.pi)
        for d_f in (dL, dR):
            d_iv = ctx.from_frac(d_f)
            ln_d = ctx.ln(d_iv)
            ln_1_lnd = ctx.ln(ctx.add(ctx.one, ln_d))
            one_p_md = ctx.add(ctx.one, ctx.mul(mu_iv, d_iv))
            h_iv = ctx.sub(ctx.sub(ctx.mul(one_p_md, g_over_pi), ln_d), ln_1_lnd)
            if h_iv[1] > worst_hi:
                worst_hi = h_iv[1]
            if h_iv[1] >= lb_iv[0]:
                raise ValueError("coarse dual bound >= LB at index " + str(idx))
        prev_r = dR
    if prev_r != end_frac:
        raise ValueError("coarse cover does not reach end_frac")
    return worst_hi


def certify_tail(ctx, delta_min_int, lb_iv):
    """Elementary analytic upper bound for all delta >= delta_min_int."""
    if delta_min_int < 20:
        raise ValueError("delta_min_int too small for monotone tail bound")
    one_iv = ctx.one
    d0_iv = ctx.from_int(delta_min_int)
    t0 = ctx.ln(d0_iv)
    # Require ln(t0) > 1 (i.e. t0 > e) so (ln(t) + K)/t is strictly decreasing for t >= t0
    ln_t0 = ctx.ln(t0)
    if ln_t0[0] <= ctx.scale:
        raise ValueError("ln(ln(delta_min)) not > 1; tail monotonicity not certified")

    # C_2 = pi/3 + 2*(1 - ln(3)) + 4*exp(-2*pi)/(1 - exp(-2*pi))^2
    pi_over_3 = ctx.div(ctx.pi, ctx.from_int(3))
    ln3 = ctx.ln(ctx.from_int(3))
    one_m_ln3 = ctx.sub(one_iv, ln3)
    two_one_m_ln3 = (2 * one_m_ln3[0], 2 * one_m_ln3[1])
    e2p = ctx.exp_neg(ctx.two_pi)
    ome = ctx.sub(one_iv, e2p)
    exp_term = ctx.div((4 * e2p[0], 4 * e2p[1]), ctx.mul(ome, ome))
    c2 = ctx.add(ctx.add(pi_over_3, two_one_m_ln3), exp_term)

    # a0^2 = delta_0 * t_0, E(a0) = 1/(pi*a0^2) + 3/a0 + 9/(4*a0^2)
    a0_sq = ctx.mul(d0_iv, t0)
    a0 = ctx.sqrt(a0_sq)
    e_a0 = ctx.add(
        ctx.add(
            ctx.div(one_iv, ctx.mul(ctx.pi, a0_sq)),
            ctx.div(ctx.from_int(3), a0),
        ),
        ctx.div(ctx.from_int(9), (4 * a0_sq[0], 4 * a0_sq[1])),
    )
    k_iv = ctx.add(c2, e_a0)
    tail_ub = ctx.add(
        ctx.add(one_iv, k_iv),
        ctx.div(ctx.add(ln_t0, k_iv), t0),
    )
    if tail_ub[1] >= lb_iv[0]:
        raise ValueError("analytic tail upper bound >= LB")
    return tail_ub[1]


def fmt_dec(val_int, bits, digits, round_up=False):
    scale10 = 10 ** digits
    if round_up:
        q = -(((-val_int) * scale10) >> bits)
    else:
        q = (val_int * scale10) >> bits
    neg = q < 0
    if neg:
        q = -q
    ip = q // scale10
    fp = q % scale10
    return ("-" if neg else "") + str(ip) + "." + str(fp).zfill(digits)


def run_full_certification(
    mu0_frac=F(MU0_NUM, MU0_DEN),
    lb_target=LB_TARGET,
    ub_target=UB_TARGET,
    n0=220,
    k_exp=62,
    conc_c=CONC_C,
    left_cover=LEFT_COVER,
    right_cover=RIGHT_COVER,
    delta_tail=DELTA_TAIL,
    ctx_hi=None,
    ctx_lo=None,
):
    if ctx_hi is None:
        ctx_hi = IVCtx(480)
    if ctx_lo is None:
        ctx_lo = IVCtx(128)

    if not (CONC_MU_A < mu0_frac < CONC_MU_B):
        raise ValueError("mu0 not strictly inside concavity interval")

    # 1. High-precision point evaluation at mu0
    peak = eval_peak_high_precision(ctx_hi, mu0_frac, n0=n0, k_exp=k_exp)
    L_iv = peak["L"]
    Lp_iv = peak["Lp"]

    # 2. Concavity certification on [CONC_MU_A, CONC_MU_B]
    conc = certify_concavity(
        ctx_lo, CONC_MU_A, CONC_MU_B, CONC_SUBS, conc_c, F(19, 5), F(4, 1)
    )

    # Peak upper bound: L(delta_0)_hi + max(|L'(delta_0)|)^2 / (2 * c)
    lp_max = max(abs(Lp_iv[0]), abs(Lp_iv[1]))
    lp_sq_hi = -((-(lp_max * lp_max)) >> ctx_hi.bits)
    two_c_iv = ctx_hi.from_frac(F(2) * conc_c)
    corr_iv = ctx_hi.div((lp_sq_hi, lp_sq_hi), two_c_iv)
    ub_peak_hi = L_iv[1] + corr_iv[1]
    lb_peak_lo = L_iv[0]

    # Convert certified LB to ctx_lo for coarse/tail comparisons
    lb_target_hi = ctx_hi.from_frac(lb_target)
    ub_target_hi = ctx_hi.from_frac(ub_target)
    if lb_peak_lo <= lb_target_hi[1]:
        raise ValueError("certified lower bound does not strictly exceed LB_TARGET")
    if ub_peak_hi >= ub_target_hi[0]:
        raise ValueError("certified upper bound is not strictly below UB_TARGET")

    lb_coarse_iv = ctx_lo.from_frac(lb_target)

    # 3. Coarse dual cover of [1, 3.8] and [4.0, 2^18]
    left_max_hi = certify_coarse_cover(ctx_lo, left_cover, F(1), F(19, 5), lb_coarse_iv)
    right_max_hi = certify_coarse_cover(
        ctx_lo, right_cover, F(4), F(delta_tail), lb_coarse_iv
    )

    # 4. Analytic tail for all delta >= 2^18
    tail_ub_hi = certify_tail(ctx_lo, delta_tail, lb_coarse_iv)

    # 5. Strict improvement over live 16a.md bounds
    if not (LIVE_DU_LB < LIVE_TIR_LB < lb_target < ub_target < LIVE_DU_UB):
        raise ValueError("target bracket does not strictly improve live records")

    return {
        "lb_hi_int": lb_peak_lo,
        "ub_hi_int": ub_peak_hi,
        "bits_hi": ctx_hi.bits,
        "bits_lo": ctx_lo.bits,
        "conc": conc,
        "left_max_hi": left_max_hi,
        "right_max_hi": right_max_hi,
        "tail_ub_hi": tail_ub_hi,
        "lp_max": lp_max,
    }


def main():
    ctx_hi = IVCtx(480)
    ctx_lo = IVCtx(128)
    print("=== Certification: Brezis-Gallouet-Wainger C_16a (120-digit two-sided) ===")
    res = run_full_certification(ctx_hi=ctx_hi, ctx_lo=ctx_lo)
    width_bits = (res["ub_hi_int"] - res["lb_hi_int"]).bit_length() - res["bits_hi"]
    print("  [PASS] Peak LB (120d)  =", fmt_dec(res["lb_hi_int"], res["bits_hi"], 120, False))
    print("  [PASS] Peak UB (120d)  =", fmt_dec(res["ub_hi_int"], res["bits_hi"], 120, True))
    print("  [PASS] Target LB (120d)=", LB_STR)
    print("  [PASS] Target UB (120d)=", UB_STR)
    print("  [PASS] Raw width       < 2^" + str(width_bits))
    print(
        "  [PASS] Concavity max L'' <=",
        fmt_dec(res["conc"]["worst_lpp_hi"], res["bits_lo"], 6, True),
        "on delta in ["
        + fmt_dec(res["conc"]["delta_min_hi"], res["bits_lo"], 4, True)
        + ", "
        + fmt_dec(res["conc"]["delta_max_lo"], res["bits_lo"], 4, False)
        + "]",
    )
    print(
        "  [PASS] Left cover [1, 3.8] max H <=",
        fmt_dec(res["left_max_hi"], res["bits_lo"], 7, True),
    )
    print(
        "  [PASS] Right cover [4, 2^18] max H <=",
        fmt_dec(res["right_max_hi"], res["bits_lo"], 7, True),
    )
    print(
        "  [PASS] Analytic tail [2^18, inf) UB <=",
        fmt_dec(res["tail_ub_hi"], res["bits_lo"], 6, True),
    )

    print("=== Planted-Error Negative Controls (8/8) ===")
    bad_left = ((11, 10, 14231, 8320, 813197761, 462648753),) + LEFT_COVER[1:]
    ncs = [
        ("NC1: overclaimed LB (+10^-120)", {"lb_target": LB_TARGET + F(1, 10 ** 120)}),
        ("NC2: overclaimed UB (-10^-120)", {"ub_target": UB_TARGET - F(1, 10 ** 120)}),
        ("NC3: nonpositive mu0", {"mu0_frac": F(-1, 10)}),
        ("NC4: n0 too small (n0=2)", {"n0": 2}),
        ("NC5: k_exp too small (k_exp=10)", {"k_exp": 10}),
        ("NC6: gap in left coarse cover", {"left_cover": bad_left}),
        ("NC7: overclaimed concavity bound (c=1)", {"conc_c": F(1)}),
    ]
    for label, kwargs in ncs:
        try:
            run_full_certification(ctx_hi=ctx_hi, ctx_lo=ctx_lo, **kwargs)
            raise RuntimeError("Negative control FAILED to reject: " + label)
        except ValueError as exc:
            print("  [PASS REJECT]", label, "->", exc)
    # NC8: test analytic tail bound directly at insufficient cutoff delta_tail = 100
    try:
        certify_tail(ctx_lo, 100, ctx_lo.from_frac(LB_TARGET))
        raise RuntimeError("Negative control FAILED to reject: NC8")
    except ValueError as exc:
        print("  [PASS REJECT] NC8: insufficient tail cutoff (delta_tail=100) ->", exc)
    print("All 8/8 negative controls rejected.")


if __name__ == "__main__":
    main()
