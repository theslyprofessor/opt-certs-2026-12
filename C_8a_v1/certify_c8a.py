#!/usr/bin/env python3
"""Zero-float exact rational / scaled-integer interval verifier for C_8a <= 4.81398.

Verifies all finite inequalities of Varlamov's smoothed explicit formula framework
(Kadiri [K2005] + Platt-Trudgian [PT2021] + Yang [Y2024] + Lehman [L1966] + Nemes [N2017])
extended with 2D (L, A) band partitioning and a degree-8 polynomial autocorrelation kernel.

Arithmetic: 100% pure Python int and fractions.Fraction (zero float, zero math/flint/numpy).
Includes 7 planted-error negative controls (NC1..NC7).
"""
from fractions import Fraction
import heapq
import json
import sys
import time
from pathlib import Path

# ---------------------------------------------------------------------------
# Pure-int integer helpers (no math import)
# ---------------------------------------------------------------------------

def int_factorial(n):
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res

def int_comb(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(k):
        num *= n - i
        den *= i + 1
    return num // den

def int_isqrt(n):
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

def is_prime_int(p):
    if type(p) is not int or p < 2:
        return False
    r = int_isqrt(p)
    for q in range(2, r + 1):
        if p % q == 0:
            return False
    return True

# ---------------------------------------------------------------------------
# Scaled-integer rigorous interval arithmetic: Iv(lo, hi) = [lo/SCALE, hi/SCALE]
# ---------------------------------------------------------------------------

BITS = 128
SCALE = 1 << BITS

class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        if lo > hi:
            raise AssertionError(f"Inverted interval: {lo} > {hi}")
        self.lo = lo
        self.hi = hi

    def __repr__(self):
        return f"Iv({self.lo}, {self.hi})"

def iv_int(n):
    v = n << BITS
    return Iv(v, v)

def iv_frac(f):
    if not isinstance(f, Fraction):
        f = Fraction(f)
    q, r = divmod(f.numerator << BITS, f.denominator)
    return Iv(q, q + (1 if r else 0))

def iv_str(s):
    return iv_frac(Fraction(str(s)))

def iv_hull(a, b):
    return Iv(a.lo if a.lo < b.lo else b.lo, a.hi if a.hi > b.hi else b.hi)

def iv_add(a, b):
    return Iv(a.lo + b.lo, a.hi + b.hi)

def iv_sub(a, b):
    return Iv(a.lo - b.hi, a.hi - b.lo)

def iv_neg(a):
    return Iv(-a.hi, -a.lo)

def iv_abs(a):
    if a.lo >= 0:
        return a
    if a.hi <= 0:
        return Iv(-a.hi, -a.lo)
    m = -a.lo if -a.lo > a.hi else a.hi
    return Iv(0, m)

def iv_mul(a, b):
    p1 = a.lo * b.lo
    p2 = a.lo * b.hi
    p3 = a.hi * b.lo
    p4 = a.hi * b.hi
    lo = min(p1, p2, p3, p4) >> BITS
    mx = max(p1, p2, p3, p4)
    hi = -((-mx) >> BITS)
    return Iv(lo, hi)

def iv_scale_int(a, k):
    if k >= 0:
        return Iv(a.lo * k, a.hi * k)
    return Iv(a.hi * k, a.lo * k)

def iv_div_int(a, k):
    if k <= 0:
        raise AssertionError("iv_div_int requires k > 0")
    lo = a.lo // k
    hi = -((-a.hi) // k)
    return Iv(lo, hi)

def _div_lo(num, den):
    # floor((num << BITS) / den) for den > 0
    return (num << BITS) // den

def _div_hi(num, den):
    # ceil((num << BITS) / den) for den > 0
    return -((-(num << BITS)) // den)

def iv_div(a, b):
    if b.lo <= 0 and b.hi >= 0:
        raise AssertionError(f"Division by interval containing 0: {b}")
    if b.lo > 0:
        lo1 = _div_lo(a.lo, b.hi)
        lo2 = _div_lo(a.lo, b.lo)
        hi1 = _div_hi(a.hi, b.lo)
        hi2 = _div_hi(a.hi, b.hi)
        return Iv(lo1 if lo1 < lo2 else lo2, hi1 if hi1 > hi2 else hi2)
    return iv_div(iv_neg(a), iv_neg(b))

def iv_pow(a, n):
    if n == 0:
        return iv_int(1)
    if n == 1:
        return a
    res = iv_int(1)
    base = a
    e = n
    while e > 0:
        if e & 1:
            res = iv_mul(res, base)
        e >>= 1
        if e:
            base = iv_mul(base, base)
    return res

def iv_dec(a, digits=12):
    # Format lower bound of interval as decimal string (pure int)
    p10 = 10 ** digits
    neg = a.lo < 0
    v = -a.lo if neg else a.lo
    scaled = (v * p10) >> BITS
    whole, frac = divmod(scaled, p10)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{str(frac).zfill(digits)}"

# ---------------------------------------------------------------------------
# Rigorous transcendental enclosures (pi, log, exp, cos/sin, digamma)
# ---------------------------------------------------------------------------

def _arctan_inv_q(q, pairs):
    # Alternating series for arctan(1/q), q >= 5.
    # Sum 2*pairs terms (0..2*pairs-1, ends with -) gives strict lower bound;
    # adding term 2*pairs (+) gives strict upper bound.
    q2 = q * q
    # Compute in exact Fraction then round outward once
    s = Fraction(0)
    pow_q = q
    for k in range(2 * pairs):
        term = Fraction(1, (2 * k + 1) * pow_q)
        if k & 1:
            s -= term
        else:
            s += term
        pow_q *= q2
    lo_f = s
    hi_f = s + Fraction(1, (4 * pairs + 1) * pow_q)
    lo = (lo_f.numerator << BITS) // lo_f.denominator
    hi = -((-(hi_f.numerator << BITS)) // hi_f.denominator)
    return Iv(lo, hi)

# Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)
IV_PI = iv_sub(iv_scale_int(_arctan_inv_q(5, 34), 16), iv_scale_int(_arctan_inv_q(239, 14), 4))
IV_2PI = iv_scale_int(IV_PI, 2)

def _log_near_one_point(v):
    # v is scaled int in [3/4 * SCALE, 3/2 * SCALE]; returns Iv enclosing log(v/SCALE).
    # u = (v - S) / (v + S), |u| <= 1/5.
    # log(v/S) = 2 * sum_{j=0}^{32} u^{2j+1} / (2j+1) + R, |R| < 2 * (1/5)^67 / (67 * 24/25) < 10^-48 << 1/SCALE.
    num = v - SCALE
    den = v + SCALE
    u = Iv(_div_lo(num, den), _div_hi(num, den))
    u2 = iv_mul(u, u)
    # Horner from j = 32 down to 0
    acc = iv_div_int(iv_int(1), 65)
    for j in range(31, -1, -1):
        acc = iv_add(iv_div_int(iv_int(1), 2 * j + 1), iv_mul(acc, u2))
    res = iv_scale_int(iv_mul(u, acc), 2)
    return Iv(res.lo - 1, res.hi + 1)

# LOG2 = 2*log(4/3) + log(9/8), exact independent startup
def _compute_log2():
    # log(4/3): u = 1/7; log(9/8): u = 1/17
    def log_rat_small(p, q):
        # p > q > 0, u = (p-q)/(p+q) <= 1/7
        u = Fraction(p - q, p + q)
        u2 = u * u
        s = Fraction(0)
        up = u
        for j in range(36):
            s += up * Fraction(1, 2 * j + 1)
            up *= u2
        # Remainder <= 2 * up / (73 * (1 - u2))
        rem = Fraction(2) * up * Fraction(1, 73) * Fraction(1, Fraction(1) - u2)
        lo_f = Fraction(2) * s
        hi_f = lo_f + rem
        lo = (lo_f.numerator << BITS) // lo_f.denominator
        hi = -((-(hi_f.numerator << BITS)) // hi_f.denominator)
        return Iv(lo, hi)
    return iv_add(iv_scale_int(log_rat_small(4, 3), 2), log_rat_small(9, 8))

IV_LOG2 = _compute_log2()

def _log_point(v):
    if v <= 0:
        raise AssertionError(f"log of non-positive: {v}")
    e = v.bit_length() - 1 - BITS
    if e >= 0:
        # y = v / 2^e in [1, 2)
        # Keep exact enclosure of y = v / 2^e
        if (v << 1) > (3 << (BITS + e)):
            e += 1
    else:
        if (v << (-e + 1)) > (3 << BITS):
            e += 1
    # Now y = v * 2^(-e) is in [0.75, 1.5]
    if e >= 0:
        y_lo = v >> e
        y_hi = (v + (1 << e) - 1) >> e
    else:
        y_lo = v << (-e)
        y_hi = y_lo
    l_lo = _log_near_one_point(y_lo).lo
    l_hi = _log_near_one_point(y_hi).hi
    base = Iv(l_lo, l_hi)
    return iv_add(base, iv_scale_int(IV_LOG2, e))

def iv_log(a):
    if a.lo <= 0:
        raise AssertionError(f"iv_log domain error: {a}")
    return Iv(_log_point(a.lo).lo, _log_point(a.hi).hi)

def _exp_point(v):
    # Halve m times so |t| <= 1/16, Taylor degree 24, then square m times.
    # For |t| <= 1/16, |R_25(t)| <= (1/16)^25 / 25! * 2 < 2^-183 << 1/SCALE.
    av = -v if v < 0 else v
    m = 0
    thresh = SCALE >> 4
    while (av >> m) > thresh:
        m += 1
    if m == 0:
        t = Iv(v, v)
    else:
        mask = (1 << m) - 1
        t_lo = v >> m
        t_hi = (v + mask) >> m
        t = Iv(t_lo, t_hi)
    # Horner for sum_{k=0}^{30} t^k / k!
    acc = iv_int(1)
    for k in range(30, 0, -1):
        acc = iv_add(iv_int(1), iv_div_int(iv_mul(acc, t), k))
    acc = Iv(acc.lo - 1, acc.hi + 1)
    for _ in range(m):
        acc = iv_mul(acc, acc)
    return acc

def iv_exp(a):
    return Iv(_exp_point(a.lo).lo, _exp_point(a.hi).hi)

def iv_cos_sin_point(x):
    # x is Iv enclosing a point in [0, pi]. Halve 5 times (divide by 32) so 0 <= t <= pi/32 < 0.1.
    # Alternating Taylor series: 13 terms (up to t^24/24! and t^25/25!), remainder < 10^-47 << 1/SCALE.
    t = iv_div_int(x, 32)
    t2 = iv_mul(t, t)
    # cos(t) = sum_{k=0}^{16} (-1)^k t^{2k} / (2k)!
    c = iv_int(1)
    for k in range(16, 0, -1):
        c = iv_sub(iv_int(1), iv_div_int(iv_mul(c, t2), (2 * k - 1) * (2 * k)))
    c = Iv(c.lo - 1, c.hi + 1)
    # sin(t) = t * sum_{k=0}^{16} (-1)^k t^{2k} / (2k+1)!
    s = iv_int(1)
    for k in range(16, 0, -1):
        s = iv_sub(iv_int(1), iv_div_int(iv_mul(s, t2), (2 * k) * (2 * k + 1)))
    s = iv_mul(t, s)
    s = Iv(s.lo - 1, s.hi + 1)
    # Double 5 times: cos(2a) = 2*cos(a)^2 - 1, sin(2a) = 2*sin(a)*cos(a)
    one = iv_int(1)
    for _ in range(5):
        c_new = iv_sub(iv_scale_int(iv_mul(c, c), 2), one)
        s_new = iv_scale_int(iv_mul(s, c), 2)
        c, s = c_new, s_new
    return c, s

def _digamma_point(v):
    # Digamma psi(x) for real x = v/SCALE > 0.
    # Shift by K_SH = 64: psi(x) = psi(x + 64) - sum_{j=0}^{63} 1/(x + j).
    # By Nemes (2017) (4.1)-(4.2) with N=4, for real y > 0:
    # psi(y) = log(y) - 1/(2y) - 1/(12y^2) + 1/(120y^4) - 1/(252y^6) + 1/(240y^8) + R_4(y),
    # with -1/(132 y^10) < R_4(y) < 0.
    x = Iv(v, v)
    K_SH = 64
    shift_sum = iv_int(0)
    one = iv_int(1)
    for j in range(K_SH):
        shift_sum = iv_add(shift_sum, iv_div(one, iv_add(x, iv_int(j))))
    y = iv_add(x, iv_int(K_SH))
    inv_y = iv_div(one, y)
    inv_y2 = iv_mul(inv_y, inv_y)
    inv_y4 = iv_mul(inv_y2, inv_y2)
    inv_y6 = iv_mul(inv_y4, inv_y2)
    inv_y8 = iv_mul(inv_y4, inv_y4)
    inv_y10 = iv_mul(inv_y8, inv_y2)
    val = iv_log(y)
    val = iv_sub(val, iv_div_int(inv_y, 2))
    val = iv_sub(val, iv_div_int(inv_y2, 12))
    val = iv_add(val, iv_div_int(inv_y4, 120))
    val = iv_sub(val, iv_div_int(inv_y6, 252))
    val = iv_add(val, iv_div_int(inv_y8, 240))
    rem_bound = iv_div_int(inv_y10, 132)
    # R_4(y) in [-rem_bound.hi, 0]
    val = Iv(val.lo - rem_bound.hi, val.hi)
    return iv_sub(val, shift_sum)

def iv_digamma(a):
    # Digamma is strictly increasing on (0, infty)
    if a.lo <= 0:
        raise AssertionError(f"digamma domain error: {a}")
    return Iv(_digamma_point(a.lo).lo, _digamma_point(a.hi).hi)

# ---------------------------------------------------------------------------
# Exact rational polynomials (for Sturm sequence) and autocorrelation kernel
# ---------------------------------------------------------------------------

def poly_trim(p):
    res = list(p)
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res

def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)

def poly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            res[i + j] += ai * bj
    return poly_trim(res)

def poly_deriv(a):
    if len(a) <= 1:
        return [Fraction(0)]
    return poly_trim([a[i] * Fraction(i) for i in range(1, len(a))])

def poly_rem(a, b):
    b = poly_trim(b)
    if b[-1] == 0:
        raise AssertionError("Polynomial division by zero")
    r = list(poly_trim(a))
    db = len(b) - 1
    lb = b[-1]
    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
        shift = len(r) - 1 - db
        coef = r[-1] / lb
        for i in range(db + 1):
            r[shift + i] -= coef * b[i]
        r = poly_trim(r)
    return r

def construct_polynomial_kernel(config):
    a = Fraction(str(config["kernel_halfwidth"]))
    shape = [Fraction(str(v)) for v in config["kernel_shape"]]
    factor = [Fraction(1)] + shape
    qc = [Fraction(0)] * (len(factor) + 1)
    for j, c in enumerate(factor):
        qc[j] += c
        qc[j + 1] -= c
    D = 4 * (len(qc) - 1) + 1
    wc = [Fraction(0)] * (D + 1)
    for ii, ci in enumerate(qc):
        for jj, cj in enumerate(qc):
            i = 2 * ii
            j = 2 * jj
            for k in range(j + 1):
                pref = ci * cj * Fraction(int_comb(j, k) * ((-1) ** (j - k)), i + k + 1)
                power = j - k
                n = i + k + 1
                wc[power] += pref
                for ell in range(n + 1):
                    wc[power + ell] -= pref * Fraction(int_comb(n, ell) * ((-1) ** (n - ell)))
    while len(wc) > 1 and wc[-1] == 0:
        wc.pop()
    norm = wc[0]
    amplitude = Fraction(str(config.get("kernel_amplitude", "10")))
    wc = [amplitude * v / norm / (a ** j) for j, v in enumerate(wc)]
    d = Fraction(2) * a
    degree = len(wc) - 1
    at0 = [wc[j] * Fraction(int_factorial(j)) for j in range(degree + 1)]
    atd = [
        sum(
            wc[k] * Fraction(int_factorial(k), int_factorial(k - j)) * (d ** (k - j))
            for k in range(j, degree + 1)
        )
        for j in range(degree + 1)
    ]
    fourth = [wc[k + 4] * Fraction(int_factorial(k + 4), int_factorial(k)) for k in range(degree - 3)]
    bn = max(13, len(fourth) - 1)
    bern4 = [
        sum(
            fourth[j] * (d ** j) * Fraction(int_comb(i, j), int_comb(bn, j))
            for j in range(min(i, len(fourth) - 1) + 1)
        )
        for i in range(bn + 1)
    ]
    derivative = [Fraction(j + 1) * qc[j + 1] for j in range(len(qc) - 1)]
    n = len(derivative) - 1
    bern_qprime = [
        sum(derivative[j] * Fraction(int_comb(i, j), int_comb(n, j)) for j in range(i + 1))
        for i in range(n + 1)
    ]
    M4 = max(abs(v) for v in bern4)
    return dict(
        a=a, d=d, qc=qc, norm=norm, amplitude=amplitude,
        coeff=wc, at0=at0, atd=atd, bern4=bern4, bern_qprime=bern_qprime, M4=M4
    )

# ---------------------------------------------------------------------------
# Band verifier (100% exact rational / scaled-int interval arithmetic)
# ---------------------------------------------------------------------------

def require(name, condition, value=None):
    if not condition:
        raise AssertionError(f"FAILED: {name}: {value}")

def verify_band(cfg, margin_target_frac=Fraction(1, 1000000)):
    H = iv_int(3 * (10 ** 12))
    T0 = iv_int(10 ** 10)
    K = len(cfg["c"]) - 1
    require("trigonometric degree range", 1 <= K <= 64)

    R_frac = Fraction(str(cfg["R"]))
    ASTAR_frac = Fraction(1) / R_frac
    Alo_frac = Fraction(str(cfg["Alo"]))
    Ahi_frac = Fraction(str(cfg["Ahi"]))
    Llo_frac = Fraction(str(cfg["Llo"]))
    Lhi_frac = Fraction(str(cfg["Lhi"]))

    require("ordered band rectangle", Llo_frac < Lhi_frac and Alo_frac < Ahi_frac and Ahi_frac <= ASTAR_frac)
    require("strict improvement over V2026", R_frac > Fraction(4) and R_frac < Fraction(481406, 100000), R_frac)

    R = iv_frac(R_frac)
    ASTAR = iv_frac(ASTAR_frac)
    Alo_iv = iv_frac(Alo_frac)
    Ahi_iv = iv_frac(Ahi_frac)
    Llo_iv = iv_frac(Llo_frac)
    Lhi_iv = iv_frac(Lhi_frac)

    SMIN_frac = Fraction(str(cfg["sigma_min"]))
    EMAX_frac = Fraction(str(cfg["eta_max"]))
    SMIN = iv_frac(SMIN_frac)
    EMAX = iv_frac(EMAX_frac)
    require("positive parameter ranges", SMIN_frac > Fraction(99, 100) and SMIN_frac < Fraction(1) and EMAX_frac > 0 and EMAX_frac < Fraction(1, 100))

    # Polynomial autocorrelation kernel
    require("kernel type polynomial", cfg.get("kernel_type") == "polynomial")
    pk = construct_polynomial_kernel(cfg)
    require("polynomial kernel normalization", pk["a"] > 0 and pk["norm"] > 0 and pk["amplitude"] > 0)
    require("polynomial q decreases to zero", pk["qc"][0] == 1 and sum(pk["qc"]) == 0 and all(v < 0 for v in pk["bern_qprime"]), pk["bern_qprime"])
    require("polynomial kernel endpoint identities", pk["at0"][1] == 0 and pk["atd"][0] == 0 and pk["atd"][1] == 0 and pk["atd"][2] == 0 and pk["at0"][3] == -pk["atd"][3])
    require("exact polynomial fourth derivative bound", all(abs(v) <= pk["M4"] for v in pk["bern4"]))

    d_frac = pk["d"]
    wcoeff_frac = pk["coeff"]
    wcoeff = [iv_frac(v) for v in wcoeff_frac]
    wleft = [iv_frac(v) for v in pk["at0"]]
    wright = [iv_frac(v) for v in pk["atd"]]
    d = iv_frac(d_frac)
    w0 = wleft[0]
    w20 = wleft[2]
    w30 = wleft[3]
    M4 = iv_frac(pk["M4"])
    require("kernel derivative signs", d.lo > 0 and w0.lo > 0 and w20.hi < 0 and w30.lo > 0 and M4.lo > 0)

    # Multiplier polynomial p(x)
    kr = [Fraction(str(x)) for x in cfg["kr"]]
    M = len(kr) - 1
    require("multiplier normalization", 1 <= M <= 20 and kr[0] == 1 and sum(kr) > 0)
    kap = [iv_frac(x) for x in kr]
    kappa_frac = sum(kr)
    kappa = iv_frac(kappa_frac)
    absk = iv_frac(sum(abs(x) for x in kr))

    # Bernstein positivity, lower bound >= kappa, and strict decrease on [0, 1]
    bern = [
        sum(kr[j] * Fraction(int_comb(i, j), int_comb(M, j)) for j in range(i + 1))
        for i in range(M + 1)
    ]
    require("p positive on [0,1]", all(x > 0 for x in bern), bern)
    require("p >= kappa on [0,1]", all(x >= kappa_frac for x in bern))
    require("p decreasing on [0,1]", all(bern[i + 1] < bern[i] for i in range(M)))

    # Trigonometric polynomial P(theta) = |sum c_j e^{ij theta}|^2 / ||c||^2 >= 0
    c = cfg["c"]
    require("integer spectral factor", len(c) == K + 1 and all(type(x) is int for x in c) and sum(x * x for x in c) > 0)
    cnorm = sum(x * x for x in c)
    ar = [
        Fraction(sum(c[j] * c[j + k] for j in range(K + 1 - k)) * (1 if k == 0 else 2), cnorm)
        for k in range(K + 1)
    ]
    require("P coefficients exact nonnegative", ar[0] == 1 and all(x >= 0 for x in ar), ar)
    ak = [iv_frac(x) for x in ar]
    a1_frac = ar[1]
    a1 = ak[1]
    asum_frac = sum(ar[1:])
    asum = iv_frac(asum_frac)
    Q = iv_div_int(iv_mul(iv_mul(asum, kappa), w0), 2)

    # Band sigma and eta bounds
    # logCutoff(L) = L + log(K + T0 * exp(-L))
    def log_cutoff(L_iv):
        return iv_add(L_iv, iv_log(iv_add(iv_int(K), iv_mul(T0, iv_exp(iv_neg(L_iv))))))

    lc_lo = log_cutoff(Llo_iv)
    lc_hi = log_cutoff(Lhi_iv)
    SMAX = iv_sub(iv_int(1), iv_div(Alo_iv, lc_hi))
    require("band sigma upper bound range", SMIN.hi < SMAX.lo and SMAX.hi < SCALE)
    sigma_lo_bound = iv_sub(iv_int(1), iv_div(Ahi_iv, lc_lo))
    require("parameter sigma", sigma_lo_bound.lo > SMIN.hi)
    eta_hi_bound = iv_div(Ahi_iv, Llo_iv)
    require("parameter eta", eta_hi_bound.hi < EMAX.lo)
    small_h = iv_sub(iv_int(1), iv_div(iv_int(1), iv_mul(R, IV_LOG2)))
    require("small heights", small_h.lo > (SCALE >> 1))

    # Csafe(nu) = |w20| + w30 * (1 + exp(-nu*d)) / nu + M4 / nu^2
    abs_w20 = iv_abs(w20)
    def Csafe(nu):
        t1 = iv_div(iv_mul(w30, iv_add(iv_int(1), iv_exp(iv_neg(iv_mul(nu, d))))), nu)
        t2 = iv_div(M4, iv_mul(nu, nu))
        return iv_add(abs_w20, iv_add(t1, t2))

    NU_REAL = iv_sub(iv_div(iv_int(1), EMAX), iv_int(3))
    C_REAL = Csafe(NU_REAL)
    require("real transform remainder domain", NU_REAL.lo > 0 and C_REAL.lo > 0)
    Cminus = iv_add(abs_w20, iv_mul(iv_mul(d, iv_exp(d)), iv_add(w30, iv_mul(M4, d))))
    require("W remainder at Re z >= -1", Cminus.lo > 0)

    # Paired positivity Sturm certificate (exact Fraction polynomials)
    hmin = iv_sub(iv_scale_int(SMIN, 2), iv_int(1))
    eps_frac = Fraction(str(cfg["paired_eps"]))
    cmin_frac = Fraction(2) * SMIN_frac - Fraction(1)
    require("paired epsilon range", 0 < eps_frac < 1 and 0 < cmin_frac < 1)
    C_PAIR = Csafe(iv_div(hmin, EMAX))
    lhs_pair = iv_div(iv_mul(iv_mul(EMAX, EMAX), C_PAIR), iv_mul(iv_mul(hmin, hmin), w0))
    require("paired error coefficient", lhs_pair.hi < iv_frac(eps_frac).lo)

    br = [kr[m] + (kr[m - 1] if m else Fraction(0)) for m in range(M + 1)] + [kr[-1]]
    require("horizontal boundary leading sign", sum(Fraction(2 * m + 1) * kr[m] for m in range(M + 1)) > 0)

    den = []
    num = []
    for m in range(1, M + 2):
        den.append([Fraction(m * m), Fraction(1)])
        fm = Fraction(m)
        num.append(br[m] * (fm + eps_frac / fm if br[m] <= 0 else fm - eps_frac / fm))
    pn = [Fraction(0)]
    for i in range(M + 1):
        term = [num[i]]
        for j in range(M + 1):
            if j != i:
                term = poly_mul(term, den[j])
        pn = poly_add(pn, term)
    sturm = [pn, poly_deriv(pn)]
    while len(sturm[-1]) > 1:
        rem = poly_rem(sturm[-2], sturm[-1])
        neg_rem = [-x for x in rem]
        require(f"Sturm nonzero remainder {len(sturm)}", not (len(neg_rem) == 1 and neg_rem[0] == 0))
        sturm.append(neg_rem)

    def variations(seq):
        signs = [1 if x > 0 else -1 for x in seq if x != 0]
        return sum(1 for x, y in zip(signs, signs[1:]) if x != y)

    v0 = variations([p[0] for p in sturm])
    vinf = variations([p[-1] for p in sturm])
    require("paired numerator no nonnegative roots", v0 == vinf and pn[0] > 0, (v0, vinf, pn[0]))

    # Off-strip loss & Lehman zero tails
    SHIFT = iv_add(w0, iv_div(iv_scale_int(iv_mul(Cminus, iv_mul(EMAX, EMAX)), 2), T0))
    OFF = iv_scale_int(iv_mul(SHIFT, absk), 2)
    logH = iv_log(H)
    t0_over_H = iv_div(T0, H)
    dK = iv_log(iv_add(iv_int(K), t0_over_H))
    ctail = iv_log(iv_div(iv_add(iv_int(K), t0_over_H), IV_2PI))
    dtail = iv_add(
        iv_div(iv_log(iv_div(iv_add(H, T0), IV_2PI)), iv_add(iv_scale_int(H, 2), T0)),
        iv_div(iv_log(iv_div(iv_add(iv_scale_int(H, 2), T0), T0)), H),
    )
    tail_pos = iv_mul(
        iv_mul(OFF, ASTAR),
        iv_add(
            iv_add(
                iv_div(iv_add(iv_int(1), iv_div(ctail, logH)), iv_mul(IV_2PI, T0)),
                iv_div(dtail, iv_mul(IV_2PI, logH)),
            ),
            iv_add(
                iv_div(iv_scale_int(iv_add(iv_int(1), iv_div(dK, logH)), 8), iv_mul(T0, T0)),
                iv_div(iv_int(4), iv_mul(iv_mul(logH, H), T0)),
            ),
        ),
    )
    tail_zero = iv_div(iv_scale_int(iv_mul(iv_mul(OFF, EMAX), iv_log(T0)), 2), T0)
    lim_1e8 = iv_frac(Fraction(1, 10 ** 8))
    require("zero tails k >= 1", tail_pos.hi < lim_1e8.lo)
    require("zero tail k = 0", tail_zero.hi < lim_1e8.lo)
    TAIL = iv_add(tail_zero, iv_mul(asum, tail_pos))

    # Gamma term
    gamma0 = iv_int(0)
    two_smax_m1 = iv_sub(iv_scale_int(SMAX, 2), iv_int(1))
    for m, (k_frac, k_iv) in enumerate(zip(kr, kap)):
        if k_frac > 0:
            arg = iv_add(iv_div_int(iv_add(SMAX, iv_scale_int(two_smax_m1, m)), 2), iv_int(1))
        else:
            arg = iv_add(iv_div_int(iv_add(SMIN, iv_scale_int(hmin, m)), 2), iv_int(1))
        gamma0 = iv_add(gamma0, iv_mul(k_iv, iv_digamma(arg)))
    gamma0 = iv_div_int(gamma0, 2)

    sum_ak_logk = iv_int(0)
    for k in range(1, K + 1):
        if ar[k] > 0:
            sum_ak_logk = iv_add(sum_ak_logk, iv_mul(ak[k], iv_log(iv_int(k))))
    lim_1e10 = iv_frac(Fraction(1, 10 ** 10))
    gamma_const = iv_add(
        iv_sub(gamma0, iv_div_int(iv_mul(kappa, iv_log(IV_PI)), 2)),
        iv_add(
            iv_div_int(iv_mul(kappa, sum_ak_logk), 2),
            iv_add(
                iv_neg(iv_div_int(iv_mul(iv_mul(asum, kappa), iv_log(IV_2PI)), 2)),
                iv_div_int(iv_mul(iv_mul(asum, absk), lim_1e10), 2),
            ),
        ),
    )
    xmax = iv_frac(Fraction(M + 3, 2))
    ymin = iv_div_int(H, 2)
    require("digamma argument domain", xmax.hi < ymin.lo)
    ymin2 = iv_mul(ymin, ymin)
    stirling_error = iv_add(
        iv_add(iv_div(xmax, iv_scale_int(ymin2, 2)), iv_div(iv_int(1), iv_scale_int(ymin, 12))),
        iv_div(iv_mul(xmax, xmax), iv_scale_int(ymin2, 2)),
    )
    require("Stirling error", stirling_error.hi < lim_1e10.lo)
    GAMMA = iv_neg(gamma_const)
    require("gamma constant", GAMMA.lo > 0)

    # Pole term
    H2 = iv_mul(H, H)
    H3 = iv_mul(H2, H)
    pole = iv_mul(
        iv_mul(asum, absk),
        iv_add(iv_div(iv_scale_int(w0, M), H2), iv_div(iv_mul(Cminus, iv_mul(EMAX, EMAX)), H3)),
    )
    require("nonreal pole contribution / eta", pole.hi < lim_1e10.lo)

    # Trivial-zero cubic error E3
    E3 = iv_int(0)
    for m, (k_frac, k_iv) in enumerate(zip(kr, kap)):
        sm = iv_add(SMIN, iv_scale_int(hmin, m))
        u = iv_add(sm, iv_int(2))
        cm = Csafe(iv_div(u, EMAX))
        require(f"trivial-zero series argument {m}", u.lo > 0 and cm.lo > 0)
        u2 = iv_mul(u, u)
        u3 = iv_mul(u2, u)
        e0 = iv_mul(cm, iv_add(iv_div(iv_int(1), u3), iv_div(iv_int(1), iv_scale_int(u2, 4))))
        ehigh = iv_mul(cm, iv_add(iv_div(iv_int(1), H3), iv_div(iv_int(1), iv_scale_int(H2, 2))))
        E3 = iv_add(E3, iv_mul(iv_abs(k_iv), iv_add(e0, iv_mul(asum, ehigh))))
    require("combined cubic error", E3.lo > 0)

    # Exact closed-form moments: int_0^d u^n (a1 - exp(u)) w(u) du
    # int_0^d u^m du = d^{m+1} / (m+1)
    # int_0^d u^m exp(u) du = m! * ((-1)^{m+1} + exp(d) * sum_{r=0}^m (-1)^{m-r} d^r / r!)
    exp_d = iv_exp(d)
    deg_w = len(wcoeff_frac) - 1
    max_m = 8 + deg_w
    # Precompute rational coeffs for int_0^d u^m exp(u) du = alpha_m + beta_m * exp(d)
    d_pows = [Fraction(1)]
    for _ in range(max_m + 1):
        d_pows.append(d_pows[-1] * d_frac)
    facts = [Fraction(int_factorial(m)) for m in range(max_m + 1)]
    alpha_e = []
    beta_e = []
    for m in range(max_m + 1):
        fm = facts[m]
        a_m = fm * Fraction((-1) ** (m + 1))
        b_m = Fraction(0)
        for r in range(m + 1):
            b_m += Fraction((-1) ** (m - r)) * d_pows[r] / facts[r]
        b_m *= fm
        alpha_e.append(a_m)
        beta_e.append(b_m)

    moments = []
    for n in range(9):
        const_part = Fraction(0)
        exp_part = Fraction(0)
        for j, wj in enumerate(wcoeff_frac):
            m = n + j
            const_part += wj * (a1_frac * d_pows[m + 1] / Fraction(m + 1) - alpha_e[m])
            exp_part -= wj * beta_e[m]
        moments.append(iv_add(iv_frac(const_part), iv_mul(iv_frac(exp_part), exp_d)))

    # Remainder bound for degree-8 Taylor series of D0(mu)
    rem_d0 = iv_div_int(
        iv_mul(
            iv_mul(w0, iv_add(a1, exp_d)),
            iv_mul(iv_pow(d, 10), iv_pow(iv_frac(Fraction(1, 10)), 9)),
        ),
        10 * int_factorial(9),
    )
    lim_1e12 = iv_frac(Fraction(1, 10 ** 12))
    require("degree eight Taylor remainder", rem_d0.hi < lim_1e12.lo)

    # Prime-power contribution via adaptive bisection on [0, pi]
    def eval_w_iv(u_iv):
        val = iv_int(0)
        for coef in reversed(wcoeff):
            val = iv_add(iv_mul(val, u_iv), coef)
        return val

    PRIME = iv_int(0)
    prime_ids = [v["p"] for v in cfg.get("primes", [])]
    require("distinct prime contributions", len(prime_ids) == len(set(prime_ids)))
    prime_intervals_total = 0

    for pr in cfg.get("primes", []):
        p = pr["p"]
        J = pr["J"]
        require(f"prime {p} admissibility", is_prime_int(p) and type(J) is int and J > 0)
        logp = iv_log(iv_int(p))
        bs = [iv_int(0) for _ in range(K * J + 1)]
        for j in range(1, J + 1):
            jlogp = iv_scale_int(logp, j)
            xp = iv_exp(iv_neg(iv_mul(hmin, jlogp)))
            p_lo = iv_int(0)
            xp_pow = iv_int(1)
            for k_iv in kap:
                p_lo = iv_add(p_lo, iv_mul(k_iv, xp_pow))
                xp_pow = iv_mul(xp_pow, xp)
            require(f"prime {p} power {j} p lower positive", p_lo.lo > 0)
            up = iv_mul(EMAX, jlogp)
            require(f"prime {p} power {j} in kernel support", up.lo > 0 and up.hi < d.lo)
            w_lo = eval_w_iv(up)
            require(f"prime {p} power {j} exact kernel positive", w_lo.lo > 0)
            weight = iv_mul(iv_div(iv_mul(p_lo, w_lo), w0), iv_exp(iv_neg(iv_mul(SMAX, jlogp))))
            require(f"prime {p} power {j} weight positive", weight.lo > 0)
            for k in range(K + 1):
                bs[j * k] = iv_add(bs[j * k], iv_mul(weight, ak[k]))
        # Trim trailing zero coefficients
        while len(bs) > 1 and bs[-1].hi == 0:
            bs.pop()
        require(f"prime {p} nonnegative Fourier coeffs", all(x.lo >= 0 for x in bs))
        deg_f = len(bs) - 1
        dbs = [iv_scale_int(bs[k], k) for k in range(deg_f + 1)]
        M2 = iv_int(0)
        for k in range(1, deg_f + 1):
            M2 = iv_add(M2, iv_scale_int(bs[k], k * k))

        # Adaptive bisection on [0, pi]
        # Evaluate f(theta) = sum bs[k] cos(k*theta) and f'(theta) = -sum k*bs[k] sin(k*theta)
        # using Chebyshev / complex Horner on z = c + i*s.
        def eval_interval_prime(a_frac, b_frac):
            # Interval [a_frac*pi, b_frac*pi], midpoint mid*pi, radius rad*pi
            mid_frac = (a_frac + b_frac) * Fraction(1, 2)
            rad_frac = (b_frac - a_frac) * Fraction(1, 2)
            theta = iv_mul(IV_PI, iv_frac(mid_frac))
            rad = iv_mul(IV_PI, iv_frac(rad_frac))
            cz, sz = iv_cos_sin_point(theta)
            # Baby-step giant-step z^k = (z^16)^q * z^r avoids exponential interval growth
            B = 16
            small = [(iv_int(1), iv_int(0))]
            for _ in range(B):
                pr_r, pr_i = small[-1]
                small.append((iv_sub(iv_mul(pr_r, cz), iv_mul(pr_i, sz)), iv_add(iv_mul(pr_r, sz), iv_mul(pr_i, cz))))
            zB_r, zB_i = small[B]
            Qmax = deg_f // B
            giant = [(iv_int(1), iv_int(0))]
            for _ in range(Qmax):
                gr, gi = giant[-1]
                giant.append((iv_sub(iv_mul(gr, zB_r), iv_mul(gi, zB_i)), iv_add(iv_mul(gr, zB_i), iv_mul(gi, zB_r))))
            fr = bs[0]
            dfi = iv_int(0)
            for k in range(1, deg_f + 1):
                bk = bs[k]
                if bk.hi == 0 and bk.lo == 0:
                    continue
                q_idx, r_idx = divmod(k, B)
                gr, gi = giant[q_idx]
                sr, si = small[r_idx]
                ck = iv_sub(iv_mul(gr, sr), iv_mul(gi, si))
                sk = iv_add(iv_mul(gr, si), iv_mul(gi, sr))
                fr = iv_add(fr, iv_mul(bk, ck))
                dfi = iv_add(dfi, iv_mul(dbs[k], sk))
            # f(theta) = fr, f'(theta) = -dfi
            err1 = iv_mul(iv_abs(dfi), rad)
            err2 = iv_div_int(iv_mul(M2, iv_mul(rad, rad)), 2)
            lo_iv = iv_sub(iv_sub(fr, err1), err2)
            return lo_iv.lo, fr.hi

        N0 = 64
        tol_lo = SCALE // (10 ** 7)
        heap = []
        best_hi = None
        for i in range(N0):
            a_f = Fraction(i, N0)
            b_f = Fraction(i + 1, N0)
            lo_v, hi_v = eval_interval_prime(a_f, b_f)
            if best_hi is None or hi_v < best_hi:
                best_hi = hi_v
            heapq.heappush(heap, (lo_v, 0, a_f, b_f))
        max_splits = 2000
        splits_p = 0
        while heap[0][0] < best_hi - tol_lo or heap[0][0] <= 0:
            lo_v, dep, a_f, b_f = heapq.heappop(heap)
            require(f"prime {p} adaptive split budget", splits_p < max_splits and dep < 24, (p, splits_p, dep, lo_v))
            splits_p += 1
            m_f = (a_f + b_f) * Fraction(1, 2)
            for sa, sb in ((a_f, m_f), (m_f, b_f)):
                slo, shi = eval_interval_prime(sa, sb)
                if shi < best_hi:
                    best_hi = shi
                heapq.heappush(heap, (slo, dep + 1, sa, sb))
        final_min_lo = heap[0][0]
        prime_intervals_total += len(heap)
        require(f"prime {p} certified positive minimum", final_min_lo > 0, final_min_lo)
        PRIME = iv_add(PRIME, iv_mul(logp, Iv(final_min_lo, final_min_lo)))

    # Real transform of polynomial kernel
    def real_transform(z_iv):
        inv_z = iv_div(iv_int(1), z_iv)
        left = iv_int(0)
        right = iv_int(0)
        for v0_iv, vd_iv in zip(reversed(wleft), reversed(wright)):
            left = iv_mul(iv_add(left, v0_iv), inv_z)
            right = iv_mul(iv_add(right, vd_iv), inv_z)
        return iv_sub(left, iv_mul(iv_exp(iv_neg(iv_mul(d, z_iv))), right))

    GP_w0 = iv_mul(iv_add(GAMMA, PRIME), w0)
    mu_lo_lim = iv_frac(Fraction(9, 10))
    facts_iv = [int_factorial(n) for n in range(9)]

    def eval_margin(L_iv, A_iv):
        shift = iv_log(iv_add(iv_int(K), iv_mul(T0, iv_exp(iv_neg(L_iv)))))
        L_plus_shift = iv_add(L_iv, shift)
        mu = iv_sub(iv_int(1), iv_div(shift, L_plus_shift))
        eta = iv_div(A_iv, L_iv)
        sig = iv_sub(iv_int(1), iv_div(A_iv, L_plus_shift))
        require("box inside analytic domain", mu.lo > mu_lo_lim.hi and mu.hi < SCALE and eta.lo > 0 and eta.hi < EMAX.lo and sig.lo > SMIN.hi)
        v = iv_sub(iv_int(1), mu)
        D = iv_int(0)
        v_pow = iv_int(1)
        for n in range(9):
            term = iv_div_int(iv_mul(moments[n], v_pow), facts_iv[n])
            if n & 1:
                D = iv_sub(D, term)
            else:
                D = iv_add(D, term)
            if n < 8:
                v_pow = iv_mul(v_pow, v)
        D = iv_sub(D, lim_1e12)
        inv_eta = iv_div(iv_int(1), eta)
        for m, k_iv in enumerate(kap):
            z = iv_sub(iv_sub(iv_scale_int(inv_eta, m + 1), iv_scale_int(mu, 2 * m + 1)), iv_int(1))
            require("large real W argument domain", z.lo > NU_REAL.hi)
            D = iv_add(D, iv_mul(iv_mul(a1, k_iv), real_transform(z)))
            if m:
                z1 = iv_add(iv_sub(iv_scale_int(inv_eta, m), iv_scale_int(mu, 2 * m + 1)), iv_int(1))
                z2 = iv_sub(iv_scale_int(inv_eta, m), iv_scale_int(mu, 2 * m + 1))
                require("large real W arguments domain", z1.lo > NU_REAL.hi and z2.lo > NU_REAL.hi)
                D = iv_add(D, iv_mul(k_iv, iv_sub(iv_mul(a1, real_transform(z1)), real_transform(z2))))
        eta2 = iv_mul(eta, eta)
        eta3 = iv_mul(eta2, eta)
        val = iv_add(D, iv_mul(GP_w0, eta))
        val = iv_sub(val, iv_mul(E3, eta3))
        val = iv_sub(val, TAIL)
        val = iv_sub(val, iv_mul(lim_1e10, eta))
        val = iv_sub(val, iv_mul(Q, A_iv))
        return val

    # Exact rational 2D rectangle partition with adaptive bisection
    target_iv = iv_frac(margin_target_frac)
    NL = 8
    NA = 4
    stack = []
    for i in range(NL):
        l0 = Llo_frac + (Lhi_frac - Llo_frac) * Fraction(i, NL)
        l1 = Llo_frac + (Lhi_frac - Llo_frac) * Fraction(i + 1, NL)
        for j in range(NA):
            a0 = Alo_frac + (Ahi_frac - Alo_frac) * Fraction(j, NA)
            a1b = Alo_frac + (Ahi_frac - Alo_frac) * Fraction(j + 1, NA)
            stack.append((l0, l1, a0, a1b, 0))

    leaves = 0
    splits = 0
    min_margin_lo = None
    MAXDEPTH = 32
    while stack:
        l0, l1, a0, a1b, dep = stack.pop()
        L_box = iv_hull(iv_frac(l0), iv_frac(l1))
        A_box = iv_hull(iv_frac(a0), iv_frac(a1b))
        val = eval_margin(L_box, A_box)
        if val.lo <= target_iv.hi:
            require("adaptive depth limit", dep < MAXDEPTH, (str(l0), str(l1), str(a0), str(a1b), iv_dec(val)))
            splits += 1
            if dep % 2 == 0:
                mid = (a0 + a1b) * Fraction(1, 2)
                stack.append((l0, l1, a0, mid, dep + 1))
                stack.append((l0, l1, mid, a1b, dep + 1))
            else:
                mid = (l0 + l1) * Fraction(1, 2)
                stack.append((l0, mid, a0, a1b, dep + 1))
                stack.append((mid, l1, a0, a1b, dep + 1))
            continue
        leaves += 1
        if min_margin_lo is None or val.lo < min_margin_lo:
            min_margin_lo = val.lo

    require("complete rectangle partition", leaves == NL * NA + splits)
    require("all rectangles strictly positive", min_margin_lo is not None and min_margin_lo > target_iv.hi)
    ep = eval_margin(Lhi_iv, Ahi_iv)
    return dict(
        Llo=str(Llo_frac), Lhi=str(Lhi_frac), Alo=str(Alo_frac), Ahi=str(Ahi_frac),
        leaves=leaves, prime_intervals=prime_intervals_total,
        min_margin_lo=iv_dec(Iv(min_margin_lo, min_margin_lo), 10),
        endpoint_lo=iv_dec(ep, 10),
        min_margin_raw=min_margin_lo,
    )

def verify_full(config, margin_target_frac=Fraction(1, 1000000)):
    bands = config["bands"]
    require("nonempty band list", len(bands) > 0)
    R_frac = Fraction(str(config["R"]))
    Alo_global = Fraction(str(config["Alo_global"]))
    Ahi_global = Fraction(1) / R_frac
    Llo_global = Fraction(str(config["Llo_global"]))
    Lhi_global = Fraction(str(config["Lhi_global"]))

    # Platt-Trudgian crossover: Llo_global < log(3e12)
    log_H = iv_log(iv_int(3 * (10 ** 12)))
    require("first band covers log(3e12)", iv_frac(Llo_global).hi < log_H.lo)

    # Yang crossover: log(Lhi_global) / 21.233 > 1/R
    yang_lhs = iv_div(iv_log(iv_frac(Lhi_global)), iv_frac(Fraction(21233, 1000)))
    require("Yang crossover", yang_lhs.lo > iv_frac(Ahi_global).hi)

    # Global Kadiri lower bound: Alo_global <= 1/5.69693
    require("Kadiri lower bound", Alo_global <= Fraction(100000, 569693))

    # Exact 2D coverage check over [Llo_global, Lhi_global] x [Alo_global, Ahi_global]
    Ls = sorted({Llo_global, Lhi_global} | {Fraction(str(b["Llo"])) for b in bands} | {Fraction(str(b["Lhi"])) for b in bands})
    As = sorted({Alo_global, Ahi_global} | {Fraction(str(b["Alo"])) for b in bands} | {Fraction(str(b["Ahi"])) for b in bands})
    Ls = [x for x in Ls if Llo_global <= x <= Lhi_global]
    As = [x for x in As if Alo_global <= x <= Ahi_global]
    band_rects = [
        (Fraction(str(b["Llo"])), Fraction(str(b["Lhi"])), Fraction(str(b["Alo"])), Fraction(str(b["Ahi"])))
        for b in bands
    ]
    for i in range(len(Ls) - 1):
        l0, l1 = Ls[i], Ls[i + 1]
        for j in range(len(As) - 1):
            a0, a1 = As[j], As[j + 1]
            covered = any(bl0 <= l0 and l1 <= bl1 and ba0 <= a0 and a1 <= ba1 for (bl0, bl1, ba0, ba1) in band_rects)
            require(f"2D cell covered ({l0},{l1})x({a0},{a1})", covered)

    results = []
    min_raw = None
    for b in bands:
        require("band R matches global R", Fraction(str(b["R"])) == R_frac)
        res = verify_band(b, margin_target_frac=margin_target_frac)
        results.append(res)
        if min_raw is None or res["min_margin_raw"] < min_raw:
            min_raw = res["min_margin_raw"]
    return results, min_raw

# ---------------------------------------------------------------------------
# Planted-error negative controls (NC1..NC7)
# ---------------------------------------------------------------------------

def run_negative_controls(config):
    import copy
    controls = []

    def expect_fail(nc_id, desc, fn):
        try:
            fn()
        except AssertionError as e:
            controls.append((nc_id, desc, "REJECTED_OK", str(e)[:90]))
            return
        raise AssertionError(f"NEGATIVE CONTROL FAILED (verifier accepted invalid input!): {nc_id}: {desc}")

    # NC1: Impossible bound R = 4.80000 on Band 6c
    def nc1():
        b = copy.deepcopy(config["bands"][-1])
        b["R"] = "4.80000"
        b["Ahi"] = "100000/480000"
        verify_band(b)
    expect_fail("NC1", "Impossible bound R=4.80000", nc1)

    # NC2: Corrupt trig factor c so a_k < 0
    def nc2():
        b = copy.deepcopy(config["bands"][0])
        b["c"][0] = -b["c"][0] * 10
        verify_band(b)
    expect_fail("NC2", "Negative trig cosine coefficient a_k < 0", nc2)

    # NC3: Corrupt kernel shape so q'(y) not < 0
    def nc3():
        b = copy.deepcopy(config["bands"][-1])
        b["kernel_shape"] = ["5.0", "-1.0"]
        verify_band(b)
    expect_fail("NC3", "Non-monotone kernel q(y)", nc3)

    # NC4: Corrupt multiplier kr so p(x) not decreasing on [0,1]
    def nc4():
        b = copy.deepcopy(config["bands"][0])
        b["kr"][1] = "0.5"
        verify_band(b)
    expect_fail("NC4", "Non-decreasing multiplier p(x)", nc4)

    # NC5: Corrupt paired_eps / kr so Sturm paired positivity fails
    def nc5():
        b = copy.deepcopy(config["bands"][0])
        b["paired_eps"] = "0.5"
        verify_band(b)
    expect_fail("NC5", "Sturm paired positivity violation", nc5)

    # NC6: 2D coverage gap in A-strips
    def nc6():
        c = copy.deepcopy(config)
        c["bands"][-3]["Ahi"] = "1/5"
        verify_full(c)
    expect_fail("NC6", "2D (L,A) band coverage gap", nc6)

    # NC7: Yang crossover failure (Lhi too small)
    def nc7():
        c = copy.deepcopy(config)
        c["Lhi_global"] = "82.0"
        verify_full(c)
    expect_fail("NC7", "Yang crossover violation", nc7)

    return controls

def main():
    t0 = time.monotonic()
    param_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("parameters.json")
    config = json.loads(param_path.read_text())

    # 1. Run all 7 planted-error negative controls first
    ncs = run_negative_controls(config)
    require("all 7 negative controls rejected", len(ncs) == 7)

    # 2. Run full exact verification
    results, min_raw = verify_full(config)
    elapsed_ms = int((time.monotonic() - t0) * 1000)

    out = {
        "status": "PASS",
        "statement": f"C_8a <= {config['R']}",
        "arithmetic": "100% zero-float pure Python int/Fraction (128-bit outward-rounded intervals)",
        "global_min_margin_lo": iv_dec(Iv(min_raw, min_raw), 10),
        "band_count": len(results),
        "total_leaves": sum(r["leaves"] for r in results),
        "total_prime_intervals": sum(r["prime_intervals"] for r in results),
        "negative_controls_passed": len(ncs),
        "elapsed_ms": elapsed_ms,
        "bands": [{k: v for k, v in r.items() if k != "min_margin_raw"} for r in results],
    }
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    main()
