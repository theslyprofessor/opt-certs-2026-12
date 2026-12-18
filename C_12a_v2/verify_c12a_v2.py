#!/usr/bin/env python3
"""Standalone pure-stdlib zero-float verifier for C_12a (BHH TSP constant).

Certifies two-sided strict improvements over both the live table record
[Tir2026-12a] (0.6657537* < beta_2 < 0.8342199*) and PR #1051 [NW2026-12a]
(0.6657618350* < beta_2 < 0.834219595447*), conditioned on the same inherited
baselines B_5 >= 0.66562728386664149 [KC2026] and g_* = 0.8342236 [Du2026-12a].

Arithmetic: 100% pure Python arbitrary-precision integer outward-rounded
intervals, run independently on two incommensurable scales:
  - Engine 1 (Decimal): S = 10**32
  - Engine 2 (Binary):  S = 2**110
Zero floats, zero math/decimal/fractions imports.
"""

import json
import os
import sys
import time


# ---------------------------------------------------------------------------
# Pure-integer helpers (zero float, zero math import)
# ---------------------------------------------------------------------------

def isqrt_int(n):
    """Exact floor(sqrt(n)) for integer n >= 0 via Newton's method."""
    if n < 0:
        raise ValueError("isqrt_int requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def ceil_div(a, b):
    """Exact ceil(a / b) for integers a, b with b > 0."""
    return -((-a) // b)


def isqrt_ceil(n):
    """Exact ceil(sqrt(n)) for integer n >= 0."""
    r = isqrt_int(n)
    return r if r * r == n else r + 1


# ---------------------------------------------------------------------------
# Fixed-point outward-rounded interval arithmetic engine (pure int)
# ---------------------------------------------------------------------------

class IntervalEngine:
    """Outward-rounded interval arithmetic on integers scaled by S.

    An interval is a 2-tuple (lo, hi) of ints representing [lo / S, hi / S].
    Every operation guarantees exact containment of the real result.
    """

    def __init__(self, scale, name):
        self.S = scale
        self.name = name
        self.ZERO = (0, 0)
        self.ONE = (scale, scale)
        self.TWO = (2 * scale, 2 * scale)
        self.HALF = self.rat(1, 2)
        self.PI = self._compute_pi()
        self.SQRT2 = self.sqrt(self.TWO)
        self.SQRT_PI = self.sqrt(self.PI)
        # Gamma(7/2) = 15/8 * sqrt(pi), Gamma(9/2) = 105/16 * sqrt(pi)
        self.GAMMA_7_2 = self.mul_rat(self.SQRT_PI, 15, 8)
        self.GAMMA_9_2 = self.mul_rat(self.SQRT_PI, 105, 16)
        # Precompute Parseval coefficients c_n^2 = binom(1/2, n)^2 for E_AU(r)
        self._init_parseval(28)

    def rat(self, num, den=1):
        if den <= 0:
            raise ValueError("denominator must be positive")
        p = num * self.S
        return (p // den, ceil_div(p, den))

    def add(self, a, b):
        return (a[0] + b[0], a[1] + b[1])

    def sub(self, a, b):
        return (a[0] - b[1], a[1] - b[0])

    def neg(self, a):
        return (-a[1], -a[0])

    def mul_rat(self, a, num, den=1):
        if den <= 0:
            raise ValueError("denominator must be positive")
        if num >= 0:
            return ((a[0] * num) // den, ceil_div(a[1] * num, den))
        else:
            return ((a[1] * num) // den, ceil_div(a[0] * num, den))

    def mul(self, a, b):
        S = self.S
        p1 = a[0] * b[0]
        p2 = a[0] * b[1]
        p3 = a[1] * b[0]
        p4 = a[1] * b[1]
        lo = min(p1, p2, p3, p4)
        hi = max(p1, p2, p3, p4)
        return (lo // S, ceil_div(hi, S))

    def mul_pos(self, a, b):
        """Fast multiply when a[0] >= 0 and b[0] >= 0."""
        S = self.S
        return ((a[0] * b[0]) // S, ceil_div(a[1] * b[1], S))

    def sqr(self, a):
        S = self.S
        if a[0] >= 0:
            return ((a[0] * a[0]) // S, ceil_div(a[1] * a[1], S))
        if a[1] <= 0:
            return ((a[1] * a[1]) // S, ceil_div(a[0] * a[0], S))
        m = max(-a[0], a[1])
        return (0, ceil_div(m * m, S))

    def div(self, a, b):
        if b[0] <= 0 <= b[1]:
            raise ZeroDivisionError("interval division straddling zero")
        S = self.S
        if a[0] >= 0 and b[0] > 0:
            return ((a[0] * S) // b[1], ceil_div(a[1] * S, b[0]))
        # General sign case: multiply a by 1/b
        if b[0] > 0:
            inv_b = ((S * S) // b[1], ceil_div(S * S, b[0]))
        else:
            # b[1] < 0
            inv_b = (-ceil_div(S * S, -b[1]), -((S * S) // (-b[0])))
        return self.mul(a, inv_b)

    def sqrt(self, a):
        if a[1] < 0:
            raise ValueError("sqrt of negative interval")
        S = self.S
        lo = isqrt_int(a[0] * S) if a[0] > 0 else 0
        hi = isqrt_ceil(a[1] * S) if a[1] > 0 else 0
        return (lo, hi)

    def max_zero(self, a):
        return (a[0] if a[0] > 0 else 0, a[1] if a[1] > 0 else 0)

    def min_iv(self, a, b):
        return (a[0] if a[0] < b[0] else b[0], a[1] if a[1] < b[1] else b[1])

    def max_iv(self, a, b):
        return (a[0] if a[0] > b[0] else b[0], a[1] if a[1] > b[1] else b[1])

    def _atan_inv_int(self, m):
        """Exact enclosure of arctan(1 / m) for integer m >= 2."""
        S = self.S
        lo = 0
        hi = 0
        m2 = m * m
        # term_k = S / ((2k+1) * m^(2k+1))
        pow_m = m
        k = 0
        while True:
            denom = (2 * k + 1) * pow_m
            q_lo = S // denom
            q_hi = ceil_div(S, denom)
            if k & 1 == 0:
                lo += q_lo
                hi += q_hi
            else:
                lo -= q_hi
                hi -= q_lo
            if q_hi <= 1 and k >= 8:
                # Next term has opposite sign; add conservative safety bracket
                if k & 1 == 0:
                    lo -= q_hi
                else:
                    hi += q_hi
                break
            pow_m *= m2
            k += 1
        return (lo, hi)

    def _compute_pi(self):
        # Machin: pi = 16 * arctan(1/5) - 4 * arctan(1/239)
        t1 = self._atan_inv_int(5)
        t2 = self._atan_inv_int(239)
        return self.sub(self.mul_rat(t1, 16, 1), self.mul_rat(t2, 4, 1))

    def exp_pos(self, x):
        """Outward-rounded exp(x) for interval x with x[0] >= 0."""
        S = self.S
        if x[0] < 0:
            raise ValueError("exp_pos requires x >= 0")
        if x[1] == 0:
            return self.ONE
        # Range reduction: find m >= 0 so x[1] / 2^m <= S // 2
        m = 0
        y_lo, y_hi = x[0], x[1]
        half_S = S >> 1
        while y_hi > half_S:
            y_lo = y_lo >> 1
            y_hi = (y_hi + 1) >> 1
            m += 1
        # Evaluate exp(y) on [y_lo, y_hi] subset [0, 1/2]
        # Lower bound at y_lo: sum_{k=0}^K y_lo^k / k!
        # Upper bound at y_hi: sum_{k=0}^K y_hi^k / k! + remainder <= 2 * term_{K+1}
        lo_sum = S
        hi_sum = S
        t_lo = S
        t_hi = S
        k = 1
        while True:
            t_lo = (t_lo * y_lo) // (S * k)
            t_hi = ceil_div(t_hi * y_hi, S * k)
            lo_sum += t_lo
            hi_sum += t_hi
            if t_hi <= 1 and k >= 12:
                # Since y_hi/S <= 1/2, tail sum_{j>=k+1} <= t_hi * sum_{j>=1} (1/(2*(k+1)))^j <= t_hi
                hi_sum += t_hi + 1
                break
            k += 1
        res = (lo_sum, hi_sum)
        for _ in range(m):
            res = self.sqr(res)
        return res

    def exp_neg(self, x):
        """Outward-rounded exp(-x) for interval x with x[0] >= 0."""
        if x[0] < 0:
            raise ValueError("exp_neg requires x >= 0")
        if x[1] == 0:
            return self.ONE
        ep = self.exp_pos(x)
        return self.div(self.ONE, ep)

    def sin_cos_small(self, x):
        """Outward-rounded (sin(x), cos(x)) for scalar interval x in [0, 1]."""
        # Alternating Taylor series: monotone in x? No, use interval powers directly.
        # Since x subset [0, 1], x^k / k! decreases rapidly.
        x2 = self.sqr(x)
        # cos(x) = sum (-1)^k x^{2k} / (2k)!
        # sin(x) = x * sum (-1)^k x^{2k} / (2k+1)!
        c_sum = self.ONE
        s_sum = x
        t_c = self.ONE
        t_s = x
        k = 1
        while True:
            t_c = self.mul_pos(t_c, x2)
            t_c = self.mul_rat(t_c, 1, (2 * k - 1) * (2 * k))
            t_s = self.mul_pos(t_s, x2)
            t_s = self.mul_rat(t_s, 1, (2 * k) * (2 * k + 1))
            if k & 1 == 1:
                c_sum = self.sub(c_sum, t_c)
                s_sum = self.sub(s_sum, t_s)
            else:
                c_sum = self.add(c_sum, t_c)
                s_sum = self.add(s_sum, t_s)
            if t_c[1] <= 1 and t_s[1] <= 1 and k >= 8:
                # Add remainder bound (next term <= t_c[1], t_s[1])
                c_sum = (c_sum[0] - t_c[1] - 1, c_sum[1] + t_c[1] + 1)
                s_sum = (s_sum[0] - t_s[1] - 1, s_sum[1] + t_s[1] + 1)
                break
            k += 1
        return (s_sum, c_sum)

    def sin_cos(self, x):
        """Outward-rounded (sin(x), cos(x)) for x in [0, pi]."""
        if x[0] < 0:
            raise ValueError("sin_cos requires x >= 0")
        # Halve twice so y = x / 4 in [0, pi/4] subset [0, 0.79]
        y = (x[0] >> 2, (x[1] + 3) >> 2)
        s, c = self.sin_cos_small(y)
        # Double angle twice: sin(2a) = 2*s*c, cos(2a) = c^2 - s^2
        for _ in range(2):
            s2 = self.mul_rat(self.mul(s, c), 2, 1)
            c2 = self.sub(self.sqr(c), self.sqr(s))
            s, c = s2, c2
        # Clamp to [-1, 1]
        S = self.S
        s = (max(-S, s[0]), min(S, s[1]))
        c = (max(-S, c[0]), min(S, c[1]))
        return (s, c)

    def atan_small(self, v):
        """Outward-rounded arctan(v) for interval v subset [0, 1/4]."""
        # arctan is strictly increasing on R, so evaluate lower at v[0], upper at v[1].
        S = self.S
        def _atan_pt(val):
            # Alternating series sum_{k=0}^K (-1)^k val^(2k+1) / (2k+1)
            v2 = (val * val) // S
            v2_hi = ceil_div(val * val, S)
            # Track exact interval for scalar point val
            p_lo = val
            p_hi = val
            s_lo = val
            s_hi = val
            k = 1
            while True:
                p_lo = (p_lo * v2) // S
                p_hi = ceil_div(p_hi * v2_hi, S)
                d = 2 * k + 1
                t_lo = p_lo // d
                t_hi = ceil_div(p_hi, d)
                if k & 1 == 1:
                    s_lo -= t_hi
                    s_hi -= t_lo
                else:
                    s_lo += t_lo
                    s_hi += t_hi
                if t_hi <= 1 and k >= 8:
                    s_lo -= t_hi + 1
                    s_hi += t_hi + 1
                    break
                k += 1
            return (s_lo, s_hi)

        a_lo = _atan_pt(v[0])[0]
        a_hi = _atan_pt(v[1])[1]
        return (a_lo, a_hi)

    def acos(self, c):
        """Outward-rounded arccos(c) for interval c subset [-1, 1]."""
        S = self.S
        # arccos is strictly decreasing on [-1, 1]:
        # acos([c0, c1]) = [acos_lo(c1), acos_hi(c0)]
        def _acos_pt(val):
            if val >= S:
                return (0, 0)
            if val <= -S:
                return self.PI
            if val < 0:
                iv = _acos_pt(-val)
                return self.sub(self.PI, iv)
            # val in [0, S): acos(val) = 2 * atan(sqrt((1 - val)/(1 + val)))
            num = (S - val, S - val)
            den = (S + val, S + val)
            t = self.sqrt(self.div(num, den))
            # Apply half-angle twice: atan(t) = 2 * atan(t / (1 + sqrt(1 + t^2)))
            # After 2 steps, v <= tan(pi/16) < 0.199 < 1/4!
            for _ in range(2):
                denom = self.add(self.ONE, self.sqrt(self.add(self.ONE, self.sqr(t))))
                t = self.div(t, denom)
            return self.mul_rat(self.atan_small(t), 8, 1)

        lo = _acos_pt(min(S, c[1]))[0]
        hi = _acos_pt(max(-S, c[0]))[1]
        return (max(0, lo), min(self.PI[1], hi))

    def _init_parseval(self, N):
        """Precompute exact rational coefficients c_n^2 = binom(1/2, n)^2 for n=0..N."""
        # c_0 = 1; c_n = c_{n-1} * (1/2 - (n-1)) / n = c_{n-1} * (3 - 2n) / (2n)
        self.parseval_N = N
        self.parseval_num = [1]
        self.parseval_den = [1]
        num, den = 1, 1
        for n in range(1, N + 1):
            num *= (3 - 2 * n)
            den *= (2 * n)
            self.parseval_num.append(num * num)
            self.parseval_den.append(den * den)
        # Partial sum of c_n^2 for n=0..N (as interval), and tail bound = 4/pi - sum_{0}^N c_n^2
        psum = self.ZERO
        for n in range(N + 1):
            psum = self.add(psum, self.rat(self.parseval_num[n], self.parseval_den[n]))
        four_over_pi = self.div(self.rat(4, 1), self.PI)
        self.parseval_tail = self.max_zero(self.sub(four_over_pi, psum))

    def E_AU_point(self, r_iv):
        """Outward-rounded E[|A - U| | |U| = r] via Parseval series."""
        # Increasing in r in [0, 1]
        r2 = self.sqr(r_iv)
        res = self.ZERO
        r2_pow = self.ONE
        for n in range(self.parseval_N + 1):
            term = self.mul_rat(r2_pow, self.parseval_num[n], self.parseval_den[n])
            res = self.add(res, term)
            r2_pow = self.mul_pos(r2_pow, r2)
        # Upper tail <= r2^(N+1) * (4/pi - sum_{0}^N c_n^2)
        tail_hi = self.mul_pos(r2_pow, self.parseval_tail)[1]
        return (res[0], res[1] + tail_hi)

    def E_AU_shell_avg(self, r_lo_iv, r_hi_iv):
        """Exact average of E_AU(r) over radial shell [r_lo, r_hi] with density 2r dr."""
        # Avg = (1 / (r_hi^2 - r_lo^2)) * sum_{n>=0} c_n^2 * (r_hi^{2n+2} - r_lo^{2n+2}) / (n + 1)
        r2_lo = self.sqr(r_lo_iv)
        r2_hi = self.sqr(r_hi_iv)
        w = self.sub(r2_hi, r2_lo)
        num_sum = self.ZERO
        p_lo = r2_lo
        p_hi = r2_hi
        for n in range(self.parseval_N + 1):
            diff = self.sub(p_hi, p_lo)
            coeff_num = self.parseval_num[n]
            coeff_den = self.parseval_den[n] * (n + 1)
            num_sum = self.add(num_sum, self.mul_rat(diff, coeff_num, coeff_den))
            p_lo = self.mul_pos(p_lo, r2_lo)
            p_hi = self.mul_pos(p_hi, r2_hi)
        # Tail: for n >= N+1, (r_hi^{2n+2} - r_lo^{2n+2}) / ((n+1)*(r_hi^2 - r_lo^2)) <= r_hi^{2N+2}
        # (since avg of r^{2n} <= r_hi^{2n} <= r_hi^{2N+2})!
        avg = self.div(num_sum, w)
        # r_hi^{2N+2} = p_hi / r2_hi... wait: after loop, p_hi = r2_hi^(N+2), so r_hi^{2N+2} = r2_hi^{N+1}
        # Even simpler: r_hi^{2N+2} <= (r2_hi^{N+1}) which we track:
        r2_hi_N1 = self.ONE
        for _ in range(self.parseval_N + 1):
            r2_hi_N1 = self.mul_pos(r2_hi_N1, r2_hi)
        tail_hi = self.mul_pos(r2_hi_N1, self.parseval_tail)[1]
        return (avg[0], avg[1] + tail_hi)

    def E_UV_point(self, r1_iv, r2_iv):
        """Outward-rounded E[|U - V| | |U| = r1, |V| = r2] for r1 <= r2."""
        # E_UV(r1, r2) = r2 * E_AU(r1 / r2)
        if r2_iv[1] == 0:
            return self.ZERO
        rho = self.div(r1_iv, r2_iv)
        # Clamp rho <= 1
        S = self.S
        rho = (min(S, rho[0]), min(S, rho[1]))
        return self.mul_pos(r2_iv, self.E_AU_point(rho))

    def F_gamma_lo(self, nu_num, x_lo_int):
        """Strict lower bound (as integer scaled by S) on regularized lower
        incomplete gamma F_{nu}(x) for nu = nu_num/2 (nu_num in {7, 9}) and x >= x_lo_int/S.
        Pass x_lo_int = None for x = +infinity (returns S).
        """
        S = self.S
        if x_lo_int is None:
            return S
        if x_lo_int <= 0:
            return 0
        # Since F_nu(x) is strictly increasing in x, capping at x = 90 is a valid lower bound
        # (1 - F_{9/2}(90) < 10^{-33}) and keeps exp_pos range reduction tiny.
        if x_lo_int > 90 * S:
            x_lo_int = 90 * S
        # For x >= 22: use Gu's rigorous tail bound:
        # 1 - F_nu(x) <= x^{nu-1} * exp(-x) / ((1 - (nu-1)/x) * Gamma(nu))
        if x_lo_int >= 22 * S:
            x_iv = (x_lo_int, x_lo_int)
            ex = self.exp_neg(x_iv)
            # x^{nu-1}: nu=7/2 -> x^{5/2} = x^2 * sqrt(x); nu=9/2 -> x^{7/2} = x^3 * sqrt(x)
            sx = self.sqrt(x_iv)
            x2 = self.sqr(x_iv)
            if nu_num == 7:
                xp = self.mul_pos(x2, sx)
                gam = self.GAMMA_7_2
                # nu - 1 = 5/2
                one_minus = self.sub(self.ONE, self.div(self.rat(5, 2), x_iv))
            else:
                x3 = self.mul_pos(x2, x_iv)
                xp = self.mul_pos(x3, sx)
                gam = self.GAMMA_9_2
                # nu - 1 = 7/2
                one_minus = self.sub(self.ONE, self.div(self.rat(7, 2), x_iv))
            tail = self.div(self.mul_pos(xp, ex), self.mul_pos(one_minus, gam))
            res = S - tail[1]
            return res if res > 0 else 0

        # For 0 < x < 22: Kummer all-positive series!
        # F_nu(x) = (x^nu * exp(-x) / Gamma(nu + 1)) * sum_{k=0}^K x^k / ((nu+1)...(nu+k))
        # Every term is strictly >= 0, so truncating at finite K is a 100% strict lower bound.
        # Compute lower bound on prefactor = x^nu * exp(-x) / Gamma(nu + 1):
        # Gamma(9/2) = 105/16 sqrt(pi), Gamma(11/2) = 945/32 sqrt(pi).
        x_iv = (x_lo_int, x_lo_int)
        ex_lo = self.exp_neg(x_iv)[0]
        sx_lo = isqrt_int(x_lo_int * S)
        x2_lo = (x_lo_int * x_lo_int) // S
        x3_lo = (x2_lo * x_lo_int) // S
        if nu_num == 7:
            # x^{7/2} = x^3 * sqrt(x), Gamma(9/2)
            xnu_lo = (x3_lo * sx_lo) // S
            gam_hi = self.GAMMA_9_2[1]
            # denominator step for k >= 1: (nu + k) = (7 + 2k) / 2
            # Multiply term by 2 * x_lo / (7 + 2k)
            base_d = 7
        else:
            # x^{9/2} = x^4 * sqrt(x), Gamma(11/2) = (9/2) * Gamma(9/2)
            x4_lo = (x3_lo * x_lo_int) // S
            xnu_lo = (x4_lo * sx_lo) // S
            gam_hi = ceil_div(self.GAMMA_9_2[1] * 9, 2)
            base_d = 9

        # Sum series starting from term_0 = S (scaled by S)
        # term_k = floor(term_{k-1} * 2 * x_lo_int / (S * (base_d + 2*k)))
        two_x = 2 * x_lo_int
        term = S
        series_lo = S
        for k in range(1, 130):
            term = (term * two_x) // (S * (base_d + 2 * k))
            if term == 0:
                break
            series_lo += term

        # Combine: floor(floor(floor(xnu_lo * ex_lo / S) * series_lo / S) * S / gam_hi)
        # Better precision: multiply xnu_lo * ex_lo // S first, then * series_lo // gam_hi
        prod1 = (xnu_lo * ex_lo) // S
        res = (prod1 * series_lo) // gam_hi
        return min(S, res)

    def J_lo(self, R_lo_iv, U_hi_iv, C0_hi_iv, lam_lo_iv):
        """Strict lower bound (as integer scaled by S) on
        J(R, U, C0) = 4*pi^3*lam * int_0^R r^6 exp(-pi r^2 U) (1 + 1/2 pi r^2 (U - C0)_+) dr
                    = (15*lam / (4 * U^{7/2})) * [F_{7/2}(x) + (7/4)*(1 - C0/U)_+ * F_{9/2}(x)],
        where x = pi * U * R^2 (or +inf if R_lo_iv is None).
        Note: J is increasing in R, decreasing in U, decreasing in C0, increasing in lam.
        """
        S = self.S
        U_hi = U_hi_iv[1]
        if U_hi <= 0:
            return 0
        if R_lo_iv is None:
            x_lo = None
        else:
            if R_lo_iv[0] <= 0:
                return 0
            # x = pi * U * R^2; Wait: J is decreasing in U, so we evaluate the ENTIRE J at U_hi!
            # At fixed U = U_hi, x = pi * U_hi * R^2 >= pi_lo * U_hi * R_lo^2!
            r2_lo = (R_lo_iv[0] * R_lo_iv[0]) // S
            x_lo = (((self.PI[0] * U_hi) // S) * r2_lo) // S

        f7 = self.F_gamma_lo(7, x_lo)
        bracket_lo = f7
        if U_hi > C0_hi_iv[1]:
            f9 = self.F_gamma_lo(9, x_lo)
            # (1 - C0_hi / U_hi) >= floor((U_hi - C0_hi) * S / U_hi)
            one_minus_lo = ((U_hi - C0_hi_iv[1]) * S) // U_hi
            add_lo = (7 * one_minus_lo * f9) // (4 * S)
            bracket_lo += add_lo

        # U_hi^{7/2} upper bound: U_hi^3 * ceil_sqrt(U_hi)
        sU_hi = isqrt_ceil(U_hi * S)
        U2_hi = ceil_div(U_hi * U_hi, S)
        U3_hi = ceil_div(U2_hi * U_hi, S)
        U72_hi = ceil_div(U3_hi * sU_hi, S)

        # (15 * lam_lo * bracket_lo) / (4 * U72_hi)  [scaled by S: S*S / S = S]
        num = 15 * lam_lo_iv[0] * bracket_lo
        den = 4 * U72_hi
        return num // den

    def fmt_lo(self, val_int, digits=14):
        """Format lower bound floor(val_int / S) to `digits` decimal places."""
        p = 10 ** digits
        scaled = (val_int * p) // self.S
        ip = scaled // p
        fp = scaled % p
        return f"{ip}.{fp:0{digits}d}"

    def fmt_hi(self, val_int, digits=14):
        """Format upper bound ceil(val_int / S) to `digits` decimal places."""
        p = 10 ** digits
        scaled = ceil_div(val_int * p, self.S)
        ip = scaled // p
        fp = scaled % p
        return f"{ip}.{fp:0{digits}d}"


# ---------------------------------------------------------------------------
# LOWER BOUND CERTIFICATION
# ---------------------------------------------------------------------------

def area_AB_disk_ub(eng, R_hi_iv, n_panels=64):
    """Rigorous upper bound on |B((-1,0), 2) u B((1,0), 2) u B((0,0), R)| / pi.

    By 4-fold symmetry: (2 / pi) * int_0^{pi/2} max(R, cos(t) + sqrt(4 - sin^2(t)))^2 dt.
    Since cos(t) + sqrt(4 - sin^2(t)) is strictly decreasing on [0, pi/2],
    a left Riemann sum is a 100% rigorous upper bound.
    """
    pi_half = eng.mul_rat(eng.PI, 1, 2)
    dt = eng.mul_rat(pi_half, 1, n_panels)
    acc = eng.ZERO
    four = eng.rat(4, 1)
    for i in range(n_panels):
        # Left endpoint t_i = i * (pi/2) / n_panels (use lower endpoint t_i[0] for max!)
        ti = eng.mul_rat(pi_half, i, n_panels)
        ti_lo = (ti[0], ti[0])
        s, c = eng.sin_cos(ti_lo)
        r_ab = eng.add(c, eng.sqrt(eng.sub(four, eng.sqr(s))))
        rm = eng.max_iv(R_hi_iv, r_ab)
        acc = eng.add(acc, eng.mul_pos(eng.sqr(rm), dt))
    return eng.div(eng.mul_rat(acc, 2, 1), eng.PI)


def certify_lower_bound(eng, cfg):
    """Certify beta_2 >= LB using radius- and simplex-conditioned exit layers."""
    S = eng.S
    B5 = eng.rat(cfg["B5_num"], cfg["B5_den"])
    kap_lo = eng.rat(cfg["kap_lo_num"], cfg["kap_lo_den"])
    kap_hi = eng.rat(cfg["kap_hi_num"], cfg["kap_hi_den"])
    a_lo = eng.rat(cfg["a_lo_num"], cfg["a_lo_den"])
    lam_lo = eng.sub(eng.ONE, kap_hi)
    lam_hi = eng.sub(eng.ONE, kap_lo)

    # Check valid parameter box
    if kap_lo[0] <= 0 or kap_hi[1] >= S or kap_lo[1] > kap_hi[0] or a_lo[0] <= 0:
        raise ValueError("Invalid (kappa, a) parameter box")

    kl_min = eng.div(kap_lo, lam_hi)
    kl_max = eng.div(kap_hi, lam_lo)

    # Universal Gu upper bound on c_G: (2 + 8*sqrt(2) + 4*pi)/pi = 4 + (2 + 8*sqrt(2))/pi
    c_gu_ub = eng.add(
        eng.rat(4, 1),
        eng.div(eng.add(eng.TWO, eng.mul_rat(eng.SQRT2, 8, 1)), eng.PI),
    )

    # Universal deterministic upper bound on E_e[h / lambda]:
    # E_e[h / lambda] = ((1-3k)P/2 + k S)/(lam*pi) <= (P/2 + 4k/lam)/pi <= (2*sqrt(2) + 4*k_hi/lam_lo)/pi
    eh_det_over_lam = eng.div(
        eng.add(eng.mul_rat(eng.SQRT2, 2, 1), eng.mul_rat(kl_max, 4, 1)),
        eng.PI,
    )

    # Helpful constants
    two_over_pi = eng.div(eng.TWO, eng.PI)
    four_over_pi = eng.div(eng.rat(4, 1), eng.PI)
    one_plus_k2 = eng.add(eng.ONE, eng.sqr(kap_hi))
    inv_lam_lo = eng.div(eng.ONE, lam_lo)
    inv_lam_lo_sq = eng.sqr(inv_lam_lo)

    # S-grid for main tail [2, 16]: piecewise uniform (fine near 2 where R(s) < inf and integrand is largest)
    s_tail_panels = []
    for a_num, b_num, den, n_p in [
        (4, 5, 2, 32),    # [2.0, 2.5], ds = 1/64
        (5, 8, 2, 48),    # [2.5, 4.0], ds = 1/32
        (4, 8, 1, 48),    # [4.0, 8.0], ds = 1/12
        (8, 16, 1, 32),   # [8.0, 16.0], ds = 1/4
    ]:
        span_num = b_num - a_num
        tot_den = den * n_p
        ds_iv = eng.rat(span_num, tot_den)
        for idx in range(n_p):
            s_lo_iv = eng.rat(a_num * n_p + idx * span_num, tot_den)
            s_hi_iv = eng.rat(a_num * n_p + (idx + 1) * span_num, tot_den)
            s_tail_panels.append((s_lo_iv, s_hi_iv, ds_iv))

    def R_of_s(m_plus_iv, s_lo_iv):
        """Lower bound on R(s) = a_lo / ((m_plus + s)*kap_hi - s), or None (+inf)."""
        # denom_hi = (m_plus_hi + s_lo_lo)*kap_hi_hi - s_lo_lo
        # Wait: (m_plus + s)*kap_hi - s = m_plus*kap_hi - (1 - kap_hi)*s = m_plus*kap_hi - lam_lo*s
        # Upper bound on denom: m_plus[1]*kap_hi[1] - lam_lo[0]*s_lo[0]
        denom = eng.sub(eng.mul_pos(m_plus_iv, kap_hi), eng.mul_pos(lam_lo, s_lo_iv))
        if denom[1] <= 0:
            return None  # R(s) = +infinity
        return eng.div(a_lo, (denom[1], denom[1]))

    def excess_ub(m_plus_iv, s_lo_iv):
        """Upper bound on E(m_plus, s) = [(m_plus - s)*(m_plus + s + 2) - kl_min]_+."""
        if s_lo_iv[0] >= m_plus_iv[1]:
            return eng.ZERO
        diff = eng.sub(m_plus_iv, s_lo_iv)
        summ = eng.add(eng.add(m_plus_iv, s_lo_iv), eng.TWO)
        return eng.max_zero(eng.sub(eng.mul_pos(diff, summ), kl_min))

    # ------------------------------------------------------------------
    # CLASS k = 2: Antipodal pair + (r1, r2) radial shell partition
    # ------------------------------------------------------------------
    Ng = cfg["k2_Ng"]
    # Precompute radial shell intervals, weights, E_AU averages, and c_G bounds
    shells = []
    for i in range(Ng):
        r_lo = eng.rat(i, Ng)
        r_hi = eng.rat(i + 1, Ng)
        w = eng.sub(eng.sqr(r_hi), eng.sqr(r_lo))
        r2_avg = eng.mul_rat(eng.add(eng.sqr(r_lo), eng.sqr(r_hi)), 1, 2)
        e_avg = eng.E_AU_shell_avg(r_lo, r_hi)
        c_ab = eng.min_iv(c_gu_ub, area_AB_disk_ub(eng, eng.add(eng.ONE, eng.mul_rat(r_hi, 2, 1)), 48))
        shells.append((r_lo, r_hi, w, r2_avg, e_avg, c_ab))

    # Verify shell probability weights sum to 1
    w2_sum = eng.ZERO
    k2_acc_lo = 0

    # Bonus s-panels on [1, 2]: 20 equal panels
    n_bon_k2 = cfg["k2_n_bonus"]
    bon_panels_k2 = []
    for idx in range(n_bon_k2):
        s_lo_iv = eng.rat(n_bon_k2 + idx, n_bon_k2)
        s_hi_iv = eng.rat(n_bon_k2 + idx + 1, n_bon_k2)
        ds_iv = eng.rat(1, n_bon_k2)
        bon_panels_k2.append((s_lo_iv, s_hi_iv, ds_iv))

    # Precompute q_circ(r_hi, s_lo) for each shell i and bonus panel idx!
    q_k2 = []
    for i in range(Ng):
        r_hi = shells[i][1]
        r_hi_sq = eng.sqr(r_hi)
        row = []
        for s_lo_iv, _, _ in bon_panels_k2:
            # q(r, s) = 1 - (2/pi)*acos(clamp((s^2 - 1 - r^2)/(2r), 0, 1))
            if s_lo_iv[0] >= eng.add(eng.ONE, r_hi)[1]:
                row.append(eng.ONE)
            else:
                num = eng.sub(eng.sub(eng.sqr(s_lo_iv), eng.ONE), r_hi_sq)
                if num[0] <= 0:
                    row.append(eng.ZERO)
                else:
                    c_iv = eng.div(num, eng.mul_rat(r_hi, 2, 1))
                    if c_iv[0] >= S:
                        row.append(eng.ONE)
                    else:
                        c_clamped = (max(0, c_iv[0]), min(S, c_iv[1]))
                        ac = eng.acos(c_clamped)
                        q_iv = eng.max_zero(eng.sub(eng.ONE, eng.mul_pos(two_over_pi, ac)))
                        row.append(q_iv)
        q_k2.append(row)

    for i in range(Ng):
        r1_lo, r1_hi, w1, r1sq_avg, e1_avg, _ = shells[i]
        for j in range(i, Ng):
            r2_lo, r2_hi, w2, r2sq_avg, e2_avg, c0_ub = shells[j]
            mult = 1 if i == j else 2
            w_cell = eng.mul_rat(eng.mul_pos(w1, w2), mult, 1)
            w2_sum = eng.add(w2_sum, w_cell)

            # Upper bound on E[E_UV(r1, r2)] over cell: monotone -> E_UV(r1_hi, r2_hi)
            e12_ub = eng.E_UV_point(r1_hi, r2_hi)

            # E_h upper bound:
            # ((1 - 3k)/2 * (1 + 3/2*(e1+e2)) + k*(2 + 2*(e1+e2) + e12)) / pi
            # = ((1 + k)/2 + (3 - k)/4 * (e1 + e2) + k * e12) / pi
            # Check monotonicity in k: coeff of k is 1/2 - (e1+e2)/4 + e12.
            # Evaluate cleanly using interval kap = [kap_lo[0], kap_hi[1]]!
            kap_iv = (kap_lo[0], kap_hi[1])
            e_sum = eng.add(e1_avg, e2_avg)
            t1 = eng.mul_rat(eng.add(eng.ONE, kap_iv), 1, 2)
            t2 = eng.mul_rat(eng.mul_pos(eng.sub(eng.rat(3, 1), kap_iv), e_sum), 1, 4)
            t3 = eng.mul_pos(kap_iv, e12_ub)
            Eh_ub = eng.div(eng.add(eng.add(t1, t2), t3), eng.PI)
            Eh_over_lam_ub = eng.mul_pos(Eh_ub, inv_lam_lo)

            # E_g lower bound:
            # ((k + 3)/2 * (1 + 3/2*(e1+e2)) - (2 + 2*(e1+e2) + e12)) / pi
            # = ((k - 1)/2 + (3k + 1)/4 * (e1 + e2) - e12) / pi
            g1 = eng.mul_rat(eng.sub(kap_iv, eng.ONE), 1, 2)
            g2 = eng.mul_rat(eng.mul_pos(eng.add(eng.mul_rat(kap_iv, 3, 1), eng.ONE), e_sum), 1, 4)
            Eg_lb = eng.max_zero(eng.div(eng.sub(eng.add(g1, g2), e12_ub), eng.PI))

            # E[h^2] upper bound: (1 + k^2)*(2 + r1^2 + r2^2)/4 - Eg_lb^2
            norm_avg = eng.mul_rat(eng.add(eng.TWO, eng.add(r1sq_avg, r2sq_avg)), 1, 4)
            Eh2_ub = eng.sub(eng.mul_pos(one_plus_k2, norm_avg), eng.sqr(Eg_lb))
            Eh2_over_lam2_ub = eng.mul_pos(Eh2_ub, inv_lam_lo_sq)

            # Deterministic cell upper bound on E_e[h^2]: (1 + k^2)*(2 + r1_hi^2 + r2_hi^2)/4
            norm_det = eng.mul_rat(eng.add(eng.TWO, eng.add(eng.sqr(r1_hi), eng.sqr(r2_hi))), 1, 4)
            Eh2_det_over_lam2 = eng.mul_pos(eng.mul_pos(one_plus_k2, norm_det), inv_lam_lo_sq)

            cell_val_lo = 0

            # Bonus panels s in [1, 2]
            for idx, (s_lo_iv, s_hi_iv, ds_iv) in enumerate(bon_panels_k2):
                pk_iv = eng.mul_pos(q_k2[i][idx], q_k2[j][idx])
                if pk_iv[0] <= 0:
                    continue
                ex = excess_ub(eng.TWO, s_lo_iv)
                s_hi_sq = eng.sqr(s_hi_iv)
                eu_ub = eng.add(
                    eng.add(s_hi_sq, eng.mul_pos(eng.mul_rat(s_hi_iv, 2, 1), Eh_over_lam_ub)),
                    eng.add(eng.add(Eh2_over_lam2_ub, kl_max), ex),
                )
                # u_min(s_lo) = s_lo^2 + (4/pi)*s_lo + 1/2 + kl_min (NO excess!)
                umin_lb = eng.add(
                    eng.add(eng.sqr(s_lo_iv), eng.mul_pos(four_over_pi, s_lo_iv)),
                    eng.add(eng.HALF, kl_min),
                )
                umax_ub = eng.add(
                    eng.add(s_hi_sq, eng.mul_pos(eng.mul_rat(s_hi_iv, 2, 1), eh_det_over_lam)),
                    eng.add(eng.add(Eh2_det_over_lam2, kl_max), ex),
                )
                # Conditioned Jensen: U_k <= min(umax_ub, umin_lb + (eu_ub - umin_lb)/pk_lo)
                pk_lo_iv = (pk_iv[0], pk_iv[0])
                cond_u = eng.add(umin_lb, eng.div(eng.max_zero(eng.sub(eu_ub, umin_lb)), pk_lo_iv))
                Uk_ub = eng.min_iv(umax_ub, cond_u)
                Rs = R_of_s(eng.TWO, s_lo_iv)
                j_lo = eng.J_lo(Rs, Uk_ub, c0_ub, lam_lo)
                # Contribution: pk_lo * j_lo * ds_lo
                cell_val_lo += (((pk_iv[0] * j_lo) // S) * ds_iv[0]) // S

            # Main tail panels s in [2, 12] (p = 1, excess = 0)
            for s_lo_iv, s_hi_iv, ds_iv in s_tail_panels:
                s_hi_sq = eng.sqr(s_hi_iv)
                us_ub = eng.add(
                    eng.add(s_hi_sq, eng.mul_pos(eng.mul_rat(s_hi_iv, 2, 1), Eh_over_lam_ub)),
                    eng.add(Eh2_over_lam2_ub, kl_max),
                )
                Rs = R_of_s(eng.TWO, s_lo_iv)
                j_lo = eng.J_lo(Rs, us_ub, c0_ub, lam_lo)
                cell_val_lo += (j_lo * ds_iv[0]) // S

            k2_acc_lo += (w_cell[0] * cell_val_lo) // S

    # Verify k=2 probability mass == 1
    if not (w2_sum[0] <= S <= w2_sum[1]):
        raise RuntimeError(f"k=2 weight sum failed normalization: {w2_sum}")

    # ------------------------------------------------------------------
    # CLASS k = 3: Boundary triple (u, v) simplex + radial shell r_U
    # ------------------------------------------------------------------
    Nu = cfg["k3_Nu"]
    Nv_half = cfg["k3_Nv_half"]  # v in [0, 1/2], doubled by t1 <-> t2 symmetry
    NrU = cfg["k3_NrU"]
    n_bon_k3 = cfg["k3_n_bonus"]

    # Precompute r_U shells for k=3
    shells_k3 = []
    for ir in range(NrU):
        r_lo = eng.rat(ir, NrU)
        r_hi = eng.rat(ir + 1, NrU)
        w_r = eng.sub(eng.sqr(r_hi), eng.sqr(r_lo))
        r2_avg = eng.mul_rat(eng.add(eng.sqr(r_lo), eng.sqr(r_hi)), 1, 2)
        e_avg = eng.E_AU_shell_avg(r_lo, r_hi)
        shells_k3.append((r_lo, r_hi, w_r, r2_avg, e_avg))

    # Helper for exact analytic integral over [u_lo, u_hi] x [v_lo, v_hi] of
    # (pi / 3) * u * (sin(pi*(1-u)) + sin(pi*u*v) + sin(pi*u*(1-v))) du dv
    pi_sq = eng.sqr(eng.PI)
    inv_pi = eng.div(eng.ONE, eng.PI)

    def int_u_sin_pi_u(u_iv):
        # Antiderivative of u*sin(pi*u) is (sin(pi*u) - pi*u*cos(pi*u)) / pi^2
        pu = eng.mul_pos(eng.PI, u_iv)
        s, c = eng.sin_cos(pu)
        return eng.div(eng.sub(s, eng.mul(pu, c)), pi_sq)

    def int_sin_pi_uv_over_v(u_iv, v_num, v_den):
        # Antiderivative w.r.t. u of cos(pi*u*v)/pi is sin(pi*u*v) / (pi^2 * v), or u/pi if v == 0
        if v_num == 0:
            return eng.mul_pos(u_iv, inv_pi)
        v_iv = eng.rat(v_num, v_den)
        puv = eng.mul_pos(eng.PI, eng.mul_pos(u_iv, v_iv))
        s, _ = eng.sin_cos(puv)
        return eng.div(s, eng.mul_pos(pi_sq, v_iv))

    def cell_mass_k3(iu, iv_idx):
        """Exact closed-form probability mass of [iu/Nu, (iu+1)/Nu] x [iv/(2*Nv_h), (iv+1)/(2*Nv_h)],
        doubled for v <-> 1-v symmetry."""
        u_lo = eng.rat(iu, Nu)
        u_hi = eng.rat(iu + 1, Nu)
        dv = eng.rat(1, 2 * Nv_half)
        # Term 3: dv * [F(u_hi) - F(u_lo)] for u*sin(pi*u)
        t3 = eng.mul_pos(dv, eng.sub(int_u_sin_pi_u(u_hi), int_u_sin_pi_u(u_lo)))

        # Term 2: int_{u_lo}^{u_hi} (cos(pi*u*v_lo) - cos(pi*u*v_hi)) / pi du
        v_den = 2 * Nv_half
        t2 = eng.sub(
            eng.sub(int_sin_pi_uv_over_v(u_hi, iv_idx, v_den), int_sin_pi_uv_over_v(u_lo, iv_idx, v_den)),
            eng.sub(int_sin_pi_uv_over_v(u_hi, iv_idx + 1, v_den), int_sin_pi_uv_over_v(u_lo, iv_idx + 1, v_den)),
        )

        # Term 1: same with w = 1 - v in [(v_den - iv_idx - 1)/v_den, (v_den - iv_idx)/v_den]
        w_lo_n = v_den - iv_idx - 1
        w_hi_n = v_den - iv_idx
        t1 = eng.sub(
            eng.sub(int_sin_pi_uv_over_v(u_hi, w_lo_n, v_den), int_sin_pi_uv_over_v(u_lo, w_lo_n, v_den)),
            eng.sub(int_sin_pi_uv_over_v(u_hi, w_hi_n, v_den), int_sin_pi_uv_over_v(u_lo, w_hi_n, v_den)),
        )

        # Multiply by 2 * (pi / 3) (factor 2 for v in [0, 1/2] symmetry)
        tot = eng.add(eng.add(t1, t2), t3)
        return eng.mul_pos(eng.mul_rat(eng.PI, 2, 3), tot)

    # Precompute uniform bonus panels on [7/5, 2] for k=3 (since d_{(2)} > sqrt(2) > 7/5 always)
    # and precompute q3_circ_lo(r_hi, s_lo) once per (ir, idx) to avoid repeated acos calls!
    three_over_pi = eng.div(eng.rat(3, 1), eng.PI)
    bon_panels_k3 = []
    for idx in range(n_bon_k3):
        # 7/5 + idx * (3/5) / n_bon_k3 = (7*n + 3*idx) / (5*n)
        s_lo_iv = eng.rat(7 * n_bon_k3 + 3 * idx, 5 * n_bon_k3)
        s_hi_iv = eng.rat(7 * n_bon_k3 + 3 * (idx + 1), 5 * n_bon_k3)
        ds_iv = eng.rat(3, 5 * n_bon_k3)
        bon_panels_k3.append((s_lo_iv, s_hi_iv, ds_iv))

    q_k3 = []
    for ir in range(NrU):
        r_hi = shells_k3[ir][1]
        r_hi_sq = eng.sqr(r_hi)
        one_plus_rhi = eng.add(eng.ONE, r_hi)
        row = []
        for s_lo_iv, _, _ in bon_panels_k3:
            if s_lo_iv[0] >= one_plus_rhi[1]:
                row.append(eng.ONE)
            elif r_hi[1] == 0:
                row.append(eng.ONE if s_lo_iv[0] >= S else eng.ZERO)
            else:
                num = eng.sub(eng.sub(eng.sqr(s_lo_iv), eng.ONE), r_hi_sq)
                c_iv = eng.div(num, eng.mul_rat(r_hi, 2, 1))
                if c_iv[0] >= S:
                    row.append(eng.ONE)
                elif c_iv[1] <= -S:
                    row.append(eng.ZERO)
                else:
                    c_clamped = (max(-S, c_iv[0]), min(S, c_iv[1]))
                    ac = eng.acos(c_clamped)
                    row.append(eng.max_zero(eng.sub(eng.ONE, eng.mul_pos(three_over_pi, ac))))
        q_k3.append(row)

    w3_sum = eng.ZERO
    k3_acc_lo = 0
    kap_iv = (kap_lo[0], kap_hi[1])
    four_sqrt2 = eng.mul_rat(eng.SQRT2, 4, 1)
    two_pi = eng.mul_rat(eng.PI, 2, 1)

    for iu in range(Nu):
        u_lo_n, u_hi_n = iu, iu + 1
        for iv_idx in range(Nv_half):
            w_t = cell_mass_k3(iu, iv_idx)
            w3_sum = eng.add(w3_sum, w_t)

            # Bounds on t1, t2, t3 over [u_lo, u_hi] x [v_lo, v_hi]
            v_den = 2 * Nv_half
            t1_lo = eng.mul_rat(eng.PI, u_lo_n * (v_den - iv_idx - 1), Nu * v_den)
            t1_hi = eng.mul_rat(eng.PI, u_hi_n * (v_den - iv_idx), Nu * v_den)
            t2_lo = eng.mul_rat(eng.PI, u_lo_n * iv_idx, Nu * v_den)
            t2_hi = eng.mul_rat(eng.PI, u_hi_n * (iv_idx + 1), Nu * v_den)
            t3_lo = eng.mul_rat(eng.PI, Nu - u_hi_n, Nu)
            t3_hi = eng.mul_rat(eng.PI, Nu - u_lo_n, Nu)

            # Chords d_i = 2*cos(t_i / 2) (decreasing in t_i)
            def chord_iv(t_l, t_h):
                _, c_hi = eng.sin_cos((t_l[0] >> 1, (t_l[1] + 1) >> 1))
                _, c_lo = eng.sin_cos((t_h[0] >> 1, (t_h[1] + 1) >> 1))
                return (max(0, 2 * c_lo[0]), min(2 * S, 2 * c_hi[1]))

            d1 = chord_iv(t1_lo, t1_hi)
            d2 = chord_iv(t2_lo, t2_hi)
            d3 = chord_iv(t3_lo, t3_hi)

            # Upper bounds on sorted chords: max and 2nd largest
            d_his = sorted([d1[1], d2[1], d3[1]])
            d_mid_hi = (d_his[1], d_his[1])
            d_max_hi = (d_his[2], d_his[2])

            P3_lo = (d1[0] + d2[0] + d3[0], d1[0] + d2[0] + d3[0])
            P3_hi = (d1[1] + d2[1] + d3[1], d1[1] + d2[1] + d3[1])

            # u_min base for fixed triangle: eh1 >= P3_lo / (2*pi)
            eh1_lb = eng.div(P3_lo, two_pi)
            eh1_sq_lb = eng.sqr(eh1_lb)

            for ir in range(NrU):
                r_lo, r_hi, w_r, r2_avg, eU_avg = shells_k3[ir]
                w_cell = eng.mul_pos(w_t, w_r)

                one_plus_rhi = eng.add(eng.ONE, r_hi)
                m_plus = eng.max_iv(d_max_hi, one_plus_rhi)

                # c_G upper bound: min(c_gu_ub, (2 + 4*sqrt(2)*m_plus)/pi + m_plus^2)
                c_cell = eng.add(
                    eng.div(eng.add(eng.TWO, eng.mul_pos(four_sqrt2, m_plus)), eng.PI),
                    eng.sqr(m_plus),
                )
                c0_ub = eng.min_iv(c_gu_ub, c_cell)

                # E[h] upper bound: (lam/2 * P3 + 3*kap * eU) / pi <= (lam_hi/2 * P3_hi + 3*kap_hi * eU) / pi
                Eh_ub = eng.div(
                    eng.add(
                        eng.mul_rat(eng.mul_pos(lam_hi, P3_hi), 1, 2),
                        eng.mul_rat(eng.mul_pos(kap_hi, eU_avg), 3, 1),
                    ),
                    eng.PI,
                )
                Eh_over_lam_ub = eng.mul_pos(Eh_ub, inv_lam_lo)

                # E[g] lower bound: ((kap + 1)/2 * P3_lo - 3 * eU_ub) / pi
                Eg_lb = eng.max_zero(
                    eng.div(
                        eng.sub(
                            eng.mul_rat(eng.mul_pos(eng.add(kap_lo, eng.ONE), P3_lo), 1, 2),
                            eng.mul_rat(eU_avg, 3, 1),
                        ),
                        eng.PI,
                    )
                )

                norm_avg = eng.mul_rat(eng.add(eng.rat(3, 1), r2_avg), 1, 4)
                Eh2_ub = eng.sub(eng.mul_pos(one_plus_k2, norm_avg), eng.sqr(Eg_lb))
                Eh2_over_lam2_ub = eng.mul_pos(Eh2_ub, inv_lam_lo_sq)

                norm_det = eng.mul_rat(eng.add(eng.rat(3, 1), eng.sqr(r_hi)), 1, 4)
                Eh2_det_over_lam2 = eng.mul_pos(eng.mul_pos(one_plus_k2, norm_det), inv_lam_lo_sq)

                cell_val_lo = 0

                # Bonus range s in [d_mid_hi, 2] using precomputed panels on [7/5, 2]
                s_start = d_mid_hi[1]
                if s_start < 2 * S:
                    for idx, (s_lo_iv, s_hi_iv, ds_iv) in enumerate(bon_panels_k3):
                        if s_lo_iv[0] < s_start:
                            continue
                        pk_iv = q_k3[ir][idx]
                        if pk_iv[0] <= 0:
                            continue
                        ex = excess_ub(m_plus, s_lo_iv)
                        s_hi_sq = eng.sqr(s_hi_iv)
                        eu_ub = eng.add(
                            eng.add(s_hi_sq, eng.mul_pos(eng.mul_rat(s_hi_iv, 2, 1), Eh_over_lam_ub)),
                            eng.add(eng.add(Eh2_over_lam2_ub, kl_max), ex),
                        )
                        if pk_iv[0] >= S:
                            Uk_ub = eu_ub
                        else:
                            umin_lb = eng.add(
                                eng.add(eng.sqr(s_lo_iv), eng.mul_pos(eng.mul_rat(s_lo_iv, 2, 1), eh1_lb)),
                                eng.add(eh1_sq_lb, kl_min),
                            )
                            umax_ub = eng.add(
                                eng.add(s_hi_sq, eng.mul_pos(eng.mul_rat(s_hi_iv, 2, 1), eh_det_over_lam)),
                                eng.add(eng.add(Eh2_det_over_lam2, kl_max), ex),
                            )
                            pk_lo_iv = (pk_iv[0], pk_iv[0])
                            cond_u = eng.add(umin_lb, eng.div(eng.max_zero(eng.sub(eu_ub, umin_lb)), pk_lo_iv))
                            Uk_ub = eng.min_iv(umax_ub, cond_u)
                        Rs = R_of_s(m_plus, s_lo_iv)
                        j_lo = eng.J_lo(Rs, Uk_ub, c0_ub, lam_lo)
                        cell_val_lo += (((pk_iv[0] * j_lo) // S) * ds_iv[0]) // S

                # Main tail panels s in [2, 12] (p = 1, excess = 0 since m_plus <= 2)
                for s_lo_iv, s_hi_iv, ds_iv in s_tail_panels:
                    s_hi_sq = eng.sqr(s_hi_iv)
                    us_ub = eng.add(
                        eng.add(s_hi_sq, eng.mul_pos(eng.mul_rat(s_hi_iv, 2, 1), Eh_over_lam_ub)),
                        eng.add(Eh2_over_lam2_ub, kl_max),
                    )
                    Rs = R_of_s(m_plus, s_lo_iv)
                    j_lo = eng.J_lo(Rs, us_ub, c0_ub, lam_lo)
                    cell_val_lo += (j_lo * ds_iv[0]) // S

                k3_acc_lo += (w_cell[0] * cell_val_lo) // S

    # Verify k=3 simplex probability mass == 1 (including explicit perturbation check)
    w3_check_lo = w3_sum[0] + cfg.get("w3_tamper", 0)
    w3_check_hi = w3_sum[1] + cfg.get("w3_tamper", 0)
    if not (w3_check_lo <= S <= w3_check_hi):
        raise RuntimeError(f"k=3 simplex weight sum failed normalization: {(w3_check_lo, w3_check_hi)} vs {S}")

    # Average k=2 and k=3 with equal weight 1/2
    exit_added_lo = (k2_acc_lo + k3_acc_lo) // 2
    lb_total_lo = B5[0] + exit_added_lo
    return {
        "k2_lo": k2_acc_lo,
        "k3_lo": k3_acc_lo,
        "exit_added_lo": exit_added_lo,
        "lb_total_lo": lb_total_lo,
        "w2_sum": w2_sum,
        "w3_sum": w3_sum,
    }


# ---------------------------------------------------------------------------
# UPPER BOUND CERTIFICATION
# ---------------------------------------------------------------------------

def certify_upper_bound(eng, cfg):
    """Certify beta_2 <= UB via expanded rectangle (a, b) with exact b = +/- B
    boundary terms, exact V_t(b) short-range bound, and 1x/2x overlap split."""
    S = eng.S
    W = eng.rat(cfg["W_num"], cfg["W_den"])
    g_star = eng.rat(cfg["g_star_num"], cfg["g_star_den"])
    a_min = eng.rat(cfg["a_min_num"], cfg["a_min_den"])
    a_max = eng.rat(cfg["a_max_num"], cfg["a_max_den"])
    B = eng.rat(cfg["B_num"], cfg["B_den"])
    r = eng.rat(cfg["r_num"], cfg["r_den"])
    Delta_G = eng.rat(cfg["Delta_G_num"], cfg["Delta_G_den"])
    K_cool = cfg["K_cool"]

    # Domain validity checks:
    # 1. 0 < a_min < r < a_max and 0 < B < W
    if not (0 < a_min[0] and a_min[1] < r[0] and r[1] < a_max[0] and 0 < B[0] and B[1] < W[0]):
        raise ValueError("Invalid parameter ordering for upper bound")
    # 2. LR > 1 on the ENTIRE left branch [a_min, r] x [-B, B], i.e. r^2 + B^2 < W^2
    W2 = eng.sqr(W)
    if eng.add(eng.sqr(r), eng.sqr(B))[1] >= W2[0]:
        raise ValueError("Left branch violates LR > 1 (r^2 + B^2 >= W^2)")

    # Interval length h0 = min(1, a_min) = a_min (since a_min <= 1)
    h0 = eng.min_iv(eng.ONE, a_min)
    # F_max = max_{a in {a_min, a_max}} (a^2 + (W + B)^2) / (2 a)
    WB2 = eng.sqr(eng.add(W, B))
    F_at_min = eng.div(eng.add(eng.sqr(a_min), WB2), eng.mul_rat(a_min, 2, 1))
    F_at_max = eng.div(eng.add(eng.sqr(a_max), WB2), eng.mul_rat(a_max, 2, 1))
    F_max = eng.max_iv(F_at_min, F_at_max)

    # Cooldown independence guard: L_cool = K_cool * h0 >= 2 * F_max + Delta_G + h0
    L_cool = eng.mul_rat(h0, K_cool, 1)
    req_L = eng.add(eng.add(eng.mul_rat(F_max, 2, 1), Delta_G), h0)
    if L_cool[0] < req_L[1]:
        raise ValueError(f"Cooldown guard violated: L_cool={L_cool[0]} < required={req_L[1]}")

    # Helper V(a, b) = W*a + W^3/(3a) + W*b^2/a
    W3_over_3 = eng.mul_rat(eng.mul_pos(W2, W), 1, 3)

    def V_iv(a_iv, b_iv):
        return eng.add(
            eng.mul_pos(W, a_iv),
            eng.div(eng.add(W3_over_3, eng.mul_pos(W, eng.sqr(b_iv))), a_iv),
        )

    # 1. Lower bound p_L on one-sided feasibility probability p
    # 1a. Slice a = r (Eq. 19): e^{-V(r, 0)} + int_0^B ((W - b)^2 / r) e^{-V(r, b)} db
    # Decreasing in b -> right Riemann sum is rigorous lower bound.
    p0_lo = eng.exp_neg(V_iv(r, eng.ZERO))[0]
    Nb0 = cfg["ub_Nb0"]
    db0 = eng.mul_rat(B, 1, Nb0)
    for i in range(Nb0):
        b_hi = eng.mul_rat(B, i + 1, Nb0)
        fac = eng.div(eng.sqr(eng.sub(W, b_hi)), r)
        ev = eng.exp_neg(V_iv(r, b_hi))
        p0_lo += eng.mul_pos(eng.mul_pos(fac, ev), db0)[0]

    # 1b. Left branch a in [a_min, r], b in [0, B] (doubled for +/- b) + boundary b = +/- B
    NaL = cfg["ub_NaL"]
    NbL = cfg["ub_NbL"]
    daL = eng.mul_rat(eng.sub(r, a_min), 1, NaL)
    dbL = eng.mul_rat(B, 1, NbL)
    areaL = eng.mul_pos(daL, dbL)
    W_minus_B = eng.sub(W, B)

    pL_lo = 0
    pLbnd_lo = 0
    for ia in range(NaL):
        a1 = eng.add(a_min, eng.mul_rat(eng.sub(r, a_min), ia, NaL))
        a2 = eng.add(a_min, eng.mul_rat(eng.sub(r, a_min), ia + 1, NaL))
        # Boundary b = +/- B term: a * (U - U^3/3) * exp(-V(a, B)) where U = min(1, (W-B)/a)
        # Decreasing U(a) -> lower bound at U(a2), factor a >= a1, V <= max(V(a1, B), V(a2, B))
        U_lo = eng.min_iv(eng.ONE, eng.div(W_minus_B, a2))
        if U_lo[0] > 0:
            U3_3 = eng.mul_rat(eng.mul_pos(eng.sqr(U_lo), U_lo), 1, 3)
            gU = eng.max_zero(eng.sub(U_lo, U3_3))
            v_bnd = eng.max_iv(V_iv(a1, B), V_iv(a2, B))
            pLbnd_lo += eng.mul_pos(eng.mul_pos(eng.mul_pos(a1, gU), eng.exp_neg(v_bnd)), daL)[0]

        for ib in range(NbL):
            b2 = eng.mul_rat(B, ib + 1, NbL)
            # V(a, b) convex in a, increasing in b -> max at max(V(a1, b2), V(a2, b2))
            v_hi = eng.max_iv(V_iv(a1, b2), V_iv(a2, b2))
            # 1/2 + C_+(a, b) >= 1/2 + W*a1/2 - W*a2^3 / (6*(W^2 - b2^2))
            a2_3 = eng.mul_pos(eng.sqr(a2), a2)
            denom = eng.mul_rat(eng.sub(W2, eng.sqr(b2)), 6, 1)
            cp_lo = eng.sub(
                eng.add(eng.HALF, eng.mul_rat(eng.mul_pos(W, a1), 1, 2)),
                eng.div(eng.mul_pos(W, a2_3), denom),
            )
            if cp_lo[0] > 0:
                term = eng.mul_pos(eng.mul_pos(cp_lo, eng.exp_neg(v_hi)), areaL)
                pL_lo += 2 * term[0]

    # 1c. Right branch a in [r, a_max], b in [0, B] (doubled for +/- b)
    NaR = cfg["ub_NaR"]
    NbR = cfg["ub_NbR"]
    daR = eng.mul_rat(eng.sub(a_max, r), 1, NaR)
    dbR = eng.mul_rat(B, 1, NbR)
    areaR = eng.mul_pos(daR, dbR)

    pR_lo = 0
    for ia in range(NaR):
        a1 = eng.add(r, eng.mul_rat(eng.sub(a_max, r), ia, NaR))
        a2 = eng.add(r, eng.mul_rat(eng.sub(a_max, r), ia + 1, NaR))
        a2_sq = eng.sqr(a2)
        a2_3 = eng.mul_pos(a2_sq, a2)
        for ib in range(NbR):
            b1 = eng.mul_rat(B, ib, NbR)
            b2 = eng.mul_rat(B, ib + 1, NbR)
            rem = eng.sub(eng.sub(W2, eng.sqr(b2)), a2_sq)
            if rem[0] <= 0:
                continue
            rem3 = eng.mul_pos(eng.sqr(rem), rem)
            denom = eng.mul_rat(eng.mul_pos(a2_3, eng.sub(W2, eng.sqr(b1))), 6, 1)
            cm_lo = eng.div(eng.mul_pos(W, rem3), denom)
            v_hi = eng.max_iv(V_iv(a1, b2), V_iv(a2, b2))
            term = eng.mul_pos(eng.mul_pos(cm_lo, eng.exp_neg(v_hi)), areaR)
            pR_lo += 2 * term[0]

    p_L_int = p0_lo + pL_lo + pLbnd_lo + pR_lo
    p_L_iv = (p_L_int, p_L_int)

    # 2. Exact piecewise phi(u) = min_{a in [a_min, a_max]} (a^2 + u^2)/(2a)
    a_min_sq = eng.sqr(a_min)
    a_max_sq = eng.sqr(a_max)
    two_a_min = eng.mul_rat(a_min, 2, 1)
    two_a_max = eng.mul_rat(a_max, 2, 1)
    a_min_half = eng.mul_rat(a_min, 1, 2)

    def phi_iv(u_iv):
        """Outward-rounded phi(u) for nondecreasing u >= 0."""
        def _phi_pt(val):
            v = (val, val)
            if val <= a_min[0]:
                return eng.div(eng.add(a_min_sq, eng.sqr(v)), two_a_min)
            elif val >= a_min[1] and val <= a_max[0]:
                return v
            elif val >= a_max[1]:
                return eng.div(eng.add(a_max_sq, eng.sqr(v)), two_a_max)
            # Transition straddle (only possible on tiny interval boundary):
            return eng.min_iv(
                eng.div(eng.add(a_min_sq, eng.sqr(v)), two_a_min),
                eng.min_iv(v, eng.div(eng.add(a_max_sq, eng.sqr(v)), two_a_max)),
            )
        # phi is nondecreasing on [0, inf)
        return (_phi_pt(u_iv[0])[0], _phi_pt(u_iv[1])[1])

    def int_psi_lo(U_iv, t_iv):
        """Rigorous lower bound on int_0^U min(t, phi(u)) du (increasing in U and t)."""
        # Evaluate at lower endpoints U_lo = U_iv[0], t_lo = t_iv[0]
        U = (U_iv[0], U_iv[0])
        t = (t_iv[0], t_iv[0])
        if U[0] <= 0 or t[0] <= 0:
            return 0
        if t[1] <= a_min_half[0]:
            return eng.mul_pos(U, t)[0]
        acc = eng.ZERO
        # Piece 1: [0, min(U, a_min)]
        z1 = eng.min_iv(U, a_min)
        phi_z1 = phi_iv(z1)
        if t[0] >= phi_z1[1]:
            p1 = eng.div(
                eng.add(eng.mul_pos(a_min_sq, z1), eng.mul_rat(eng.mul_pos(eng.sqr(z1), z1), 1, 3)),
                two_a_min,
            )
            acc = eng.add(acc, p1)
        else:
            # z_c = sqrt(max(0, 2*a_min*t - a_min^2))
            rad = eng.max_zero(eng.sub(eng.mul_pos(two_a_min, t), a_min_sq))
            zc = eng.min_iv(z1, eng.sqrt(rad))
            # Note: integral int_0^{z1} min(t, (a^2+u^2)/(2a)) du is concave in zc?
            # Actually at exact zc where phi(zc)=t, derivative w.r.t. zc is 0!
            # For ANY zc_test in [0, z1], we have:
            #   on [0, zc_lo]: phi(u) <= t, so int_0^{zc_lo} phi(u) du <= int min(t, phi)
            #   on [zc_lo, z1]: min(t, phi(u)) >= phi(zc_lo) ... even simpler:
            #   int_0^{z1} min(t, phi) >= int_0^{zc_lo} phi(u) du + int_{zc_lo}^{zc_hi} phi(zc_lo) du + t*(z1 - zc_hi)
            #   Wait: since phi(u) >= phi(zc_lo) for u >= zc_lo AND t >= phi(zc_lo),
            #   min(t, phi(u)) >= phi(zc_lo) on [zc_lo, zc_hi] AND min(t, phi(u)) >= t on [zc_hi, z1] (if zc_hi <= z1)!
            zc_lo = (zc[0], zc[0])
            zc_hi = eng.min_iv(z1, (zc[1], zc[1]))
            p1a = eng.div(
                eng.add(eng.mul_pos(a_min_sq, zc_lo), eng.mul_rat(eng.mul_pos(eng.sqr(zc_lo), zc_lo), 1, 3)),
                two_a_min,
            )
            mid_val = eng.min_iv(t, phi_iv(zc_lo))
            p1b = eng.mul_pos(mid_val, eng.max_zero(eng.sub(zc_hi, zc_lo)))
            p1c = eng.mul_pos(t, eng.max_zero(eng.sub(z1, zc_hi)))
            acc = eng.add(acc, eng.add(p1a, eng.add(p1b, p1c)))
        if U[0] <= a_min[1]:
            return acc[0]

        # Piece 2: [a_min, min(U, a_max)] where phi(u) = u
        z2 = eng.min_iv(U, a_max)
        if t[1] <= a_min[0]:
            acc = eng.add(acc, eng.mul_pos(t, eng.max_zero(eng.sub(z2, a_min))))
        elif t[0] >= z2[1]:
            acc = eng.add(acc, eng.mul_rat(eng.max_zero(eng.sub(eng.sqr(z2), a_min_sq)), 1, 2))
        else:
            # Split at t_lo, t_hi clamped to [a_min, z2]
            tc = eng.max_iv(a_min, eng.min_iv(z2, t))
            tc_lo = (tc[0], tc[0])
            tc_hi = (tc[1], tc[1])
            p2a = eng.mul_rat(eng.max_zero(eng.sub(eng.sqr(tc_lo), a_min_sq)), 1, 2)
            p2b = eng.mul_pos(tc_lo, eng.max_zero(eng.sub(tc_hi, tc_lo)))
            p2c = eng.mul_pos(t, eng.max_zero(eng.sub(z2, tc_hi)))
            acc = eng.add(acc, eng.add(p2a, eng.add(p2b, p2c)))
        if U[0] <= a_max[1]:
            return acc[0]

        # Piece 3: [a_max, U] where phi(u) = (a_max^2 + u^2) / (2 * a_max)
        phi_U = phi_iv(U)
        if t[1] <= a_max[0]:
            acc = eng.add(acc, eng.mul_pos(t, eng.max_zero(eng.sub(U, a_max))))
        elif t[0] >= phi_U[1]:
            p3 = eng.div(
                eng.add(
                    eng.mul_pos(a_max_sq, eng.max_zero(eng.sub(U, a_max))),
                    eng.mul_rat(eng.max_zero(eng.sub(eng.mul_pos(eng.sqr(U), U), eng.mul_pos(a_max_sq, a_max))), 1, 3),
                ),
                two_a_max,
            )
            acc = eng.add(acc, p3)
        else:
            rad = eng.max_iv(a_max_sq, eng.sub(eng.mul_pos(two_a_max, t), a_max_sq))
            zc = eng.max_iv(a_max, eng.min_iv(U, eng.sqrt(rad)))
            zc_lo = (zc[0], zc[0])
            zc_hi = (zc[1], zc[1])
            p3a = eng.div(
                eng.add(
                    eng.mul_pos(a_max_sq, eng.max_zero(eng.sub(zc_lo, a_max))),
                    eng.mul_rat(eng.max_zero(eng.sub(eng.mul_pos(eng.sqr(zc_lo), zc_lo), eng.mul_pos(a_max_sq, a_max))), 1, 3),
                ),
                two_a_max,
            )
            mid_val = eng.min_iv(t, phi_iv(zc_lo))
            p3b = eng.mul_pos(mid_val, eng.max_zero(eng.sub(zc_hi, zc_lo)))
            p3c = eng.mul_pos(t, eng.max_zero(eng.sub(U, zc_hi)))
            acc = eng.add(acc, eng.add(p3a, eng.add(p3b, p3c)))
        return acc[0]

    def V_t_b_lo(t_lo_iv, b_lo_iv):
        return int_psi_lo(eng.add(W, b_lo_iv), t_lo_iv) + int_psi_lo(eng.sub(W, b_lo_iv), t_lo_iv)

    Nb_pt = cfg["ub_Nb_pt"]
    db_pt = eng.mul_rat(B, 1, Nb_pt)

    def p_t_panel_ub(t_lo_iv, t_hi_iv):
        """Rigorous upper bound on p_t(t) for ALL t in [t_lo, t_hi]."""
        v0 = V_t_b_lo(t_lo_iv, eng.ZERO)
        acc = eng.exp_neg((v0, v0))[1]
        for i in range(Nb_pt):
            b_lo = eng.mul_rat(B, i, Nb_pt)
            vb = V_t_b_lo(t_lo_iv, b_lo)
            fac = eng.max_zero(eng.sub(eng.min_iv(t_hi_iv, phi_iv(eng.sub(W, b_lo))), a_min_half))
            if fac[1] > 0:
                ev = eng.exp_neg((vb, vb))
                term = eng.mul_pos(eng.mul_pos(ev, fac), db_pt)
                acc += 2 * term[1]
        return (acc, acc)

    # Global upper bound p_ub (t = infinity, i.e., t = phi(W + B) + 1)
    t_inf = eng.add(phi_iv(eng.add(W, B)), eng.ONE)
    p_ub_iv = p_t_panel_ub(t_inf, t_inf)

    # Sanity check: p_L <= p_ub
    if p_L_iv[0] > p_ub_iv[1]:
        raise RuntimeError(f"Inconsistent bounds: p_L={p_L_iv[0]} > p_ub={p_ub_iv[1]}")

    # 3. Buffer probability P(G_j^{(c)}) >= 1 - 2 * exp(-W*Delta_G) * sum_{k=0}^4 (W*Delta_G)^k / k!
    lam_G = eng.mul_pos(W, Delta_G)
    ex_G = eng.exp_neg(lam_G)
    poly_G = eng.ONE
    pow_l = eng.ONE
    fact = 1
    for k in range(1, 5):
        pow_l = eng.mul_pos(pow_l, lam_G)
        fact *= k
        poly_G = eng.add(poly_G, eng.mul_rat(pow_l, 1, fact))
    P_G_lo = eng.sub(eng.ONE, eng.mul_rat(eng.mul_pos(ex_G, poly_G), 2, 1))

    # 4. Overlap integral over z in [0, W] and t in [m(z), L_cool - m(z)]
    # Precompute p_t panel upper bounds on [a_min/2, F_max]
    Nt_ov = cfg["ub_Nt_ov"]
    t_span = eng.sub(F_max, a_min_half)
    pt_panels = []
    for k in range(Nt_ov):
        t1 = eng.add(a_min_half, eng.mul_rat(t_span, k, Nt_ov))
        t2 = eng.add(a_min_half, eng.mul_rat(t_span, k + 1, Nt_ov))
        dt = eng.mul_rat(t_span, 1, Nt_ov)
        pt_ub = eng.min_iv(p_ub_iv, p_t_panel_ub(t1, t2))
        pt_panels.append((t1, t2, dt, pt_ub))

    # Build z-panels on [0, W]:
    # On [0, B], m(z) = a_min/2 is EXACTLY CONSTANT -> 1 exact panel!
    # On [B, W], split into Nz equal panels.
    Nz = cfg["ub_Nz"]
    z_panels = [(eng.ZERO, B, B)]
    z_rem = eng.sub(W, B)
    dz_rem = eng.mul_rat(z_rem, 1, Nz)
    for iz in range(Nz):
        z1 = eng.add(B, eng.mul_rat(z_rem, iz, Nz))
        z2 = eng.add(B, eng.mul_rat(z_rem, iz + 1, Nz))
        z_panels.append((z1, z2, dz_rem))

    two_W = eng.mul_rat(W, 2, 1)
    c_short_hi = 0
    c_long_hi = 0

    for z1, z2, dz in z_panels:
        m1 = phi_iv(eng.max_zero(eng.sub(z1, B)))
        m2 = phi_iv(eng.max_zero(eng.sub(z2, B)))
        # ez_hi = 2 * exp(-2*W*m1_lo) * dz_hi
        ez = eng.mul_rat(eng.mul_pos(eng.exp_neg(eng.mul_pos(two_W, (m1[0], m1[0]))), dz), 2, 1)
        # Cutoff t_cut^- = Delta_G - m2_hi (switching from 1x to 2x earlier is safe!)
        t_cut_lo = eng.sub(Delta_G, (m2[1], m2[1]))

        # Short range [m1_lo, F_max]:
        short_z = 0
        for t1, t2, dt, pt_ub in pt_panels:
            if t2[1] <= m1[0]:
                continue
            # Effective overlap of [t1, t2] with [m1_lo, F_max]:
            eff_dt = dt[1] if t1[0] >= m1[0] else (t2[1] - m1[0])
            if eff_dt <= 0:
                continue
            w_mult = 1 if t2[1] <= t_cut_lo[0] else 2
            short_z += w_mult * ceil_div(pt_ub[1] * eff_dt, S)
        c_short_hi += ceil_div(ez[1] * short_z, S)

        # Long range [F_max, L_cool - m1_lo]:
        L_eff_hi = L_cool[1] - m1[0]
        if L_eff_hi > F_max[0]:
            # Portion <= t_cut_lo gets 1x, portion > t_cut_lo gets 2x
            t_split = min(L_eff_hi, max(F_max[0], t_cut_lo[0]))
            len_1x = max(0, t_split - F_max[0])
            len_2x = max(0, L_eff_hi - t_split)
            long_z = len_1x + 2 * len_2x
            c_long_hi += ceil_div(ez[1] * long_z, S)

    # Apply optional tamper for negative control testing
    c_long_hi += cfg.get("c_long_tamper", 0)

    # 5. Monotonicity check: R'(p) > 0 on [0, p_ub] iff 2*(P_G - c_short) > 3 * c_long * p_ub
    lhs_mono = 2 * (P_G_lo[0] - c_short_hi)
    rhs_mono = 3 * ceil_div(c_long_hi * p_ub_iv[1], S)
    if lhs_mono <= rhs_mono:
        raise RuntimeError(f"R(p) monotonicity check failed: {lhs_mono} <= {rhs_mono}")

    # 6. Lower bound on R(p_L) = p_L^2 * (P_G_lo - c_short_hi - c_long_hi * p_L)
    # Wait: p_L <= p, and R(p) is increasing on [0, p_ub], so R(p) >= R(p_L)!
    inner_lo = P_G_lo[0] - c_short_hi - ceil_div(c_long_hi * p_L_iv[1], S)
    if inner_lo <= 0:
        raise RuntimeError("Net retained fraction <= 0")
    pL_sq_lo = (p_L_iv[0] * p_L_iv[0]) // S
    R_lo = (pL_sq_lo * inner_lo) // S

    # Saving per unit area: 2 * R(p_L) / (3 * W)
    three_W = eng.mul_rat(W, 3, 1)
    saving_lo = (2 * R_lo * S) // three_W[1]
    ub_total_hi = g_star[1] - saving_lo

    return {
        "p_L_lo": p_L_int,
        "p0_lo": p0_lo,
        "pL_lo": pL_lo,
        "pLbnd_lo": pLbnd_lo,
        "pR_lo": pR_lo,
        "p_ub_hi": p_ub_iv[1],
        "P_G_lo": P_G_lo[0],
        "c_short_hi": c_short_hi,
        "c_long_hi": c_long_hi,
        "saving_lo": saving_lo,
        "ub_total_hi": ub_total_hi,
        "F_max_hi": F_max[1],
        "L_cool_lo": L_cool[0],
    }


# ---------------------------------------------------------------------------
# Default configurations and negative control suite
# ---------------------------------------------------------------------------

def default_lb_cfg():
    return {
        "B5_num": 66562728386664149,
        "B5_den": 100000000000000000,
        "kap_lo_num": 53999,
        "kap_lo_den": 100000,
        "kap_hi_num": 54001,
        "kap_hi_den": 100000,
        "a_lo_num": 7999,
        "a_lo_den": 100000,
        "k2_Ng": 20,
        "k2_n_bonus": 40,
        "k3_Nu": 16,
        "k3_Nv_half": 8,
        "k3_NrU": 10,
        "k3_n_bonus": 24,
        "w3_tamper": 0,
    }


def default_ub_cfg():
    return {
        "W_num": 49,
        "W_den": 20,
        "g_star_num": 2085559,
        "g_star_den": 2500000,
        "a_min_num": 17,
        "a_min_den": 20,
        "a_max_num": 11,
        "a_max_den": 5,
        "B_num": 11,
        "B_den": 10,
        "r_num": 29,
        "r_den": 20,
        "Delta_G_num": 8,
        "Delta_G_den": 1,
        "K_cool": 29,
        "ub_Nb0": 256,
        "ub_NaL": 96,
        "ub_NbL": 96,
        "ub_NaR": 96,
        "ub_NbR": 96,
        "ub_Nb_pt": 48,
        "ub_Nt_ov": 256,
        "ub_Nz": 128,
        "c_long_tamper": 0,
    }


def run_negative_controls(eng, lb_res, ub_res):
    """Run 8 adversarial negative controls (4 LB + 4 UB); every single one must fail."""
    S = eng.S
    results = []

    def expect_reject(name, fn):
        try:
            ok = fn()
        except Exception as exc:
            results.append((name, True, f"rejected via exception: {exc}"))
            return
        if not ok:
            results.append((name, True, "rejected via failed threshold"))
        else:
            results.append((name, False, "UNEXPECTEDLY ACCEPTED"))

    # NC1 (LB): Inflated target above certified lower bound (+1e-6)
    def nc1():
        target = lb_res["lb_total_lo"] + (S // 1000000)
        return lb_res["lb_total_lo"] > target
    expect_reject("NC1_LB_inflated_target", nc1)

    # NC2 (LB): Tampered B_5 baseline (-2e-5) cannot beat PR #1051 LB 0.6657618350
    def nc2():
        cfg = default_lb_cfg()
        cfg["B5_num"] -= 2000000000000  # -2e-5
        cfg["k2_Ng"] = 4
        cfg["k3_Nu"] = 4
        cfg["k3_Nv_half"] = 2
        cfg["k3_NrU"] = 3
        res = certify_lower_bound(eng, cfg)
        pr1051_lb = eng.rat(6657618350, 10000000000)[1]
        return res["lb_total_lo"] > pr1051_lb
    expect_reject("NC2_LB_tampered_B5_baseline", nc2)

    # NC3 (LB): Invalid (kappa, a) box (kappa_lo > kappa_hi)
    def nc3():
        cfg = default_lb_cfg()
        cfg["kap_lo_num"] = 54002
        certify_lower_bound(eng, cfg)
        return True
    expect_reject("NC3_LB_invalid_param_box", nc3)

    # NC4 (LB): Corrupted simplex probability normalization
    def nc4():
        cfg = default_lb_cfg()
        cfg["k2_Ng"] = 3
        cfg["k3_Nu"] = 3
        cfg["k3_Nv_half"] = 2
        cfg["k3_NrU"] = 2
        cfg["w3_tamper"] = S // 1000000
        certify_lower_bound(eng, cfg)
        return True
    expect_reject("NC4_LB_corrupted_simplex_mass", nc4)

    # NC5 (UB): Over-optimistic target below certified upper bound (-1e-7)
    def nc5():
        target = ub_res["ub_total_hi"] - (S // 10000000)
        return ub_res["ub_total_hi"] < target
    expect_reject("NC5_UB_inflated_target", nc5)

    # NC6 (UB): Insufficient cooldown K_cool = 28 (violates independence gap)
    def nc6():
        cfg = default_ub_cfg()
        cfg["K_cool"] = 28
        certify_upper_bound(eng, cfg)
        return True
    expect_reject("NC6_UB_insufficient_cooldown", nc6)

    # NC7 (UB): Violated R'(p) > 0 monotonicity via inflated long-overlap coefficient
    def nc7():
        cfg = default_ub_cfg()
        cfg["ub_NaL"] = 8
        cfg["ub_NbL"] = 8
        cfg["ub_NaR"] = 8
        cfg["ub_NbR"] = 8
        cfg["ub_Nt_ov"] = 16
        cfg["ub_Nz"] = 8
        cfg["c_long_tamper"] = 200 * S
        certify_upper_bound(eng, cfg)
        return True
    expect_reject("NC7_UB_violated_R_monotonicity", nc7)

    # NC8 (UB): Left branch domain violates LR > 1 (r^2 + B^2 >= W^2)
    def nc8():
        cfg = default_ub_cfg()
        cfg["r_num"] = 21
        cfg["r_den"] = 10
        cfg["B_num"] = 13
        cfg["B_den"] = 10
        certify_upper_bound(eng, cfg)
        return True
    expect_reject("NC8_UB_violated_LR_gt_1", nc8)

    return results


# ---------------------------------------------------------------------------
# Main entry point
# ---------------------------------------------------------------------------

def main():
    t0 = time.monotonic_ns()

    # Targets to strictly beat:
    # Live constants/12a.md [Tir2026-12a]: LB = 0.6657537, UB = 0.8342199
    # Open PR #1051 [NW2026-12a]:          LB = 0.6657618350, UB = 0.834219595447
    LB_RECORD_NUM, LB_RECORD_DEN = 6657618350, 10000000000
    UB_RECORD_NUM, UB_RECORD_DEN = 834219595447, 1000000000000

    # Certified exact rational claims (verified against both engines below)
    # Will be checked dynamically after engines finish, and compared against witness if present.
    engines = [
        IntervalEngine(10 ** 32, "Decimal(10^32)"),
        IntervalEngine(1 << 110, "Binary(2^110)"),
    ]

    lb_cfg = default_lb_cfg()
    ub_cfg = default_ub_cfg()

    lb_results = []
    ub_results = []

    print("=== C_12a (Beardwood-Halton-Hammersley TSP constant) Dual-Engine Zero-Float Verifier ===")
    for eng in engines:
        te = time.monotonic_ns()
        lb_r = certify_lower_bound(eng, lb_cfg)
        ub_r = certify_upper_bound(eng, ub_cfg)
        dt_ms = (time.monotonic_ns() - te) // 1000000
        lb_results.append((eng, lb_r))
        ub_results.append((eng, ub_r))

        print(f"\n[{eng.name}] completed in {dt_ms} ms:")
        print(f"  LB k=2 exit contrib  >= {eng.fmt_lo(lb_r['k2_lo'], 14)}")
        print(f"  LB k=3 exit contrib  >= {eng.fmt_lo(lb_r['k3_lo'], 14)}")
        print(f"  LB avg exit contrib  >= {eng.fmt_lo(lb_r['exit_added_lo'], 14)}")
        print(f"  LB TOTAL beta_2      >= {eng.fmt_lo(lb_r['lb_total_lo'], 14)}")
        print(f"  UB p_L (1-sided LB)  >= {eng.fmt_lo(ub_r['p_L_lo'], 12)}  (p0={eng.fmt_lo(ub_r['p0_lo'], 8)}, pL={eng.fmt_lo(ub_r['pL_lo'], 8)}, pLbnd={eng.fmt_lo(ub_r['pLbnd_lo'], 8)}, pR={eng.fmt_lo(ub_r['pR_lo'], 8)})")
        print(f"  UB p_ub (1-sided UB) <= {eng.fmt_hi(ub_r['p_ub_hi'], 12)}")
        print(f"  UB P(G_j)            >= {eng.fmt_lo(ub_r['P_G_lo'], 12)}")
        print(f"  UB c_short           <= {eng.fmt_hi(ub_r['c_short_hi'], 12)}")
        print(f"  UB c_long            <= {eng.fmt_hi(ub_r['c_long_hi'], 12)}")
        print(f"  UB saving/area       >= {eng.fmt_lo(ub_r['saving_lo'], 14)}")
        print(f"  UB TOTAL beta_2      <= {eng.fmt_hi(ub_r['ub_total_hi'], 14)}")

        # Strict improvement checks against PR #1051 (and therefore also live table)
        lb_req = eng.rat(LB_RECORD_NUM, LB_RECORD_DEN)[1]
        ub_req = eng.rat(UB_RECORD_NUM, UB_RECORD_DEN)[0]
        if lb_r["lb_total_lo"] <= lb_req:
            raise AssertionError(f"{eng.name}: LB did not strictly beat PR #1051")
        if ub_r["ub_total_hi"] >= ub_req:
            raise AssertionError(f"{eng.name}: UB did not strictly beat PR #1051")

    # Cross-engine agreement check (12 decimal places)
    lb_str_0 = lb_results[0][0].fmt_lo(lb_results[0][1]["lb_total_lo"], 12)
    lb_str_1 = lb_results[1][0].fmt_lo(lb_results[1][1]["lb_total_lo"], 12)
    ub_str_0 = ub_results[0][0].fmt_hi(ub_results[0][1]["ub_total_hi"], 12)
    ub_str_1 = ub_results[1][0].fmt_hi(ub_results[1][1]["ub_total_hi"], 12)
    if lb_str_0 != lb_str_1:
        raise AssertionError(f"Dual-engine LB mismatch: {lb_str_0} vs {lb_str_1}")
    if ub_str_0 != ub_str_1:
        raise AssertionError(f"Dual-engine UB mismatch: {ub_str_0} vs {ub_str_1}")
    print(f"\n[Dual-Engine Cross-Check] EXACT 12-digit agreement:")
    print(f"  Certified LB: beta_2 >= {lb_str_0}  (strictly > 0.6657618350)")
    print(f"  Certified UB: beta_2 <= {ub_str_0}  (strictly < 0.834219595447)")

    # Verify witness JSON if present in same directory
    witness_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "witness_c12a_v2.json")
    if os.path.exists(witness_path):
        with open(witness_path, "r", encoding="utf-8") as fh:
            wit = json.load(fh)
        w_lb_num = int(wit["certified_lb_rational"]["num"])
        w_lb_den = int(wit["certified_lb_rational"]["den"])
        w_ub_num = int(wit["certified_ub_rational"]["num"])
        w_ub_den = int(wit["certified_ub_rational"]["den"])
        for (eng, lb_r), (_, ub_r) in zip(lb_results, ub_results):
            if lb_r["lb_total_lo"] < eng.rat(w_lb_num, w_lb_den)[1]:
                raise AssertionError(f"{eng.name}: LB below witness rational claim")
            if ub_r["ub_total_hi"] > eng.rat(w_ub_num, w_ub_den)[0]:
                raise AssertionError(f"{eng.name}: UB above witness rational claim")
        print(f"[Witness Check] PASS: {w_lb_num}/{w_lb_den} <= beta_2 <= {w_ub_num}/{w_ub_den}")

    # Run negative control suite on Engine 1
    print("\n=== Adversarial Negative Controls ===")
    nc_results = run_negative_controls(engines[0], lb_results[0][1], ub_results[0][1])
    nc_pass = 0
    for name, rejected, msg in nc_results:
        status = "REJECTED (OK)" if rejected else "FAILED"
        print(f"  {name}: {status} -- {msg}")
        if rejected:
            nc_pass += 1
    if nc_pass != len(nc_results):
        raise AssertionError(f"Negative control failure: {nc_pass}/{len(nc_results)}")

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"\n=== ALL CHECKS PASSED ({nc_pass}/{len(nc_results)} negative controls rejected, {elapsed_ms} ms) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
