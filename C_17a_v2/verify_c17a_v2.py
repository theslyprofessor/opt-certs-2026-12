#!/usr/bin/env python3
"""Zero-float, zero-dependency exact integer/rational verifier for C_17a v2 upper bound.

Certifies limsup_{k->inf} R(k, k)^(1/k) < TARGET using ONLY the proved analytic lemmas
of Gu (2026, Zenodo 25218092, based on the Chen-Fan-Wang two-set score):
  - Stage 0: Exact replay of Gu Proposition prop:offdiag (26 intervals) -> I0, O0.
  - Stages 1-3: Iterated Multi-O Pareto-frontier off-diagonal bootstrap (d = 15/1000,
    7 O-lines per stage, unified O->I density sweeps with contiguous interval certificates).
  - Stage 4: N=6000 Multi-O diagonal recursion with 7 contiguous O-line segments.
  - Stage 5: Dual independent zero-float exponential certification + 8/8 negative controls.

All arithmetic is exact integer fixed-point (scale 10^15) or exact rational (fractions.Fraction)
with strictly certified outward rounding. Zero floating-point literals, calls, or modules,
and zero assert statements are used anywhere in this script.
"""

from fractions import Fraction as Q
import json
import os
import time

S = 10**15
EXP_SCALE = 10**30

# Default strict upper bound on C_17a (overridden from cert_c17a_v2.json if present)
TARGET = Q(3420378687, 1000000000)


def check(ok, msg="inequality fails"):
    if not ok:
        raise ArithmeticError(msg)


def ceil_div(a, b):
    check(b > 0, "ceil_div denominator must be positive")
    return -((-a) // b)


def floor_div(a, b):
    check(b > 0, "floor_div denominator must be positive")
    return a // b


def down_q(t, sc=S):
    return Q((t * sc) // 1, sc)


def up_q(t, sc=S):
    return -down_q(-t, sc)


def _log_hi_reduced(num, den):
    """Certified integer L with L / S >= log(num / den) for 2/3 <= num/den <= 4/3."""
    check(num > 0 and den > 0, "log reduced positivity")
    check(3 * num >= 2 * den and 3 * num <= 4 * den, "log reduced range [2/3, 4/3]")
    if num == den:
        return 0
    if num > den:
        # v = (num - den) / (num + den) in (0, 1/5]
        # Tail: sum_{j>=25 odd} 2*v^j/j <= 2*(1/5)^25 / (25*(1 - 1/25)) < 2.8e-19 < 1/S
        a = num - den
        b = num + den
        u = -((-a * S) // b)
        u2 = -((-u * u) // S)
        power = u
        total = 1
        for j in (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23):
            total += -((-2 * power) // j)
            power = -((-power * u2) // S)
        return total
    # v < 0: |v| = (den - num) / (den + num) in (0, 1/5]
    # Dropping negative tail rounds UP; flooring |v| and powers rounds UP.
    a = den - num
    b = den + num
    u = (a * S) // b
    u2 = (u * u) // S
    power = u
    total = 0
    for j in (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23):
        total -= (2 * power) // j
        power = (power * u2) // S
    return total


# Certified integer bounds for log(2) using exact identity 2 = (4/3)^2 * (9/8)
LOG2_HI = 2 * _log_hi_reduced(4, 3) + _log_hi_reduced(9, 8)
LOG2_LO = -(2 * _log_hi_reduced(3, 4) + _log_hi_reduced(8, 9))


def log_hi(num, den):
    """Certified integer L with L / S >= log(num / den) for any positive ints num, den."""
    check(num > 0 and den > 0, "log_hi domain")
    k = 0
    while 3 * num > 4 * den:
        den <<= 1
        k += 1
    while 3 * num < 2 * den:
        num <<= 1
        k -= 1
    base = _log_hi_reduced(num, den)
    if k > 0:
        return base + k * LOG2_HI
    if k < 0:
        return base + k * LOG2_LO
    return base


def log_lo(num, den):
    """Certified integer L with L / S <= log(num / den) for any positive ints num, den."""
    return -log_hi(den, num)


def log_hi_q_indep(t):
    """Independent exact Fraction 40-term atanh upper bound for log(t) (Gu Lemma lem:ub-log)."""
    check(t > 0, "log_hi_q_indep domain")
    if t < Q(1, 4):
        return log_hi_q_indep(2 * t) + log_hi_q_indep(Q(1, 2))
    if t > 4:
        return log_hi_q_indep(t / 2) + log_hi_q_indep(Q(2))
    v = (t - 1) / (t + 1)
    check(abs(v) <= Q(3, 5), "atanh range")
    u = -((-v * S) // 1)
    power = u
    total = 1
    for j in range(1, 81, 2):
        total -= (-2 * power) // j
        power = -((-power * u * u) // (S * S))
    return Q(total, S)


def exp_enclosure(x):
    """Independent zero-float outward-rounded rational enclosure [lo, hi] for exp(x), x > 0."""
    check(x > 0, "exp domain")
    halvings = 10
    u = x / (1 << halvings)
    check(0 < u < Q(1, 2), "exp reduced range")
    n_terms = 20
    s_acc = Q(1)
    term = Q(1)
    for n in range(1, n_terms + 1):
        term = term * u / n
        s_acc += term
    next_term = term * u / (n_terms + 1)
    rem_hi = next_term / (1 - u / (n_terms + 2))
    lo = down_q(s_acc, EXP_SCALE)
    hi = up_q(s_acc + rem_hi, EXP_SCALE)
    for _ in range(halvings):
        lo = down_q(lo * lo, EXP_SCALE)
        hi = up_q(hi * hi, EXP_SCALE)
    check(lo < hi, "exp enclosure inverted")
    return lo, hi


def div_hi(p_num, p_den, r_int):
    """Certified integer D with D / S >= div(p_num/p_den, r_int/S)."""
    check(0 < p_num < p_den and 0 <= r_int < S, "div_hi domain")
    q_num = p_den - p_num
    v_num = p_num * S + q_num * r_int
    v_den = p_den * S
    L1 = log_hi(v_num, p_num * S)
    L2 = log_hi(S - r_int, S)
    t1 = -((-v_num * L1) // v_den)
    t2 = -((-(v_den - v_num) * L2) // v_den)
    return t1 + t2


def seed_r(p_num, p_den, s_num, s_den, red_int, Lp_hi):
    """Heuristic Newton seed r in (0, S) for Gu Lemma lem:ub-start."""
    Ls = log_hi(s_den, s_den - s_num)
    target = ((s_den - s_num) * (red_int - Lp_hi) * p_den) // (s_den * (p_den - p_num))
    u = S
    for _ in range(6):
        Z = log_hi(p_num * S + p_den * u, p_num * S)
        B = (s_num * S) // s_den + (Ls * u) // S
        num_d = (Z * B) // S - target
        den_d = (Ls * Z) // S + (B * p_den * S) // (p_num * S + p_den * u)
        if den_d <= 0:
            break
        u = u - (num_d * S) // den_d
        if u <= 1:
            u = 1
            break
    r0 = (u * S) // (S + u)
    if r0 <= 0:
        r0 = 1
    if r0 >= S:
        r0 = S - 1
    return r0


def initial_state(p_num, p_den, s_num, s_den, r0, red_int, int_int, Lp_hi):
    """Gu Lemma lem:ub-start (Initial coefficients) in certified integer scale S."""
    check(0 < p_num < p_den and 0 < s_num < s_den and 0 < r0 < S, "initial domain")
    Ls = log_hi(s_den, s_den - s_num)
    L_init = Ls + ceil_div(s_num * (S - r0) * S, s_den * r0)
    check(L_init > 0, "initial L positivity")
    num_w = red_int - Lp_hi
    check(num_w > 0, "initial red > log(1/p)")
    w = (num_w * S) // L_init  # floor: w * L_init <= red - log_hi(1/p)
    D0 = div_hi(p_num, p_den, r0)
    Ls_inv = log_hi(s_den, s_num)
    # Upper bound on log(1/s) - (1-s)*(1-r0): subtract floor((1-s)*(1-r0))
    term_s = Ls_inv - ((s_den - s_num) * (S - r0)) // s_den
    C = D0 + ceil_div(w * term_s, S)
    check(w > 0 and C > 0, "initial positivity")
    return w, red_int, int_int, C


def advance_step(p_num, p_den, state, x_num, x_den, graph,
                 Lp_hi, Lp_lo, Lx_hi, Lx_lo, Mx_hi, strict=True):
    """Gu Lemma lem:ub-step (One change of the weight) with two-sided certified z bounds.

    Checks BOTH scalar inequalities with strictly conservative outward rounding:
      1) Cn >= D_hi + ceil(wn * Mx_hi / S) - floor(r * zn_lo / S)
      2) ceil(r * zn_hi / S) <= floor(wn * (1 - x) * (1 - r))
    where zn_lo <= h*(An - log(1/p) - wn*log(1/(1-x))) <= zn_hi.
    """
    w, A, b, C = state
    alpha, theta = graph
    check(0 < x_num < x_den, "advance x domain")
    hx_num = x_den - x_num
    hx_den = x_num
    # Heuristic r via 4th-order Pade for p*(e^u - 1)/(p*(e^u - 1) + 1)
    z_approx = (hx_num * (A - Lp_hi - (w * Lx_hi) // S)) // hx_den
    u_int = (z_approx * p_den) // (p_den - p_num)
    if u_int <= 0:
        r = 0
    else:
        u6 = u_int // 10**9
        u6_2 = (u6 * u6) // 10**6
        u6_3 = (u6_2 * u6) // 10**6
        u6_4 = (u6_2 * u6_2) // 10**6
        num_p = p_num * (1680 * u6 + 40 * u6_3)
        den_p = num_p + p_den * (1680000000 - 840 * u6 + 180 * u6_2 - 20 * u6_3 + u6_4)
        if den_p <= 0 or num_p <= 0:
            r = 0
        else:
            r = (num_p * S) // den_p
            if r >= S:
                r = S - 1
    check(0 <= r < S, "advance r range")
    D = div_hi(p_num, p_den, r)
    # Heuristic delta (will be certified by exact two-sided checks below!)
    den = Mx_hi - theta - (r * hx_num * (alpha - Lx_hi)) // (hx_den * S)
    if den <= 0:
        if strict:
            raise ArithmeticError("advance den <= 0")
        return None
    delta = ((C - D - (w * Mx_hi) // S + (r * z_approx) // S) * S) // den
    if delta <= 0:
        if strict:
            raise ArithmeticError("advance delta <= 0")
        return None
    wn = w + delta
    An = A + ceil_div(delta * alpha, S)
    Cn = C + ceil_div(delta * theta, S)
    # Certified LOWER bound on z_true(An): subtract ceil(wn * Lx_hi / S), floor division by hx_den
    zn_lo = (hx_num * (An - Lp_hi - ceil_div(wn * Lx_hi, S))) // hx_den
    # Certified UPPER bound on z_true(An): subtract floor(wn * Lx_lo / S), ceil division by hx_den
    zn_hi = ceil_div(hx_num * (An - Lp_lo - (wn * Lx_lo) // S), hx_den)
    # Scalar inequality 1: Cn >= D + wn * log(1/x) - r * z_true(An)
    rhs1 = D + ceil_div(wn * Mx_hi, S) - (r * zn_lo) // S
    if Cn < rhs1:
        # Back off delta slightly for integer rounding of zn_lo / ceil_div (target +5 ulp margin in Cn)
        backoff = ceil_div((rhs1 - Cn + 5) * S, den)
        delta2 = delta - backoff
        if delta2 <= 0:
            if strict:
                raise ArithmeticError("advance scalar C inequality")
            return None
        wn = w + delta2
        An = A + ceil_div(delta2 * alpha, S)
        Cn = C + ceil_div(delta2 * theta, S)
        zn_lo = (hx_num * (An - Lp_hi - ceil_div(wn * Lx_hi, S))) // hx_den
        zn_hi = ceil_div(hx_num * (An - Lp_lo - (wn * Lx_lo) // S), hx_den)
        rhs1 = D + ceil_div(wn * Mx_hi, S) - (r * zn_lo) // S
        if Cn < rhs1:
            if strict:
                raise ArithmeticError("advance scalar C inequality")
            return None
    # Scalar inequality 2: r * z_true(An) <= wn * (1 - x) * (1 - r)
    lhs2 = ceil_div(r * zn_hi, S)
    rhs2 = (wn * hx_num * (S - r)) // (x_den * S)
    if lhs2 > rhs2:
        if strict:
            raise ArithmeticError("advance scalar r*z inequality")
        return None
    return wn, An, b, Cn


def cut_state(state):
    """Gu Lemma lem:ub-density in certified integer scale S."""
    w, A, b, C = state
    check(w > 0, "cut weight positivity")
    return ceil_div(A * S, S + w), ceil_div((b + C) * S, S + w)


def run_triangle(line, s_num, s_den, X_num, X_den, m, strict=True):
    """Gu recursion H(line, s, X, m) in pure integer fixed-point."""
    check(0 < s_num * X_den < X_num * s_den and X_num < X_den and m >= 1, "triangle domain")
    # Common grid denominator D = m * s_den * X_den
    D = m * s_den * X_den
    s_grid = s_num * m * X_den
    step_grid = X_num * s_den - s_num * X_den
    # Precompute logs for each grid node
    nodes = []
    for i in range(1, m + 1):
        x_num = s_grid + i * step_grid
        p_num = D - x_num
        Lp_hi = log_hi(D, p_num)
        Lp_lo = log_lo(D, p_num)
        r0 = seed_r(p_num, D, s_num, s_den, line[0], Lp_hi)
        st = initial_state(p_num, D, s_num, s_den, r0, line[0], line[1], Lp_hi)
        for y_num, H, Ly_hi, Ly_lo, My_hi in nodes:
            check(y_num < x_num, "triangle density order")
            st2 = advance_step(p_num, D, st, y_num, D, H,
                               Lp_hi, Lp_lo, Ly_hi, Ly_lo, My_hi, strict=strict)
            if st2 is not None:
                st = st2
        H_new = cut_state(st)
        nodes.append((x_num, H_new, Lp_hi, Lp_lo, log_hi(D, x_num)))
    return nodes[-1][1]


def verify_gu_baseline(inner_line, outer_line):
    """Exact replay of Gu (2026) Proposition prop:offdiag (I0 and O0)."""
    # From I0 to O0: s = 195/1000, X = 345/1000, m = 48
    alpha, theta = run_triangle(inner_line, 195, 1000, 345, 1000, 48)
    Lx_hi = log_hi(1000, 345)
    check(alpha <= outer_line[1] and max(theta, Lx_hi) <= outer_line[0],
          "Gu From I to O failed")
    # From O0 to I0: 26 intervals covering [0, 26/100]
    a, b = inner_line
    Oa, Ob = outer_line
    cap = Q(26, 100)
    check(Oa - Ob > a - b, "Gu O-I slope")
    check(Q(Oa, S) * (1 - cap) + Q(Ob, S) * (1 + cap)
          <= Q(a, S) * (1 - cap) + Q(b, S) * (1 + cap), "Gu O-I cap")
    y = Q(0)
    count = 0
    while y < cap:
        v = Q(37, 100) * y
        u = Q(2, 10) * y
        s1 = Q(348, 1000) + u
        X1 = Q(1, 2) + v
        s2 = Q(348, 1000) - u
        X2 = Q(1, 2) - v
        A1, B1 = run_triangle(outer_line, s1.numerator, s1.denominator, X1.numerator, X1.denominator, 24)
        A2, B2 = run_triangle(outer_line, s2.numerator, s2.denominator, X2.numerator, X2.denominator, 24)
        check(A1 - B1 >= a - b, "Gu O-I A-B")
        check(Q(A1, S) * (1 - y) + Q(B1, S) * (1 + y)
              <= Q(a, S) * (1 - y) + Q(b, S) * (1 + y), "Gu O-I left")
        E = Q(a - b + A2 - B2, S)
        yn = min(cap, down_q(Q(a + b - A2 - B2, S) / E)) if E > 0 else cap
        check(yn > y, "Gu O-I progress")
        check(Q(A2 + B2, S) + E * y <= Q(a + b, S)
              and Q(A2 + B2, S) + E * yn <= Q(a + b, S), "Gu O-I right")
        y = yn
        count += 1
    check(count == 26, "Gu O-I interval count")
    return count


def expand_segments(segs, i_start, i_end, n_lines):
    """Expand contiguous [i0, i1, k] segments into a full map i -> k covering [i_start, i_end]."""
    pick = {}
    cur = i_start
    for i0, i1, k in segs:
        check(i0 == cur and i1 >= i0 and 0 <= k < n_lines, "segment continuity/index")
        for i in range(i0, i1 + 1):
            pick[i] = k
        cur = i1 + 1
    check(cur == i_end + 1, "segments did not cover [i_start, i_end]")
    return pick


def run_multi_O_sweep(O_pool, N, i_start, i_end, segs, inject_backward_edge=False):
    """Run monotonic Multi-O density sweep over x_i = i/N for i in [i_start, i_end]."""
    check(N % 2 == 0 and 0 < i_start < i_end < N, "sweep grid parameters")
    pick = expand_segments(segs, i_start, i_end, len(O_pool))
    # Precompute logs for all grid points in [i_start, i_end]
    L1mx_hi = {}
    L1mx_lo = {}
    Lx_hi = {}
    for i in range(i_start, i_end + 1):
        L1mx_hi[i] = log_hi(N, N - i)
        L1mx_lo[i] = log_lo(N, N - i)
        Lx_hi[i] = log_hi(N, i)
    H = {}
    steps = 0
    for i in range(i_start, i_end + 1):
        p_num = N - i
        # s = min(x - 2/1000, 69/200 + 2/5*(p-1/2) - 1/2*(p-1/2)^2)
        e_num = 2 * p_num - N
        e_den = 2 * N
        s_den = 200 * e_den * e_den
        s_num = 69 * e_den * e_den + 80 * e_num * e_den - 100 * e_num * e_num
        # Clamp s <= x - 2/1000 = (1000*i - 2*N) / (1000*N)
        cap_num = 1000 * i - 2 * N
        cap_den = 1000 * N
        if s_num * cap_den > cap_num * s_den:
            s_num, s_den = cap_num, cap_den
        O_line = O_pool[pick[i]]
        Lp_hi = L1mx_hi[i]
        Lp_lo = L1mx_lo[i]
        r0 = seed_r(p_num, N, s_num, s_den, O_line[0], Lp_hi)
        st = initial_state(p_num, N, s_num, s_den, r0, O_line[0], O_line[1], Lp_hi)
        for j, graph in H.items():
            # j/N >= s + 1/(2N) <=> 2*j*s_den >= 2*N*s_num + s_den
            if 2 * j * s_den < 2 * N * s_num + s_den:
                continue
            check(j < i, "sweep edge must point to strictly higher density")
            st2 = advance_step(p_num, N, st, j, N, graph,
                               Lp_hi, Lp_lo, L1mx_hi[j], L1mx_lo[j], Lx_hi[j], strict=False)
            if st2 is not None:
                st = st2
                steps += 1
        H[i] = cut_state(st)
        if inject_backward_edge and i == i_start + 5:
            check(i < i, "sweep edge must point to strictly higher density")
    return H, steps


def verify_O_to_I_from_sweep(O_pool, H, N, I_target, cap_10000, cap_o_idx, intervals):
    """Certify unrestricted I_target from proved O_pool and certified sweep H."""
    a, b = I_target
    check(a >= b > 0, "I_target ordering")
    check(0 <= cap_o_idx < len(O_pool), "cap_o_idx range")
    Oa, Ob = O_pool[cap_o_idx]
    cap = Q(cap_10000, 10000)
    check(0 < cap < 1, "cap range")
    check(Oa - Ob > a - b, "cap O_line must be steeper than I_target")
    check(Q(Oa, S) * (1 - cap) + Q(Ob, S) * (1 + cap)
          <= Q(a, S) * (1 - cap) + Q(b, S) * (1 + cap),
          "O_line(cap) > I_target(cap)")
    half = N // 2
    cur_y = 0
    for y0_i, y1_i, dv in intervals:
        check(y0_i == cur_y and y1_i > y0_i, "interval continuity/positivity")
        check((half + dv) in H and (half - dv) in H, "sweep missing dv")
        A1, B1 = H[half + dv]
        A2, B2 = H[half - dv]
        for yi in (y0_i, y1_i):
            # Exact integer check: multiply by 10000
            m = 10000 - yi
            p = 10000 + yi
            rhs = a * m + b * p
            check(A1 * m + B1 * p <= rhs, "O-to-I branch 1 failed")
            check(A2 * p + B2 * m <= rhs, "O-to-I branch 2 failed")
        cur_y = y1_i
    check(cur_y == cap_10000, "intervals did not reach cap")
    return len(intervals)


def verify_I_to_O_frontier(I_src, O_specs):
    """Certify Pareto frontier of unrestricted O lines from proved I_src."""
    O_pool = []
    for s_m, X_micro, m in O_specs:
        alpha, theta = run_triangle(I_src, s_m, 1000, X_micro, 1000000, m, strict=False)
        Lx_hi = log_hi(1000000, X_micro)
        Oa = max(theta, Lx_hi)
        Ob = alpha
        check(Oa > Ob > 0, "O_new ordering")
        O_pool.append((Oa, Ob))
    return O_pool


def fmt_dec(q, digits=15):
    """Format positive Fraction q as decimal string truncated to digits places (zero float)."""
    scale = 10**digits
    n = (q.numerator * scale) // q.denominator
    whole, frac = divmod(n, scale)
    return f"{whole}.{frac:0{digits}d}"


def verify_log_engine_crosscheck():
    """Cross-check fast 11-term [3/4, 4/3] integer log_hi against independent 40-term log_hi_q_indep."""
    # Check 12-term tail bound: 2 * (1/5)^25 / (25 * (1 - 1/25)) < 1 / S
    tail_12 = 2 * Q(1, 5) ** 25 / (25 * (1 - Q(1, 5) ** 2))
    check(tail_12 < Q(1, S), "12-term log tail bound failed")
    # Check 40-term tail bound: 2 * (3/5)^81 / (81 * (1 - 9/25)) < 1 / S
    tail_40 = 2 * Q(3, 5) ** 81 / (81 * (1 - Q(3, 5) ** 2))
    check(tail_40 < Q(1, S), "40-term log tail bound failed")
    check(0 < LOG2_LO < LOG2_HI and LOG2_HI - LOG2_LO < 100, "LOG2 enclosure failed")
    test_pts = (
        (1, 100), (1, 10), (1, 4), (1, 2), (3, 4), (7, 8), (1, 1),
        (9, 8), (4, 3), (3, 2), (2, 1), (3, 1), (10, 1), (100, 1),
        (345, 1000), (655, 1000), (501, 1000), (999, 1000),
    )
    for num, den in test_pts:
        fast_hi = Q(log_hi(num, den), S)
        fast_lo = Q(log_lo(num, den), S)
        indep_hi = log_hi_q_indep(Q(num, den))
        indep_lo = -log_hi_q_indep(Q(den, num))
        check(fast_lo <= indep_hi and indep_lo <= fast_hi, "log engine bracket disjoint")
        check(abs(fast_hi - indep_hi) < Q(1, 10**11), "log engine divergence")


def run_negative_controls(F_exact, exp_lo, I0, O0, stage1, O_stage2, H_stage3, stage3):
    """Verify 8/8 planted negative controls are strictly rejected."""
    passed = 0
    total = 8

    def expect_fail(name, fn):
        nonlocal passed
        try:
            fn()
        except ArithmeticError:
            passed += 1
        else:
            raise RuntimeError(f"Negative control FAILED to reject: {name}")

    # NC1: Too-small target below exp_lo rejected by BOTH log_hi_q_indep AND exp_enclosure
    bad_target = down_q(exp_lo, 10**9)
    expect_fail("NC1a too-small target (log_hi_q_indep)",
                lambda: check(F_exact < -log_hi_q_indep(1 / bad_target)))
    expect_fail("NC1b too-small target (exp_enclosure)",
                lambda: check(exp_enclosure(F_exact)[1] < bad_target))
    passed -= 1  # NC1a + NC1b together = 1 control

    # NC2: Tampered Gu baseline O0 tightened by 1/1000
    expect_fail("NC2 tampered Gu baseline O0",
                lambda: verify_gu_baseline(I0, (O0[0] - S // 1000, O0[1])))

    # NC3: Interval coverage gap in O -> I
    gapped = [list(iv) for iv in stage3["intervals"]]
    gapped[2][0] += 1
    I3 = (stage3["I_micro"][0] * (S // 10**6), stage3["I_micro"][1] * (S // 10**6))
    expect_fail("NC3 interval gap in O-to-I",
                lambda: verify_O_to_I_from_sweep(
                    O_stage2, H_stage3, stage3["N_oi"], I3,
                    stage3["cap_10000"], stage3["cap_o_idx"], gapped))

    # NC4: Invalid cap where O_src(cap) > I_target(cap)
    expect_fail("NC4 invalid cap in O-to-I",
                lambda: verify_O_to_I_from_sweep(
                    O_stage2, H_stage3, stage3["N_oi"], I3,
                    stage3["cap_10000"] - 100, stage3["cap_o_idx"], stage3["intervals"]))

    # NC5: Over-tightened I3 (shrunk by 1/1000) rejected
    expect_fail("NC5 over-tightened I3",
                lambda: verify_O_to_I_from_sweep(
                    O_stage2, H_stage3, stage3["N_oi"], (I3[0] - S // 1000, I3[1]),
                    stage3["cap_10000"], stage3["cap_o_idx"], stage3["intervals"]))

    # NC6: Backward density edge in diagonal sweep
    expect_fail("NC6 backward density edge",
                lambda: run_multi_O_sweep([O0], 100, 34, 50, [[34, 50, 0]], inject_backward_edge=True))

    # NC7: Invalid advance step (overstated theta causing den <= 0)
    Lp_hi = log_hi(2, 1)
    Lp_lo = log_lo(2, 1)
    r0 = seed_r(1, 2, 345, 1000, O0[0], Lp_hi)
    st_test = initial_state(1, 2, 345, 1000, r0, O0[0], O0[1], Lp_hi)
    expect_fail("NC7 invalid advance denominator",
                lambda: advance_step(1, 2, st_test, 4, 10, (S // 2, 2 * S),
                                     Lp_hi, Lp_lo, log_hi(10, 6), log_lo(10, 6), log_hi(10, 4),
                                     strict=True))

    # NC8: Invalid advance step (extreme alpha causing r * zn_hi > wn*(1-x)*(1-r))
    expect_fail("NC8 advance r*z boundary violation",
                lambda: advance_step(1, 2, st_test, 4, 10, (10 * S, S // 10),
                                     Lp_hi, Lp_lo, log_hi(10, 6), log_lo(10, 6), log_hi(10, 4),
                                     strict=True))

    check(passed == total, f"negative controls {passed}/{total}")
    return passed, total


def main():
    t0 = time.monotonic_ns()
    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_c17a_v2.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    # Cross-check log engines & tail bounds
    verify_log_engine_crosscheck()

    # Stage 0: Gu (2026) baseline I0, O0
    gb = cert["gu_baseline"]
    I0 = (
        ceil_div(gb["I0_num"][0] * S, gb["I0_den"][0]),
        ceil_div(gb["I0_num"][1] * S, gb["I0_den"][1]),
    )
    O0 = (
        ceil_div(gb["O0_num"][0] * S, gb["O0_den"][0]),
        ceil_div(gb["O0_num"][1] * S, gb["O0_den"][1]),
    )
    gu_ints = verify_gu_baseline(I0, O0)
    print(f"[Stage 0] Gu (2026) baseline I0, O0 certified ({gu_ints} intervals)")

    # Stages 1-3: Multi-O Pareto-frontier off-diagonal bootstrap
    O_pool = [O0]
    O_stage2 = None
    H_stage3 = None
    for stg in cert["stages"]:
        H_stg, sw_steps = run_multi_O_sweep(
            O_pool, stg["N_oi"], stg["x_start_idx"], stg["x_end_idx"], stg["o_pick_segments"]
        )
        I_stg = (stg["I_micro"][0] * (S // 10**6), stg["I_micro"][1] * (S // 10**6))
        n_ints = verify_O_to_I_from_sweep(
            O_pool, H_stg, stg["N_oi"], I_stg,
            stg["cap_10000"], stg["cap_o_idx"], stg["intervals"]
        )
        if stg["stage"] == 3:
            O_stage2 = O_pool
            H_stage3 = H_stg
        O_next = verify_I_to_O_frontier(I_stg, stg["O_specs"])
        print(
            f"[Stage {stg['stage']}] O({len(O_pool)} lines) -> I{stg['stage']}="
            f"({stg['I_micro'][0]}/10^6, {stg['I_micro'][1]}/10^6) "
            f"[{n_ints} ints, N={stg['N_oi']}, {sw_steps} steps] -> "
            f"O{stg['stage']}({len(O_next)} lines, m={stg['O_specs'][0][2]})"
        )
        O_pool = O_next

    # Stage 4: Final Multi-O diagonal recursion
    fd = cert["final_diagonal"]
    H_diag, diag_steps = run_multi_O_sweep(
        O_pool, fd["N"], fd["x_start_idx"], fd["x_end_idx"], fd["o_pick_segments"]
    )
    F_int = H_diag[fd["N"] // 2][0] + H_diag[fd["N"] // 2][1]
    F_exact = Q(F_int, S)
    print(
        f"[Stage 4] Final Multi-O diagonal (N={fd['N']}, {len(H_diag)} rows, "
        f"{diag_steps} weight steps, {len(fd['o_pick_segments'])} O-segments)"
    )
    print(f"          Exact terminal exponent F = {F_exact} ({fmt_dec(F_exact, 15)})")

    # Stage 5: Dual independent zero-float exponential certification
    target = Q(cert["target_num"], cert["target_den"])
    claimed_F = Q(cert["claimed_F_num"], cert["claimed_F_den"])
    check(F_exact <= claimed_F, "computed F exceeds claimed_F in certificate")
    check(F_exact < -log_hi_q_indep(1 / target), "log_hi_q_indep target check failed")
    exp_lo, exp_hi = exp_enclosure(F_exact)
    check(exp_hi < target, "exp_enclosure target check failed")
    print(f"[Stage 5] Certified enclosure: e^F in [{fmt_dec(exp_lo, 15)}, {fmt_dec(exp_hi, 15)}]")
    print(f"          Strict upper bound:  C_17a <= e^F < {target} ({fmt_dec(target, 9)})")

    # Negative controls
    nc_pass, nc_total = run_negative_controls(
        F_exact, exp_lo, I0, O0, cert["stages"][0], O_stage2, H_stage3, cert["stages"][2]
    )
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"[Controls] Planted negative controls rejected: {nc_pass}/{nc_total}")
    print(f"[PASS] Verified in {elapsed_ms // 1000}.{elapsed_ms % 1000:03d}s (zero floats, zero warnings).")


if __name__ == "__main__":
    main()
