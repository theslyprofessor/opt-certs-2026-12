#!/usr/bin/env python3
"""
Standalone pure-Python stdlib, zero-float, zero-assert verifier for the
Stanley-Wilf lower bound:

    C_30a = lim_{n -> inf} |Av_n(1324)|^{1/n} >= 21509 / 2000 = 10.7545

Mathematical architecture (direct drop-in upgrade of [Du2026-30a-LB],
Palomar Lean 4.36.0 Apache-2.0 spine):
  1. Right-Spine + Sibling-Leaf BFS Transfer (RightSpine.lean, prop_leaf)
     and Harris-FKG finiteness (Harris.lean, prop_Zfinite), verified in exact
     Fraction arithmetic.
  2. Exact universal domino singularity dual-number Taylor recursion
     (DominoTaylor.lean, DominoSmall.lean, SmallForestCheck.lean) across ALL
     82,500 plane forests of size |F| <= 11 with exact Dyck-word mirror pairing,
     using certified outward-rounded fixed-point integer intervals (S_INT = 10^14).
  3. Exact plane-forest WL generating-series recursion across ALL 82,500 plane
     forests of size |F| <= 11 at K = 16 evaluation points, yielding certified
     per-forest upper bounds y0_hi(F) and worst-case Y[0..11], YR[0..10].
  4. Exact integer verification of all 2,704 sixteen-point moment-LP certificates
     across m = 11..179 (LPCheck.lean) plus exact Fraction geometric tail closure
     for all m >= 180 (MomentBound.lean).
  5. Exact Fraction certification of all 7 exponential domino densities
     (DominoDensity.lean, prop_density) including global discriminant identities.
  6. Exact integer-interval envelope domination (m = 0..180 and tail m >= 181),
     nonnegative per-forest deficit savings across all 82,500 forests |F| <= 11,
     and strict positive Jensen contradiction margin alpha_lo > cost_hi - savings_lo.
  7. Built-in AST zero-float/zero-assert self-audit, exact combinatorial sanity
     checks, and 10 planted-error negative controls.
"""

import array
import ast
import copy
import gc
import hashlib
import json
import os
import time
from fractions import Fraction


class VerificationError(Exception):
    """Raised whenever any exact mathematical invariant or check fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def fdiv(a, b):
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    require(fb != 0, "Division by zero in fdiv")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def idiv_floor(a, b):
    require(b > 0, "Nonpositive divisor in idiv_floor")
    return a // b


def idiv_ceil(a, b):
    require(b > 0, "Nonpositive divisor in idiv_ceil")
    return -((-a) // b)


def fr(pair):
    require(
        isinstance(pair, list) and len(pair) == 2
        and type(pair[0]) is int and type(pair[1]) is int
        and pair[1] > 0,
        f"Invalid rational pair: {pair}",
    )
    return Fraction(pair[0], pair[1])


def fpow_int(base, exp):
    require(type(exp) is int and exp >= 0, f"Invalid exponent: {exp}")
    res = Fraction(1, 1)
    b = base if isinstance(base, Fraction) else Fraction(base, 1)
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e >>= 1
    return res


def frac_to_dec(val, digits=10):
    sign = "-" if val < 0 else ""
    av = -val if val < 0 else val
    scale = 10 ** digits
    scaled = (av.numerator * scale) // av.denominator
    int_part = scaled // scale
    frac_part = scaled % scale
    return f"{sign}{int_part}.{str(frac_part).zfill(digits)}"


def iv_of_frac(x, scale):
    return (idiv_floor(x.numerator * scale, x.denominator),
            idiv_ceil(x.numerator * scale, x.denominator))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b, scale):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = p1 if p1 < p2 else p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1 if p1 > p2 else p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return (lo // scale, -((-hi) // scale))


def iv_div_pos(a, b, scale):
    require(b[0] > 0 and b[1] >= b[0], "Nonpositive denominator interval in iv_div_pos")
    # Outward-rounded enclosure for a / b with b > 0
    if a[0] >= 0:
        lo = (a[0] * scale) // b[1]
        hi = -((-(a[1] * scale)) // b[0])
    elif a[1] <= 0:
        lo = (a[0] * scale) // b[0]
        hi = -((-(a[1] * scale)) // b[1])
    else:
        lo = (a[0] * scale) // b[0]
        hi = -((-(a[1] * scale)) // b[0])
    return (lo, hi)


def iv_log1p_upper_int(u_hi, scale):
    """
    Certified integer-interval upper bound on log(1 + u) for 0 <= u <= u_hi / scale.
    With t = u / (2 + u) in [0, 1):
      log(1 + u) <= 2 * sum_{i=0}^{6} t^{2i+1} / (2i + 1)
                    + 2 * t^15 / (15 * (1 - t^2)).
    Returns integer hi such that log(1 + u) <= hi / scale.
    """
    require(u_hi >= 0, "u_hi must be nonnegative in iv_log1p_upper_int")
    if u_hi == 0:
        return 0
    den = 2 * scale + u_hi
    t_hi = idiv_ceil(u_hi * scale, den)
    t2_hi = idiv_ceil(t_hi * t_hi, scale)
    require(t2_hi < scale, "t^2 must be strictly below 1 in iv_log1p_upper_int")
    acc = 0
    tp = t_hi
    for i in range(7):
        acc += idiv_ceil(2 * tp, 2 * i + 1)
        tp = idiv_ceil(tp * t2_hi, scale)
    rem_den = 15 * (scale - t2_hi)
    acc += idiv_ceil(2 * tp * scale, rem_den)
    return acc


def rat_log_lower(x_val, terms=8):
    """
    Exact rational lower bound on log(x_val) for x_val >= 1.
    Truncating 2 * sum_{i>=0} t^{2i+1} / (2i + 1) at t = (x_val - 1) / (x_val + 1)
    yields a strict lower bound for all x_val > 1.
    """
    require(x_val >= 1, "rat_log_lower requires x_val >= 1")
    if x_val == 1:
        return Fraction(0, 1)
    u = x_val - 1
    t = fdiv(u, 2 + u)
    t2 = t * t
    acc = Fraction(0, 1)
    tp = t
    for i in range(terms):
        acc += fdiv(2 * tp, 2 * i + 1)
        tp = tp * t2
    return acc


def run_ast_self_audit(script_path):
    """Verify ZERO float/complex literals, ZERO float() calls, ZERO ast.Assert nodes."""
    with open(script_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=script_path)
    float_literals = 0
    float_calls = 0
    assert_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in ("float", "complex", "round"):
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in ("float", "evalf"):
                float_calls += 1
        elif isinstance(node, ast.Assert):
            assert_nodes += 1
    require(float_literals == 0, f"AST audit failed: {float_literals} float/complex literals")
    require(float_calls == 0, f"AST audit failed: {float_calls} float-producing calls")
    require(assert_nodes == 0, f"AST audit failed: {assert_nodes} ast.Assert nodes")
    return {
        "float_literals": float_literals,
        "float_calls": float_calls,
        "assert_nodes": assert_nodes,
    }


def verify_combinatorial_sanity():
    """
    Exact Fraction combinatorial sanity checks for:
      1. Right-Spine transfer_psi0: W_{S+}(r_t) >= mu0 * W_S(r_t) for all leaf additions |S| <= 4.
      2. Leaf-sibling transfer_psi1: W_{S+}(r_t) >= mu1 * W_S(r_t) with mu1 = (1-3t)/(1-4t)
         for all sibling-leaf additions |S| <= 4.
      3. Sharpness equality witnesses for both transfer_psi0 and transfer_psi1.
    """
    q_test = Fraction(1, 10)
    t_test = q_test * (1 - q_test)
    r_test = fdiv(1, 1 - q_test)
    mu0_test = fdiv(1 - q_test, 1 - 2 * q_test)
    mu1_test = fdiv(1 - 3 * t_test, 1 - 4 * t_test)
    qb = q_test * mu0_test
    deg = 6
    B_ser = [mu0_test * fpow_int(qb, d) for d in range(deg + 1)]

    def mul_ser(sa, sb):
        out = [Fraction(0, 1)] * (deg + 1)
        for i in range(deg + 1):
            ai = sa[i]
            if ai == 0:
                continue
            for j in range(deg + 1 - i):
                out[i + j] += ai * sb[j]
        return out

    def apply_R(ser):
        inner = [Fraction(0, 1)] * (deg + 1)
        for d in range(deg + 1):
            val = ser[d]
            if d + 1 <= deg:
                val += (r_test - 1) * r_test * ser[d + 1]
            if d >= 1:
                val += (r_test - 1) * ser[d]
            inner[d] = val
        return mul_ser(B_ser, inner)

    memo_W = {}

    def eval_W(forest):
        if forest in memo_W:
            return memo_W[forest]
        if not forest:
            res = [Fraction(1, 1)] + [Fraction(0, 1)] * deg
        else:
            res = mul_ser(apply_R(eval_W(forest[:-1])), eval_W(forest[-1]))
        memo_W[forest] = res
        return res

    def gen_forests(n):
        if n == 0:
            return [()]
        out = []
        for mL in range(n):
            for L in gen_forests(mL):
                for C in gen_forests(n - 1 - mL):
                    out.append(L + (C,))
        return out

    def leaf_additions(forest):
        out = []
        for i in range(len(forest) + 1):
            fp = forest[:i] + ((),) + forest[i:]
            is_sib = (i > 0 and forest[i - 1] == ())
            out.append((fp, is_sib))
        for i, tr in enumerate(forest):
            for tr2, is_sib in leaf_additions(tr):
                out.append((forest[:i] + (tr2,) + forest[i + 1:], is_sib))
        return out

    gen_pairs = 0
    sib_pairs = 0
    eq_psi0 = False
    eq_psi1 = False
    for n in range(5):
        for f in gen_forests(n):
            wf = eval_W(f)[0]
            for f2, is_sib in leaf_additions(f):
                wf2 = eval_W(f2)[0]
                require(wf2 >= mu0_test * wf, f"transfer_psi0 failed at {f} -> {f2}")
                if wf2 == mu0_test * wf:
                    eq_psi0 = True
                gen_pairs += 1
                if is_sib:
                    require(wf2 >= mu1_test * wf, f"transfer_psi1 failed at {f} -> {f2}")
                    if wf2 == mu1_test * wf:
                        eq_psi1 = True
                    sib_pairs += 1
    require(eq_psi0 and eq_psi1, "Expected exact sharpness witnesses for psi0 and psi1")
    return gen_pairs, sib_pairs


def compute_catalan_counts(max_m):
    cat = [1]
    for m in range(1, max_m + 1):
        cat.append(sum(cat[mL] * cat[m - 1 - mL] for mL in range(m)))
    return cat


def compute_dual_rho_mir_int_iv(qRho_iv, max_m, scale):
    """
    Certified integer-interval computation of universal domino small-forest density
    lower bounds rho_mir_lo[m][idx] = rho_lo(F.mirror) for ALL plane forests |F| <= max_m.
    Matches DominoTaylor.lean, DominoSmall.lean, and SmallForestCheck.lean verbatim.
    """
    require(
        isinstance(qRho_iv, list) and len(qRho_iv) == 2
        and type(qRho_iv[0]) is int and type(qRho_iv[1]) is int,
        "Invalid qRho_iv",
    )
    ql, qh = qRho_iv[0], qRho_iv[1]
    require(0 < ql < qh and 2 * qh < scale, "qRho_iv out of (0, 1/2)")
    qlo_f = Fraction(ql, scale)
    qhi_f = Fraction(qh, scale)
    rho_dom = Fraction(4, 27)
    require(qlo_f * (1 - qlo_f) < rho_dom < qhi_f * (1 - qhi_f), "qRho_iv does not bracket qRho")

    iv_one = (scale, scale)
    q_iv = (ql, qh)
    one_m_q = iv_sub(iv_one, q_iv)
    require(one_m_q[0] > 0, "1 - qRho <= 0")
    r_iv = iv_div_pos(iv_one, one_m_q, scale)
    sr_iv = iv_sub(r_iv, iv_one)
    require(sr_iv[0] > 0, "rRho - 1 <= 0")
    one_m_qr = iv_sub(iv_one, iv_mul(q_iv, r_iv, scale))
    require(one_m_qr[0] > 0, "1 - qRho * rRho <= 0")
    Br_iv = iv_div_pos(iv_one, one_m_qr, scale)
    qb_iv = iv_mul(q_iv, Br_iv, scale)
    Bser = [Br_iv]
    for _ in range(max_m):
        Bser.append(iv_mul(Bser[-1], qb_iv, scale))

    vw_iv = iv_of_frac(Fraction(3, 2), scale)
    one_m_qw = iv_sub(iv_one, iv_mul(q_iv, vw_iv, scale))
    require(one_m_qw[0] > 0, "1 - qRho * 3/2 <= 0")
    Bw_iv = iv_div_pos(iv_one, one_m_qw, scale)
    dBw_iv = iv_mul(q_iv, iv_mul(Bw_iv, Bw_iv, scale), scale)
    rm1_iv = sr_iv
    rm1r_iv = iv_mul(rm1_iv, r_iv, scale)
    vw_m_r = iv_sub(vw_iv, r_iv)
    require(vw_m_r[0] > 0, "3/2 - rRho <= 0")
    cw_iv = iv_div_pos(iv_mul(rm1_iv, vw_iv, scale), vw_m_r, scale)
    vw_m_r2 = iv_mul(vw_m_r, vw_m_r, scale)
    require(vw_m_r2[0] > 0, "(3/2 - rRho)^2 <= 0")
    dcw_iv = iv_neg(iv_div_pos(rm1r_iv, vw_m_r2, scale))

    # W_rho_taylor_rec for wSer[0..max_m]
    t_iv = iv_of_frac(rho_dom, scale)
    D_iv = iv_of_frac(Fraction(27, 16), scale)
    inv0 = iv_div_pos(iv_one, sr_iv, scale)
    neg_inv0 = iv_neg(inv0)
    invSr = [inv0]
    for _ in range(max_m):
        invSr.append(iv_mul(invSr[-1], neg_inv0, scale))
    bSer = []
    hSer = []
    pSer = []
    tD_iv = iv_mul(t_iv, D_iv, scale)
    r2_iv = iv_mul(r_iv, r_iv, scale)
    two_r_iv = iv_add(r_iv, r_iv)
    for k in range(max_m + 1):
        b_term = iv_mul(r_iv, invSr[k], scale)
        if k >= 1:
            b_term = iv_add(b_term, invSr[k - 1])
        bk = iv_mul(t_iv, b_term, scale)
        bSer.append(bk)
        if k == 0:
            hk = (0, 0)
        else:
            ht = iv_mul(r2_iv, invSr[k], scale)
            ht = iv_add(ht, iv_mul(two_r_iv, invSr[k - 1], scale))
            if k >= 2:
                ht = iv_add(ht, invSr[k - 2])
            hk = iv_neg(iv_mul(t_iv, ht, scale))
        hSer.append(hk)
        pSer.append(iv_add(hk, iv_mul(tD_iv, bk, scale)))

    require(r_iv[0] > 0, "rRho <= 0")
    w0 = iv_div_pos(D_iv, r_iv, scale)
    denomW = iv_sub(iv_mul(iv_add(t_iv, t_iv), w0, scale), pSer[0])
    require(denomW[0] > 0, "denomW <= 0 in W_rho_taylor_rec")
    wSer = [w0]
    for k in range(1, max_m + 1):
        rhs = iv_neg(hSer[k])
        for i in range(1, k):
            rhs = iv_sub(rhs, iv_mul(t_iv, iv_mul(wSer[i], wSer[k - i], scale), scale))
        for i in range(1, k + 1):
            rhs = iv_add(rhs, iv_mul(pSer[i], wSer[k - i], scale))
        wSer.append(iv_div_pos(rhs, denomW, scale))

    cat = compute_catalan_counts(max_m)
    c59 = iv_of_frac(Fraction(5, 9), scale)
    c16 = iv_of_frac(Fraction(1, 6), scale)
    tm_ivs = [iv_of_frac(fpow_int(rho_dom, m), scale) for m in range(max_m + 1)]

    # Compact flat array('q') tables for m = 0..max_m-1
    wc0_l = [array.array("q", [scale])]; wc0_h = [array.array("q", [scale])]
    wc1_l = [array.array("q", [0])]; wc1_h = [array.array("q", [0])]
    wcs_l = [array.array("q", [scale] + [0] * max_m)]
    wcs_h = [array.array("q", [scale] + [0] * max_m)]

    of0_iv = iv_of_frac(Fraction(1, 2), scale)
    of0_l = [array.array("q", [of0_iv[0]])]; of0_h = [array.array("q", [of0_iv[1]])]
    of1_l = [array.array("q", [scale])]; of1_h = [array.array("q", [scale])]
    of_s0 = iv_sub(wSer[0], iv_one)
    ofs_l = [array.array("q", [of_s0[0]] + [wSer[d][0] for d in range(1, max_m + 1)])]
    ofs_h = [array.array("q", [of_s0[1]] + [wSer[d][1] for d in range(1, max_m + 1)])]

    wcR0_l = []; wcR0_h = []; wcR1_l = []; wcR1_h = []; wcRs_l = []; wcRs_h = []
    ofR0_l = []; ofR0_h = []; ofR1_l = []; ofR1_h = []; ofRs_l = []; ofRs_h = []
    rho_lo = [array.array("q", [0] * cat[m]) for m in range(max_m + 1)]

    comb0 = iv_mul(tm_ivs[0], iv_add(iv_mul(c59, of0_iv, scale), iv_mul(c16, iv_one, scale)), scale)
    require(comb0[0] >= 0, "Negative rho_lo at m=0")
    rho_lo[0][0] = comb0[0]

    def apply_r_level(src0_l, src0_h, src1_l, src1_h, srcs_l, srcs_h, cm, str_s, degR):
        str_R = degR + 1
        d0_l = array.array("q", [0] * cm); d0_h = array.array("q", [0] * cm)
        d1_l = array.array("q", [0] * cm); d1_h = array.array("q", [0] * cm)
        ds_l = array.array("q", [0] * (cm * str_R)); ds_h = array.array("q", [0] * (cm * str_R))
        in_l = [0] * str_R; in_h = [0] * str_R
        for i in range(cm):
            sb = i * str_s
            f0 = (srcs_l[sb], srcs_h[sb])
            v0 = (src0_l[i], src0_h[i])
            v1 = (src1_l[i], src1_h[i])
            diff0 = iv_sub(v0, f0)
            iw0 = iv_add(v0, iv_mul(cw_iv, diff0, scale))
            iw1 = iv_add(iv_add(v1, iv_mul(dcw_iv, diff0, scale)), iv_mul(cw_iv, v1, scale))
            gv0 = iv_mul(Bw_iv, iw0, scale)
            gv1 = iv_add(iv_mul(Bw_iv, iw1, scale), iv_mul(dBw_iv, iw0, scale))
            d0_l[i] = gv0[0]; d0_h[i] = gv0[1]
            d1_l[i] = gv1[0]; d1_h[i] = gv1[1]
            for d in range(str_R):
                u0 = (srcs_l[sb + d], srcs_h[sb + d])
                u1 = iv_add(u0, iv_mul(rm1r_iv, (srcs_l[sb + d + 1], srcs_h[sb + d + 1]), scale))
                if d >= 1:
                    u1 = iv_add(u1, iv_mul(rm1_iv, u0, scale))
                in_l[d] = u1[0]; in_h[d] = u1[1]
            rb = i * str_R
            for d in range(str_R):
                acc = (0, 0)
                for j in range(d + 1):
                    ij = (in_l[d - j], in_h[d - j])
                    if ij[0] != 0 or ij[1] != 0:
                        acc = iv_add(acc, iv_mul(Bser[j], ij, scale))
                ds_l[rb + d] = acc[0]; ds_h[rb + d] = acc[1]
        return d0_l, d0_h, d1_l, d1_h, ds_l, ds_h

    for m in range(max_m):
        cm = cat[m]
        str_s = max_m - m + 1
        degR = max_m - 1 - m
        r_wc = apply_r_level(wc0_l[m], wc0_h[m], wc1_l[m], wc1_h[m], wcs_l[m], wcs_h[m], cm, str_s, degR)
        r_of = apply_r_level(of0_l[m], of0_h[m], of1_l[m], of1_h[m], ofs_l[m], ofs_h[m], cm, str_s, degR)
        wcR0_l.append(r_wc[0]); wcR0_h.append(r_wc[1])
        wcR1_l.append(r_wc[2]); wcR1_h.append(r_wc[3])
        wcRs_l.append(r_wc[4]); wcRs_h.append(r_wc[5])
        ofR0_l.append(r_of[0]); ofR0_h.append(r_of[1])
        ofR1_l.append(r_of[2]); ofR1_h.append(r_of[3])
        ofRs_l.append(r_of[4]); ofRs_h.append(r_of[5])

        nm = m + 1
        cn = cat[nm]
        nstr = max_m - nm + 1
        tm_iv = tm_ivs[nm]
        rarr = rho_lo[nm]
        pos = 0
        if nm < max_m:
            nw0_l = array.array("q", [0] * cn); nw0_h = array.array("q", [0] * cn)
            nw1_l = array.array("q", [0] * cn); nw1_h = array.array("q", [0] * cn)
            nws_l = array.array("q", [0] * (cn * nstr)); nws_h = array.array("q", [0] * (cn * nstr))
            no0_l = array.array("q", [0] * cn); no0_h = array.array("q", [0] * cn)
            no1_l = array.array("q", [0] * cn); no1_h = array.array("q", [0] * cn)
            nos_l = array.array("q", [0] * (cn * nstr)); nos_h = array.array("q", [0] * (cn * nstr))
            for mL in range(nm):
                mC = nm - 1 - mL
                strL = max_m - mL
                strC = max_m - mC + 1
                lw0_l = wcR0_l[mL]; lw0_h = wcR0_h[mL]; lw1_l = wcR1_l[mL]; lw1_h = wcR1_h[mL]
                lws_l = wcRs_l[mL]; lws_h = wcRs_h[mL]
                lo0_l = ofR0_l[mL]; lo0_h = ofR0_h[mL]; lo1_l = ofR1_l[mL]; lo1_h = ofR1_h[mL]
                los_l = ofRs_l[mL]; los_h = ofRs_h[mL]
                cw0_l = wc0_l[mC]; cw0_h = wc0_h[mC]; cw1_l = wc1_l[mC]; cw1_h = wc1_h[mC]
                cws_l = wcs_l[mC]; cws_h = wcs_h[mC]
                for i in range(cat[mL]):
                    wv0 = (lw0_l[i], lw0_h[i]); wv1 = (lw1_l[i], lw1_h[i])
                    ov0 = (lo0_l[i], lo0_h[i]); ov1 = (lo1_l[i], lo1_h[i])
                    lsb = i * strL
                    for j in range(cat[mC]):
                        cv0 = (cw0_l[j], cw0_h[j]); cv1 = (cw1_l[j], cw1_h[j])
                        g_w0 = iv_mul(wv0, cv0, scale)
                        g_w1 = iv_add(iv_mul(wv0, cv1, scale), iv_mul(wv1, cv0, scale))
                        g_o0 = iv_mul(ov0, cv0, scale)
                        g_o1 = iv_add(iv_mul(ov0, cv1, scale), iv_mul(ov1, cv0, scale))
                        nw0_l[pos] = g_w0[0]; nw0_h[pos] = g_w0[1]
                        nw1_l[pos] = g_w1[0]; nw1_h[pos] = g_w1[1]
                        no0_l[pos] = g_o0[0]; no0_h[pos] = g_o0[1]
                        no1_l[pos] = g_o1[0]; no1_h[pos] = g_o1[1]
                        comb = iv_mul(tm_iv, iv_add(iv_mul(c59, g_o0, scale), iv_mul(c16, g_o1, scale)), scale)
                        rarr[pos] = comb[0] if comb[0] > 0 else 0
                        csb = j * strC; nsb = pos * nstr
                        for d in range(nstr):
                            aw = (0, 0); ao = (0, 0)
                            for u in range(d + 1):
                                cs_iv = (cws_l[csb + d - u], cws_h[csb + d - u])
                                if cs_iv[0] != 0 or cs_iv[1] != 0:
                                    aw = iv_add(aw, iv_mul((lws_l[lsb + u], lws_h[lsb + u]), cs_iv, scale))
                                    ao = iv_add(ao, iv_mul((los_l[lsb + u], los_h[lsb + u]), cs_iv, scale))
                            nws_l[nsb + d] = aw[0]; nws_h[nsb + d] = aw[1]
                            nos_l[nsb + d] = ao[0]; nos_h[nsb + d] = ao[1]
                        pos += 1
            wc0_l.append(nw0_l); wc0_h.append(nw0_h); wc1_l.append(nw1_l); wc1_h.append(nw1_h)
            wcs_l.append(nws_l); wcs_h.append(nws_h)
            of0_l.append(no0_l); of0_h.append(no0_h); of1_l.append(no1_l); of1_h.append(no1_h)
            ofs_l.append(nos_l); ofs_h.append(nos_h)
        else:
            # Top level nm == max_m: only (ov0, ov1) needed for rho_lo!
            tm0 = tm_iv[0]; c59_0 = c59[0]; c16_0 = c16[0]
            for mL in range(nm):
                mC = nm - 1 - mL
                lo0_l = ofR0_l[mL]; lo1_l = ofR1_l[mL]
                cw0_l = wc0_l[mC]; cw1_l = wc1_l[mC]
                for i in range(cat[mL]):
                    o0 = lo0_l[i]; o1 = lo1_l[i]
                    require(o0 >= 0 and o1 >= 0, "Negative DualNode lower bound at top level")
                    for j in range(cat[mC]):
                        c0 = cw0_l[j]; c1 = cw1_l[j]
                        require(c0 >= 0 and c1 >= 0, "Negative wc DualNode lower bound at top level")
                        go0_lo = (o0 * c0) // scale
                        go1_lo = (o0 * c1) // scale + (o1 * c0) // scale
                        inner_lo = (c59_0 * go0_lo) // scale + (c16_0 * go1_lo) // scale
                        val_lo = (tm0 * inner_lo) // scale
                        rarr[pos] = val_lo if val_lo > 0 else 0
                        pos += 1

    del wc0_l, wc0_h, wc1_l, wc1_h, wcs_l, wcs_h
    del of0_l, of0_h, of1_l, of1_h, ofs_l, ofs_h
    del wcR0_l, wcR0_h, wcR1_l, wcR1_h, wcRs_l, wcRs_h
    del ofR0_l, ofR0_h, ofR1_l, ofR1_h, ofRs_l, ofRs_h
    gc.collect()

    # Exact Dyck-word mirror pairing (F <-> F.mirror) verifying canonical order bijection!
    codes = [array.array("I", [0])]
    rho_mir_lo = [array.array("q", [rho_lo[0][0]])]
    for m in range(1, max_m + 1):
        arr = array.array("I", [0] * cat[m])
        pos = 0
        for mL in range(m):
            mC = m - 1 - mL
            sh = 2 * mC + 2
            obit = 1 << (2 * mC + 1)
            for cL in codes[mL]:
                hi = (cL << sh) | obit
                for cC in codes[mC]:
                    arr[pos] = hi | (cC << 1)
                    pos += 1
        require(pos == cat[m], f"Forest count mismatch at m={m}")
        idx_map = {code: i for i, code in enumerate(arr)}
        require(len(idx_map) == cat[m], f"Duplicate Dyck code at m={m}")
        codes.append(arr)
        bits = 2 * m
        src_rho = rho_lo[m]
        mir_arr = array.array("q", [0] * cat[m])
        for i, code in enumerate(arr):
            rev = 0
            x = code
            for _ in range(bits):
                rev = (rev << 1) | ((x & 1) ^ 1)
                x >>= 1
            j_mir = idx_map.get(rev, -1)
            require(j_mir >= 0, f"Mirror forest missing at m={m}, i={i}")
            mir_arr[i] = src_rho[j_mir]
        rho_mir_lo.append(mir_arr)
    del codes, rho_lo
    gc.collect()
    return rho_mir_lo, cat


def compute_wl_small_int_iv(q_rat, r_rat, v_rat, pts_rat, max_m, scale, den_y):
    """
    Certified nonnegative integer-interval computation of WL across ALL plane
    forests |F| <= max_m, returning:
      - Y_small[0..max_m][0..K-1] (scaled by den_y)
      - YR_small[0..max_m-1][0..K-1] (scaled by den_y)
      - y0_hi_list[0..max_m] (flat array('q') per size, scaled by scale)
    """
    K = len(pts_rat)
    cat = compute_catalan_counts(max_m)
    Bv_rat = fdiv(1, 1 - q_rat * v_rat)
    Bs_rat = [fdiv(1, 1 - q_rat * s) for s in pts_rat]
    Br_rat = Bs_rat[0]
    c_rat = fdiv((r_rat - 1) * v_rat, v_rat - r_rat)
    cs_rat = [Fraction(0, 1)] + [fdiv((r_rat - 1) * s, s - r_rat) for s in pts_rat[1:]]
    qb_rat = q_rat * Br_rat

    Bv0, Bv1 = iv_of_frac(Bv_rat, scale)
    c0, c1 = iv_of_frac(c_rat, scale)
    Bs_iv = [iv_of_frac(x, scale) for x in Bs_rat]
    cs_iv = [(0, 0)] + [iv_of_frac(x, scale) for x in cs_rat[1:]]
    Bs0 = [x[0] for x in Bs_iv]; Bs1 = [x[1] for x in Bs_iv]
    cs0 = [x[0] for x in cs_iv]; cs1 = [x[1] for x in cs_iv]
    rm1_0, rm1_1 = iv_of_frac(r_rat - 1, scale)
    rm1r_0, rm1r_1 = iv_of_frac((r_rat - 1) * r_rat, scale)
    Bser_iv = [iv_of_frac(Br_rat * fpow_int(qb_rat, d), scale) for d in range(max_m + 1)]
    Bser0 = [x[0] for x in Bser_iv]; Bser1 = [x[1] for x in Bser_iv]

    require(Bv0 > 0 and c0 > 0 and rm1_0 > 0 and rm1r_0 > 0, "Nonpositive WL param")
    for k in range(K):
        require(Bs0[k] > 0, f"Nonpositive Bs[{k}]")
        if k >= 1:
            require(cs0[k] > 0, f"Nonpositive cs[{k}]")

    fv0 = [array.array("q", [scale])]; fv1 = [array.array("q", [scale])]
    fp0 = [array.array("q", [scale] * K)]; fp1 = [array.array("q", [scale] * K)]
    sr0 = [array.array("q", [scale] + [0] * max_m)]; sr1 = [array.array("q", [scale] + [0] * max_m)]
    Rfv0 = []; Rfv1 = []; Rfp0 = []; Rfp1 = []; Rsr0 = []; Rsr1 = []
    Y_small = [[0] * K for _ in range(max_m + 1)]
    YR_small = [[0] * K for _ in range(max_m)]
    Y_small[0] = [den_y] * K
    y0_hi_list = [array.array("q", [0] * cat[m]) for m in range(max_m + 1)]
    y0_hi_list[0][0] = scale

    for m in range(max_m):
        cm = cat[m]
        str_s = max_m - m + 1
        degR = max_m - 1 - m
        str_R = degR + 1
        cfv0 = fv0[m]; cfv1 = fv1[m]; cfp0 = fp0[m]; cfp1 = fp1[m]; csr0 = sr0[m]; csr1 = sr1[m]
        rfv0 = array.array("q", [0] * cm); rfv1 = array.array("q", [0] * cm)
        rfp0 = array.array("q", [0] * (cm * K)); rfp1 = array.array("q", [0] * (cm * K))
        rsr0 = array.array("q", [0] * (cm * str_R)); rsr1 = array.array("q", [0] * (cm * str_R))
        inner0 = [0] * str_R; inner1 = [0] * str_R
        yr_m = YR_small[m]
        for i in range(cm):
            sb = i * str_s
            f0_0 = csr0[sb]; f0_1 = csr1[sb]
            v_0 = cfv0[i]; v_1 = cfv1[i]
            d0 = v_0 - f0_1
            if d0 < 0:
                d0 = 0
            d1 = v_1 - f0_0
            require(d1 >= 0, "Negative upper diff in WL fv")
            gv0 = (Bv0 * (v_0 + (c0 * d0) // scale)) // scale
            gv1 = -((-(Bv1 * (v_1 - ((-(c1 * d1)) // scale)))) // scale)
            require(gv0 > 0 and gv1 >= gv0, "Invalid gv interval in WL")
            rfv0[i] = gv0; rfv1[i] = gv1
            for d in range(str_R):
                u0 = csr0[sb + d]; u1 = csr1[sb + d]
                n0 = csr0[sb + d + 1]; n1 = csr1[sb + d + 1]
                a0 = u0 + (rm1r_0 * n0) // scale
                a1 = u1 - ((-(rm1r_1 * n1)) // scale)
                if d >= 1:
                    a0 += (rm1_0 * u0) // scale
                    a1 -= (-(rm1_1 * u1)) // scale
                inner0[d] = a0; inner1[d] = a1
            rb = i * str_R
            for d in range(str_R):
                a0 = 0; a1 = 0
                for j in range(d + 1):
                    a0 += (Bser0[j] * inner0[d - j]) // scale
                    a1 -= (-(Bser1[j] * inner1[d - j])) // scale
                rsr0[rb + d] = a0; rsr1[rb + d] = a1
            pb = i * K
            rfp0[pb] = rsr0[rb]; rfp1[pb] = rsr1[rb]
            val0 = -((-(rfp1[pb] * den_y)) // gv0)
            if val0 > yr_m[0]:
                yr_m[0] = val0
            for k in range(1, K):
                p_0 = cfp0[pb + k]; p_1 = cfp1[pb + k]
                dk0 = p_0 - f0_1
                if dk0 < 0:
                    dk0 = 0
                dk1 = p_1 - f0_0
                require(dk1 >= 0, "Negative upper diff in WL fpts")
                gp0 = (Bs0[k] * (p_0 + (cs0[k] * dk0) // scale)) // scale
                gp1 = -((-(Bs1[k] * (p_1 - ((-(cs1[k] * dk1)) // scale)))) // scale)
                rfp0[pb + k] = gp0; rfp1[pb + k] = gp1
                valk = -((-(gp1 * den_y)) // gv0)
                if valk > yr_m[k]:
                    yr_m[k] = valk
        Rfv0.append(rfv0); Rfv1.append(rfv1)
        Rfp0.append(rfp0); Rfp1.append(rfp1)
        Rsr0.append(rsr0); Rsr1.append(rsr1)

        nm = m + 1
        cn = cat[nm]
        nstr = max_m - nm + 1
        yarr = y0_hi_list[nm]
        ym = Y_small[nm]
        pos = 0
        if nm < max_m:
            nfv0 = array.array("q", [0] * cn); nfv1 = array.array("q", [0] * cn)
            nfp0 = array.array("q", [0] * (cn * K)); nfp1 = array.array("q", [0] * (cn * K))
            nsr0 = array.array("q", [0] * (cn * nstr)); nsr1 = array.array("q", [0] * (cn * nstr))
            for mL in range(nm):
                mC = nm - 1 - mL
                strL = max_m - mL
                strC = max_m - mC + 1
                l_v0 = Rfv0[mL]; l_v1 = Rfv1[mL]; l_p0 = Rfp0[mL]; l_p1 = Rfp1[mL]
                l_s0 = Rsr0[mL]; l_s1 = Rsr1[mL]
                c_v0 = fv0[mC]; c_v1 = fv1[mC]; c_p0 = fp0[mC]; c_p1 = fp1[mC]
                c_s0 = sr0[mC]; c_s1 = sr1[mC]
                for i in range(cat[mL]):
                    lv0 = l_v0[i]; lv1 = l_v1[i]
                    lpb = i * K; lsb = i * strL
                    for j in range(cat[mC]):
                        nv0 = (lv0 * c_v0[j]) // scale
                        nv1 = -((-(lv1 * c_v1[j])) // scale)
                        require(nv0 > 0, "Nonpositive nv0 in WL")
                        nfv0[pos] = nv0; nfv1[pos] = nv1
                        cpb = j * K; npb = pos * K
                        for k in range(K):
                            np0 = (l_p0[lpb + k] * c_p0[cpb + k]) // scale
                            np1 = -((-(l_p1[lpb + k] * c_p1[cpb + k])) // scale)
                            nfp0[npb + k] = np0; nfp1[npb + k] = np1
                            yk = -((-(np1 * den_y)) // nv0)
                            if yk > ym[k]:
                                ym[k] = yk
                        y0_val = -((-(nfp1[npb] * scale)) // nv0)
                        require(0 <= y0_val <= scale, "y0_val out of [0, 1] in WL")
                        yarr[pos] = y0_val
                        csb = j * strC; nsb = pos * nstr
                        for d in range(nstr):
                            a0 = 0; a1 = 0
                            for u in range(d + 1):
                                a0 += (l_s0[lsb + u] * c_s0[csb + d - u]) // scale
                                a1 -= (-(l_s1[lsb + u] * c_s1[csb + d - u])) // scale
                            nsr0[nsb + d] = a0; nsr1[nsb + d] = a1
                        pos += 1
            fv0.append(nfv0); fv1.append(nfv1)
            fp0.append(nfp0); fp1.append(nfp1)
            sr0.append(nsr0); sr1.append(nsr1)
        else:
            for mL in range(nm):
                mC = nm - 1 - mL
                l_v0 = Rfv0[mL]; l_p1 = Rfp1[mL]; c_v0 = fv0[mC]; c_p1 = fp1[mC]
                for i in range(cat[mL]):
                    lv0 = l_v0[i]; lpb = i * K; lp01 = l_p1[lpb]
                    for j in range(cat[mC]):
                        nv0 = (lv0 * c_v0[j]) // scale
                        require(nv0 > 0, "Nonpositive nv0 at top level in WL")
                        cpb = j * K
                        n01 = -((-(lp01 * c_p1[cpb])) // scale)
                        y0_val = -((-(n01 * scale)) // nv0)
                        require(0 <= y0_val <= scale, "y0_val out of [0, 1] at top level")
                        yarr[pos] = y0_val
                        y0_d = -((-(n01 * den_y)) // nv0)
                        if y0_d > ym[0]:
                            ym[0] = y0_d
                        for k in range(1, K):
                            nk1 = -((-(l_p1[lpb + k] * c_p1[cpb + k])) // scale)
                            yk = -((-(nk1 * den_y)) // nv0)
                            if yk > ym[k]:
                                ym[k] = yk
                        pos += 1

    del fv0, fv1, fp0, fp1, sr0, sr1, Rfv0, Rfv1, Rfp0, Rfp1, Rsr0, Rsr1
    gc.collect()
    return Y_small, YR_small, y0_hi_list


def certify_exp_density_exact(cert):
    """
    Verify all 14 exact hypotheses of prop_density (DominoDensity.lean) in pure
    Fraction arithmetic, including the global discriminant identity.
    """
    rho = Fraction(4, 27)
    p = fr(cert["p"])
    tV0_lo = fr(cert["tV0_lo"])
    tV0_hi = fr(cert["tV0_hi"])
    g_lo = fr(cert["g_lo"])
    g_hi = fr(cert["g_hi"])
    require(0 < p < Fraction(1, 2), "exp p out of (0, 1/2)")
    require(0 < tV0_lo < tV0_hi, "Invalid tV0 bracket ordering")
    require(0 < g_lo < g_hi, "Invalid g bracket ordering")

    h_p = 1 - fdiv(rho * (1 + p) * (1 + p), p)
    E_p = 1 - rho * (1 + p) * (1 + p)
    require(h_p > 0 and E_p > 0, "h_p or E_p nonpositive")
    W_lam_p = 1 + fdiv(h_p, E_p)
    u_star = fdiv(h_p, W_lam_p * W_lam_p)
    lam = fdiv(u_star, rho)
    require(0 < lam < 1, "lambda out of (0, 1)")
    D_lam = fdiv((1 - p * p) * W_lam_p, E_p)
    require(rho * D_lam < 1, "rho * D_lam >= 1")
    s0 = fdiv(rho * D_lam, 1 - rho * D_lam)
    require(0 < s0 < Fraction(1, 3), "s0 out of (0, 1/3)")

    h_s0 = 1 - fdiv(rho * (1 + s0) * (1 + s0), s0)
    b_s0 = fdiv(rho * (1 + s0), s0)
    H_star = fdiv(h_s0, rho)
    P_b = H_star + Fraction(27, 16) * b_s0

    disc_lhs = P_b * P_b - 4 * H_star
    disc_rhs = fdiv(fpow_int(1 - 2 * s0, 3) * (9 - 2 * s0), 16 * s0 * s0)
    require(disc_lhs == disc_rhs and disc_lhs > 0, "Global discriminant identity failed")

    def P(X):
        return X * X - P_b * X + H_star

    W_lo = 1 + tV0_lo * b_s0
    W_hi = 1 + tV0_hi * b_s0
    require(W_lo > fdiv(P_b, 2), "W_lo not strictly above midpoint of P")
    require(P(W_lo) < 0 and P(W_hi) > 0, "P bracket for W* failed")

    c_star = Fraction(1, 3) + Fraction(4, 9) * u_star * D_lam

    def Q(X):
        return X * X - c_star * X + Fraction(1, 3) * u_star

    require(g_hi < fdiv(c_star, 2) and g_hi < Fraction(1, 3), "g_hi out of valid range")
    require(Q(g_lo) > 0 and Q(g_hi) < 0, "Q bracket for g* failed")

    coeff_dg = Fraction(4, 9) - Fraction(16, 27) * u_star * D_lam
    require(coeff_dg >= 0, "coeff_dg negative")
    dg_num = Fraction(4, 9) * u_star - coeff_dg * g_lo
    require(dg_num >= 0, "dg numerator negative")
    dg_hi = fdiv(dg_num, c_star - 2 * g_hi)
    require(dg_hi <= Fraction(4, 9), "dg_hi > 4/9")

    tV_lo = fdiv(Fraction(1, 2) - Fraction(4, 9) * tV0_hi, Fraction(1, 3) - g_lo)
    require(tV_lo >= 0, "tV_lo negative")
    tV_hi = fdiv(Fraction(1, 2) - Fraction(4, 9) * tV0_lo, Fraction(1, 3) - g_hi)
    dtV_num = 1 + Fraction(16, 27) * tV0_hi - (Fraction(4, 9) - dg_hi) * tV_lo
    require(dtV_num >= 0, "dtV numerator negative")
    dtV_hi = fdiv(dtV_num, Fraction(1, 3) - g_hi)

    V_hi = Fraction(1, 2) + g_hi * tV_hi
    dV_hi = 1 + dg_hi * tV_hi + g_hi * dtV_hi
    mu_hi = Fraction(5, 9) * V_hi + Fraction(1, 6) * dV_hi
    return lam, mu_hi, s0


def verify_lower_bound(lb, precomputed=None):
    """
    Certify lim_{n->inf} |Av_n(1324)|^{1/n} >= C_LB in pure int/Fraction arithmetic.
    Raises VerificationError on any failure.
    """
    C_LB = fr(lb["C_LB"])
    require(C_LB > 0, "C_LB must be positive")
    z = fdiv(1, C_LB)
    leaf = lb["leaf"]
    mu0 = fr(leaf["mu0"])
    mu1 = fr(leaf["mu1"])
    T2_lo = fr(leaf["T2_lo"])
    q_eff_lo = fr(leaf["q_eff_lo"])
    q = fr(lb["q"])
    v = fr(lb["v"])
    aux_pts = [fr(p) for p in lb["aux_pts"]]
    exact_m = lb["exact_m"]
    M_max = lb["M_max"]
    J_chk = lb["J_chk"]
    S_INT = lb["S_INT"]
    DEN_Y = lb["DEN_Y"]
    DEN_W = lb["DEN_W"]
    qRho_iv = lb["qRho_iv"]
    K_t = fr(lb["K_t"])
    exp_certs = lb["exp_certs"]
    A_weights = [fr(a_) for a_ in lb["A_weights"]]
    lp_certs = lb["lp_certs"]

    require(type(exact_m) is int and exact_m >= 1, "Invalid exact_m")
    require(type(M_max) is int and M_max > exact_m, "Invalid M_max")
    require(type(J_chk) is int and J_chk >= 10, "Invalid J_chk")
    require(type(S_INT) is int and S_INT >= 10 ** 12, "Invalid S_INT")
    require(type(DEN_Y) is int and DEN_Y > 0, "Invalid DEN_Y")
    require(type(DEN_W) is int and DEN_W > 0, "Invalid DEN_W")

    # 1. Exact prop_leaf (RightSpine.lean) & prop_Zfinite (Harris.lean) checks
    require(0 < z and 8 * z < 1, "z out of (0, 1/8)")
    require(mu0 > 1, "mu0 <= 1")
    require(fdiv(mu0 * (mu0 - 1), (2 * mu0 - 1) * (2 * mu0 - 1)) <= z, "prop_leaf mu0 condition failed")
    require(mu0 <= mu1, "mu0 > mu1")
    require(mu1 <= fdiv(1 - 3 * z, 1 - 4 * z), "prop_leaf mu1 condition failed")
    g_rat = fdiv(mu1, mu0)
    require(T2_lo > 0 and g_rat * T2_lo < 1, "T2_lo out of valid range")
    B_quad = 1 + (g_rat - 1) * (z * mu0)
    require(2 * g_rat * T2_lo < B_quad, "T2_lo not below quadratic midpoint")
    require(g_rat * T2_lo * T2_lo - B_quad * T2_lo + z * mu0 > 0, "T2_lo quadratic check failed")
    den_eff = 1 - (z * mu1 - z * mu0)
    require(den_eff > 0, "den_eff <= 0")
    t_eff = fdiv(z * mu0, den_eff)
    require(t_eff < Fraction(1, 4), "t_eff >= 1/4")
    require(0 < q_eff_lo < Fraction(1, 2), "q_eff_lo out of (0, 1/2)")
    require(q_eff_lo * (1 - q_eff_lo) < t_eff, "q_eff_lo*(1-q_eff_lo) >= t_eff")
    Phi2 = 1 + fdiv(T2_lo, 1 - g_rat * T2_lo)
    require(q_eff_lo * Phi2 < 1, "q_eff_lo * Phi2 >= 1")
    w1 = fdiv(z * mu0, 1 - q_eff_lo)
    theta_hi = Phi2 + fdiv((Phi2 - 1) * Phi2 * w1, 1 - q_eff_lo * Phi2)

    require(0 < q < Fraction(1, 2), "q out of (0, 1/2)")
    t0 = q * (1 - q)
    theta = fdiv(t0, z)
    require(theta > 0 and theta <= theta_hi, "prop_leaf theta bound failed")

    require(v > 0, "v <= 0")
    v2_inv = fdiv(1, v * v)
    require(v2_inv < Fraction(1, 2), "v^{-2} >= 1/2")
    require(1 - 4 * z * theta * theta > 0, "Harris discriminant nonpositive")
    require(z * theta * theta < v2_inv * (1 - v2_inv), "Harris convergence z*theta^2 < v^{-2}(1-v^{-2}) failed")
    require(q * v < 1, "q * v >= 1")

    r = fdiv(1, 1 - q)
    require(r < v, "r >= v")
    Bv = fdiv(1, 1 - q * v)
    pts = [r] + aux_pts
    K = len(pts)
    require(K >= 2, "Need at least 2 evaluation points")
    for idx in range(K - 1):
        require(pts[idx] < pts[idx + 1], "Evaluation points must be strictly increasing")
    require(pts[-1] < v, "Top evaluation point >= v")

    Bs = [fdiv(1, 1 - q * s) for s in pts]
    Br = Bs[0]
    beta = fdiv(Br, Bv)
    c = fdiv((r - 1) * v, v - r)
    cs = [Fraction(0, 1)] + [fdiv((r - 1) * s, s - r) for s in pts[1:]]
    a_pts = [fdiv(s, v) for s in pts]
    rho_last = fdiv(fdiv(Bs[-1], Bv) * (1 + cs[-1]), 1 + c)
    K_last = fdiv(1 + c, 1 + cs[-1])
    require(0 < rho_last < 1 and 0 < K_last < 1, "rho_last or K_last out of (0, 1)")
    require((J_chk + 1) * a_pts[0] <= J_chk, "(J_chk + 1) * (r / v) > J_chk")
    for k in range(1, K):
        require(fdiv(Bs[k], Bv) * cs[k] >= c, f"Point k={k} fails (B(s_k)/B(v))*c_k >= c")

    # 2 & 3. Compute (or reuse validated cache for negative controls) Dual & WL small-forest tables
    if precomputed is None:
        rho_mir_lo, forest_counts = compute_dual_rho_mir_int_iv(qRho_iv, exact_m, S_INT)
        Y_small, YR_small, y0_hi_list = compute_wl_small_int_iv(q, r, v, pts, exact_m, S_INT, DEN_Y)
    else:
        rho_mir_lo = precomputed["rho_mir_lo"]
        forest_counts = precomputed["forest_counts"]
        Y_small = [list(row) for row in precomputed["Y_small"]]
        YR_small = [list(row) for row in precomputed["YR_small"]]
        y0_hi_list = precomputed["y0_hi_list"]
        # Still validate qRho_iv bracket whenever called!
        ql, qh = qRho_iv[0], qRho_iv[1]
        require(0 < ql < qh and 2 * qh < S_INT, "qRho_iv out of (0, 1/2)")
        require(
            Fraction(ql, S_INT) * (1 - Fraction(ql, S_INT)) < Fraction(4, 27)
            < Fraction(qh, S_INT) * (1 - Fraction(qh, S_INT)),
            "qRho_iv does not bracket qRho",
        )

    expected_counts = compute_catalan_counts(exact_m)
    require(forest_counts == expected_counts, "Small-forest Catalan counts mismatch")
    for m in range(exact_m + 1):
        require(len(y0_hi_list[m]) == expected_counts[m], f"y0 count mismatch at m={m}")
        require(len(rho_mir_lo[m]) == expected_counts[m], f"rho_mir count mismatch at m={m}")

    # 4. Exact integer verification of ALL moment-LP certificates (m = exact_m..M_max-1, k = 0..K-1)
    a_iv = [iv_of_frac(x, S_INT) for x in a_pts]
    APow = []
    for i in range(K):
        row = [(S_INT, S_INT)]
        ai = a_iv[i]
        require(ai[0] >= 0, "Negative a_iv lower bound")
        for _ in range(J_chk):
            prev = row[-1]
            row.append((idiv_floor(prev[0] * ai[0], S_INT), idiv_ceil(prev[1] * ai[1], S_INT)))
        APow.append(row)

    beta_hi = idiv_ceil(beta.numerator * S_INT, beta.denominator)
    rm1_hi = idiv_ceil((r - 1).numerator * S_INT, (r - 1).denominator)
    c1_hi = [0] + [
        idiv_ceil((fdiv(Bs[k], Bv) * (1 + cs[k])).numerator * S_INT,
                  (fdiv(Bs[k], Bv) * (1 + cs[k])).denominator)
        for k in range(1, K)
    ]
    c2_lo = [0] + [
        idiv_floor((fdiv(Bs[k], Bv) * cs[k]).numerator * S_INT,
                   (fdiv(Bs[k], Bv) * cs[k]).denominator)
        for k in range(1, K)
    ]
    HHi = []
    for k in range(K):
        row = []
        for j in range(J_chk + 1):
            if k == 0:
                fac = idiv_ceil(beta_hi * (S_INT + j * rm1_hi), S_INT)
                row.append(idiv_ceil(fac * APow[0][j][1], S_INT))
            else:
                pos = idiv_ceil(c1_hi[k] * APow[k][j][1], S_INT)
                neg = idiv_floor(c2_lo[k] * APow[0][j][0], S_INT)
                row.append(pos - neg)
        HHi.append(row)

    tauJ_hi = [[0] * K for _ in range(K)]
    for k in range(1, K):
        for i in range(k + 1, K):
            step_rat = fdiv(a_pts[k], a_pts[i])
            step_hi = idiv_ceil(step_rat.numerator * S_INT, step_rat.denominator)
            pval = S_INT
            for _ in range(J_chk):
                pval = idiv_ceil(pval * step_hi, S_INT)
            tauJ_hi[k][i] = pval

    Y = Y_small + [[0] * K for _ in range(M_max - exact_m)]
    YR = YR_small + [[0] * K for _ in range(M_max - exact_m)]

    c_num, c_den = c.numerator, c.denominator
    opc_rat = 1 + c
    opc_num, opc_den = opc_rat.numerator, opc_rat.denominator
    rho_num, rho_den = rho_last.numerator, rho_last.denominator
    beta_facJ_int = idiv_ceil(beta_hi * (S_INT + J_chk * rm1_hi), S_INT)
    a0 = APow[0]

    require(len(lp_certs) == M_max - exact_m, "lp_certs length mismatch")
    moment_certs_checked = 0
    for idx_m, m in enumerate(range(exact_m, M_max)):
        row_certs = lp_certs[idx_m]
        require(len(row_certs) == K, f"LP row length mismatch at m={m}")
        Yrow = Y[m]
        for k in range(K):
            rc = row_certs[k]
            R_int = rc["R"]
            require(type(R_int) is int and 0 < R_int <= DEN_Y, f"R out of (0, DEN_Y] at m={m}, k={k}")
            if rc.get("closed"):
                require(k == K - 1, f"Closed shortcut only valid at k=K-1 (got k={k})")
                require(rho_num * Yrow[K - 1] <= R_int * rho_den, f"Closed bound failed at m={m}")
            else:
                wSparse = rc["wSparse"]
                wc_int = rc["wc"]
                require(type(wc_int) is int and wc_int >= 0, f"Invalid wc at m={m}, k={k}")
                obj_sum = 0
                wLo = []
                for pair in wSparse:
                    require(
                        isinstance(pair, list) and len(pair) == 2
                        and type(pair[0]) is int and type(pair[1]) is int
                        and 0 <= pair[0] < K and pair[1] >= 0,
                        f"Invalid wSparse entry at m={m}, k={k}",
                    )
                    idx_w, val_w = pair[0], pair[1]
                    obj_sum += val_w * Yrow[idx_w]
                    wLo.append((idx_w, idiv_floor(val_w * S_INT, DEN_W)))
                require(
                    (obj_sum + wc_int * DEN_Y) * opc_den <= opc_num * R_int * DEN_W,
                    f"Expectation bound failed at m={m}, k={k}",
                )
                wcLo = idiv_floor(wc_int * S_INT, DEN_W)
                cRHi = idiv_ceil(c_num * R_int * S_INT, c_den * DEN_Y)
                hk = HHi[k]
                for j in range(J_chk + 1):
                    lhs = wcLo
                    for idx_w, wl in wLo:
                        lhs += idiv_floor(wl * APow[idx_w][j][0], S_INT)
                    rhs = hk[j] + idiv_ceil(cRHi * a0[j][1], S_INT)
                    require(lhs >= rhs, f"Finite-j moment bound failed at m={m}, k={k}, j={j}")
                if k == 0:
                    require(
                        idiv_ceil((beta_facJ_int + cRHi) * a0[J_chk][1], S_INT) <= wcLo,
                        f"Infinite-j tail failed at m={m}, k=0",
                    )
                else:
                    c1k = c1_hi[k]
                    tail_ok = idiv_ceil(c1k * APow[k][J_chk][1], S_INT) <= wcLo
                    if not tail_ok:
                        for idx_w, wl in wLo:
                            if idx_w > k and idiv_ceil(c1k * tauJ_hi[k][idx_w], S_INT) <= wl:
                                tail_ok = True
                                break
                            if idx_w == k and c1k <= wl:
                                tail_ok = True
                                break
                    require(tail_ok, f"Infinite-j tail failed at m={m}, k={k}")
            YR[m][k] = R_int
            moment_certs_checked += 1
        for k in range(K):
            mx = 0
            for m1 in range(m + 1):
                prod = idiv_ceil(YR[m1][k] * Y[m - m1][k], DEN_Y)
                if prod > mx:
                    mx = prod
            Y[m + 1][k] = mx

    # 5. Exact certified geometric tail closure for ALL m >= M_max (MomentBound.lean)
    c0_last = fdiv((r - 1) * r, pts[-1] - r)
    require(0 < c0_last <= 1, "c0_last out of (0, 1]")
    require(0 < K_t <= 1, "K_t out of (0, 1]")
    rho_lo_i = idiv_floor(rho_last.numerator * S_INT, rho_last.denominator)
    rho_hi_i = idiv_ceil(rho_last.numerator * S_INT, rho_last.denominator)
    require(0 < rho_lo_i <= rho_hi_i < S_INT, "rho_last interval out of (0, 1)")
    # Certified integer lower bounds rho_pow_lo[j] / S_INT <= rho_last^j
    rho_pow_lo = [S_INT]
    for _ in range(2 * M_max + 1):
        rho_pow_lo.append(idiv_floor(rho_pow_lo[-1] * rho_lo_i, S_INT))
    # Certified integer upper bound rho_last^M_max <= rho_pow_hi_M / S_INT
    rho_pow_hi_M = S_INT
    for _ in range(M_max):
        rho_pow_hi_M = idiv_ceil(rho_pow_hi_M * rho_hi_i, S_INT)

    for j in range(M_max + 1):
        require(Y[j][0] * S_INT <= DEN_Y * rho_pow_lo[j], f"Y[{j}][0] > rho_last^{j}")
    for j in range(M_max):
        require(YR[j][0] * S_INT <= DEN_Y * rho_pow_lo[j + 1], f"YR[{j}][0] > rho_last^{j+1}")
    Kt_num, Kt_den = K_t.numerator, K_t.denominator
    require(
        Y[M_max][0] * Kt_den * S_INT <= DEN_Y * Kt_num * rho_pow_lo[M_max],
        "Y[M_max][0] > K_t * rho_last^M_max",
    )
    den_y2 = DEN_Y * DEN_Y
    for m1 in range(M_max):
        yr_m1 = YR[m1][0]
        m2_start = M_max - 1 - m1
        if m2_start < 0:
            m2_start = 0
        for m2 in range(m2_start, M_max):
            require(
                yr_m1 * Y[m2][0] * Kt_den * S_INT <= den_y2 * Kt_num * rho_pow_lo[m1 + 1 + m2],
                f"Split tail closure failed at ({m1}, {m2})",
            )
    Y_M_rat = Fraction(Y[M_max][0], DEN_Y)
    Kt_rho_M_hi = K_t * Fraction(rho_pow_hi_M, S_INT)
    Y_tail = Y_M_rat if Y_M_rat >= Kt_rho_M_hi else Kt_rho_M_hi
    require(Y_tail < 1, "Y_tail >= 1")
    lhs_contr = beta * ((1 - c0_last) * K_t + c0_last * K_last)
    rhs_contr = K_t * rho_last * (1 + c * (1 - Y_tail))
    require(lhs_contr <= rhs_contr, "Geometric tail contraction inequality failed")

    # 6. Certify all E exponential densities (DominoDensity.lean, prop_density)
    E = len(exp_certs)
    require(E == len(A_weights) and E >= 1, "exp_certs/A_weights mismatch")
    require(all(aw >= 0 for aw in A_weights), "Negative A_weight")
    lams = []
    mubars = []
    exp_summary = []
    for i in range(E):
        lam_i, mu_hi_i, s0_i = certify_exp_density_exact(exp_certs[i])
        lams.append(lam_i)
        mubars.append(mu_hi_i)
        exp_summary.append({
            "p": exp_certs[i]["p"],
            "lam_dec": frac_to_dec(lam_i, 8),
            "mu_bar_dec": frac_to_dec(mu_hi_i, 8),
            "s0_dec": frac_to_dec(s0_i, 6),
            "A_weight": [A_weights[i].numerator, A_weights[i].denominator],
        })

    # 7. Envelope domination (m = 0..M_max + infinite tail) + small-forest subtraction + final strict margin
    c_iv = iv_of_frac(c, S_INT)
    c_lo_i, c_hi_i = c_iv[0], c_iv[1]
    require(c_lo_i > 0, "c_lo_i <= 0")

    A_lo = [idiv_floor(aw.numerator * S_INT, aw.denominator) for aw in A_weights]
    lam_lo_tab = []
    for i in range(E):
        li_lo = idiv_floor(lams[i].numerator * S_INT, lams[i].denominator)
        row = [S_INT]
        for _ in range(M_max):
            row.append(idiv_floor(row[-1] * li_lo, S_INT))
        lam_lo_tab.append(row)

    env_lo = []
    for m in range(M_max + 1):
        s_env = 0
        for i in range(E):
            s_env += idiv_floor(A_lo[i] * lam_lo_tab[i][m], S_INT)
        env_lo.append(s_env)

    # Check m = 0..M_max envelope domination using certified integer-interval deficit_hi
    for m in range(M_max + 1):
        y_hi_i = idiv_ceil(Y[m][0] * S_INT, DEN_Y)
        require(0 <= y_hi_i <= S_INT, f"Y[{m}][0] out of [0, 1]")
        u_num = idiv_ceil(c_hi_i * y_hi_i, S_INT)
        u_den = S_INT + idiv_floor(c_lo_i * (S_INT - y_hi_i), S_INT)
        u_hi_i = idiv_ceil(u_num * S_INT, u_den)
        def_hi_i = iv_log1p_upper_int(u_hi_i, S_INT)
        require(def_hi_i <= env_lo[m], f"Mid envelope deficit bound failed at m={m}")

    # Check infinite tail domination (m >= M_max + 1) using certified integer lower bounds
    tail_req = fdiv(c * K_t, 1 + c * (1 - Y_tail))
    tail_supply = Fraction(0, 1)
    for i in range(E):
        if lams[i] >= rho_last:
            ratio_rat = fdiv(lams[i], rho_last)
            ratio_lo_i = idiv_floor(ratio_rat.numerator * S_INT, ratio_rat.denominator)
            p_lo = S_INT
            for _ in range(M_max + 1):
                p_lo = idiv_floor(p_lo * ratio_lo_i, S_INT)
            tail_supply += A_weights[i] * Fraction(p_lo, S_INT)
    require(tail_req <= tail_supply, "Infinite exponential tail domination failed")

    # Small-forest subtraction across ALL sum(CAT[0..exact_m]) forests (LPCheck.lean)
    savings_lo_int = 0
    total_small_forests = 0
    for m in range(exact_m + 1):
        em = env_lo[m]
        y0s = y0_hi_list[m]
        rms = rho_mir_lo[m]
        for idx_f in range(expected_counts[m]):
            y_hi_i = y0s[idx_f]
            rm_lo_i = rms[idx_f]
            require(0 <= y_hi_i <= S_INT, f"y0 out of [0, 1] at m={m}, idx={idx_f}")
            require(rm_lo_i >= 0, f"Negative rho_mir_lo at m={m}, idx={idx_f}")
            u_num = idiv_ceil(c_hi_i * y_hi_i, S_INT)
            u_den = S_INT + idiv_floor(c_lo_i * (S_INT - y_hi_i), S_INT)
            u_hi_i = idiv_ceil(u_num * S_INT, u_den)
            def_hi_i = iv_log1p_upper_int(u_hi_i, S_INT)
            delta_i = em - def_hi_i
            require(delta_i >= 0, f"Negative small-forest delta at m={m}, idx={idx_f}")
            savings_lo_int += idiv_floor(rm_lo_i * delta_i, S_INT)
            total_small_forests += 1

    # Final strict Jensen contradiction: cost_hi - savings_lo < alpha_lo
    X_final = fdiv(z * Bv * (1 + c), Fraction(4, 27))
    alpha_lo = rat_log_lower(X_final, terms=8)
    cost_hi = sum(A_weights[i] * mubars[i] for i in range(E))
    savings_lo = Fraction(savings_lo_int, S_INT)
    net_cost_hi = cost_hi - savings_lo
    require(alpha_lo > net_cost_hi, "Final strict margin alpha_lo > cost_hi - savings_lo failed")

    cache_out = None
    if precomputed is None:
        cache_out = {
            "rho_mir_lo": rho_mir_lo,
            "forest_counts": forest_counts,
            "Y_small": Y_small,
            "YR_small": YR_small,
            "y0_hi_list": y0_hi_list,
        }

    return {
        "passed": True,
        "C_LB_rat": [C_LB.numerator, C_LB.denominator],
        "C_LB_dec": frac_to_dec(C_LB, 6),
        "theta_dec": frac_to_dec(theta, 8),
        "q_rat": [q.numerator, q.denominator],
        "v_rat": [v.numerator, v.denominator],
        "num_eval_points": K,
        "exact_m": exact_m,
        "total_small_forests": total_small_forests,
        "forest_counts": forest_counts,
        "moment_certs_checked": moment_certs_checked,
        "M_max": M_max,
        "rho_last_dec": frac_to_dec(rho_last, 8),
        "K_t_rat": [K_t.numerator, K_t.denominator],
        "exponentials": exp_summary,
        "alpha_lo_dec": frac_to_dec(alpha_lo, 10),
        "cost_hi_dec": frac_to_dec(cost_hi, 10),
        "savings_lo_dec": frac_to_dec(savings_lo, 10),
        "net_cost_hi_dec": frac_to_dec(net_cost_hi, 10),
        "strict_margin_dec": frac_to_dec(alpha_lo - net_cost_hi, 10),
    }, cache_out


def run_negative_controls(lb_clean, cache_clean):
    """Run 10 planted-error negative controls; EVERY mutation MUST raise VerificationError."""
    controls = []

    def expect_fail(name, mutated, precomp):
        failed = False
        reason = ""
        try:
            verify_lower_bound(mutated, precomputed=precomp)
        except VerificationError as exc:
            failed = True
            reason = str(exc)
        require(failed, f"Negative control {name} unexpectedly PASSED!")
        controls.append({"name": name, "rejected": True, "reason": reason})

    # NC1: Inflate C_LB beyond certified bound
    m1 = copy.deepcopy(lb_clean)
    m1["C_LB"] = [21511, 2000]
    expect_fail("nc_01_inflate_C_LB", m1, cache_clean)

    # NC2: Inflate mu0 above Psi(z) in prop_leaf
    m2 = copy.deepcopy(lb_clean)
    m2["leaf"]["mu0"] = [m2["leaf"]["mu0"][0] + 5000, m2["leaf"]["mu0"][1]]
    expect_fail("nc_02_inflate_mu0_leaf", m2, cache_clean)

    # NC3: Inflate q so theta exceeds prop_leaf bound
    m3 = copy.deepcopy(lb_clean)
    m3["q"] = [m3["q"][0] + 5000, m3["q"][1]]
    expect_fail("nc_03_inflate_q_theta", m3, cache_clean)

    # NC4: Inflate v past Harris convergence z*theta^2 < v^{-2}(1 - v^{-2})
    m4 = copy.deepcopy(lb_clean)
    m4["v"] = [m4["v"][0] + 50000, m4["v"][1]]
    expect_fail("nc_04_break_harris_v", m4, cache_clean)

    # NC5: Corrupt qRho_iv bracket (shift both below true qRho)
    m5 = copy.deepcopy(lb_clean)
    m5["qRho_iv"] = [m5["qRho_iv"][0] - 1000, m5["qRho_iv"][0] - 1]
    expect_fail("nc_05_corrupt_qRho_bracket", m5, cache_clean)

    # NC6: Corrupt small-forest count in precomputed table
    c6 = dict(cache_clean)
    c6["forest_counts"] = list(cache_clean["forest_counts"])
    c6["forest_counts"][11] = c6["forest_counts"][11] - 1
    expect_fail("nc_06_corrupt_small_forest_count", lb_clean, c6)

    # NC7: Deflate R in a moment-LP entry (violates LP expectation bound)
    m7 = copy.deepcopy(lb_clean)
    m7["lp_certs"][0][0]["R"] = m7["lp_certs"][0][0]["R"] - 100000
    expect_fail("nc_07_violate_lp_row", m7, cache_clean)

    # NC8: Deflate K_t below geometric tail contraction threshold
    m8 = copy.deepcopy(lb_clean)
    m8["K_t"] = [m8["K_t"][0] - 50, m8["K_t"][1]]
    expect_fail("nc_08_violate_Kt_tail", m8, cache_clean)

    # NC9: Corrupt expMuHi quadratic root bracket tV0_hi
    m9 = copy.deepcopy(lb_clean)
    lo_n, lo_d = m9["exp_certs"][0]["tV0_lo"]
    m9["exp_certs"][0]["tV0_lo"] = [lo_n - 2000000, lo_d]
    m9["exp_certs"][0]["tV0_hi"] = [lo_n - 1000000, lo_d]
    expect_fail("nc_09_break_expMuHi_bracket", m9, cache_clean)

    # NC10: Deflate A_weights[1] so mid-envelope check fails
    m10 = copy.deepcopy(lb_clean)
    m10["A_weights"][1] = [m10["A_weights"][1][0] - 50000000, m10["A_weights"][1][1]]
    expect_fail("nc_10_deflate_A_weight", m10, cache_clean)

    # NC11: Inflate tail exponential A_weights[-1] so ALL envelope/small-forest checks pass
    # but ONLY the final strict Jensen margin alpha_lo > cost_hi - savings_lo fails
    m11 = copy.deepcopy(lb_clean)
    a_last_n, a_last_d = m11["A_weights"][-1]
    m11["A_weights"][-1] = [a_last_n + a_last_d // 1000, a_last_d]
    expect_fail("nc_11_break_final_jensen_margin", m11, cache_clean)

    # NC12: Deflate wc in an LP entry while keeping R unchanged (violates finite-j / tail LP check)
    m12 = copy.deepcopy(lb_clean)
    m12["lp_certs"][0][0]["wc"] = 0
    expect_fail("nc_12_break_lp_moment_or_tail", m12, cache_clean)

    return controls


def main():
    t_start = time.monotonic_ns()
    script_path = os.path.abspath(__file__)
    cert_dir = os.path.dirname(script_path)
    cert_path = os.path.join(cert_dir, "certificate.json")

    ast_res = run_ast_self_audit(script_path)
    gen_pairs, sib_pairs = verify_combinatorial_sanity()

    with open(cert_path, "rb") as f:
        raw_bytes = f.read()
    cert_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    lb_data = json.loads(raw_bytes.decode("utf-8"))

    lb_res, cache_clean = verify_lower_bound(lb_data, precomputed=None)
    nc_res = run_negative_controls(lb_data, cache_clean)

    elapsed_ms = (time.monotonic_ns() - t_start) // 1000000
    print(f"AST_AUDIT: {ast_res}")
    print(
        f"COMBINATORIAL_SANITY: {gen_pairs} general leaf-add pairs (psi0 sharp), "
        f"{sib_pairs} sibling leaf-add pairs (psi1 sharp)"
    )
    print(f"CERT_SHA256: {cert_sha256} ({len(raw_bytes)} bytes)")
    print(
        f"SMALL_FORESTS_CERTIFIED: m <= {lb_res['exact_m']} "
        f"({lb_res['total_small_forests']} plane forests: {lb_res['forest_counts']})"
    )
    print(
        f"MOMENT_LP_CERTIFIED: {lb_res['moment_certs_checked']} entries "
        f"(K={lb_res['num_eval_points']}, m={lb_res['exact_m']}..{lb_res['M_max'] - 1}, "
        f"rho_last={lb_res['rho_last_dec']}, K_t={lb_res['K_t_rat'][0]}/{lb_res['K_t_rat'][1]})"
    )
    print(
        f"LOWER_BOUND_CERTIFIED: C_30a >= {lb_res['C_LB_rat'][0]}/{lb_res['C_LB_rat'][1]} "
        f"= {lb_res['C_LB_dec']} (theta={lb_res['theta_dec']}, "
        f"alpha_lo={lb_res['alpha_lo_dec']}, cost_hi={lb_res['cost_hi_dec']}, "
        f"savings_lo={lb_res['savings_lo_dec']}, net_cost_hi={lb_res['net_cost_hi_dec']}, "
        f"margin={lb_res['strict_margin_dec']})"
    )
    print(f"NEGATIVE_CONTROLS: {len(nc_res)}/{len(nc_res)} planted faults rejected")
    for nc in nc_res:
        print(f"  [REJECTED] {nc['name']}: {nc['reason']}")
    print(f"ELAPSED_MS: {elapsed_ms}")


if __name__ == "__main__":
    main()
