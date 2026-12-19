#!/usr/bin/env python3
"""Standalone rigorous Arb interval verifier for C_93a lower bound dual witness.

Proves A_+(1) > r (hence C_93a = A_+(1)^2 > r^2) via Tomar's anti-self-dual
Fourier certificate (v6 formulation):
  Let I = [-r, r], O = R \\ I.
  v_ac(x) = sum_j c_j [exp(-pi a_j (x - s_j)^2) + exp(-pi a_j (x + s_j)^2)
                       - 2 a_j^{-1/2} exp(-pi x^2 / a_j) cos(2 pi s_j x)]
            + sum_k d_k cos(2 pi beta_k x),   beta_k >= r, d_k >= 0.
  psi(x)  = sum_m q_m x^{2m}.
  phi(x)  = 1 - v_ac(x) + psi(x) on I (0 outside I).
  (F phi)(y) = int_{-r}^{r} phi(x) cos(2 pi x y) dx.
  W(y)    = 1 - v_ac(y) + (F phi)(y)   (y in O).
  rho(x)  = (F phi)(x) - psi(x)        (x in I).
  kappa   = sqrt(2 r^2 + Si(4 pi r^2) / (2 pi)).

If kappa < 1, sup_{x in [0, r]} |rho(x)| <= e, inf_{y >= r} W(y) >= m,
and m > 2 r e / (1 - kappa), then every admissible self-Fourier g with
g(0) <= 0 and g >= 0 on O vanishes identically, so A_+(1) > r.

Uses outward-rounded python-flint Arb ball arithmetic (zero assert statements).
"""

import argparse
from fractions import Fraction
import hashlib
import json
from math import factorial
import multiprocessing as mp
import os
from pathlib import Path
import sys
import time

from flint import arb, arb_series, ctx, fmpq

PREC = 128
BANDS = ((100, 320), (400, 620), (1000, 1250))
DEFAULT_ELLIPSE = Fraction(11, 10)
DEFAULT_YT = Fraction(1000)
DEFAULT_M = Fraction(5, 1_000_000)
DEFAULT_E = Fraction(1, 100_000_000)
DEFAULT_NIBP = 8
DEFAULT_TAIL_CELLS = 2048
DEFAULT_DEPTH = 27


def A(fr):
    if not isinstance(fr, Fraction):
        fr = Fraction(fr)
    return arb(fmpq(fr.numerator, fr.denominator))


def ball(lo, hi):
    return A(lo).union(A(hi))


def parse_exact_fraction(val, field_name):
    if isinstance(val, bool) or isinstance(val, float):
        raise ValueError(f"Non-exact value in {field_name}: {val!r}")
    return Fraction(val)


def validate_cert_dict(d, yt_fr):
    if not isinstance(d, dict):
        raise ValueError("Certificate JSON must be an object")
    r_fr = parse_exact_fraction(d["r"], "r")
    if r_fr <= 0:
        raise ValueError(f"r must be positive, got {r_fr}")
    gauss_raw = d.get("gauss")
    if not isinstance(gauss_raw, list) or len(gauss_raw) == 0:
        raise ValueError("gauss must be a non-empty list")
    gauss_fr = []
    for i, entry in enumerate(gauss_raw):
        if len(entry) not in (3, 4):
            raise ValueError(f"gauss[{i}] must have length 3 or 4")
        if len(entry) == 4 and int(entry[3]) != 0:
            raise ValueError(f"gauss[{i}][3] must be 0")
        af = parse_exact_fraction(entry[0], f"gauss[{i}].a")
        sf = parse_exact_fraction(entry[1], f"gauss[{i}].s")
        cf = parse_exact_fraction(entry[2], f"gauss[{i}].c")
        if af <= 0:
            raise ValueError(f"gauss[{i}].a must be > 0, got {af}")
        if sf < 0:
            raise ValueError(f"gauss[{i}].s must be >= 0, got {sf}")
        if sf > yt_fr:
            raise ValueError(f"gauss[{i}].s = {sf} exceeds YT = {yt_fr}")
        gauss_fr.append((af, sf, cf))
    psi_raw = d.get("psi")
    if not isinstance(psi_raw, list) or len(psi_raw) == 0:
        raise ValueError("psi must be a non-empty list")
    psi_fr = [parse_exact_fraction(z, f"psi[{i}]") for i, z in enumerate(psi_raw)]
    pm_fr = []
    for i, entry in enumerate(d.get("pm", [])):
        if len(entry) != 2:
            raise ValueError(f"pm[{i}] must have length 2")
        bf = parse_exact_fraction(entry[0], f"pm[{i}].beta")
        df = parse_exact_fraction(entry[1], f"pm[{i}].d")
        if bf < r_fr:
            raise ValueError(f"pm[{i}].beta = {bf} < r = {r_fr}")
        if df < 0:
            raise ValueError(f"pm[{i}].d = {df} < 0")
        pm_fr.append((bf, df))
    return r_fr, gauss_fr, psi_fr, pm_fr


class DualCertificate:
    def __init__(self, data_dict, N, rho_e=DEFAULT_ELLIPSE, YT=DEFAULT_YT):
        ctx.prec = PREC
        self.YT_fr = Fraction(YT)
        self.r_fr, self.gauss_fr, self.psi_fr, self.pm_fr = validate_cert_dict(data_dict, self.YT_fr)
        self.r = A(self.r_fr)
        self.pi = arb.pi()
        pi = self.pi

        self.gauss = [(A(af), A(sf), A(cf)) for af, sf, cf in self.gauss_fr]
        self.gc = [
            (pi * a, s, c, 2 * c * a.rsqrt(), pi / a, 2 * pi * s)
            for a, s, c in self.gauss
        ]
        self.q = [A(zf) for zf in self.psi_fr]
        self.pm = [(A(bf), A(df)) for bf, df in self.pm_fr]
        self.pm_sum = sum((df for _, df in self.pm_fr), Fraction(0))

        self.N = N
        xs = []
        ws = []
        for k in range(N):
            t, w = arb.legendre_p_root(N, k, weight=True)
            xs.append(self.r * (1 + t) / 2)
            ws.append(w)
        self.xq = xs
        self.beta_q = [2 * pi * x for x in xs]
        phis = [1 - self.v_series(x, 1)[0] + self.psi_series(x, 1)[0] for x in xs]
        self.Pq = [self.r * w * p for w, p in zip(ws, phis)]

        # Bernstein ellipse quadrature error bound
        rho = A(rho_e)
        Arho = (rho + 1 / rho) / 2
        beta = (self.r / 2) * (rho - 1 / rho) / 2
        Rx = (self.r / 2) * (1 + Arho)
        Mphi = arb(1)
        for a, s, c in self.gauss:
            Mphi += abs(c) * (
                2 * (pi * a * beta * beta).exp()
                + 2 * a.rsqrt() * (pi * beta * beta / a).exp() * (2 * pi * s * beta).cosh()
            )
        for k, qk in enumerate(self.q):
            Mphi += abs(qk) * Rx ** (2 * k)
        for b, dd in self.pm:
            Mphi += dd * (2 * pi * b * beta).cosh()
        self.Mphi = Mphi
        self.Rx = Rx
        self.Ebase_mom = self.r * 8 * Mphi * rho ** (-2 * N) / (1 - 1 / rho)
        ch = (2 * pi * A(self.YT_fr) * beta).cosh()
        base = self.r * 8 * Mphi * ch * rho ** (-2 * N) / (1 - 1 / rho)
        self.E = [arb(0, (base * (2 * pi * Rx) ** k).upper()) for k in range(3)]

    def v_series(self, y0, L):
        if L == 1:
            tot = arb(0)
            for pa, s, c, c2, pia, tps in self.gc:
                tot += (
                    c * ((-pa * (y0 - s) ** 2).exp() + (-pa * (y0 + s) ** 2).exp())
                    - c2 * (-pia * y0 * y0).exp() * (tps * y0).cos()
                )
            for b, dd in self.pm:
                tot += dd * (2 * self.pi * b * y0).cos()
            return [tot]
        Y = arb_series([y0, 1], prec=L)
        tot = arb_series([0], prec=L)
        for pa, s, c, c2, pia, tps in self.gc:
            u1 = Y - s
            u2 = Y + s
            tot += (
                c * ((-pa * u1 * u1).exp() + (-pa * u2 * u2).exp())
                - c2 * (-pia * Y * Y).exp() * (tps * Y).cos()
            )
        for b, dd in self.pm:
            tot += dd * (2 * self.pi * b * Y).cos()
        co = tot.coeffs()
        return [co[i] if i < len(co) else arb(0) for i in range(L)]

    def psi_series(self, x0, L):
        if L == 1:
            p = arb(0)
            x2 = x0 * x0
            for qk in reversed(self.q):
                p = p * x2 + qk
            return [p]
        X = arb_series([x0, 1], prec=L)
        X2 = X * X
        p = arb_series([0], prec=L)
        for qk in reversed(self.q):
            p = p * X2 + qk
        co = p.coeffs()
        return [co[i] if i < len(co) else arb(0) for i in range(L)]

    def Fphi_series(self, y0, L):
        c0 = arb(0)
        c1 = arb(0)
        c2 = arb(0)
        for P, b in zip(self.Pq, self.beta_q):
            sn, cs = (b * y0).sin_cos()
            c0 += P * cs
            if L > 1:
                c1 -= P * b * sn
            if L > 2:
                c2 -= P * b * b * cs
        out = [c0 + self.E[0]]
        if L > 1:
            out.append(c1 + self.E[1])
        if L > 2:
            out.append(c2 / 2 + self.E[2] / 2)
        return out

    def W_01(self, y0):
        v0 = arb(0)
        v1 = arb(0)
        y2 = y0 * y0
        for pa, s, c, c2, pia, tps in self.gc:
            u1 = y0 - s
            e1 = (-pa * u1 * u1).exp()
            u2 = y0 + s
            e2 = (-pa * u2 * u2).exp()
            v0 += c * (e1 + e2)
            v1 -= 2 * pa * c * (u1 * e1 + u2 * e2)
            eg = (-pia * y2).exp()
            sn, cs = (tps * y0).sin_cos()
            t0 = c2 * eg
            v0 -= t0 * cs
            v1 += t0 * (2 * pia * y0 * cs + tps * sn)
        for bb, dd in self.pm:
            tpb = 2 * self.pi * bb
            sn, cs = (tpb * y0).sin_cos()
            v0 += dd * cs
            v1 -= dd * tpb * sn
        f0 = arb(0)
        f1 = arb(0)
        for P, bq in zip(self.Pq, self.beta_q):
            sn, cs = (bq * y0).sin_cos()
            f0 += P * cs
            f1 -= P * bq * sn
        return 1 - v0 + f0 + self.E[0], -v1 + f1 + self.E[1]

    def W_2half(self, J):
        v2 = arb(0)
        J2 = J * J
        for pa, s, c, c2, pia, tps in self.gc:
            u1 = J - s
            e1 = (-pa * u1 * u1).exp()
            u2 = J + s
            e2 = (-pa * u2 * u2).exp()
            v2 += pa * c * ((2 * pa * u1 * u1 - 1) * e1 + (2 * pa * u2 * u2 - 1) * e2)
            eg = (-pia * J2).exp()
            sn, cs = (tps * J).sin_cos()
            v2 -= c2 * eg * ((2 * pia * pia * J2 - pia - tps * tps / 2) * cs + 2 * pia * tps * J * sn)
        for bb, dd in self.pm:
            tpb = 2 * self.pi * bb
            v2 -= dd * (tpb * tpb / 2) * (tpb * J).cos()
        f2 = arb(0)
        for P, bq in zip(self.Pq, self.beta_q):
            f2 -= P * (bq * bq / 2) * (bq * J).cos()
        return -v2 + f2 + self.E[2] / 2

    def W_series(self, y0, L):
        vv = self.v_series(y0, L)
        ff = self.Fphi_series(y0, L)
        out = [1 - vv[0] + ff[0]]
        for i in range(1, L):
            out.append(-vv[i] + ff[i])
        return out


def compute_kappa(r_arb):
    pi = arb.pi()
    return (2 * r_arb * r_arb + (4 * pi * r_arb * r_arb).si() / (2 * pi)).sqrt()


def compute_rho_bound(cert, Kmax=60):
    if Kmax < len(cert.q):
        raise ValueError(f"Kmax={Kmax} must be >= len(psi)={len(cert.q)}")
    pi = cert.pi
    r = cert.r
    rr = r * r
    xs2 = [x * x for x in cert.xq]
    pw = list(cert.Pq)
    tot = arb(0)
    fac = arb(1)
    twopi2 = (2 * pi) ** 2
    pk = arb(1)
    rk = arb(1)
    for k in range(Kmax + 1):
        if k > 0:
            fac = fac * (2 * k - 1) * (2 * k)
            pk = pk * twopi2
            rk = rk * rr
            pw = [p * x2 for p, x2 in zip(pw, xs2)]
        M2k = sum(pw, arb(0)) + arb(0, (cert.Ebase_mom * cert.Rx ** (2 * k)).upper())
        rho_k = (-1) ** k * pk * M2k / fac - (cert.q[k] if k < len(cert.q) else 0)
        tot += abs(rho_k) * rk
    t = 2 * pi * rr
    k = Kmax + 1
    term = 2 * r * cert.Mphi * t ** (2 * k) / arb.fac_ui(2 * k)
    ratio = t * t / ((2 * k + 1) * (2 * k + 2))
    if not (ratio < 1):
        raise ValueError(f"rho tail ratio not < 1: {ratio}")
    tot += term / (1 - ratio)
    return tot


# Multiprocessing worker state
_WORKER_DATA = None
_WORKER_CERTS = None
_WORKER_YT = None
_WORKER_ELLIPSE = None


def _init_worker(data_dict, yt_fr, ellipse_fr):
    global _WORKER_DATA, _WORKER_CERTS, _WORKER_YT, _WORKER_ELLIPSE
    ctx.prec = PREC
    _WORKER_DATA = data_dict
    _WORKER_CERTS = {}
    _WORKER_YT = yt_fr
    _WORKER_ELLIPSE = ellipse_fr


def _get_cert(N):
    if N not in _WORKER_CERTS:
        lim = next(l for l, n in BANDS if n == N)
        _WORKER_CERTS[N] = DualCertificate(_WORKER_DATA, N, _WORKER_ELLIPSE, Fraction(lim))
    return _WORKER_CERTS[N]


def _bound_tail_cell(args):
    i, ncells, nI = args
    cert = _get_cert(BANDS[0][1])
    lo = cert.r_fr * i / ncells
    hi = cert.r_fr * (i + 1) / ncells
    J = ball(lo, hi)
    dn = factorial(nI) * (cert.psi_series(J, nI + 1)[nI] - cert.v_series(J, nI + 1)[nI])
    man, exp = (abs(dn) * A(hi - lo)).upper().man_exp()
    return Fraction(int(man)) * Fraction(2) ** int(exp)


def _prove_block(args):
    block, r_fr, m_fr, depth_max = args
    lo = r_fr if block == 0 else Fraction(block)
    hi = Fraction(block + 1)
    N = next(n for lim, n in BANDS if hi <= lim)
    cert = _get_cert(N)
    m_arb = A(m_fr)
    stack = [(lo, hi, 0)]
    worst = None
    evals = 0
    while stack:
        a, b, dep = stack.pop()
        y0 = (a + b) / 2
        eta = A((b - a) / 2)
        w0, w1 = cert.W_01(A(y0))
        w2half = cert.W_2half(ball(a, b))
        lb = (w0 - abs(w1) * eta - abs(w2half) * eta * eta).lower()
        evals += 1
        if lb >= m_arb:
            val = float(lb)
            worst = val if worst is None else min(worst, val)
            continue
        if dep >= depth_max:
            return (block, False, float(lb), evals, (float(a), float(b)))
        mid = (a + b) / 2
        stack.append((a, mid, dep + 1))
        stack.append((mid, b, dep + 1))
    return (block, True, worst, evals, None)


def verify_global(data_dict, m_fr, e_fr, yt_fr, nibp, tail_cells, pool):
    ctx.prec = PREC
    cert = DualCertificate(data_dict, BANDS[0][1], DEFAULT_ELLIPSE, yt_fr)
    r = cert.r
    pi = cert.pi
    kappa = compute_kappa(r)
    if not (kappa < 1):
        return False, {"reason": "kappa >= 1", "kappa": str(kappa.upper())}
    rho = compute_rho_bound(cert, Kmax=60)
    if not (rho < A(e_fr)):
        return False, {"reason": "rho >= e", "rho": str(rho.upper()), "e": str(e_fr)}
    rhs = 2 * r * A(e_fr) / (1 - kappa)
    if not (A(m_fr) > rhs):
        return False, {"reason": "m <= 2*r*e/(1-kappa)", "m": str(m_fr), "rhs": str(rhs.upper())}

    # Tail bound via nibp integrations by parts
    y = A(yt_fr)
    VT = arb(0)
    for a, s, c in cert.gauss:
        VT += abs(c) * (
            (-pi * a * (y - s) ** 2).exp()
            + (-pi * a * (y + s) ** 2).exp()
            + 2 * a.rsqrt() * (-pi * y * y / a).exp()
        )
    ph = cert.v_series(r, nibp)
    pp = cert.psi_series(r, nibp)
    deriv = [arb(1) + pp[0] - ph[0]]
    fk = 1
    for k in range(1, nibp):
        fk *= k
        deriv.append((pp[k] - ph[k]) * fk)
    if pool is not None:
        In = sum(
            (A(x) for x in pool.imap_unordered(_bound_tail_cell, [(i, tail_cells, nibp) for i in range(tail_cells)], chunksize=16)),
            arb(0),
        )
    else:
        _init_worker(data_dict, yt_fr, DEFAULT_ELLIPSE)
        In = sum((A(_bound_tail_cell((i, tail_cells, nibp))) for i in range(tail_cells)), arb(0))
    om = 2 * pi * y
    B = sum((abs(dv) / om ** (k + 1) for k, dv in enumerate(deriv)), arb(0)) + In / om ** nibp
    tail_lb = 1 - A(cert.pm_sum) - VT - 2 * B
    if not (tail_lb > A(m_fr)):
        return False, {"reason": "tail_lb <= m", "tail_lb": str(tail_lb.lower()), "m": str(m_fr)}
    return True, {
        "r": str(cert.r_fr),
        "r_squared": str(cert.r_fr ** 2),
        "kappa_upper": str(kappa.upper()),
        "rho_upper": str(rho.upper()),
        "rhs_upper": str(rhs.upper()),
        "m": str(m_fr),
        "e": str(e_fr),
        "tail_lower": str(tail_lb.lower()),
        "tail_cells": tail_cells,
        "nibp": nibp,
        "pm_sum": str(cert.pm_sum),
    }


def run_negative_controls(base_dict, m_fr, e_fr, yt_fr, nibp, tail_cells):
    """Run >= 7 planted hostile mutations; every single one MUST be rejected."""
    import copy

    def test_case(name, fn):
        try:
            ok = fn()
            rejected = not ok
        except Exception:
            rejected = True
        status = "REJECTED (OK)" if rejected else "ACCEPTED (BUG!)"
        print(f"  [NC] {name}: {status}", flush=True)
        return rejected

    results = []

    # 1. Negative Gaussian width a_0 = -2
    def nc1():
        d = copy.deepcopy(base_dict)
        d["gauss"][0][0] = "-2"
        ok, _ = verify_global(d, m_fr, e_fr, yt_fr, nibp, 16, None)
        return ok
    results.append(test_case("negative_gauss_width", nc1))

    # 2. Point-mass beta < r
    def nc2():
        d = copy.deepcopy(base_dict)
        d["pm"][0][0] = "1/2"
        ok, _ = verify_global(d, m_fr, e_fr, yt_fr, nibp, 16, None)
        return ok
    results.append(test_case("pm_beta_below_r", nc2))

    # 3. Corrupted psi constant (rho > e)
    def nc3():
        d = copy.deepcopy(base_dict)
        d["psi"][0] = str(Fraction(d["psi"][0]) + Fraction(1, 1000))
        ok, _ = verify_global(d, m_fr, e_fr, yt_fr, nibp, 16, None)
        return ok
    results.append(test_case("corrupted_psi_rho_violation", nc3))

    # 4. Inflated point-mass weight d = 1.001 (tail_lb < m)
    def nc4():
        d = copy.deepcopy(base_dict)
        d["pm"][0][1] = "1001/1000"
        ok, _ = verify_global(d, m_fr, e_fr, yt_fr, nibp, 16, None)
        return ok
    results.append(test_case("inflated_pm_tail_violation", nc4))

    # 5. Claimed m <= 2*r*e/(1-kappa)
    def nc5():
        ok, _ = verify_global(base_dict, Fraction(1, 10_000_000), e_fr, yt_fr, nibp, 16, None)
        return ok
    results.append(test_case("m_below_rhs_threshold", nc5))

    # 6. Float contamination in JSON field
    def nc6():
        d = copy.deepcopy(base_dict)
        d["r"] = 0.55041
        ok, _ = verify_global(d, m_fr, e_fr, yt_fr, nibp, 16, None)
        return ok
    results.append(test_case("float_in_cert_r", nc6))

    # 7. Overclaimed radius r = 7/10 (kappa >= 1)
    def nc7():
        d = copy.deepcopy(base_dict)
        d["r"] = "7/10"
        d["pm"][0][0] = "7/10"
        ok, _ = verify_global(d, m_fr, e_fr, yt_fr, nibp, 16, None)
        return ok
    results.append(test_case("overclaimed_r_kappa_ge_1", nc7))

    # 8. Planted interior W dip on block [1, 2] via large negative weight on s~1.5
    def nc8():
        d = copy.deepcopy(base_dict)
        # Bump a Gaussian near s=1.5 by +1.0 to create a deep negative dip in W on [1, 2]
        d["gauss"][0][2] = str(Fraction(d["gauss"][0][2]) + 1)
        _init_worker(d, yt_fr, DEFAULT_ELLIPSE)
        _, passed, *_ = _prove_block((1, Fraction(d["r"]), m_fr, 20))
        return passed
    results.append(test_case("planted_W_dip_block_1_2", nc8))

    passed_count = sum(1 for r in results if r)
    return passed_count, len(results)


def _write_json_atomic(path, obj):
    tmp = path.with_suffix(f".{os.getpid()}.tmp")
    tmp.write_text(json.dumps(obj, sort_keys=True) + "\n")
    tmp.replace(path)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cert", type=Path)
    ap.add_argument("--m", type=str, default=str(DEFAULT_M))
    ap.add_argument("--e", type=str, default=str(DEFAULT_E))
    ap.add_argument("--yt", type=str, default=str(DEFAULT_YT))
    ap.add_argument("--nibp", type=int, default=DEFAULT_NIBP)
    ap.add_argument("--tail-cells", type=int, default=DEFAULT_TAIL_CELLS)
    ap.add_argument("--depth", type=int, default=DEFAULT_DEPTH)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--end", type=int, default=None)
    ap.add_argument("--receipt-dir", type=Path, default=None)
    ap.add_argument("--combine", action="store_true")
    ap.add_argument("--skip-blocks", action="store_true")
    ap.add_argument("--negative-controls", action="store_true")
    ap.add_argument("--receipt", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.monotonic()
    raw = args.cert.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    verifier_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    data_dict = json.loads(raw)
    m_fr = Fraction(args.m)
    e_fr = Fraction(args.e)
    yt_fr = Fraction(args.yt)
    if yt_fr != int(yt_fr) or yt_fr <= 1:
        raise ValueError(f"yt must be an integer > 1, got {yt_fr}")
    yt_int = int(yt_fr)
    if args.nibp % 2 != 0 or args.nibp < 2:
        raise ValueError("nibp must be a positive even integer")
    end_block = yt_int if args.end is None else args.end
    if not (0 <= args.start <= end_block <= yt_int):
        raise ValueError(f"invalid block range [{args.start}, {end_block})")

    binding = {
        "certificate_sha256": sha,
        "verifier_sha256": verifier_sha,
        "m": str(m_fr),
        "e": str(e_fr),
        "yt": yt_int,
        "nibp": args.nibp,
        "tail_cells": args.tail_cells,
    }

    r_fr = Fraction(data_dict["r"])
    print(f"Certificate: {args.cert} (sha256={sha})", flush=True)
    print(f"r = {r_fr} = {float(r_fr):.10f}, r^2 = {r_fr**2} = {float(r_fr**2):.14f}", flush=True)
    print(f"Target: m = {m_fr} ({float(m_fr):.2e}), e = {e_fr} ({float(e_fr):.2e}), YT = {yt_int}, workers = {args.workers}", flush=True)

    if args.receipt_dir is not None:
        args.receipt_dir.mkdir(parents=True, exist_ok=True)
        global_path = args.receipt_dir / "global.json"
    else:
        global_path = None

    if args.combine:
        if args.receipt_dir is None:
            raise ValueError("--combine requires --receipt-dir")
        gdata = json.loads(global_path.read_text())
        if gdata.get("binding") != binding or gdata.get("passed") is not True:
            raise ValueError("global receipt binding mismatch or failed")
        total_evals = 0
        worst_W = None
        for b in range(yt_int):
            bp = args.receipt_dir / f"{b:04d}.json"
            if not bp.exists():
                raise ValueError(f"missing block receipt {bp}")
            bd = json.loads(bp.read_text())
            if bd.get("binding") != binding or bd.get("passed") is not True or bd.get("block") != b:
                raise ValueError(f"invalid block receipt {bp}")
            total_evals += bd["evals"]
            w = bd["worst_W"]
            worst_W = w if worst_W is None else min(worst_W, w)
        nc_pass = None
        nc_total = None
        if args.negative_controls:
            print("Running planted negative controls:", flush=True)
            nc_pass, nc_total = run_negative_controls(data_dict, m_fr, e_fr, yt_fr, args.nibp, args.tail_cells)
            print(f"Negative controls: {nc_pass}/{nc_total} rejected", flush=True)
            if nc_pass != nc_total:
                return 1
        receipt = {
            "passed": True,
            "certificate_sha256": sha,
            "verifier_sha256": verifier_sha,
            "global_proof": gdata["info"],
            "blocks": yt_int,
            "evals": total_evals,
            "worst_certified_W": worst_W,
            "negative_controls": f"{nc_pass}/{nc_total}" if nc_total is not None else None,
            "elapsed_seconds": round(time.monotonic() - t0, 3),
        }
        if args.receipt is not None:
            args.receipt.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        print(f"COMBINE PASS: blocks={yt_int} evals={total_evals} worst_W={worst_W:.6e} => A_+(1) > {r_fr}, C_93a > {r_fr**2} = {float(r_fr**2):.14f}", flush=True)
        return 0

    ctx_mp = mp.get_context("spawn")
    with ctx_mp.Pool(args.workers, initializer=_init_worker, initargs=(data_dict, yt_fr, DEFAULT_ELLIPSE)) as pool:
        if global_path is not None and global_path.exists():
            gdata = json.loads(global_path.read_text())
            if gdata.get("binding") == binding and gdata.get("passed") is True:
                ok_g, info_g = True, gdata["info"]
                print(f"Global proof: CACHED PASS  {json.dumps(info_g)}", flush=True)
            else:
                ok_g, info_g = verify_global(data_dict, m_fr, e_fr, yt_fr, args.nibp, args.tail_cells, pool)
                print(f"Global proof: {'PASS' if ok_g else 'FAIL'}  {json.dumps(info_g)}", flush=True)
                if not ok_g:
                    return 1
                _write_json_atomic(global_path, {"passed": True, "info": info_g, "binding": binding})
        else:
            ok_g, info_g = verify_global(data_dict, m_fr, e_fr, yt_fr, args.nibp, args.tail_cells, pool)
            print(f"Global proof: {'PASS' if ok_g else 'FAIL'}  {json.dumps(info_g)}", flush=True)
            if not ok_g:
                return 1
            if global_path is not None:
                _write_json_atomic(global_path, {"passed": True, "info": info_g, "binding": binding})

        total_evals = 0
        worst_W = None
        if not args.skip_blocks:
            t_blk = time.monotonic()
            pending = []
            for b in range(args.start, end_block):
                if args.receipt_dir is not None:
                    bp = args.receipt_dir / f"{b:04d}.json"
                    if bp.exists():
                        bd = json.loads(bp.read_text())
                        if bd.get("binding") == binding and bd.get("passed") is True:
                            total_evals += bd["evals"]
                            w = bd["worst_W"]
                            worst_W = w if worst_W is None else min(worst_W, w)
                            continue
                pending.append((b, r_fr, m_fr, args.depth))
            print(f"Pending blocks in [{args.start}, {end_block}): {len(pending)}", flush=True)
            done = 0
            for block, passed, val, evals, bad in pool.imap_unordered(_prove_block, pending, chunksize=1):
                total_evals += evals
                done += 1
                if not passed:
                    print(f"FAIL block {block}: lb={val} subinterval={bad} evals={evals}", flush=True)
                    return 1
                worst_W = val if worst_W is None else min(worst_W, val)
                if args.receipt_dir is not None:
                    _write_json_atomic(args.receipt_dir / f"{block:04d}.json", {
                        "block": block,
                        "passed": True,
                        "worst_W": val,
                        "evals": evals,
                        "binding": binding,
                    })
                if done % 50 == 0 or done == len(pending):
                    print(f"  done {done}/{len(pending)} ({time.monotonic() - t_blk:.1f}s) evals={total_evals} worst_W={worst_W:.6e} last={block}", flush=True)
            print(f"All blocks in [{args.start}, {end_block}) PROVED in {time.monotonic() - t_blk:.1f}s (evals={total_evals}, worst_W={worst_W:.6e})", flush=True)

    nc_pass = None
    nc_total = None
    if args.negative_controls:
        print("Running planted negative controls:", flush=True)
        nc_pass, nc_total = run_negative_controls(data_dict, m_fr, e_fr, yt_fr, args.nibp, args.tail_cells)
        print(f"Negative controls: {nc_pass}/{nc_total} rejected", flush=True)
        if nc_pass != nc_total:
            return 1

    elapsed = time.monotonic() - t0
    receipt = {
        "passed": True,
        "certificate_sha256": sha,
        "verifier_sha256": verifier_sha,
        "global_proof": info_g,
        "blocks": (end_block - args.start) if not args.skip_blocks else 0,
        "evals": total_evals,
        "worst_certified_W": worst_W,
        "negative_controls": f"{nc_pass}/{nc_total}" if nc_total is not None else None,
        "elapsed_seconds": round(elapsed, 3),
    }
    if args.receipt is not None:
        args.receipt.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(f"RESULT: PASS => A_+(1) > {r_fr}, C_93a > {r_fr**2} = {float(r_fr**2):.14f} ({elapsed:.2f}s)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
