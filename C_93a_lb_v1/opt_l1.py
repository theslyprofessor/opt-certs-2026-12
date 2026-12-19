#!/usr/bin/env python3
"""L1-minimum-perturbation cutting-plane LP for C_93a lower bound dual witness.

Minimizes ||dc||_1 subject to W(y) >= m_target on [r, y_max], keeping all
Gaussians (a_j, s_j) from the pinned [Feng2026f] witness (and optionally d_pm).
"""

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import time

import numpy as np
from scipy.optimize import linprog
from scipy.special import roots_legendre


def build_system(r, a, s, n_nys=400):
    u, w = roots_legendre(n_nys)
    x = (u + 1.0) * r / 2.0
    wq = w * r
    K = np.cos(2.0 * np.pi * np.outer(x, x)) * wq[None, :]
    A = np.eye(n_nys) - K

    xx = x[:, None]
    B = (
        np.exp(-np.pi * a[None, :] * (xx - s[None, :]) ** 2)
        + np.exp(-np.pi * a[None, :] * (xx + s[None, :]) ** 2)
        - (2.0 / np.sqrt(a[None, :]))
        * np.exp(-np.pi * xx ** 2 / a[None, :])
        * np.cos(2.0 * np.pi * xx * s[None, :])
    )
    b0 = np.cos(2.0 * np.pi * r * x)
    ones = np.ones(n_nys)
    RHS = np.column_stack([ones, b0, B])
    PHI = np.linalg.solve(A, RHS)
    WPHI = PHI * wq[:, None]
    return x, wq, WPHI


def eval_W_basis(y, r, a, s, x, WPHI):
    y = np.atleast_1d(y)
    F = np.cos(2.0 * np.pi * np.outer(y, x)) @ WPHI
    yy = y[:, None]
    B = (
        np.exp(-np.pi * a[None, :] * (yy - s[None, :]) ** 2)
        + np.exp(-np.pi * a[None, :] * (yy + s[None, :]) ** 2)
        - (2.0 / np.sqrt(a[None, :]))
        * np.exp(-np.pi * yy ** 2 / a[None, :])
        * np.cos(2.0 * np.pi * yy * s[None, :])
    )
    return B + F[:, 2:]


def eval_W_vec(y, r, a, s, x, WPHI, d_val, c_val):
    phi = WPHI[:, 0] - d_val * WPHI[:, 1] - WPHI[:, 2:] @ c_val
    out = np.empty(len(y), dtype=np.float64)
    for i in range(0, len(y), 2000):
        yc = y[i:i+2000]
        Fphi = np.cos(2.0 * np.pi * np.outer(yc, x)) @ phi
        yy = yc[:, None]
        B = (
            np.exp(-np.pi * a[None, :] * (yy - s[None, :]) ** 2)
            + np.exp(-np.pi * a[None, :] * (yy + s[None, :]) ** 2)
            - (2.0 / np.sqrt(a[None, :]))
            * np.exp(-np.pi * yy ** 2 / a[None, :])
            * np.cos(2.0 * np.pi * yy * s[None, :])
        )
        out[i:i+2000] = 1.0 - (d_val * np.cos(2.0 * np.pi * r * yc) + B @ c_val) + Fphi
    return out, phi


def local_minima(W, k_max=200, min_sep=2):
    n = len(W)
    cand = []
    if n >= 2 and W[0] <= W[1]:
        cand.append(0)
    if n >= 3:
        m = (W[1:-1] <= W[:-2]) & (W[1:-1] <= W[2:])
        cand.extend((np.where(m)[0] + 1).tolist())
    if n >= 2 and W[-1] <= W[-2]:
        cand.append(n - 1)
    cand = np.array(cand, dtype=int)
    order = cand[np.argsort(W[cand])]
    picked = []
    for idx in order:
        if all(abs(idx - p) >= min_sep for p in picked):
            picked.append(idx)
            if len(picked) >= k_max:
                break
    return np.array(picked, dtype=int)


def refine_minima(y, W, idxs, r, a, s, x, WPHI, d_val, c_val):
    """3-point parabolic refinement of local minima indices."""
    phi = WPHI[:, 0] - d_val * WPHI[:, 1] - WPHI[:, 2:] @ c_val
    n = len(y)
    ref_y = []
    for i in idxs:
        if 0 < i < n - 1:
            x0, x1, x2 = y[i - 1], y[i], y[i + 1]
            y0, y1, y2 = W[i - 1], W[i], W[i + 1]
            # Uniform-ish quadratic vertex
            denom = (x0 - x1) * (x0 - x2) * (x1 - x2)
            if abs(denom) > 0:
                A = (x2 * (y1 - y0) + x1 * (y0 - y2) + x0 * (y2 - y1)) / denom
                B = (x2 * x2 * (y0 - y1) + x1 * x1 * (y2 - y0) + x0 * x0 * (y1 - y2)) / denom
                if A > 0:
                    xv = -B / (2.0 * A)
                    if x0 <= xv <= x2:
                        ref_y.append(xv)
                        continue
        ref_y.append(y[i])
    return np.array(ref_y, dtype=np.float64)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", type=Path, default=Path("/Users/ntiruviluamala/math-wave/C_93a_lb_v1/ref_feng2026f/continued.json"))
    ap.add_argument("--r", type=float, required=True)
    ap.add_argument("--m-target", type=float, default=1.5e-5)
    ap.add_argument("--c-max", type=float, default=10000.0)
    ap.add_argument("--y-max", type=float, default=200.0)
    ap.add_argument("--n-nys", type=int, default=420)
    ap.add_argument("--iters", type=int, default=20)
    ap.add_argument("--n-psi", type=int, default=21)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    d = json.loads(args.base.read_text())
    pairs = np.array([[float(Fraction(z)) for z in row[:3]] for row in d["gauss"]])
    a, s, c0 = pairs.T
    d0 = float(Fraction(d["pm"][0][1]))
    M = len(a)
    r = args.r
    print(f"r={r:.8f} (r^2={r*r:.14f})  M={M}  d0={d0}  m_target={args.m_target:.2e}", flush=True)

    x, wq, WPHI = build_system(r, a, s, n_nys=args.n_nys)
    # Dense grid: 0.0002 spacing on [r, 5], 0.0005 on [5, 20], 0.001 on [20, 80]
    y_check = np.unique(np.concatenate([
        np.linspace(r, 1.0, 2500),
        np.linspace(1.0, 5.0, 20000),
        np.linspace(5.0, 20.0, 30000),
        np.linspace(20.0, 80.0, 60000),
        np.linspace(80.0, args.y_max, 30000),
    ]))

    W0, phi0 = eval_W_vec(y_check, r, a, s, x, WPHI, d0, c0)
    print(f"Base W0 ({time.time()-t0:.2f}s): min={W0.min():+.4e} at y={y_check[np.argmin(W0)]:.5f}", flush=True)

    if W0.min() >= args.m_target:
        print("Base already satisfies W0 >= m_target!")
        c_sol = c0.copy()
        phi_sol = phi0.copy()
    else:
        lm = local_minima(W0, k_max=300, min_sep=4)
        lm = lm[W0[lm] < 5e-4]
        y_act = refine_minima(y_check, W0, lm, r, a, s, x, WPHI, d0, c0)
        if len(y_act) < 20:
            lm = local_minima(W0, k_max=40, min_sep=4)
            y_act = refine_minima(y_check, W0, lm, r, a, s, x, WPHI, d0, c0)
        A_act = eval_W_basis(y_act, r, a, s, x, WPHI)
        w0_act, _ = eval_W_vec(y_act, r, a, s, x, WPHI, d0, c0)

        obj = np.ones(2 * M)
        bounds = []
        for j in range(M):
            bounds.append((0.0, max(0.0, args.c_max - c0[j])))
        for j in range(M):
            bounds.append((0.0, max(0.0, c0[j] + args.c_max)))

        c_sol = None
        phi_sol = None
        for it in range(args.iters):
            t1 = time.time()
            A_ub = np.hstack([A_act, -A_act])
            b_ub = w0_act - args.m_target
            res = linprog(obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
            dt = time.time() - t1
            if not res.success:
                print(f"it={it:2d}: LP failed ({res.message})", flush=True)
                break
            dc = res.x[:M] - res.x[M:]
            c_cur = c0 + dc
            W_cur, phi_cur = eval_W_vec(y_check, r, a, s, x, WPHI, d0, c_cur)
            lm_new = local_minima(W_cur, k_max=150, min_sep=4)
            ref_y = refine_minima(y_check, W_cur, lm_new, r, a, s, x, WPHI, d0, c_cur)
            W_ref, _ = eval_W_vec(ref_y, r, a, s, x, WPHI, d0, c_cur)
            mi_g = int(np.argmin(W_cur))
            mi_r = int(np.argmin(W_ref))
            if W_ref[mi_r] < W_cur[mi_g]:
                min_W = float(W_ref[mi_r])
                min_y = float(ref_y[mi_r])
            else:
                min_W = float(W_cur[mi_g])
                min_y = float(y_check[mi_g])
            print(f"it={it:2d} n_act={len(y_act):4d} dt={dt:4.2f}s ||dc||_1={res.fun:8.3f} max|dc|={np.abs(dc).max():6.3f} min_W={min_W:+.4e} at y={min_y:.5f}", flush=True)
            c_sol, phi_sol = c_cur, phi_cur
            if min_W >= args.m_target * 0.92:
                print("FEASIBLE & CONVERGED!", flush=True)
                break
            add = []
            for yy, ww in zip(ref_y, W_ref):
                if ww < args.m_target * 0.95 and np.min(np.abs(y_act - yy)) > 5e-5:
                    add.append(float(yy))
                    if len(add) >= 60:
                        break
            if not add:
                print("No new violated points.", flush=True)
                break
            add = np.array(add)
            An = eval_W_basis(add, r, a, s, x, WPHI)
            wn, _ = eval_W_vec(add, r, a, s, x, WPHI, d0, c0)
            y_act = np.concatenate([y_act, add])
            A_act = np.vstack([A_act, An])
            w0_act = np.concatenate([w0_act, wn])

    if c_sol is not None and args.out is not None:
        # Clean rational rounding: keep exact original a, s strings from base
        r_fr = Fraction(f"{r:.10f}").limit_denominator(10**9)
        poly = [
            ((-1) ** k * (2 * np.pi) ** (2 * k) / math.factorial(2 * k) * np.dot(phi_sol, x ** (2 * k)))
            for k in range(args.n_psi)
        ]
        # Store dc rounded to 1e-10 (clean small denominator!) + base c
        gauss_out = []
        for j in range(M):
            c_str = d["gauss"][j][2]
            c_new = c_sol[j]
            if abs(c_new - c0[j]) > 1e-12:
                # 12 decimal digits rational
                c_fr = Fraction(round(float(c_new), 11)).limit_denominator(10**11)
                c_str = str(c_fr)
            gauss_out.append([d["gauss"][j][0], d["gauss"][j][1], c_str])

        out_data = {
            "problem": d.get("problem", "C_93a lower bound"),
            "r": str(r_fr),
            "gauss": gauss_out,
            "pm": [[str(r_fr), d["pm"][0][1]]],
            "psi": [str(Fraction(f"{coef:.17g}")) for coef in poly],
            "conventions": d.get("conventions", {}),
        }
        args.out.write_text(json.dumps(out_data, indent=0) + "\n")
        print(f"Wrote {args.out}: r={r_fr}, r^2={float(r_fr**2):.14f}", flush=True)


if __name__ == "__main__":
    main()
