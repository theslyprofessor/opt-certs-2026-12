#!/usr/bin/env python3
"""Fast Clarabel SOCP + Laguerre colleague-root cutting planes -> exact rational cert -> Sonny verify.py Layers 0-3!"""
import copy
import importlib.util
import json
import math
import time
from fractions import Fraction
import numpy as np
import cvxpy as cp

with open("/Users/ntiruviluamala/math-wave/C_36a_v1/ref/sonny/cert_36a.json") as f:
    base = json.load(f)

spec = importlib.util.spec_from_file_location("sonny_verify", "/Users/ntiruviluamala/math-wave/C_36a_v1/ref/sonny/verify.py")
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
v.flint.ctx.prec = 256

rho0_F = Fraction(base["rho0"])
rho1_F = Fraction(base["rho1"])
rho0 = float(rho0_F)
rho1 = float(rho1_F)
L = base["L"]
m_radial = base["m_radial"]
m0 = m_radial[0]

A_blocks_F = [[[Fraction(x) for x in row] for row in blk] for blk in base["A_blocks"]]
Q0_F = [row[1:] for row in A_blocks_F[0][1:]]
A_blocks = [[[float(x) for x in row] for row in blk] for blk in A_blocks_F]
Q0 = np.array([row[1:] for row in A_blocks[0][1:]], dtype=np.float64)
eigvals, eigvecs = np.linalg.eigh(Q0)
Q0_sqrt = eigvecs @ np.diag(np.sqrt(eigvals)) @ eigvecs.T
A_sub = [Q0] + [np.array(A_blocks[l], dtype=np.float64) for l in range(1, L + 1)]


def eval_phi(x, D2):
    x = np.asarray(x, dtype=np.float64)
    out = np.zeros((x.shape[0], D2 + 1), dtype=np.float64)
    ex = np.exp(-0.5 * x)
    out[:, 0] = ex
    if D2 >= 1:
        out[:, 1] = (1.0 - 0.5 * x) * ex
    for k in range(1, D2):
        out[:, k + 1] = ((2 * (k + 1) - x) * out[:, k] - k * out[:, k - 1]) / (k + 2)
    return out


def eval_cheb(t, m):
    t = np.asarray(t, dtype=np.float64)
    T = np.zeros((t.shape[0], m), dtype=np.float64)
    T[:, 0] = 1.0
    if m >= 2:
        T[:, 1] = t
    for k in range(1, m - 1):
        T[:, k + 1] = 2.0 * t * T[:, k] - T[:, k - 1]
    return T


def eval_K(u):
    tu = (2.0 * u - (rho1 + rho0)) / (rho1 - rho0)
    T = eval_cheb(tu, max(m_radial))
    K = np.zeros_like(u, dtype=np.float64)
    for l in range(L + 1):
        ml = m_radial[l]
        Tl = T[:, :ml]
        K += np.sum((Tl @ A_sub[l]) * Tl, axis=1)
    return K


def laguerre_companion_roots(c):
    n = len(c) - 1
    d = np.array([c[k] / math.sqrt(k + 1) for k in range(n + 1)], dtype=np.float64)
    if abs(d[n]) < 1e-30:
        return np.array([])
    J = np.zeros((n, n), dtype=np.float64)
    for k in range(n):
        J[k, k] = 2 * k + 2
        if k + 1 < n:
            val = -math.sqrt((k + 1) * (k + 2))
            J[k, k + 1] = val
            J[k + 1, k] = val
    beta_n = math.sqrt(n * (n + 1))
    for k in range(n):
        J[n - 1, k] += beta_n * (d[k] / d[n])
    eigs = np.linalg.eigvals(J)
    real_eigs = eigs[np.abs(eigs.imag) < 1e-6].real
    return np.sort(real_eigs)


def exact_schur_c0(b_fracs, lam_F):
    n = len(b_fracs)
    M = [[lam_F * Q0_F[i][j] for j in range(n)] + [b_fracs[i]] for i in range(n)]
    for i in range(n):
        piv = M[i][i]
        for j in range(i + 1, n):
            fac = M[j][i] / piv
            for k in range(i, n + 1):
                M[j][k] -= fac * M[i][k]
    x = [Fraction(0)] * n
    for i in range(n - 1, -1, -1):
        s = M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))
        x[i] = s / M[i][i]
    return sum(b_fracs[i] * x[i] for i in range(n))


def solve_cp(D2, free_lambda=False, margin_qp=1e-8, margin_u=1e-8, max_rounds=20):
    t0 = time.time()
    w_max = 4.2 * D2 + 50.0
    w_grid = np.unique(np.concatenate([
        np.linspace(0.0, 50.0, 250),
        np.linspace(50.0, 140.0, 200),
        np.linspace(140.0, w_max, 150),
    ]))
    z_grid = np.unique(np.concatenate([
        np.linspace(rho1, rho1 + 50.0, 250),
        np.linspace(rho1 + 50.0, 140.0, 200),
        np.linspace(140.0, w_max, 150),
    ]))
    u_grid = np.linspace(rho0, rho1, 300)

    signs = np.array([(-1.0) ** k for k in range(D2 + 1)])
    vol = (rho0 ** 2) / 128.0
    u_dense = np.linspace(rho0, rho1, 5000)
    phi_u_d = eval_phi(u_dense, D2)
    tu_d = (2.0 * u_dense - (rho1 + rho0)) / (rho1 - rho0)
    Ty_u_d = (eval_cheb(tu_d, m0) @ Q0_sqrt) * (2.0 * np.exp(-0.25 * (u_dense - rho0)))[:, None]
    K_u_d = eval_K(u_dense) * np.exp(-0.5 * (u_dense - rho0))

    cv = yv = None
    lv = 1.0
    for rnd in range(max_rounds):
        c = cp.Variable(D2 + 1)
        y = cp.Variable(m0)
        t = cp.Variable(nonneg=True)
        lam = cp.Variable(pos=True) if free_lambda else 1.0

        phi_w = eval_phi(w_grid, D2) * signs[None, :]
        phi_z = eval_phi(z_grid, D2)
        phi_u = eval_phi(u_grid, D2)
        tu = (2.0 * u_grid - (rho1 + rho0)) / (rho1 - rho0)
        Ty_u = (eval_cheb(tu, m0) @ Q0_sqrt) * (2.0 * np.exp(-0.25 * (u_grid - rho0)))[:, None]
        K_u = eval_K(u_grid) * np.exp(-0.5 * (u_grid - rho0))

        # Scale rows gently (cap at 1e3) so distant points still get positive margin without blowing up cond
        wn = np.linalg.norm(phi_w, axis=1)
        zn = np.linalg.norm(phi_z, axis=1)
        w_margin = margin_qp * wn
        z_margin = margin_qp * zn

        cons = [
            signs @ c == 1.0,
            c[D2] >= 1e-10,
            phi_w @ c >= w_margin,
            phi_z @ c <= -z_margin,
            phi_u @ c + Ty_u @ y + lam * K_u <= -margin_u,
        ]
        if free_lambda:
            cons.append(cp.quad_over_lin(y, lam) <= t)
            cons.append(lam >= 0.2)
            cons.append(lam <= 5.0)
        else:
            cons.append(cp.sum_squares(y) <= t)

        prob = cp.Problem(cp.Minimize(vol * (cp.sum(c) + t)), cons)
        try:
            prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
        except Exception:
            prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7)
        if prob.status not in ("optimal", "optimal_inaccurate"):
            print(f"D2={D2} free_lam={free_lambda} rnd={rnd} status={prob.status}", flush=True)
            break
        cv = c.value
        yv = y.value
        lv = float(lam.value) if free_lambda else 1.0

        rQ = laguerre_companion_roots(cv * signs)
        rQ_pos = rQ[rQ > 0.0]
        rP = laguerre_companion_roots(cv)
        rP_far = rP[rP > rho1]

        fu = phi_u_d @ cv + Ty_u_d @ yv + lv * K_u_d
        max_u = float(np.max(fu))

        if len(rQ_pos) == 0 and len(rP_far) == 0 and max_u <= -0.2 * margin_u:
            print(f"  Converged at rnd={rnd} ({time.time()-t0:.2f}s) bound={prob.value:.12f} lam={lv:.6f} maxU={max_u:.2e}", flush=True)
            break

        if len(rQ_pos) > 0:
            pts = np.concatenate([[0.0], rQ_pos, [rQ_pos[-1] + 2.0]])
            mids = 0.5 * (pts[:-1] + pts[1:])
            w_grid = np.unique(np.concatenate([w_grid, mids, rQ_pos]))
        if len(rP_far) > 0:
            pts = np.concatenate([[rho1], rP_far, [rP_far[-1] + 2.0]])
            mids = 0.5 * (pts[:-1] + pts[1:])
            z_grid = np.unique(np.concatenate([z_grid, mids, rP_far]))
        if max_u > -0.2 * margin_u:
            idx = np.where(fu > -0.2 * margin_u)[0]
            idx = idx[np.argsort(-fu[idx])[:25]]
            u_grid = np.unique(np.concatenate([u_grid, u_dense[idx]]))
    else:
        print(f"  Max rounds reached ({time.time()-t0:.2f}s) rQ={len(rQ_pos)} rP={len(rP_far)} maxU={max_u:.2e}", flush=True)

    # Rationalize & verify with Sonny's verify.py Layers 0-3!
    DEN = 1 << 52
    lam_F = Fraction(1, 1) if not free_lambda else Fraction(round(lv * (1 << 24)), 1 << 24)
    bv = Q0_sqrt @ yv
    b_F = [Fraction(round(float(x) * DEN), DEN) for x in bv]
    c_F = [Fraction(round(float(x) * DEN), DEN) for x in cv]
    q0_cur = sum(((-1) ** k) * c_F[k] for k in range(D2 + 1))
    c_F[0] += Fraction(1, 1) - q0_cur

    c0_min = exact_schur_c0(b_F, lam_F)
    c0_F = c0_min + Fraction(1, 10 ** 13)
    c0_F = Fraction(math.ceil(c0_F * (10 ** 15)), 10 ** 15)

    exact_bound = (rho0_F * rho0_F / Fraction(128, 1)) * (sum(c_F) + c0_F)
    claimed_F = Fraction(math.ceil(exact_bound * (10 ** 12)), 10 ** 12)

    cert = copy.deepcopy(base)
    cert["D2"] = D2
    cert["c_laguerre"] = [f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator) for x in c_F]
    new_A = []
    for l in range(L + 1):
        blk = A_blocks_F[l]
        if l == 0:
            sz = len(blk)
            mat = [[None] * sz for _ in range(sz)]
            mat[0][0] = c0_F
            for i in range(1, sz):
                mat[0][i] = b_F[i - 1]
                mat[i][0] = b_F[i - 1]
            for i in range(1, sz):
                for j in range(1, sz):
                    mat[i][j] = lam_F * blk[i][j]
            new_A.append([[f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator) for x in row] for row in mat])
        else:
            new_A.append([[f"{(lam_F*x).numerator}/{(lam_F*x).denominator}" if (lam_F*x).denominator != 1 else str((lam_F*x).numerator) for x in row] for row in blk])
    cert["A_blocks"] = new_A
    cert["exact_bound"] = f"{exact_bound.numerator}/{exact_bound.denominator}"
    cert["claimed_upper_bound"] = f"{claimed_F.numerator}/{claimed_F.denominator}"

    print(f"=== D2={D2} free_lam={free_lambda} lam={float(lam_F):.6f} exact={float(exact_bound):.12f} (gain vs NW: {0.633175978821 - float(exact_bound):+.9f}) ===", flush=True)
    try:
        cc = v.check_layer0_exact_schema(cert)
        min_piv = v.check_layer1_exact_psd(cc["A_blocks"])
        pm, qm = v.check_layer2_exact_sturm(cc)
        params = v.build_arb_params(cc, pm)
        l3 = v.check_layer3_arb_pair(params)
        print(f"  PASS ALL LAYERS 0-3!! min_piv={min_piv:.3e} layer3={l3}", flush=True)
        return cert, exact_bound
    except Exception as e:
        print(f"  FAILED: {e}", flush=True)
        return None, exact_bound


if __name__ == "__main__":
    for D2 in [35, 43, 51, 59]:
        solve_cp(D2, free_lambda=False, margin_qp=1e-7, margin_u=1e-7)
        solve_cp(D2, free_lambda=True, margin_qp=1e-7, margin_u=1e-7)
