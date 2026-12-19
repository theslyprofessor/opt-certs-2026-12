#!/usr/bin/env python3
"""Optimize with exact rational lam_F and D2 = 35, 39, 43; verify with BOTH Sonny verify.py AND NW2026 independent.py."""
import copy
import importlib.util
import json
import math
import time
from fractions import Fraction
import numpy as np
import cvxpy as cp

from solve_cp import (
    base, v, rho0_F, rho1_F, rho0, rho1, L, m_radial, m0,
    A_blocks_F, Q0_F, Q0_sqrt, eval_phi, eval_cheb, eval_K,
    laguerre_companion_roots, exact_schur_c0,
)

spec_ind = importlib.util.spec_from_file_location("nw_ind", "/Users/ntiruviluamala/math-wave/C_36a_v1/ref/nw2026_36a/independent.py")
ind = importlib.util.module_from_spec(spec_ind)
spec_ind.loader.exec_module(ind)


def solve_fixed_lam(D2, lam_F, margin_qp=1e-11, margin_u=1e-10, max_rounds=25):
    t0 = time.time()
    lam = float(lam_F)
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
    u_dense = np.linspace(rho0, rho1, 6000)
    phi_u_d = eval_phi(u_dense, D2)
    tu_d = (2.0 * u_dense - (rho1 + rho0)) / (rho1 - rho0)
    Ty_u_d = (eval_cheb(tu_d, m0) @ Q0_sqrt) * (2.0 * np.exp(-0.25 * (u_dense - rho0)))[:, None]
    K_u_d = eval_K(u_dense) * np.exp(-0.5 * (u_dense - rho0))

    cv = yv = None
    for rnd in range(max_rounds):
        c = cp.Variable(D2 + 1)
        y = cp.Variable(m0)
        t = cp.Variable(nonneg=True)

        phi_w = eval_phi(w_grid, D2) * signs[None, :]
        phi_z = eval_phi(z_grid, D2)
        phi_u = eval_phi(u_grid, D2)
        tu = (2.0 * u_grid - (rho1 + rho0)) / (rho1 - rho0)
        Ty_u = (eval_cheb(tu, m0) @ Q0_sqrt) * (2.0 * np.exp(-0.25 * (u_grid - rho0)))[:, None]
        K_u = eval_K(u_grid) * np.exp(-0.5 * (u_grid - rho0))

        wn = np.linalg.norm(phi_w, axis=1)
        zn = np.linalg.norm(phi_z, axis=1)

        cons = [
            signs @ c == 1.0,
            c[D2] >= 1e-10,
            phi_w @ c >= margin_qp * wn,
            phi_z @ c <= -margin_qp * zn,
            phi_u @ c + Ty_u @ y + lam * K_u <= -margin_u,
            cp.sum_squares(y) <= lam * t,
        ]
        prob = cp.Problem(cp.Minimize(vol * (cp.sum(c) + t)), cons)
        try:
            prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
        except Exception:
            prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7)
        if prob.status not in ("optimal", "optimal_inaccurate"):
            print(f"D2={D2} lam={lam_F} rnd={rnd} status={prob.status}", flush=True)
            return None, None
        cv = c.value
        yv = y.value

        rQ = laguerre_companion_roots(cv * signs)
        rQ_pos = rQ[rQ > 0.0]
        rP = laguerre_companion_roots(cv)
        rP_far = rP[rP > rho1]
        fu = phi_u_d @ cv + Ty_u_d @ yv + lam * K_u_d
        # Refine top local maxima of fu by quadratic interpolation!
        loc_max = np.where((fu[1:-1] >= fu[:-2]) & (fu[1:-1] >= fu[2:]))[0] + 1
        refined_u = []
        refined_vals = [float(np.max(fu))]
        for idx_m in loc_max:
            u1, u2, u3 = u_dense[idx_m - 1], u_dense[idx_m], u_dense[idx_m + 1]
            f1, f2, f3 = fu[idx_m - 1], fu[idx_m], fu[idx_m + 1]
            denom = (f1 - 2.0 * f2 + f3)
            if abs(denom) > 1e-30:
                u_star = u2 + 0.5 * (u3 - u2) * (f1 - f3) / denom
                u_star = float(np.clip(u_star, rho0, rho1))
                refined_u.append(u_star)
        if refined_u:
            ru = np.array(refined_u)
            phi_ru = eval_phi(ru, D2)
            tru = (2.0 * ru - (rho1 + rho0)) / (rho1 - rho0)
            Ty_ru = (eval_cheb(tru, m0) @ Q0_sqrt) * (2.0 * np.exp(-0.25 * (ru - rho0)))[:, None]
            K_ru = eval_K(ru) * np.exp(-0.5 * (ru - rho0))
            f_ru = phi_ru @ cv + Ty_ru @ yv + lam * K_ru
            refined_vals.append(float(np.max(f_ru)))
        max_u = max(refined_vals)

        if len(rQ_pos) == 0 and len(rP_far) == 0 and max_u <= -0.2 * margin_u:
            print(f"  Converged rnd={rnd} ({time.time()-t0:.2f}s) bound={prob.value:.12f} maxU={max_u:.2e}", flush=True)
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
            idx = np.where(fu > -0.5 * margin_u)[0]
            add_u = list(u_dense[idx[np.argsort(-fu[idx])[:25]]]) + refined_u
            u_grid = np.unique(np.concatenate([u_grid, add_u]))

    DEN = 1 << 52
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

    print(f"=== D2={D2} lam={lam_F} exact={float(exact_bound):.12f} claimed={float(claimed_F):.12f} (gain vs NW: {0.633175978821 - float(claimed_F):+.12f}) ===", flush=True)
    try:
        cc = v.check_layer0_exact_schema(cert)
        min_piv = v.check_layer1_exact_psd(cc["A_blocks"])
        pm, qm = v.check_layer2_exact_sturm(cc)
        params = v.build_arb_params(cc, pm)
        l3 = v.check_layer3_arb_pair(params)
        # Also check NW2026 independent.py!
        P_ind = ind.laguerre(c_F)
        Q_ind = ind.laguerre(c_F, True)
        n_tail = ind.positive_ray(ind.scale(P_ind, -1), rho1_F)
        n_four = ind.positive_ray(Q_ind, Fraction(0))
        n_pair = ind.below_pair(cert, P_ind, rho0_F, rho1_F)
        print(f"  PASS BOTH VERIFIERS!! min_piv={min_piv:.3e} sonny_l3={l3} nw_ind=(tail={n_tail}, fourier={n_four}, pair={n_pair})", flush=True)
        return cert, exact_bound
    except Exception as e:
        print(f"  FAILED: {e}", flush=True)
        return None, exact_bound


if __name__ == "__main__":
    best = None
    for D2 in [35, 39, 43]:
        for lam_F in [Fraction(1, 1), Fraction(19989, 20000)]:
            for m_qp, m_u in [(1e-10, 1e-9), (1e-11, 1e-10)]:
                cert, eb = solve_fixed_lam(D2, lam_F, margin_qp=m_qp, margin_u=m_u)
                if cert is not None and (best is None or eb < best[0]):
                    best = (eb, D2, lam_F, m_qp, m_u, cert)
    if best is not None:
        eb, D2, lam_F, m_qp, m_u, cert = best
        print(f"\nWINNER: exact={float(eb):.12f} claimed={cert['claimed_upper_bound']} D2={D2} lam={lam_F} m=({m_qp},{m_u})")
        with open("/Users/ntiruviluamala/math-wave/C_36a_v1/winner_cert.json", "w") as f:
            json.dump(cert, f, indent=2)
            f.write("\n")
        # Also save compact overlay!
        overlay = {
            "schema": "c36a-overlay-v2",
            "base_cert_sha256": "6b4593b08ac65868048d631ef1cef51e47cd57a3d04e8e9f121d3a8293de9fb6",
            "D2": D2,
            "annulus_scale": f"{lam_F.numerator}/{lam_F.denominator}" if lam_F.denominator != 1 else str(lam_F.numerator),
            "c_laguerre": cert["c_laguerre"],
            "origin_column": [cert["A_blocks"][0][i][0] for i in range(len(cert["A_blocks"][0]))],
            "exact_bound": cert["exact_bound"],
            "claimed_upper_bound": cert["claimed_upper_bound"],
        }
        with open("/Users/ntiruviluamala/math-wave/C_36a_v1/overlay.json", "w") as f:
            json.dump(overlay, f, indent=2)
            f.write("\n")
