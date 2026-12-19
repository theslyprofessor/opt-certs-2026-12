#!/usr/bin/env python3
"""Energy-preconditioned L-BFGS-B for Poisson-kernel C_82a lower bound (v3)."""
import time
import numpy as np
from scipy.optimize import minimize

POLYS = [
    [0, 1],
    [-1, 1],
    [1, -3, 4, -2, 1],
    [1, -6, 17, -27, 26, -16, 8, -3, 1],
]

# Slightly padded around the 6 contact arcs so endpoints are strictly interior to pole support
ARCS = [
    (0.4430, 0.5340),
    (0.5360, 0.6170),
    (0.6400, 0.8020),
    (1.4190, 1.6285),
    (1.6305, 1.8310),
    (1.9430, np.pi),
]

def eval_poly_w(coeffs, w):
    val = np.zeros_like(w, dtype=np.complex128)
    for c in reversed(coeffs):
        val = val * w + c
    return val

def build_poles(total_main=550):
    poles = []
    # Allocate poles proportional to 0.25 + width (gives long arc [1.943, pi] ~220 poles!)
    weights_arc = [0.25 + (b - a) for a, b in ARCS]
    sw = sum(weights_arc)
    for (a, b), wa in zip(ARCS, weights_arc):
        width = b - a
        n_arc = max(40, int(round(total_main * wa / sw)))
        k = np.arange(1, n_arc + 1)
        if abs(b - np.pi) < 1e-6:
            u = 1.0 - np.cos((2 * k - 1) * np.pi / (4 * n_arc))
        else:
            u = 0.5 * (1.0 - np.cos((2 * k - 1) * np.pi / (2 * n_arc)))
        thetas = a + width * u
        spacings = np.diff(np.concatenate(([a], thetas, [b])))
        local_h = 0.5 * (spacings[:-1] + spacings[1:])
        for th, lh in zip(thetas, local_h):
            d = min(0.12, max(2e-4, 1.5 * lh))
            poles.append((1.0 - d) * np.exp(1j * th))
        # Second deeper smooth layer
        n2 = max(8, n_arc // 5)
        th2 = np.linspace(a + 0.03 * width, b - 0.03 * width, n2)
        for th in th2:
            d = min(0.20, max(0.004, 0.10 * width))
            poles.append((1.0 - d) * np.exp(1j * th))
    return np.array(poles, dtype=np.complex128)

def poisson_potentials(poles, z):
    u = 1.0 - z
    in_disk = np.abs(u) <= 1.0
    Z = z[None, :]
    U = u[None, :]
    P = poles[:, None]
    Pc = np.conj(P)
    direct = 0.5 * (np.log(np.abs(Z - P)) + np.log(np.abs(Z - Pc)))
    cross_out = 0.5 * (np.log(np.abs(U - P)) + np.log(np.abs(U - Pc)))
    cross_in = 0.5 * (np.log(np.abs(1.0 - U * Pc)) + np.log(np.abs(1.0 - U * P)))
    cross = np.where(in_disk[None, :], cross_in, cross_out)
    return direct + cross, direct, cross

def poisson_density(poles, z):
    P = poles[:, None]
    Pc = np.conj(P)
    Z = z[None, :]
    num = 1.0 - np.abs(P)**2
    return 0.5 * num * (1.0 / (np.abs(Z - P)**2) + 1.0 / (np.abs(Z - Pc)**2))

def build_energy_matrix(poles, n_quad=32768):
    P = poles[:, None]
    Q_direct = 0.5 * (np.log(np.abs(1.0 - np.conj(P) * poles[None, :]))
                    + np.log(np.abs(1.0 - P * poles[None, :])))
    n1 = n_quad // 3
    n2 = 2 * n1
    t1 = (np.arange(n1) + 0.5) * (np.pi / 3.0) / n1
    t2 = np.pi / 3.0 + (np.arange(n2) + 0.5) * (2.0 * np.pi / 3.0) / n2
    t_q = np.concatenate([t1, t2])
    wt = np.concatenate([np.full(n1, (1.0 / 3.0) / n1), np.full(n2, (2.0 / 3.0) / n2)])
    z_q = np.exp(1j * t_q)
    _, _, cross = poisson_potentials(poles, z_q)
    rho = poisson_density(poles, z_q)
    Q_cross = (cross * wt[None, :]) @ rho.T
    return Q_direct + 0.5 * (Q_cross + Q_cross.T)

def warm_start_from_son(poles, t_fit):
    raw = open("/tmp/c82_ref/son_c82_lower.cert").read().split()
    denom = int(raw[1])
    poly_count = int(raw[6])
    k_max = int(raw[7])
    pos = 8
    c_son = []
    for _ in range(poly_count):
        c_son.append(int(raw[pos]) / denom)
        d = int(raw[pos + 1])
        pos += 2 + d + 1
    a_son = np.array([int(x) / denom for x in raw[pos:pos + k_max + 1]])

    N = 16384
    dcoef = np.zeros(2 * N)
    dcoef[0] = a_son[0]
    dcoef[1:k_max + 1] = 2.0 * a_son[1:]
    dens_full = np.fft.fft(dcoef).real[:N + 1]
    t_full = np.linspace(0.0, np.pi, N + 1)
    dens_target = np.interp(t_fit, t_full, np.maximum(dens_full, 0.0))

    z_fit = np.exp(1j * t_fit)
    R = poisson_density(poles, z_fit)
    M = len(poles)
    A = R @ R.T + 1e-3 * np.eye(M)
    b = R @ dens_target
    w0 = np.linalg.solve(A, b)
    return np.array(c_son), w0

def run_opt():
    t0 = time.time()
    poles = build_poles(total_main=550)
    M = len(poles)

    ts = [np.linspace(0.0, np.pi, 8193)[1:]]
    for a, b in ARCS:
        ts.append(np.linspace(max(1e-5, a - 0.005), min(np.pi, b + 0.005), 3500))
    t_grid = np.unique(np.concatenate(ts))
    z_grid = np.exp(1j * t_grid)
    w_grid = z_grid * (1.0 - z_grid)
    f_grid = np.log(np.maximum(1.0, np.abs(1.0 - z_grid)))

    Phi, _, _ = poisson_potentials(poles, z_grid)
    Q_logs = np.vstack([np.log(np.maximum(1e-300, np.abs(eval_poly_w(p, w_grid)))) for p in POLYS])
    Q_en = build_energy_matrix(poles, n_quad=32768)

    c0, w0 = warm_start_from_son(poles, t_grid)
    L0 = float(np.sum(w0))
    E0 = 0.5 * float(w0 @ (Q_en @ w0)) / L0
    F0 = f_grid - (c0 @ Q_logs) - (w0 @ Phi) + E0
    print(f"Setup M={M}, N={len(t_grid)} in {time.time()-t0:.2f}s", flush=True)
    print(f"Warm start: minF={F0.min():.12f} E={E0:.9f} L={L0:.8f} sum|w|={np.sum(np.abs(w0)):.5f}", flush=True)

    eigvals, eigvecs = np.linalg.eigh(Q_en)
    # Keep preconditioner floor tight so all energy modes move cleanly
    scale = 1.0 / np.sqrt(np.maximum(np.abs(eigvals), 1e-9) / L0)
    P_mat = eigvecs * scale[None, :]
    P_inv = eigvecs.T / scale[:, None]

    Phi_u = P_mat.T @ Phi
    Q_en_u = P_mat.T @ Q_en @ P_mat
    ones_u = P_mat.T @ np.ones(M)

    c_scale = np.array([0.005, 0.005, 0.001, 0.0002])
    u0 = P_inv @ w0
    y = np.concatenate([c0 / c_scale, u0])

    def make_obj(beta):
        def obj_and_grad(y):
            c = y[:4] * c_scale
            u = y[4:]
            L = float(ones_u @ u)
            if L <= 1e-4:
                return 1e6, np.zeros_like(y)
            Qu = Q_en_u @ u
            E = 0.5 * float(u @ Qu) / L
            F = f_grid - (c @ Q_logs) - (u @ Phi_u) + E
            F_min = float(F.min())
            ex = np.exp(-beta * (F - F_min))
            s = float(ex.sum())
            soft_min = F_min - np.log(s) / beta
            p = ex / s

            grad_E_u = (Qu / L) - (E / L) * ones_u
            g_c = -(Q_logs @ p) * c_scale
            g_u = -(Phi_u @ p) + grad_E_u
            return -soft_min, np.concatenate([-g_c, -g_u])
        return obj_and_grad

    for beta, maxiter in [(5e5, 300), (5e6, 500), (5e7, 800), (5e8, 1200), (3e9, 1500), (1e10, 1500)]:
        res = minimize(make_obj(beta), y, method="L-BFGS-B", jac=True,
                       options={"maxiter": maxiter, "ftol": 1e-16, "gtol": 1e-14, "maxcor": 60})
        y = res.x
        c = y[:4] * c_scale
        w = P_mat @ y[4:]
        L = float(np.sum(w))
        E = 0.5 * float(w @ (Q_en @ w)) / L
        F = f_grid - (c @ Q_logs) - (w @ Phi) + E
        print(f"beta={beta:9.0e} it={res.nit:4d}: minF={F.min():.12f} E={E:.10f} L={L:.8f} sum|w|={np.sum(np.abs(w)):.5f}", flush=True)

    # Ultra-fine check N = 131072
    t_fine = np.linspace(0.0, np.pi, 131073)[1:]
    z_fine = np.exp(1j * t_fine)
    w_fine = z_fine * (1.0 - z_fine)
    f_fine = np.log(np.maximum(1.0, np.abs(1.0 - z_fine)))
    Phi_f, _, _ = poisson_potentials(poles, z_fine)
    Q_logs_f = np.vstack([np.log(np.maximum(1e-300, np.abs(eval_poly_w(p, w_fine)))) for p in POLYS])
    c = y[:4] * c_scale
    w = P_mat @ y[4:]
    L = float(np.sum(w))
    E = 0.5 * float(w @ (Q_en @ w)) / L
    F_fine = f_fine - (c @ Q_logs_f) - (w @ Phi_f) + E
    degs = np.array([len(p) - 1 for p in POLYS])
    print(f"\nFINE CHECK (N=131072): min F(t) = {F_fine.min():.12f} at t = {t_fine[np.argmin(F_fine)]:.6f}")
    for i, (a, b) in enumerate(ARCS):
        m = (t_fine >= a - 0.01) & (t_fine <= b + 0.01)
        idx = np.argmin(F_fine[m])
        print(f"  Arc {i+1} [{a:.4f}, {b:.4f}]: minF={F_fine[m].min():.12f} at t={t_fine[m][idx]:.6f}")
    print(f"  c = {c}")
    print(f"  Budget B = {L + float(np.sum(c * degs)):.12f}")
    print(f"  Gain over Son2026j (0.249832614): {F_fine.min() - 0.249832614:+.3e}")
    print(f"  Gap to 4-poly limit (0.2498326561): {0.2498326561 - F_fine.min():.3e}")
    print(f"  Total elapsed: {time.time()-t0:.2f}s")
    np.savez("/Users/ntiruviluamala/math-wave/C_82a_v1/poisson_sol.npz", poles=poles, c=c, w=w, E=E, minF=F_fine.min())

if __name__ == "__main__":
    run_opt()
