import json, sys, time
import numpy as np
import highspy
from fractions import Fraction

sys.path.insert(0, "/Users/ntiruviluamala/math-wave/records/wave111/C_97a")
sys.path.insert(0, "/Users/ntiruviluamala/math-wave/records/C_97a_v2")
from test_k12_vs_k22 import eval_seg_basis
import verify_c97a_v2 as vmod

cert_path = "/Users/ntiruviluamala/math-wave/records/C_97a_v2/certificate_c97a_v2.json"
cert = json.load(open(cert_path))
T = int(cert["T"])
segs_q = [(Fraction(a), Fraction(b), vL, vR) for (a, b, vL, vR) in cert["segments"]]
segs_f = [(float(a), float(b), vL, vR) for (a, b, vL, vR) in segs_q]
y_q = [Fraction(s) for s in cert["tail_y"]]
y_f = [float(y) for y in y_q]
p_q = [Fraction(s) for s in cert["p"]]
a_q = [Fraction(s) for s in cert["tail_a"]]
K = len(y_q)
n_p = len(p_q)
n_v = n_p + K
n_vars = n_v + K + 1

v = np.array([float(x) for x in p_q] + [float(x) for x in a_q])

# Dense evaluation grid on [0, 14]
x1 = np.linspace(0.0, 7.5, 45001)
x2 = np.linspace(7.5, 14.0, 6501)
x_grid = np.unique(np.concatenate([x1, x2]))
mask = np.ones(len(x_grid), dtype=bool)
for yk in y_f:
    mask &= (np.abs(x_grid - yk) > 1e-6)
extra = []
for yk in y_f:
    for eps in [1e-10, 1e-8, 1e-6, 1e-5, 1e-4]:
        if yk - eps > 0:
            extra.append(yk - eps)
        extra.append(yk + eps)
x_grid = np.sort(np.unique(np.concatenate([x_grid[mask], np.array(extra)])))
t_b = time.time()
h0_g, A_g = eval_seg_basis(x_grid, segs_f, n_p, float(T), y_f)
print(f"Built eval grid ({len(x_grid)} pts) in {time.time()-t_b:.1f}s", flush=True)

def find_all_peaks(v_cur, thresh=1.17501754852):
    h_g = h0_g + A_g @ v_cur
    abs_g = np.abs(h_g)
    cand_x = []
    if abs_g[0] > thresh:
        cand_x.append(0.0)
    for i in range(1, len(abs_g) - 1):
        if abs_g[i] >= abs_g[i - 1] and abs_g[i] >= abs_g[i + 1] and abs_g[i] > thresh - 5e-5:
            xl, xm, xr = x_grid[i - 1], x_grid[i], x_grid[i + 1]
            if any(xl <= yk <= xr for yk in y_f):
                cand_x.append(float(xm))
                continue
            fl, fm, fr = abs_g[i - 1], abs_g[i], abs_g[i + 1]
            d1, d2 = xm - xl, xr - xm
            denom = (d1 + d2) * (d2 * (fl - fm) + d1 * (fr - fm))
            if abs(denom) > 1e-30:
                xv = xm + 0.5 * (d2 * d2 * (fl - fm) - d1 * d1 * (fr - fm)) / denom * (d1 + d2)
                cand_x.append(float(xv) if xl < xv < xr else float(xm))
            else:
                cand_x.append(float(xm))
    if not cand_x:
        return [], [], float(np.max(abs_g))
    # Parabolic refinement around candidates (skipping points right at y_k or 0)
    arr = np.array(cand_x)
    delta = 1e-6
    pts3 = np.concatenate([np.maximum(0.0, arr - delta), arr, arr + delta])
    h0_3, A_3 = eval_seg_basis(pts3, segs_f, n_p, float(T), y_f)
    vals3 = np.abs(h0_3 + A_3 @ v_cur).reshape(3, len(arr))
    fl, fm, fr = vals3[0], vals3[1], vals3[2]
    denom = fl - 2.0 * fm + fr
    safe_denom = np.where(denom < -1e-25, denom, -1.0)
    shift = np.where(denom < -1e-25, 0.5 * delta * (fl - fr) / safe_denom, 0.0)
    shift = np.clip(shift, -delta, delta)
    # Don't shift across a jump y_k or below 0
    arr_ref = np.maximum(0.0, arr + shift)
    for idx_c in range(len(arr)):
        if any(abs(arr[idx_c] - yk) < 2e-5 for yk in y_f) or arr[idx_c] < 2e-5:
            arr_ref[idx_c] = arr[idx_c]
    h0_r, A_r = eval_seg_basis(arr_ref, segs_f, n_p, float(T), y_f)
    vals_r = np.abs(h0_r + A_r @ v_cur)
    pairs = [(float(arr_ref[k]), float(vals_r[k])) for k in range(len(arr_ref)) if vals_r[k] > thresh]
    pairs.sort(key=lambda p: -p[1])
    px = [p[0] for p in pairs]
    pv = [p[1] for p in pairs]
    max_v = max(float(np.max(abs_g)), pv[0] if pv else 0.0)
    return px, pv, max_v

# Build initial active_x: Nyquist-safe coarse grid + jump neighborhoods + ALL initial peaks
active_x = list(np.linspace(0.0, 7.5, 751)) + list(np.linspace(7.5, 10.5, 251)) + list(np.linspace(10.5, 14.0, 176))
for yk in y_f:
    for eps in [1e-10, 1e-8, 1e-6, 1e-4]:
        if yk - eps > 0:
            active_x.append(yk - eps)
        active_x.append(yk + eps)
px0, pv0, max0 = find_all_peaks(v, thresh=1.1750175485)
print(f"Initial: {len(px0)} peaks > 1.1750175485, max_cont={max0:.15f}", flush=True)
active_x.extend(px0)
active_x.sort()
clean_x = []
for xv in active_x:
    if not clean_x or xv - clean_x[-1] > 1e-7:
        clean_x.append(xv)
active_x = clean_x

EPS_B = 1e-11

def solve_lp_x(x_pts, v0, M0, sc, cm, rad, tol=1e-11):
    h0, A_all = eval_seg_basis(np.array(x_pts), segs_f, n_p, float(T), y_f)
    Mx = len(x_pts)
    r_val = h0 + A_all @ v0

    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 8)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", tol)
    h.setOptionValue("primal_feasibility_tolerance", 1e-9)
    h.setOptionValue("dual_feasibility_tolerance", 1e-9)
    inf = highspy.kHighsInf

    costs = np.zeros(n_vars); costs[-1] = 1.0
    lower = np.empty(n_vars); upper = np.empty(n_vars)
    lower[:n_p] = np.maximum(-rad, sc * (-3.0 + EPS_B - v0[:n_p]))
    upper[:n_p] = np.minimum(rad, sc * (1.0 - EPS_B - v0[:n_p]))
    lower[n_p:n_v] = np.maximum(-rad, sc * (-10.0 - v0[n_p:n_v]))
    upper[n_p:n_v] = np.minimum(rad, sc * (10.0 - v0[n_p:n_v]))
    lower[n_v:n_v+K] = 0.0
    upper[n_v:n_v+K] = sc * 10.0
    lower[-1] = -1e6; upper[-1] = 1e6
    h.addCols(n_vars, costs, lower, upper, 0, np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([], dtype=np.float64))

    for k in range(K):
        a0k = v0[n_p + k]
        h.addRow(-inf, -sc * a0k, 2, np.array([n_p + k, n_v + k], dtype=np.int32), np.array([1.0, -1.0]))
        h.addRow(-inf, sc * a0k, 2, np.array([n_p + k, n_v + k], dtype=np.int32), np.array([-1.0, -1.0]))
    h.addRow(-inf, sc * np.pi * T * 0.99, K, np.arange(n_v, n_v + K, dtype=np.int32), np.ones(K))

    col_idx_all = np.append(np.arange(n_v, dtype=np.int32), np.int32(n_vars - 1))
    for idx in range(Mx):
        row_a = A_all[idx]
        h.addRow(-inf, sc * (M0 - r_val[idx]), n_v + 1, col_idx_all, np.append(row_a, -cm))
        h.addRow(-inf, sc * (M0 + r_val[idx]), n_v + 1, col_idx_all, np.append(-row_a, -cm))

    h.run()
    st = h.getModelStatus()
    if st != highspy.HighsModelStatus.kOptimal:
        return st, v0, M0
    sol = np.array(h.getSolution().col_value)
    v_new = v0 + sol[:n_v] / sc
    v_new[:n_p] = np.clip(v_new[:n_p], -3.0, 1.0)
    M_act = float(np.max(np.abs(h0 + A_all @ v_new)))
    return st, v_new, M_act

M_act = 1.17501754852
max_cont = max0

# Monotone trust-region polishing: only tighten step size when max_cont is actually close to target!
for it in range(18):
    t_it = time.time()
    excess = max_cont - 1.17501754852
    if excess > 2e-4:
        sc, cm, rad = 1e4, 1e-2, 5.0    # |dv| <= 5e-4
    elif excess > 2e-5:
        sc, cm, rad = 1e5, 1e-2, 20.0   # |dv| <= 2e-4
    elif excess > 2e-6:
        sc, cm, rad = 1e5, 1e-2, 5.0    # |dv| <= 5e-5
    elif excess > 2e-7:
        sc, cm, rad = 1e6, 1e-2, 10.0   # |dv| <= 1e-5
    elif excess > 2e-8:
        sc, cm, rad = 1e6, 1e-2, 2.0    # |dv| <= 2e-6
    elif excess > 2e-9:
        sc, cm, rad = 1e7, 1e-2, 5.0    # |dv| <= 5e-7
    elif excess > 2e-10:
        sc, cm, rad = 1e7, 1e-2, 1.0    # |dv| <= 1e-7
    else:
        sc, cm, rad = 1e8, 1e-2, 2.0    # |dv| <= 2e-8

    st, v_cand, M_new = solve_lp_x(active_x, v, M_act, sc, cm, rad, tol=1e-11)
    if st != highspy.HighsModelStatus.kOptimal:
        st, v_cand, M_new = solve_lp_x(active_x, v, M_act, sc, cm * 10.0, rad, tol=1e-10)
    if st == highspy.HighsModelStatus.kOptimal:
        v = v_cand
        M_act = M_new
    px, pv, max_cont = find_all_peaks(v, thresh=max(M_act, 1.17501754852) + 1e-11)
    argmax_str = f"x={px[0]:.4f}" if px else "none"
    print(f"  it={it:2d} sc={sc:8.0f} rad={rad:4.1f} ({time.time()-t_it:4.1f}s): st={st.name}, pts={len(active_x)}, M_act={M_act:.15f}, max_cont={max_cont:.15f} ({argmax_str}), peaks={len(px)}", flush=True)

    for xp in px[:120]:
        if all(abs(xp - x0) > 1e-7 for x0 in active_x):
            active_x.append(xp)
    active_x.sort()

    if max_cont < 1.1750175498:
        SCALE_P = 10**14
        p_q = [Fraction(max(-3 * SCALE_P, min(1 * SCALE_P, round(float(val) * SCALE_P))), SCALE_P) for val in v[:n_p]]
        a_q = [Fraction(round(float(ak) * SCALE_P), SCALE_P) for ak in v[n_p:]]
        b_num = int(np.ceil((max_cont + 4e-12) * 10**11))
        cert["p"] = [str(x) for x in p_q]
        cert["tail_a"] = [str(x) for x in a_q]
        cert["bound_num"] = b_num
        cert["bound_den"] = 10**11
        with open(cert_path, "w") as f:
            json.dump(cert, f)
        print(f"  -> Saved candidate: B={b_num}/10^11 (C_97a >= {10**11/b_num:.15f})", flush=True)
    if max_cont - M_act < 5e-12 and max_cont < 1.1750175487:
        break

print("\nRunning zero-float verifier on final certificate_c97a_v2.json...", flush=True)
try:
    res = vmod.verify_certificate(cert_path, verbose=True)
    print("*** ZERO-FLOAT CERTIFIED RECORD ACHIEVED! ***", flush=True)
except vmod.VerificationError as e:
    print(f"Verifier caught: {e}", flush=True)
