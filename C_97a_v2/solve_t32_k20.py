import json, sys, time
import numpy as np
import highspy
from fractions import Fraction

sys.path.insert(0, "/Users/ntiruviluamala/math-wave/records/wave111/C_97a")
from test_k12_vs_k22 import eval_seg_basis

y_primal = json.load(open("/Users/ntiruviluamala/math-wave/records/wave111/C_97a/primal_zeros.json"))
z_all = json.load(open("/Users/ntiruviluamala/math-wave/records/wave111/C_97a/ghat_zeros.json"))

T = 32
K = 20
SCALE_KNOT = 10**10

# Exact rational y_list from y_primal_clean
y_raw = list(y_primal[:14]) + [4.6473670000] + y_primal[17:]
y_q = [Fraction(round(val * SCALE_KNOT), SCALE_KNOT) for val in y_raw[:K]]
y_f = [float(y) for y in y_q]

# Exact rational graded dyadic grid: 1/128 on [1, 10], 1/64 on [10, 32] + jumps up to z_max = 7.5
grid_q = []
for i in range(128, 10 * 128):
    grid_q.append(Fraction(i, 128))
for i in range(10 * 64, T * 64 + 1):
    grid_q.append(Fraction(i, 64))

jumps_q = [Fraction(round(z * SCALE_KNOT), SCALE_KNOT) for z in z_all if 1.0 + 0.002 < z < 7.5 - 0.002]
grid_clean = [g for g in grid_q if all(abs(float(g) - float(z)) > 0.0015 for z in jumps_q)]
pts = sorted([(g, False) for g in grid_clean] + [(z, True) for z in jumps_q], key=lambda p: p[0])

segs_q = []
var_idx = 0
for i in range(len(pts) - 1):
    a, _ = pts[i]
    b, is_jump_b = pts[i + 1]
    vL = var_idx
    var_idx += 1
    vR = var_idx
    segs_q.append((a, b, vL, vR))
    if is_jump_b:
        var_idx += 1
n_p = var_idx + 1
n_v = n_p + K
n_vars = n_v + K + 1
segs_f = [(float(a), float(b), vL, vR) for (a, b, vL, vR) in segs_q]
print(f"T={T}, K={K}, n_segs={len(segs_q)}, n_p={n_p}, n_jumps={len(jumps_q)}, y_K={y_f[-1]:.6f}", flush=True)

# Dense grid on [0, 14] for cutting planes
Xmax = 14.0
x_mid = min(Xmax, y_f[-1] + 2.0)
x1 = np.linspace(0.0, x_mid, int(x_mid * 3000) + 1)
x2 = np.linspace(x_mid, Xmax, int((Xmax - x_mid) * 500) + 1)
x_dense = np.unique(np.concatenate([x1, x2]))
mask = np.ones(len(x_dense), dtype=bool)
for yk in y_f:
    mask &= (np.abs(x_dense - yk) > 1e-6)
extra = []
for yk in y_f:
    for eps in [1e-9, 1e-7, 1e-5, 1e-4, 5e-4, 2e-3]:
        if yk - eps > 0:
            extra.append(yk - eps)
        extra.append(yk + eps)
x_dense = np.sort(np.unique(np.concatenate([x_dense[mask], np.array(extra)])))
t_b = time.time()
h0_d, A_d = eval_seg_basis(x_dense, segs_f, n_p, float(T), y_f)
print(f"Built dense basis ({len(x_dense)} pts) in {time.time()-t_b:.1f}s", flush=True)

# Initial active set (~1050 pts)
active_set = set()
for i, xv in enumerate(x_dense):
    if xv <= x_mid:
        if i % 24 == 0:
            active_set.add(i)
    else:
        if i % 20 == 0:
            active_set.add(i)
for yk in y_f:
    idx = np.searchsorted(x_dense, yk)
    for j in range(max(0, idx - 3), min(len(x_dense), idx + 3)):
        active_set.add(j)
active_idx = sorted(active_set)

EPS_B = 1e-11

def solve_lp(active_idx, v0, M0, sc, cm, rad, tol=1e-11):
    h0 = h0_d[active_idx]
    A_all = A_d[active_idx]
    Mx = len(active_idx)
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
        return st, v0
    sol = np.array(h.getSolution().col_value)
    v_new = v0 + sol[:n_v] / sc
    v_new[:n_p] = np.clip(v_new[:n_p], -3.0, 1.0)
    return st, v_new

v = np.zeros(n_v)
M_act = 1.175017548
t0 = time.time()

# 5 passes: global -> zoom 1e2 -> zoom 1e3 -> zoom 1e4 -> zoom 1e5
schedule = [
    (1.0, 1e-2, 100.0, 100),
    (1e2, 1e-2, 200.0, 80),
    (1e3, 1e-2, 200.0, 80),
    (1e4, 1e-2, 200.0, 80),
    (1e5, 1e-2, 200.0, 80),
]
for it, (sc, cm, rad, n_add) in enumerate(schedule):
    t_it = time.time()
    v_start = np.zeros(n_v) if sc == 1.0 else v
    M_start = 1.175017548 if sc == 1.0 else M_act
    st, v_cand = solve_lp(active_idx, v_start, M_start, sc, cm, rad, tol=1e-11)
    if st != highspy.HighsModelStatus.kOptimal:
        st, v_cand = solve_lp(active_idx, v_start, M_start, sc, cm * 10.0, rad, tol=1e-10)
    if st == highspy.HighsModelStatus.kOptimal:
        v = v_cand
    h_dense = h0_d + A_d @ v
    abs_h = np.abs(h_dense)
    max_h = float(np.max(abs_h))
    M_act = float(np.max(abs_h[active_idx]))
    argmax_x = float(x_dense[np.argmax(abs_h)])

    active_set = set(active_idx)
    loc_max = [i for i in range(1, len(abs_h)-1) if abs_h[i] >= abs_h[i-1] and abs_h[i] >= abs_h[i+1] and abs_h[i] > M_act + 1e-12 and i not in active_set]
    if abs_h[0] > M_act + 1e-12 and 0 not in active_set:
        loc_max.append(0)
    loc_max.sort(key=lambda i: -abs_h[i])
    new_pts = loc_max[:n_add]
    active_idx = sorted(active_set | set(new_pts))
    print(f"  it={it} sc={sc:6.0f} ({time.time()-t_it:4.1f}s): st={st.name}, pts={len(active_idx)}, M_act={M_act:.14f}, max={max_h:.14f} (x={argmax_x:.4f}), +{len(new_pts)}", flush=True)

# Save exact certificate draft!
SCALE_P = 10**14
p_q = [Fraction(max(-3 * SCALE_P, min(1 * SCALE_P, round(float(val) * SCALE_P))), SCALE_P) for val in v[:n_p]]
a_q = [Fraction(round(float(ak) * SCALE_P), SCALE_P) for ak in v[n_p:]]
cert = {
    "description": "Zero-float dual Fourier certificate for C_97a = 1 / C^+(4) (v2, T=32, K=20)",
    "A": 4,
    "T": T,
    "bound_num": 117501754880,
    "bound_den": 10**11,
    "segments": [[str(a), str(b), vL, vR] for (a, b, vL, vR) in segs_q],
    "p": [str(x) for x in p_q],
    "tail_y": [str(y) for y in y_q],
    "tail_a": [str(a) for a in a_q],
}
out_json = "/Users/ntiruviluamala/math-wave/records/C_97a_v2/certificate_c97a_v2.json"
with open(out_json, "w") as f:
    json.dump(cert, f)
print(f"\nSTAGE 1 DONE ({time.time()-t0:.1f}s): max|h|={max_h:.15f} (1/M={1.0/max_h:.15f})", flush=True)
print(f"  vs PR1039 (1.175017549944): {max_h - 1.175017549944:+.3e}", flush=True)
print(f"  vs Abd2026c (1.175017548189): {max_h - 1.175017548189162:+.3e}", flush=True)
print(f"  sum|a| = {np.sum(np.abs(v[n_p:])):.4f} / {np.pi*T:.4f}", flush=True)
print(f"  Saved draft to {out_json}", flush=True)
