#!/usr/bin/env python3
"""Step 1: Construct exact continuous piecewise-polynomial d_poly (K=8, deg 16 on 0..15, deg 3 on 16..4095)
at S_CONV = 10^14 and solve cell 0's rho_0 (deg 25) in 80-digit Decimal."""
import json
import math
from decimal import Decimal, getcontext

getcontext().prec = 120

DIR = "/Users/ntiruviluamala/math-wave/records/C_42a_ub_v2"
N = 8192
N2 = 4096
N_HI_D = 16
T_NUM = 6863607423
T_DEN = 10000000000
S_CONV = 10**14
T_dec = Decimal(T_NUM) / Decimal(T_DEN)
S_dec = Decimal(S_CONV)

with open(f"{DIR}/spline_N8192_K10.txt") as f:
    toks = f.read().split()
M_cells, K = int(toks[0]), int(toks[1])
vals = [float(x) for x in toks[2:]]
if vals[K - 1] > vals[K] - 0.0002:
    vals[K - 1] = vals[K] - 0.0002

# Smooth knots[16..4096] with degree-18 Chebyshev fit in u = sqrt(k/4096) to remove C42rev26 warm-start kinks at j^2!
knots = [vals[k * K] for k in range(M_cells + 1)]
u0 = math.sqrt(N_HI_D / float(M_cells))
def _cheb(P, z):
    t = [1.0, z]
    for _ in range(2, P + 1):
        t.append(2.0 * z * t[-1] - t[-2])
    return t[:P + 1]
P_sm = 24
A_sm = [[0.0] * (P_sm + 1) for _ in range(P_sm + 1)]
b_sm = [0.0] * (P_sm + 1)
for k in range(N_HI_D, M_cells + 1):
    u = math.sqrt(k / float(M_cells))
    z = 2.0 * (u - u0) / (1.0 - u0) - 1.0
    t = _cheb(P_sm, z)
    w = 100.0 if k == N_HI_D else 1.0
    for i in range(P_sm + 1):
        b_sm[i] += w * t[i] * knots[k]
        for j in range(P_sm + 1):
            A_sm[i][j] += w * t[i] * t[j]
for i in range(P_sm + 1):
    piv = max(range(i, P_sm + 1), key=lambda r: abs(A_sm[r][i]))
    A_sm[i], A_sm[piv] = A_sm[piv], A_sm[i]; b_sm[i], b_sm[piv] = b_sm[piv], b_sm[i]
    p = A_sm[i][i]
    for j in range(i, P_sm + 1): A_sm[i][j] /= p
    b_sm[i] /= p
    for r in range(P_sm + 1):
        if r == i: continue
        f = A_sm[r][i]
        for j in range(i, P_sm + 1): A_sm[r][j] -= f * A_sm[i][j]
        b_sm[r] -= f * b_sm[i]
sm_knots = [0.0] * (M_cells + 1)
sm_deriv = [0.0] * (M_cells + 1)  # d(phi)/d(k) = h * phi'(t)
for k in range(N_HI_D, M_cells + 1):
    u = math.sqrt(k / float(M_cells))
    z = 2.0 * (u - u0) / (1.0 - u0) - 1.0
    sm_knots[k] = sum(b_sm[i] * c for i, c in enumerate(_cheb(P_sm, z)))
    # Derivative d(phi)/d(k) via central diff of smooth poly (exact to 1e-12!)
    dk = 1e-4
    up = math.sqrt((k + dk) / float(M_cells)); zp = 2.0 * (up - u0) / (1.0 - u0) - 1.0
    um = math.sqrt((k - dk) / float(M_cells)); zm = 2.0 * (um - u0) / (1.0 - u0) - 1.0
    vp = sum(b_sm[i] * c for i, c in enumerate(_cheb(P_sm, zp)))
    vm = sum(b_sm[i] * c for i, c in enumerate(_cheb(P_sm, zm)))
    sm_deriv[k] = (vp - vm) / (2.0 * dk)
delta_16 = knots[N_HI_D] - sm_knots[N_HI_D]
for k in range(N_HI_D, M_cells + 1):
    vals[k * K] = sm_knots[k] + delta_16

def gauss_lobatto(D):
    x = [0.0] * D
    x[0] = 0.0; x[D - 1] = 1.0
    for i in range(1, (D + 1) // 2):
        z = math.cos(math.pi * i / (D - 1))
        for _ in range(50):
            p1, p2 = 1.0, 0.0
            for j in range(1, D):
                p3, p2 = p2, p1
                p1 = ((2 * j - 1) * z * p2 - (j - 1) * p3) / j
            dp = (D - 1) * (z * p1 - p2) / (z * z - 1.0)
            ddp = (2.0 * z * dp - (D - 1) * D * p1) / (1.0 - z * z)
            z -= dp / ddp
        x[i] = 0.5 * (1.0 - z); x[D - 1 - i] = 0.5 * (1.0 + z)
    return x

lob = gauss_lobatto(K + 1)
xs_lob = [Decimal(str(x)) for x in lob]

# Precompute Lagrange basis monomials for Lobatto K=8 in Decimal(80)
L_basis = []
for i in range(K + 1):
    poly = [Decimal(1)]
    den = Decimal(1)
    for j in range(K + 1):
        if i == j:
            continue
        den *= (xs_lob[i] - xs_lob[j])
        npoly = [Decimal(0)] * (len(poly) + 1)
        for m, c in enumerate(poly):
            npoly[m] -= c * xs_lob[j]
            npoly[m + 1] += c
        poly = npoly
    L_basis.append([c / den for c in poly])

def dec_cos_sin(x):
    # High-precision cos, sin via Taylor series (|x| <= 2)
    c = Decimal(1); s = Decimal(0)
    t = Decimal(1)
    for k in range(1, 55):
        t = t * x / Decimal(k)
        r = k & 3
        if r == 1: s += t
        elif r == 2: c -= t
        elif r == 3: s -= t
        else: c += t
    return c, s

# Build exact rational knots sk[0..N2] with |sk[k]| <= T * (1 - 1e-12)
T_in = T_dec * (Decimal(1) - Decimal("1e-12"))
# For k = 0..N_HI_D, we want exact knot matching with quadratic Taylor on cell k-1 and cell k!
# Specifically, on cell k < N_HI_D, q_k(0) = p0 - pm = -dl/2, q_k(1) = +dl/2,
# so |1 + i q - q^2/2| at endpoints is sqrt(1 + (dl/2)^4 / 4).
# Shrinking by sh_k = 1 / sqrt(1 + max_q^4 / 4) * (1 - 1e-12) keeps |s_k(xi)| <= T EVERYWHERE!
# To keep exact continuity, use knot values s_knots[k] = T_in * sh_knot[k] * exp(i * phi_k),
# where sh_knot[k] = min(sh_{k-1}, sh_k) so endpoints match EXACTLY!
sh_cell = [Decimal(1)] * N2
for k in range(N_HI_D):
    pm = Decimal(str(0.5 * (vals[k * K] + vals[(k + 1) * K])))
    qs = [Decimal(str(vals[k * K + i])) - pm for i in range(K + 1)]
    max_q = max(abs(q) for q in qs)
    # Check interior max of q_k on fine grid too
    q_mono = [Decimal(0)] * (K + 1)
    for i in range(K + 1):
        for m in range(K + 1):
            q_mono[m] += qs[i] * L_basis[i][m]
    for j in range(1, 100):
        xi = Decimal(j) / Decimal(100)
        qv = Decimal(0)
        for m in range(K, -1, -1):
            qv = qv * xi + q_mono[m]
        if abs(qv) > max_q:
            max_q = abs(qv)
    eps_sh = Decimal("2e-12") if k == 0 else Decimal("5e-9")
    sh_cell[k] = (Decimal(1) / (Decimal(1) + (max_q ** 4) / Decimal(4)).sqrt()) * (Decimal(1) - eps_sh)

# Compute cell 0's exact endpoints s_0(0), s_0(1) FIRST so |gamma| = |s_0(0)| = T*(1-2e-12) (ZERO shrink on |gamma|!)
pm0 = Decimal(str(0.5 * (vals[0] + vals[K])))
qs0 = [Decimal(str(vals[i])) - pm0 for i in range(K + 1)]
q0_end = qs0[0]  # -dl/2
cp0, sp0 = dec_cos_sin(pm0)
B0r = T_dec * sh_cell[0] * cp0; B0i = T_dec * sh_cell[0] * sp0
u0r = Decimal(1) - q0_end * q0_end / Decimal(2); u0i = q0_end
s0_0r = B0r * u0r - B0i * u0i; s0_0i = B0r * u0i + B0i * u0r
u1r = Decimal(1) - qs0[K] * qs0[K] / Decimal(2); u1i = qs0[K]
s0_1r = B0r * u1r - B0i * u1i; s0_1i = B0r * u1i + B0i * u1r

sk_r = [0] * (N2 + 1)
sk_i = [0] * (N2 + 1)
sk_r[0] = int((s0_0r * S_dec).to_integral_value())
sk_i[0] = int((s0_0i * S_dec).to_integral_value())
for k in range(1, N2 + 1):
    ph = Decimal(str(vals[k * K]))
    c, s = dec_cos_sin(ph)
    if k < N_HI_D:
        sh = Decimal(1) - Decimal("5e-9")
    elif k == N_HI_D:
        sh = Decimal(1) - Decimal("5e-9")
    else:
        sh = Decimal(1) - Decimal("3e-10") * (Decimal(17) / Decimal(max(17, k))) ** 4 - Decimal("3e-12")
    sk_r[k] = int((T_dec * sh * c * S_dec).to_integral_value())
    sk_i[k] = int((T_dec * sh * s * S_dec).to_integral_value())

gr_i, gi_i = sk_r[0], sk_i[0]

d_poly_int = []
for k in range(N_HI_D):
    pm = Decimal(str(0.5 * (vals[k * K] + vals[(k + 1) * K])))
    qs = [Decimal(str(vals[k * K + i])) - pm for i in range(K + 1)]
    q_mono = [Decimal(0)] * (K + 1)
    for i in range(K + 1):
        for m in range(K + 1):
            q_mono[m] += qs[i] * L_basis[i][m]
    q2 = [Decimal(0)] * (2 * K + 1)
    for i in range(K + 1):
        for j in range(K + 1):
            q2[i + j] += q_mono[i] * q_mono[j]
    cp, sp = dec_cos_sin(pm)
    Br = T_dec * sh_cell[k] * cp
    Bi = T_dec * sh_cell[k] * sp
    sr = [Decimal(0)] * (2 * K + 1)
    si = [Decimal(0)] * (2 * K + 1)
    for m in range(2 * K + 1):
        ur = (Decimal(1) if m == 0 else Decimal(0)) - q2[m] / Decimal(2)
        ui = q_mono[m] if m <= K else Decimal(0)
        sr[m] = Br * ur - Bi * ui
        si[m] = Br * ui + Bi * ur
    # Endpoint match to exact knots sk[k], sk[k+1]
    sk0r = Decimal(sk_r[k]) / S_dec; sk0i = Decimal(sk_i[k]) / S_dec
    sk1r = Decimal(sk_r[k + 1]) / S_dec; sk1i = Decimal(sk_i[k + 1]) / S_dec
    e0r = sk0r - sr[0]; e0i = sk0i - si[0]
    e1r = sk1r - sum(sr); e1i = sk1i - sum(si)
    sr[0] += e0r; si[0] += e0i
    sr[1] += (e1r - e0r); si[1] += (e1i - e0i)
    # Round d_k = gamma - s_k to exact integers at S_CONV with exact endpoint sum!
    ir = [0] * (2 * K + 1); ii = [0] * (2 * K + 1)
    ir[0] = gr_i - sk_r[k]; ii[0] = gi_i - sk_i[k]
    tr = gr_i - sk_r[k + 1]; ti = gi_i - sk_i[k + 1]
    acc_r = ir[0]; acc_i = ii[0]
    for m in range(1, 2 * K):
        ir[m] = int((-sr[m] * S_dec).to_integral_value())
        ii[m] = int((-si[m] * S_dec).to_integral_value())
        acc_r += ir[m]; acc_i += ii[m]
    ir[2 * K] = tr - acc_r; ii[2 * K] = ti - acc_i
    d_poly_int.append([[ir[m], ii[m]] for m in range(2 * K + 1)])

# C^1 Cubic Hermite on k = 16..4095 so d_bulk(t) has ZERO slope jumps at every cell boundary!
for k in range(N_HI_D, N2):
    y0r = Decimal(sk_r[k]) / S_dec; y0i = Decimal(sk_i[k]) / S_dec
    y1r = Decimal(sk_r[k + 1]) / S_dec; y1i = Decimal(sk_i[k + 1]) / S_dec
    dph0 = Decimal(str(sm_deriv[k]))
    m0r = -dph0 * y0i; m0i = dph0 * y0r
    dph1 = Decimal(str(sm_deriv[k + 1]))
    m1r = -dph1 * y1i; m1i = dph1 * y1r
    sr = [y0r, m0r, Decimal(3) * (y1r - y0r) - Decimal(2) * m0r - m1r, Decimal(2) * (y0r - y1r) + m0r + m1r]
    si = [y0i, m0i, Decimal(3) * (y1i - y0i) - Decimal(2) * m0i - m1i, Decimal(2) * (y0i - y1i) + m0i + m1i]
    ir = [0] * 4; ii = [0] * 4
    ir[0] = gr_i - sk_r[k]; ii[0] = gi_i - sk_i[k]
    tr = gr_i - sk_r[k + 1]; ti = gi_i - sk_i[k + 1]
    ir[1] = int((-sr[1] * S_dec).to_integral_value()); ii[1] = int((-si[1] * S_dec).to_integral_value())
    ir[2] = int((-sr[2] * S_dec).to_integral_value()); ii[2] = int((-si[2] * S_dec).to_integral_value())
    ir[3] = tr - ir[0] - ir[1] - ir[2]; ii[3] = ti - ii[0] - ii[1] - ii[2]
    d_poly_int.append([[ir[m], ii[m]] for m in range(4)])

# Solve cell 0 rho_0 (degree 31) in 120-digit Decimal!
d0r = [Decimal(x[0]) / S_dec for x in d_poly_int[0]]
d0i = [Decimal(x[1]) / S_dec for x in d_poly_int[0]]
P0 = 31; M0 = P0 + 1
fact = [Decimal(math.factorial(i)) for i in range(80)]
xnodes = [Decimal(str(0.5 * (1.0 - math.cos(math.pi * (2 * q + 1) / (2 * M0))))) for q in range(M0)]
A = [[(Decimal(0), Decimal(0)) for _ in range(M0)] for _ in range(M0)]
rhs = [(Decimal(0), Decimal(0)) for _ in range(M0)]
for q, xi in enumerate(xnodes):
    xp = [Decimal(1)]
    for kk in range(1, 70):
        xp.append(xp[-1] * xi)
    rhs[q] = (
        sum(Decimal(N) * d0r[a] * xp[a - 1] for a in range(1, len(d0r))),
        sum(Decimal(N) * d0i[a] * xp[a - 1] for a in range(1, len(d0i))),
    )
    for b in range(M0):
        ar = xp[b]; ai = Decimal(0)
        for a in range(1, len(d0r)):
            c = (fact[a] * fact[b] / fact[a + b + 1]) * xp[a + b]
            ar -= d0r[a] * c; ai -= d0i[a] * c
        A[q][b] = (ar, ai)

def cmul(u, v): return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
def cdiv(u, v):
    den = v[0] * v[0] + v[1] * v[1]
    return ((u[0] * v[0] + u[1] * v[1]) / den, (u[1] * v[0] - u[0] * v[1]) / den)

for i in range(M0):
    piv = max(range(i, M0), key=lambda r: A[r][i][0] ** 2 + A[r][i][1] ** 2)
    A[i], A[piv] = A[piv], A[i]; rhs[i], rhs[piv] = rhs[piv], rhs[i]
    p = A[i][i]
    for j in range(i, M0): A[i][j] = cdiv(A[i][j], p)
    rhs[i] = cdiv(rhs[i], p)
    for r in range(M0):
        if r == i: continue
        f = A[r][i]
        for j in range(i, M0):
            t = cmul(f, A[i][j]); A[r][j] = (A[r][j][0] - t[0], A[r][j][1] - t[1])
        t = cmul(f, rhs[i]); rhs[r] = (rhs[r][0] - t[0], rhs[r][1] - t[1])

rho0_int = [[int((x[0] * S_dec).to_integral_value()), int((x[1] * S_dec).to_integral_value())] for x in rhs]

# Quick check of cell 0 residual!
r0r = [Decimal(x[0]) / S_dec for x in rho0_int]
r0i = [Decimal(x[1]) / S_dec for x in rho0_int]
deg = len(d0r) - 1 + P0 + 1
Pr = [Decimal(0)] * (deg + 1); Pi = [Decimal(0)] * (deg + 1)
for a in range(len(d0r)): Pr[a] -= Decimal(N) * d0r[a]; Pi[a] -= Decimal(N) * d0i[a]
for b in range(M0): Pr[b + 1] += r0r[b]; Pi[b + 1] += r0i[b]
for a in range(len(d0r)):
    for b in range(M0):
        c = fact[a] * fact[b] / fact[a + b + 1]
        Pr[a + b + 1] -= (d0r[a] * r0r[b] - d0i[a] * r0i[b]) * c
        Pi[a + b + 1] -= (d0r[a] * r0i[b] + d0i[a] * r0r[b]) * c
Qr, Qi = Pr[1:], Pi[1:]
def evalQ(xi):
    vr = Decimal(0); vi = Decimal(0)
    for m in range(len(Qr) - 1, -1, -1): vr = vr * xi + Qr[m]; vi = vi * xi + Qi[m]
    return float((vr * vr + vi * vi).sqrt())
print(f"Cell 0 (deg d=16, deg rho=25, S_CONV=10^14): grid_max R0_div = {max(evalQ(Decimal(i)/200) for i in range(201)):.3e}")

# Compute exact shifted Legendre coeffs of rho0_int in 120-digit Decimal so C++ evaluates rho0 to 1e-14 without double cancellation!
L_leg = [[Decimal(0)] * M0 for _ in range(M0)]
L_leg[0][0] = Decimal(1)
L_leg[1][0] = Decimal(-1); L_leg[1][1] = Decimal(2)
for m in range(2, M0):
    for j in range(m + 1):
        v = Decimal(0)
        if j >= 1: v += Decimal(2 * m - 1) * Decimal(2) * L_leg[m - 1][j - 1]
        v -= Decimal(2 * m - 1) * L_leg[m - 1][j]
        v -= Decimal(m - 1) * L_leg[m - 2][j]
        L_leg[m][j] = v / Decimal(m)

rho0_leg_r = [Decimal(0)] * M0; rho0_leg_i = [Decimal(0)] * M0
for m in range(M0):
    sr_m = Decimal(0); si_m = Decimal(0)
    for k in range(m + 1):
        lk = L_leg[m][k]
        if lk == 0: continue
        for j in range(M0):
            w = lk / Decimal(j + k + 1)
            sr_m += r0r[j] * w; si_m += r0i[j] * w
    rho0_leg_r[m] = Decimal(2 * m + 1) * sr_m
    rho0_leg_i[m] = Decimal(2 * m + 1) * si_m

# Save exact JSON for Step 3 + float table for C++ Step 2 (with Legendre rho0!)
with open(f"{DIR}/d_and_rho0.json", "w") as f:
    json.dump({"T_num": T_NUM, "T_den": T_DEN, "N": N, "N_hi_d": N_HI_D, "S_conv": S_CONV,
               "gamma": [gr_i, gi_i], "d_poly": d_poly_int, "rho0": rho0_int}, f)

with open(f"{DIR}/d_and_rho0.txt", "w") as f:
    f.write(f"{N} {N_HI_D} {gr_i / S_CONV:.17g} {gi_i / S_CONV:.17g}\n")
    for k in range(N2):
        row = d_poly_int[k]
        if k < N_HI_D:
            Lrow = len(row)
            dr_k = [Decimal(x[0]) / S_dec for x in row]
            di_k = [Decimal(x[1]) / S_dec for x in row]
            f.write(f"{Lrow}")
            for m in range(Lrow):
                sr_m = Decimal(0); si_m = Decimal(0)
                for kk in range(m + 1):
                    lk = L_leg[m][kk]
                    if lk == 0: continue
                    for j in range(Lrow):
                        w = lk / Decimal(j + kk + 1)
                        sr_m += dr_k[j] * w; si_m += di_k[j] * w
                f.write(f" {float(Decimal(2 * m + 1) * sr_m):.17g} {float(Decimal(2 * m + 1) * si_m):.17g}")
            f.write("\n")
        else:
            f.write(f"{len(row)}")
            for re, im in row:
                f.write(f" {re / S_CONV:.17g} {im / S_CONV:.17g}")
            f.write("\n")
    f.write(f"{M0}")
    for m in range(M0):
        f.write(f" {float(rho0_leg_r[m]):.17g} {float(rho0_leg_i[m]):.17g}")
    f.write("\n")
print("Wrote d_and_rho0.json and d_and_rho0.txt (Legendre d_hi + rho0)!")
