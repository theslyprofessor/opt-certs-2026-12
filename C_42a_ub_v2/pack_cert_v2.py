#!/usr/bin/env python3
"""Step 3: Convert Legendre coefficients from volterra_out.txt to exact integer monomials
at S_CONV = 10^14 in 60-digit Decimal and pack cert_c42a_ub_v2.json.gz."""
import gzip
import json
from decimal import Decimal, getcontext

getcontext().prec = 60

DIR = "/Users/ntiruviluamala/math-wave/records/C_42a_ub_v2"
with open(f"{DIR}/d_and_rho0.json") as f:
    base = json.load(f)

S_CONV = base["S_conv"]
S_dec = Decimal(S_CONV)

# Precompute shifted Legendre-to-monomial matrices L[m][j] for m <= 20 in exact Decimal!
MAX_P = 24
L = [[Decimal(0)] * (MAX_P + 1) for _ in range(MAX_P + 1)]
L[0][0] = Decimal(1)
L[1][0] = Decimal(-1); L[1][1] = Decimal(2)
for m in range(2, MAX_P + 1):
    for j in range(m + 1):
        v = Decimal(0)
        if j >= 1:
            v += Decimal(2 * m - 1) * Decimal(2) * L[m - 1][j - 1]
        v -= Decimal(2 * m - 1) * L[m - 1][j]
        v -= Decimal(m - 1) * L[m - 2][j]
        L[m][j] = v / Decimal(m)

with open(f"{DIR}/volterra_out.txt") as f:
    N, B0, B1 = map(int, f.readline().split())
    rho = [None] * N
    rho[0] = base["rho0"]
    for _ in range(N - 1):
        parts = f.readline().split()
        k = int(parts[0]); P = int(parts[1])
        ar = [Decimal(parts[2 + 2 * m]) for m in range(P + 1)]
        ai = [Decimal(parts[3 + 2 * m]) for m in range(P + 1)]
        cr = [Decimal(0)] * (P + 1); ci = [Decimal(0)] * (P + 1)
        for m in range(P + 1):
            for j in range(m + 1):
                cr[j] += ar[m] * L[m][j]
                ci[j] += ai[m] * L[m][j]
        rho[k] = [
            [int((cr[j] * S_dec).to_integral_value()), int((ci[j] * S_dec).to_integral_value())]
            for j in range(P + 1)
        ]
    nw = int(f.readline())
    u_weights = []
    sc = Decimal(10**12) * (Decimal(1) - Decimal("1e-11"))
    for _ in range(nw):
        parts = f.readline().split()
        k = int(parts[0]); sub = int(parts[1]); nsub = int(parts[2])
        ur = int((Decimal(parts[3]) * sc).to_integral_value())
        ui = int((Decimal(parts[4]) * sc).to_integral_value())
        al = int((Decimal(parts[5]) * Decimal(10**12)).to_integral_value())
        be = int((Decimal(parts[6]) * Decimal(10**12)).to_integral_value())
        u_weights.append([k, sub, nsub, ur, ui, al, be])

cert = {
    "T_num": base["T_num"],
    "T_den": base["T_den"],
    "N": N,
    "N_hi_d": base["N_hi_d"],
    "S_conv": S_CONV,
    "B0": B0,
    "B1": B1,
    "gamma": base["gamma"],
    "d_poly": base["d_poly"],
    "rho": rho,
    "u_weights": u_weights,
}

out_gz = f"{DIR}/cert_c42a_ub_v2.json.gz"
with gzip.open(out_gz, "wt", compresslevel=9) as f:
    json.dump(cert, f, separators=(",", ":"))
print(f"Packed {out_gz} (S_conv={S_CONV}, T={base['T_num']}/{base['T_den']}, deg_d0={len(base['d_poly'][0])-1}, deg_rho0={len(rho[0])-1})")
