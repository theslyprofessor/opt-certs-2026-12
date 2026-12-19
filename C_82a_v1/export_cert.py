#!/usr/bin/env python3
"""Export poisson_sol.npz to exact-integer C82P1 JSON certificate."""
import json
import math
import numpy as np
from fractions import Fraction

POLYS = [
    [0, 1],
    [-1, 1],
    [1, -3, 4, -2, 1],
    [1, -6, 17, -27, 26, -16, 8, -3, 1],
]

def export(npz_path, out_path, target_num, target_den=10**9, weight_den=10**16, pole_den=10**12):
    d = np.load(npz_path)
    poles = d["poles"]
    c = d["c"]
    w = d["w"]

    # Quantize poles to exact Gaussian rationals (p + i*r) / q with p^2 + r^2 < q^2
    q_poles = []
    for z, wk in zip(poles, w):
        wk_int = int(round(float(wk) * weight_den))
        if wk_int == 0:
            continue
        p = int(round(float(z.real) * pole_den))
        r = int(round(float(z.imag) * pole_den))
        # Ensure strictly inside unit disk: p^2 + r^2 < pole_den^2
        while p * p + r * r >= pole_den * pole_den:
            p = int(p * (pole_den - 1) // pole_den)
            r = int(r * (pole_den - 1) // pole_den)
        q_poles.append({"p": p, "r": r, "q": pole_den, "w_num": wk_int})

    polys_out = []
    for coeffs, cj in zip(POLYS, c):
        cj_int = int(round(float(cj) * weight_den))
        polys_out.append({"coeffs": [int(x) for x in coeffs], "c_num": cj_int})

    cert = {
        "format": "C82P1",
        "target_num": int(target_num),
        "target_den": int(target_den),
        "weight_den": int(weight_den),
        "polys": polys_out,
        "poles": q_poles,
    }
    with open(out_path, "w", encoding="ascii") as f:
        json.dump(cert, f, separators=(",", ":"))
    L_num = sum(p["w_num"] for p in q_poles)
    B_num = L_num + sum(p["c_num"] * (len(p["coeffs"]) - 1) for p in polys_out)
    print(f"Wrote {out_path}: M={len(q_poles)}, target={target_num}/{target_den} = {target_num/target_den:.12f}, B={B_num/weight_den:.12f}")

if __name__ == "__main__":
    export(
        "/Users/ntiruviluamala/math-wave/C_82a_v1/poisson_sol.npz",
        "/Users/ntiruviluamala/math-wave/C_82a_v1/c82_poisson_test.json",
        target_num=249832637,
        target_den=10**9,
    )
