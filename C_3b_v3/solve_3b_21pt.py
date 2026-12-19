#!/usr/bin/env python3
"""
High-precision KKT + marginal-balance Newton solver for C_3b on the 21-point
symmetric difference-injective support:
  E_21 = { (x, y) in Z^2 : x + y in {0, 1}, |x - y| <= 10 }
Orbits under (x, y) <-> (y, x):
  d = 0:  (0, 0)              [mult 1]
  d = 1:  (1, 0), (0, 1)      [mult 2]
  d = 2:  (1, -1), (-1, 1)    [mult 2]
  d = 3:  (2, -1), (-1, 2)    [mult 2]
  d = 4:  (2, -2), (-2, 2)    [mult 2]
  d = 5:  (3, -2), (-2, 3)    [mult 2]
  d = 6:  (3, -3), (-3, 3)    [mult 2]
  d = 7:  (4, -3), (-3, 4)    [mult 2]
  d = 8:  (4, -4), (-4, 4)    [mult 2]
  d = 9:  (5, -4), (-4, 5)    [mult 2]
  d = 10: (5, -5), (-5, 5)    [mult 2]

Uses Python's decimal module ONLY for generating the exact integer witness
at denominator D = 10^600. The standalone verifier uses zero floats and zero decimal.
"""

import json
from decimal import Decimal, getcontext
from pathlib import Path

getcontext().prec = 680

# Define orbits: (d, x, y, mult) where x >= y
ORBITS = [
    (0, 0, 0, 1),
    (1, 1, 0, 2),
    (2, 1, -1, 2),
    (3, 2, -1, 2),
    (4, 2, -2, 2),
    (5, 3, -2, 2),
    (6, 3, -3, 2),
    (7, 4, -3, 2),
    (8, 4, -4, 2),
    (9, 5, -4, 2),
    (10, 5, -5, 2),
]

N_ORB = len(ORBITS)  # 11


def eval_from_u(u):
    """Given log-weights u[0..10] with u[0]=0, return p_orb, px, ps, H_D, H_X, H_S."""
    exps = [ui.exp() for ui in u]
    Z = sum(exps[i] * ORBITS[i][3] for i in range(N_ORB))
    p = [exps[i] / Z for i in range(N_ORB)]

    px = {}
    ps = {0: Decimal(0), 1: Decimal(0)}
    for i, (d, x, y, m) in enumerate(ORBITS):
        pi = p[i]
        if m == 1:
            px[x] = px.get(x, Decimal(0)) + pi
            ps[x + y] += pi
        else:
            px[x] = px.get(x, Decimal(0)) + pi
            px[y] = px.get(y, Decimal(0)) + pi
            ps[x + y] += 2 * pi

    H_D = Decimal(0)
    for i, (_, _, _, m) in enumerate(ORBITS):
        H_D -= m * p[i] * p[i].ln()
    H_X = Decimal(0)
    for v in px.values():
        H_X -= v * v.ln()
    H_S = Decimal(0)
    for v in ps.values():
        H_S -= v * v.ln()
    return p, px, ps, H_D, H_X, H_S


def residual(vec):
    """
    Unknowns: vec[0..9] = u[1..10], vec[10] = a (= C*lam_X), vec[11] = b (= C*lam_S).
    Wait: C = H_D / H_X and at KKT, 2*a + b = C automatically!
    Let's check: actually 11 equations in 11 unknowns:
      vec[0..9] = u[1..10] (10 unknowns)
      vec[10] = alpha (1 unknown, with a = C*alpha/2, b = C*(1-alpha), C = H_D/H_X)
    Wait: at the exact optimum, H_X = H_S and C = H_D / H_X.
    """
    u = [Decimal(0)] + list(vec[:10])
    alpha = vec[10]
    p, px, ps, H_D, H_X, H_S = eval_from_u(u)
    C = H_D / H_X
    a = C * alpha / Decimal(2)
    b = C * (Decimal(1) - alpha)

    ln_px = {k: v.ln() for k, v in px.items()}
    ln_ps = {k: v.ln() for k, v in ps.items()}
    ln_p0 = p[0].ln()

    res = []
    for i in range(1, N_ORB):
        _, x, y, _ = ORBITS[i]
        lhs = p[i].ln() - ln_p0  # = u[i]
        rhs = a * (ln_px[x] + ln_px[y] - 2 * ln_px[0]) + b * (ln_ps[x + y] - ln_ps[0])
        res.append(lhs - rhs)
    res.append(H_X - H_S)
    return res, C, H_D, H_X, H_S, p


def solve_linear(A, b):
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, n):
            f = M[r][col] / pv
            for c in range(col, n + 1):
                M[r][c] -= f * M[col][c]
    x = [Decimal(0)] * n
    for col in range(n - 1, -1, -1):
        s = M[col][n] - sum(M[col][c] * x[c] for c in range(col + 1, n))
        x[col] = s / M[col][col]
    return x


def main():
    # Initialize from See2026 19-point witness
    d19 = json.load(open("/tmp/see2026/3b.json"))
    wmap = {(x, y): Decimal(w) for x, y, w in d19["points"][0]}
    w0 = wmap[(0, 0)]
    u_init = []
    for i in range(1, 10):
        _, x, y, _ = ORBITS[i]
        u_init.append((wmap[(x, y)] / w0).ln())
    # Estimate u[10] for (5, -5): a/(1-a) * ln(p_X(5)/p_X(0))... roughly -1294
    a_approx = Decimal("0.669996062013072")
    alpha_approx = Decimal("0.753232450269913")
    # Compute exact initial estimate for u[10]
    p_x5 = wmap[(5, -4)] / sum(wmap.values())
    p_x0 = (wmap[(0, 0)] + wmap[(0, 1)]) / sum(wmap.values())
    # u[10] = a*(ln(p_x5) + u[10] + ln(p0) - 2*ln(p_x0)) -> (1-a)*u[10] = a*(ln(p_x5) + ln(p0) - 2*ln(p_x0))
    p0_approx = w0 / sum(wmap.values())
    u10_init = (a_approx * (p_x5.ln() + p0_approx.ln() - 2 * p_x0.ln())) / (Decimal(1) - a_approx)
    vec = u_init + [u10_init, alpha_approx]

    print(f"Initial u[10] = {float(u10_init):.4f} (log10 p ~ {float((u10_init + p0_approx.ln())/Decimal(10).ln()):.2f})")

    # Newton with finite-difference Jacobian (eps = 1e-80 for first 3 steps, then 1e-200)
    for it in range(18):
        res, C, H_D, H_X, H_S, p = residual(vec)
        max_r = max(abs(r) for r in res)
        print(f"Iter {it:2d}: max_res = {float(max_r):.3e}, C = {str(C)[:60]}...")
        if max_r < Decimal("1e-630"):
            break
        eps = Decimal("1e-80") if max_r > Decimal("1e-40") else Decimal("1e-250")
        n = len(vec)
        J = [[Decimal(0)] * n for _ in range(n)]
        for j in range(n):
            v2 = vec[:]
            v2[j] += eps
            r2, _, _, _, _, _ = residual(v2)
            for i in range(n):
                J[i][j] = (r2[i] - res[i]) / eps
        delta = solve_linear(J, [-r for r in res])
        for j in range(n):
            vec[j] += delta[j]

    res, C, H_D, H_X, H_S, p = residual(vec)
    print(f"Converged! max_res = {float(max(abs(r) for r in res)):.3e}")
    print(f"p[10] = {float(p[10]):.6e}, log10(p[10]) = {float(p[10].ln() / Decimal(10).ln()):.3f}")
    print(f"Exact 21-pt C = {str(C)[:120]}")

    # Quantize to D = 10^600 with exact symmetry and exact sum = D
    D = 10**600
    n_orb = [0] * N_ORB
    for i in range(1, N_ORB):
        n_orb[i] = int((p[i] * Decimal(D)).to_integral_value())
    n_orb[0] = D - sum(2 * n_orb[i] for i in range(1, N_ORB))

    # Exact integer rebalancing: n_orb[1] += k, n_orb[0] -= 2*k to minimize |H_X - H_S|
    def eval_int(no):
        tot = Decimal(D)
        px = {}
        ps = {0: Decimal(0), 1: Decimal(0)}
        H_D_i = Decimal(0)
        for i, (_, x, y, m) in enumerate(ORBITS):
            pv = Decimal(no[i]) / tot
            H_D_i -= m * pv * pv.ln()
            if m == 1:
                px[x] = px.get(x, Decimal(0)) + pv
                ps[x + y] += pv
            else:
                px[x] = px.get(x, Decimal(0)) + pv
                px[y] = px.get(y, Decimal(0)) + pv
                ps[x + y] += 2 * pv
        H_X_i = sum(-v * v.ln() for v in px.values())
        H_S_i = sum(-v * v.ln() for v in ps.values())
        return H_D_i, H_X_i, H_S_i

    hd0, hx0, hs0 = eval_int(n_orb)
    # Estimate derivative d(H_X - H_S)/dk
    test_no = n_orb[:]
    test_no[1] += 10**10
    test_no[0] -= 2 * 10**10
    _, hx1, hs1 = eval_int(test_no)
    deriv = ((hx1 - hs1) - (hx0 - hs0)) / Decimal(10**10)
    k_est = int((-(hx0 - hs0) / deriv).to_integral_value())
    best_k = k_est
    best_ratio = Decimal(0)
    for dk in range(-3, 4):
        cand = n_orb[:]
        cand[1] += k_est + dk
        cand[0] -= 2 * (k_est + dk)
        hd, hx, hs = eval_int(cand)
        rat = hd / max(hx, hs)
        if rat > best_ratio:
            best_ratio = rat
            best_k = k_est + dk
    n_orb[1] += best_k
    n_orb[0] -= 2 * best_k
    hd, hx, hs = eval_int(n_orb)
    print(f"Rebalanced k={best_k}: |H_X - H_S| = {float(abs(hx - hs)):.3e}")
    print(f"Integer witness ratio = {str(hd / max(hx, hs))[:120]}")
    print(f"Min weight n_orb[10] = {n_orb[10]} ({len(str(n_orb[10]))} digits)")

    # Write witness_21pt.json
    points = []
    for i, (d, x, y, m) in enumerate(ORBITS):
        if m == 1:
            points.append([x, y, str(n_orb[i])])
        else:
            points.append([x, y, str(n_orb[i])])
            points.append([y, x, str(n_orb[i])])
    points.sort(key=lambda t: (t[0], t[1]))
    out = {
        "constant": "C_3b",
        "support_size": 21,
        "denominator": str(D),
        "points": points,
    }
    out_path = Path("/Users/ntiruviluamala/math-wave/C_3bc_v1/witness_21pt.json")
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
