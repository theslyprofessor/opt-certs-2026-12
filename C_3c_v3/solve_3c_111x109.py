#!/usr/bin/env python3
"""
High-precision KKT + marginal-balance Newton solver for C_3c on a 111x109
two-law centrally symmetric difference-injective support on Z^2, extending
the 101x99 support by 5 KKT-optimal symmetric pairs in Law 0 and 5 in Law 1.
All 5 linear forms satisfy max(|x|,|y|,|x+y|,|x+2y|,|x-y|) <= 58 < 128
(carry-free base-256).

Uses Python's decimal module ONLY to generate the exact integer witness
at scale D = 10^200. The standalone verifier uses zero floats and zero decimal.
"""

import json
import time
from decimal import Decimal, getcontext
from pathlib import Path

getcontext().prec = 260

NEW_LAW0 = [(24, -26), (26, -26), (28, -25), (26, -28), (26, -29)]
NEW_LAW1 = [(22, -28), (30, -21), (26, -26), (28, -26), (32, -26)]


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


class SymLaw:
    """Centrally symmetric law: orbits[0] = (0,0) mult 1, orbits[1..m] = (x,y) with x-y > 0 mult 2."""

    def __init__(self, pairs, init_u):
        # pairs: list of (x, y) with x-y > 0
        self.orbits = [(0, 0, 1)] + [(x, y, 2) for x, y in pairs]
        self.n = len(self.orbits)
        self.u = [Decimal(0)] + list(init_u)  # u[0] = 0 always
        # Precompute form value indices for each orbit (for positive representative;
        # by central symmetry, p_L(-v) = p_L(v), so we index by |v|!)
        self.form_idx = []
        self.form_maps = [{}, {}, {}, {}]
        for i, (x, y, m) in enumerate(self.orbits):
            vals = (abs(x), abs(y), abs(x + y), abs(x + 2 * y))
            idxs = []
            for f in range(4):
                v = vals[f]
                if v not in self.form_maps[f]:
                    self.form_maps[f][v] = len(self.form_maps[f])
                idxs.append(self.form_maps[f][v])
            self.form_idx.append(tuple(idxs))
        self.n_vals = [len(mp) for mp in self.form_maps]
        # Note: for v == 0, an orbit with mult=2 contributes 2*p_i to marginal at 0,
        # and orbit 0 contributes 1*p_0. For v > 0, each orbit with |L|=v contributes
        # p_i to +v and p_i to -v, so marginal(v) = sum_{i: |L_i|=v} p_i!
        # Let's store exact multiplicity coeff for marginal value:
        # if v == 0: coeff = m_i (1 for origin, 2 for non-origin with L=0)
        # if v > 0:  coeff = 1 (each pair contributes 1*p_i to +v and 1*p_i to -v)
        self.marg_coeff = []
        self.val_mult = [[1] * nv for nv in self.n_vals]
        for f in range(4):
            for v, idx in self.form_maps[f].items():
                self.val_mult[f][idx] = 1 if v == 0 else 2
        for i, (x, y, m) in enumerate(self.orbits):
            vals = (abs(x), abs(y), abs(x + y), abs(x + 2 * y))
            self.marg_coeff.append(tuple(m if vals[f] == 0 else 1 for f in range(4)))

    def eval_entropies(self, u=None):
        if u is None:
            u = self.u
        exps = [ui.exp() for ui in u]
        Z = sum(exps[i] * self.orbits[i][2] for i in range(self.n))
        p = [exps[i] / Z for i in range(self.n)]
        # Marginals
        margs = [[Decimal(0)] * nv for nv in self.n_vals]
        for i in range(self.n):
            pi = p[i]
            fi = self.form_idx[i]
            mc = self.marg_coeff[i]
            for f in range(4):
                margs[f][fi[f]] += mc[f] * pi
        H_D = Decimal(0)
        for i in range(self.n):
            H_D -= self.orbits[i][2] * p[i] * p[i].ln()
        H_F = [Decimal(0)] * 4
        for f in range(4):
            s = Decimal(0)
            vm = self.val_mult[f]
            mf = margs[f]
            for k in range(self.n_vals[f]):
                s -= vm[k] * mf[k] * mf[k].ln()
            H_F[f] = s
        return p, margs, H_D, H_F

    def solve_kkt(self, w, tol=Decimal("1e-235"), max_iter=15):
        """Exact analytical Newton solver for KKT equations given dual weights w[0..3]."""
        m = self.n - 1  # number of free u[1..m]
        for it in range(max_iter):
            p, margs, _, _ = self.eval_entropies(self.u)
            ln_m = [[v.ln() for v in margs[f]] for f in range(4)]
            # Residual r_i = u[i+1] - sum_f w[f] * (ln_m[f][fi[i+1][f]] - ln_m[f][fi[0][f]])
            f0 = self.form_idx[0]
            res = []
            for i in range(1, self.n):
                fi = self.form_idx[i]
                rhs = sum(w[f] * (ln_m[f][fi[f]] - ln_m[f][f0[f]]) for f in range(4))
                res.append(self.u[i] - rhs)
            max_r = max(abs(r) for r in res)
            if max_r < tol:
                break
            # Analytical Jacobian d(res_a)/d(u_b) for a,b in 1..m:
            # Note p_k = m_k^-1? No, p_k = exp(u_k) / Z, so dp_k/du_b = p_k * (delta_{kb} - m_b * p_b).
            # Since ln_m[f][v] - ln_m[f][v0] is invariant under scaling p by a constant,
            # the Z-derivative cancels out! We only need d/du_b of margs[f][v] holding Z fixed:
            # d(margs[f][v])/du_b (fixed Z) = mc[b][f] * p_b * 1_{fi[b][f] == v}.
            # Therefore d(ln_m[f][v])/du_b = (mc[b][f] * p_b / margs[f][v]) * 1_{fi[b][f] == v}!
            # So J[i-1][j-1] = delta_{ij} - sum_f w[f] * (p_j * mc[j][f]) * (1_{fi[i][f]==fi[j][f]}/margs[f][fi[i][f]] - 1_{f0[f]==fi[j][f]}/margs[f][f0[f]])
            J = [[Decimal(0)] * m for _ in range(m)]
            inv_m = [[Decimal(1) / v for v in margs[f]] for f in range(4)]
            # Precompute term for j hitting f0[f]
            base_j = [Decimal(0)] * m
            for j in range(1, self.n):
                fj = self.form_idx[j]
                mcj = self.marg_coeff[j]
                pj = p[j]
                s0 = Decimal(0)
                for f in range(4):
                    if fj[f] == f0[f]:
                        s0 += w[f] * pj * mcj[f] * inv_m[f][f0[f]]
                base_j[j - 1] = s0
            for i in range(1, self.n):
                fi = self.form_idx[i]
                row = J[i - 1]
                for j in range(1, self.n):
                    fj = self.form_idx[j]
                    val = base_j[j - 1]
                    for f in range(4):
                        if fi[f] == fj[f]:
                            val -= w[f] * p[j] * self.marg_coeff[j][f] * inv_m[f][fi[f]]
                    row[j - 1] = val
                row[i - 1] += Decimal(1)
            delta = solve_linear(J, [-r for r in res])
            # Damping if step is huge
            max_d = max(abs(d) for d in delta)
            step = Decimal(1) if max_d < Decimal("5") else Decimal("5") / max_d
            for j in range(m):
                self.u[j + 1] += step * delta[j]
        return self.eval_entropies(self.u)


def main():
    t0 = time.perf_counter()
    d = json.load(open("/Users/ntiruviluamala/math-wave/records/C_3c_v2/witness_z_101x99.json"))
    w_init = [
        Decimal("0.437657727195"),
        Decimal("0.567962654559"),
        Decimal("0.417401296718"),
        Decimal("0.251872532836"),
    ]
    m0 = Decimal(d["multiplicities"][0])
    m1 = Decimal(d["multiplicities"][1])
    theta_init = m0 / (m0 + m1)

    laws = []
    for idx, new_pts in enumerate([NEW_LAW0, NEW_LAW1]):
        pts_raw = d["points"][idx]
        wmap = {(x, y): Decimal(wt) for x, y, wt in pts_raw}
        w0 = wmap[(0, 0)]
        tot = sum(wmap.values())
        # existing positive-d pairs
        pos_pairs = sorted([(x, y) for x, y in wmap if x - y > 0], key=lambda t: t[0] - t[1])
        init_u = [(wmap[(x, y)] / w0).ln() for x, y in pos_pairs]

        # Estimate initial u for new_pts using KKT
        cx, cy, cs, c2 = {}, {}, {}, {}
        for (x, y), wt in wmap.items():
            pv = wt / tot
            cx[x] = cx.get(x, Decimal(0)) + pv
            cy[y] = cy.get(y, Decimal(0)) + pv
            cs[x + y] = cs.get(x + y, Decimal(0)) + pv
            c2[x + 2 * y] = c2.get(x + 2 * y, Decimal(0)) + pv
        p0 = w0 / tot
        log_c0 = p0.ln() - (w_init[0] * cx[0].ln() + w_init[1] * cy[0].ln() + w_init[2] * cs[0].ln() + w_init[3] * c2[0].ln())
        for x, y in new_pts:
            vals = [cx.get(x, Decimal(0)), cy.get(y, Decimal(0)), cs.get(x + y, Decimal(0)), c2.get(x + 2 * y, Decimal(0))]
            sw_new = sum(w_init[f] for f in range(4) if vals[f] == 0)
            lk = log_c0 + sum(w_init[f] * vals[f].ln() for f in range(4) if vals[f] > 0)
            lp = lk / (Decimal(1) - sw_new)
            pos_pairs.append((x, y))
            init_u.append(lp - p0.ln())
        laws.append(SymLaw(pos_pairs, init_u))

    print(f"Initialized Law 0 ({laws[0].n*2-1} pts) and Law 1 ({laws[1].n*2-1} pts)")

    # Outer 5x5 Newton on [w0, w1, w2, w3, theta]
    vec = w_init + [theta_init]

    def outer_res(v):
        w = v[:4]
        th = v[4]
        _, _, hd0, hf0 = laws[0].solve_kkt(w)
        _, _, hd1, hf1 = laws[1].solve_kkt(w)
        r0 = hd0 - sum(w[f] * hf0[f] for f in range(4))
        r1 = hd1 - sum(w[f] * hf1[f] for f in range(4))
        hbar = [th * hf0[f] + (Decimal(1) - th) * hf1[f] for f in range(4)]
        return [r0, r1, hbar[0] - hbar[1], hbar[0] - hbar[2], hbar[0] - hbar[3]], hd0, hf0, hd1, hf1

    for it in range(12):
        # Save u states so finite diffs are fast
        u0_save = laws[0].u[:]
        u1_save = laws[1].u[:]
        res, hd0, hf0, hd1, hf1 = outer_res(vec)
        max_r = max(abs(r) for r in res)
        C = sum(vec[:4])
        print(f"Outer iter {it:2d}: max_res = {float(max_r):.3e}, C = {str(C)[:90]}")
        if max_r < Decimal("1e-225"):
            break
        u0_base = laws[0].u[:]
        u1_base = laws[1].u[:]
        eps = Decimal("1e-30") if max_r > Decimal("1e-20") else Decimal("1e-100")
        J = [[Decimal(0)] * 5 for _ in range(5)]
        for j in range(5):
            v2 = vec[:]
            v2[j] += eps
            laws[0].u = u0_base[:]
            laws[1].u = u1_base[:]
            r2, _, _, _, _ = outer_res(v2)
            for i in range(5):
                J[i][j] = (r2[i] - res[i]) / eps
        laws[0].u = u0_base[:]
        laws[1].u = u1_base[:]
        delta = solve_linear(J, [-r for r in res])
        for j in range(5):
            vec[j] += delta[j]

    # Final solve at converged vec
    w = vec[:4]
    th = vec[4]
    p0, _, hd0, hf0 = laws[0].solve_kkt(w)
    p1, _, hd1, hf1 = laws[1].solve_kkt(w)
    C_exact = sum(w)
    print(f"Converged in {time.perf_counter()-t0:.2f}s!")
    print(f"Exact 111x109 C = {str(C_exact)[:100]}")
    print(f"Law 0 min p = {float(min(p0)):.3e}, log10 = {float(min(p0).ln()/Decimal(10).ln()):.2f}")
    print(f"Law 1 min p = {float(min(p1)):.3e}, log10 = {float(min(p1).ln()/Decimal(10).ln()):.2f}")

    # Quantize to exact common integer scale D = 10^200
    D = 10**200
    m0_int = int((th * Decimal(D)).to_integral_value())
    m1_int = D - m0_int

    out_points = []
    for idx, (law, p) in enumerate([(laws[0], p0), (laws[1], p1)]):
        n_orb = [0] * law.n
        for i in range(1, law.n):
            n_orb[i] = int((p[i] * Decimal(D)).to_integral_value())
            if n_orb[i] <= 0:
                raise RuntimeError(f"Law {idx} orbit {i} quantized to 0!")
        n_orb[0] = D - sum(2 * n_orb[i] for i in range(1, law.n))
        pts = [[0, 0, n_orb[0]]]
        for i in range(1, law.n):
            x, y, _ = law.orbits[i]
            pts.append([x, y, n_orb[i]])
            pts.append([-x, -y, n_orb[i]])
        pts.sort(key=lambda t: (t[0] - t[1], t[0], t[1]))
        out_points.append(pts)
        print(f"Law {idx}: {len(pts)} pts, min_w = {min(n_orb)} ({len(str(min(n_orb)))} digits)")

    out = {
        "points": out_points,
        "multiplicities": [m0_int, m1_int],
    }
    out_path = Path("/Users/ntiruviluamala/math-wave/C_3bc_v1/witness_z_111x109.json")
    out_path.write_text(json.dumps(out, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
