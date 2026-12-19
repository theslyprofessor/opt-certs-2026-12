#!/usr/bin/env python3
"""Parallel dual-weighted LLL numerator column generation for C_82a upper bound.
Supports custom denominator sets (warm-started from any do-limit-point-v1 certificate)."""
import json, math, os, sys, time
from multiprocessing import get_context
import numpy as np
from flint import fmpz_mat, fmpz_poly, ctx

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ref", "nw", "search"))
from lib82 import (
    poly_roots_f64,
    eval_log_abs_from_roots,
    eval_log_abs_poly,
    compute_denom_mahler,
    solve_full_grid_lp,
)

G = {}


def worker(args):
    seed, n_it, dmin, dmax = args
    rng = np.random.default_rng(seed)
    (
        pos_idx,
        pi_pos,
        w_pos,
        logA_pos,
        q,
        deg_A_list,
        g_pos,
        logBm_pos,
        logB0_pos,
        known,
        den_coeffs,
    ) = G["data"]
    den_fmpz = [fmpz_poly(list(reversed(c))) for c in den_coeffs]
    pi_norm = pi_pos / pi_pos.sum()
    active = np.flatnonzero(q > 1e-10)
    degA_cur = float(np.dot(q, deg_A_list))
    logA_cur_all = logA_pos @ q

    # Cluster positive dual support into contiguous regions (spikes)
    splits = np.where(np.diff(pos_idx) > 12)[0]
    cs_ = np.r_[0, splits + 1]
    ce_ = np.r_[splits + 1, len(pos_idx)]
    cm = np.array([pi_norm[a:b].sum() for a, b in zip(cs_, ce_)])
    top = np.argsort(cm)[::-1]

    out = []
    seen = set()
    for it in range(n_it):
        deg = int(rng.integers(dmin, dmax + 1))
        m_pts = min(int(rng.uniform(0.7, 1.55) * (deg + 1)) + 2, len(pos_idx))
        mode = it % 6
        p = pi_norm
        if mode in (2, 5):
            p = pi_norm.copy()
            ncl = int(rng.integers(1, min(6 if mode == 2 else 3, len(top)) + 1))
            chosen = top[rng.choice(min(15 if mode == 2 else 6, len(top)), size=ncl, replace=False)]
            for ci in chosen:
                p[cs_[ci] : ce_[ci]] *= rng.uniform(3.0, 40.0 if mode == 5 else 25.0)
            p = p / p.sum()
        sel = rng.choice(len(pos_idx), size=m_pts, replace=False, p=p)

        if mode == 0:
            log_s0 = np.zeros(len(sel))
            left = deg
            while left > 0:
                ch = [i for i in active if deg_A_list[i] <= left]
                if not ch:
                    break
                ci = ch[int(rng.integers(len(ch)))]
                log_s0 += logA_pos[sel, ci]
                left -= deg_A_list[ci]
            wt = np.sqrt(p[sel]) * np.exp(np.clip(-rng.uniform(0.55, 1.15) * log_s0, -38, 38))
        elif mode == 1:
            wt = np.sqrt(p[sel]) * np.exp(
                np.clip(-(deg / max(degA_cur, 0.5)) * rng.uniform(0.7, 1.15) * logA_cur_all[sel], -38, 38)
            )
        elif mode == 2:
            wt = np.sqrt(p[sel]) * np.exp(np.clip(-deg * rng.uniform(0.65, 1.1) * logBm_pos[sel], -38, 38))
        elif mode == 3:
            wt = np.sqrt(p[sel]) * np.exp(np.clip(-deg * rng.uniform(0.75, 1.15) * logB0_pos[sel], -38, 38))
        elif mode == 4:
            wt = np.sqrt(p[sel]) * np.exp(
                np.clip(rng.uniform(40, 350) * g_pos[sel] - deg * rng.uniform(0.7, 1.05) * logBm_pos[sel], -38, 38)
            )
        else:
            # Mode 5: sharp spike targeting using current g_pos excess
            wt = np.sqrt(p[sel]) * np.exp(
                np.clip(rng.uniform(100, 600) * np.maximum(0.0, g_pos[sel]) - deg * rng.uniform(0.8, 1.12) * logBm_pos[sel], -38, 38)
            )

        ws = w_pos[sel]
        max_e = float(np.max(wt * (np.maximum(1.0, np.abs(ws)) ** deg)))
        scale = float(1 << 48) / max(max_e, 1e-30)
        rows = []
        for k in range(deg + 1):
            wk = wt * (ws ** k) * scale
            row = []
            for v in wk:
                row += [int(round(v.real)), int(round(v.imag))]
            rows.append(row)
        try:
            _, trans = fmpz_mat(rows).lll(transform=True)
        except Exception:
            continue
        base = [fmpz_poly(r) for r in trans.tolist()[: min(6, deg + 1)]]
        trials = base + [a + b for a, b in zip(base, base[1:])] + [a - b for a, b in zip(base, base[1:])]
        if len(base) >= 3:
            trials += [base[0] + base[2], base[0] - base[2]]
        for poly in trials:
            if poly.degree() < 1 or poly.degree() > dmax + 2:
                continue
            for fac, _ in poly.factor()[1]:
                fd = fac.degree()
                if fd < 1 or fd > dmax:
                    continue
                ca = [int(v) for v in fac.coeffs()]
                if ca[-1] < 0:
                    ca = [-v for v in ca]
                cd = tuple(reversed(ca))
                if cd in known or cd in seen:
                    continue
                seen.add(cd)
                if fd > 45:
                    try:
                        rts, llc = poly_roots_f64(list(cd), prec=128)
                    except Exception:
                        continue
                    lval = eval_log_abs_from_roots(w_pos, rts, llc)
                else:
                    rts = np.roots(np.array(cd, dtype=np.float64)) if fd > 1 else np.array([-cd[1] / cd[0]])
                    lval = np.full(len(w_pos), math.log(abs(cd[0])))
                    for rt in rts:
                        lval += np.log(np.maximum(np.abs(w_pos - rt), 1e-300))
                rc = float(np.dot(pi_pos, lval))
                if rc < -1e-9:
                    fp = fmpz_poly(ca)
                    if all(fp.gcd(df).degree() == 0 for df in den_fmpz):
                        out.append((rc, cd))
    return out


def main():
    cert_path = sys.argv[1]
    out_path = sys.argv[2]
    N = int(os.environ.get("N", 65536))
    ITERS = int(os.environ.get("ITERS", 640))
    DMIN = int(os.environ.get("DMIN", 10))
    DMAX = int(os.environ.get("DMAX", 55))
    TLIM = float(os.environ.get("TLIM", 300))
    SEED = int(os.environ.get("SEED", 777))
    ADD = int(os.environ.get("ADD", 24))
    NPROC = int(os.environ.get("NPROC", 8))

    t0 = time.time()
    d = json.load(open(cert_path))
    denoms = d["denominators"]
    nums = [{"name": n["name"], "coeffs_desc": n["coeffs_desc"]} for n in d["numerators"]]
    extra = os.environ.get("EXTRA")
    if extra and os.path.exists(extra):
        seen_init = {tuple(x["coeffs_desc"]) for x in nums}
        ex = json.load(open(extra))
        ex_list = ex["nums"] if isinstance(ex, dict) and "nums" in ex else ex
        for n in ex_list:
            cd = tuple(n["coeffs_desc"])
            if cd not in seen_init:
                nums.append({"name": n["name"], "coeffs_desc": list(cd)})
                seen_init.add(cd)

    h_B = compute_denom_mahler(denoms)
    deg_B = np.array([len(r["coeffs_desc"]) - 1 for r in denoms], float)
    t = (np.arange(N) + 0.5) * math.pi / N
    z = np.exp(1j * t)
    w = z * (1 - z)
    logB = np.column_stack([eval_log_abs_from_roots(w, *poly_roots_f64(r["coeffs_desc"], 256)) for r in denoms])
    logA_cols = [eval_log_abs_poly(w, n["coeffs_desc"]) for n in nums]
    degA_list = [len(n["coeffs_desc"]) - 1 for n in nums]
    known = {tuple(n["coeffs_desc"]) for n in nums}

    logA = np.column_stack(logA_cols)
    degA = np.array(degA_list, float)
    m, q, mah, pos, g, pi = solve_full_grid_lp(logB, logA, deg_B, degA, h_B)
    best = mah + pos
    print(
        f"warm N={N}: mahler={mah:.13f} pos={pos:.6e} total={best:.13f} lib={len(nums)} act={int((q>1e-10).sum())} ({time.time()-t0:.1f}s)",
        flush=True,
    )

    stall = 0
    rnd = 0
    while time.time() - t0 < TLIM:
        rnd += 1
        pos_idx = np.flatnonzero(pi > 1e-15)
        G["data"] = (
            pos_idx,
            pi[pos_idx],
            w[pos_idx],
            logA[pos_idx, :],
            q,
            np.array(degA_list, float),
            g[pos_idx],
            logB[pos_idx, :] @ m,
            logB[pos_idx, 0] / deg_B[0],
            known,
            [r["coeffs_desc"] for r in denoms],
        )
        with get_context("fork").Pool(NPROC) as pool:
            res = pool.map(
                worker,
                [(SEED * 100003 + rnd * 101 + k, max(1, ITERS // NPROC), DMIN, DMAX) for k in range(NPROC)],
            )
        cands = sorted({cd: rc for part in res for rc, cd in part}.items(), key=lambda x: x[1])
        added = 0
        for cd, rc in cands[:ADD]:
            if cd in known:
                continue
            known.add(cd)
            nums.append({"name": f"TIR82_s{SEED}_r{rnd}_n{len(nums)}_d{len(cd)-1}", "coeffs_desc": list(cd)})
            logA_cols.append(eval_log_abs_poly(w, list(cd)))
            degA_list.append(len(cd) - 1)
            added += 1
        prev = best
        if added:
            logA = np.column_stack(logA_cols)
            degA = np.array(degA_list, float)
            m, q, mah, pos, g, pi = solve_full_grid_lp(logB, logA, deg_B, degA, h_B, init_g=g)
            best = mah + pos
        dl = best - prev
        stall = stall + 1 if dl > -1e-10 else 0
        print(
            f"r{rnd}: cands={len(cands)} +{added} lib={len(nums)} act={int((q>1e-10).sum())} mahler={mah:.13f} pos={pos:.5e} total={best:.13f} d={dl:+.2e} degA={np.dot(q,degA):.5f} m={np.round(m*deg_B,5)} ({time.time()-t0:.1f}s)",
            flush=True,
        )
        act = np.flatnonzero(q > 1e-11)
        json.dump(
            {"total_est": best, "mahler": mah, "pos": pos, "N": N, "denominators": denoms, "nums": [nums[i] for i in act]},
            open(out_path, "w"),
        )
        if stall >= 25:
            break
    print(f"DONE best={best:.13f} ({time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
