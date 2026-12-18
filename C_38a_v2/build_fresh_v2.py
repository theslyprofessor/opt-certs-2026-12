#!/usr/bin/env python3
"""
Build fresh W=17, E=12, WV=16 exact outward-rounded tables at q_new = 7005132500000000000
using Sonny's zero-float C++17 engines (strip_bc_exact, kernel_a_stream),
then assemble fresh_v2.json.gz for C_38a_v2.
"""

import gzip
import hashlib
import json
import os
import subprocess
import sys
import time

SCALE_BITS = 56
SCALE = 1 << SCALE_BITS
FUG_BITS = 64
FUG_DEN = 1 << FUG_BITS
G = 64
N = G * G

Q_NEW = 7005132500000000000
W_MAX = 17
E_MAX = 12
WV_MAX = 16
S_MIN = 4
THREADS = 8

WORK_DIR = "/tmp/c38a_v2_work"
STRIP_BIN = "/tmp/sonny_src/strip_bc_exact"
KERNEL_BIN = "/tmp/sonny_src/kernel_a_stream"
BASE_GZ = "/Users/ntiruviluamala/math-wave/records/C_38a/base.json.gz"
OUT_DIR = "/Users/ntiruviluamala/math-wave/records/C_38a_v2"


def mul_S_lo(a, b):
    return (a * b) >> SCALE_BITS


def mul_S_hi(a, b):
    return (a * b + SCALE - 1) >> SCALE_BITS


def sub_lo(a_lo, b_hi):
    d = a_lo - b_hi
    return d if d > 0 else 0


def pair_dot_lo(u, v):
    acc = 0
    for a in range(G):
        row_u = a * G
        for b in range(G):
            acc += u[row_u + b] * v[b * G + a]
    return (2 * acc) >> SCALE_BITS


def pair_dot_hi(u, v):
    acc = 0
    for a in range(G):
        row_u = a * G
        for b in range(G):
            acc += u[row_u + b] * v[b * G + a]
    return (2 * acc + SCALE - 1) >> SCALE_BITS


def parse_bc(path):
    B_val = None
    C_vec = [0] * N
    with open(path, "r") as f:
        for line in f:
            parts = line.split()
            if not parts:
                continue
            if parts[0] == "B":
                B_val = int(parts[4])
            elif parts[0] == "C":
                a = int(parts[1])
                b = int(parts[2])
                C_vec[(a - 1) * G + (b - 1)] = int(parts[3])
    if B_val is None:
        raise RuntimeError(f"Missing B in {path}")
    return B_val, C_vec


def write_vec(path, vec):
    with open(path, "w") as f:
        for v in vec:
            f.write(f"{v}\n")


def read_vec(path):
    vec = []
    with open(path, "r") as f:
        for line in f:
            s = line.strip()
            if s:
                vec.append(int(s))
    if len(vec) != N:
        raise RuntimeError(f"Expected {N} entries in {path}, got {len(vec)}")
    return vec


def run_strip(w):
    lo_p = os.path.join(WORK_DIR, f"bc_{w}_lo.txt")
    hi_p = os.path.join(WORK_DIR, f"bc_{w}_hi.txt")
    if os.path.exists(lo_p) and os.path.exists(hi_p):
        print(f"[strip w={w}] cached", flush=True)
        return parse_bc(lo_p), parse_bc(hi_p)
    t0 = time.time()
    subprocess.run(
        [STRIP_BIN, str(w), str(G), str(Q_NEW), "2", lo_p, hi_p, str(THREADS), "0", WORK_DIR],
        check=True,
    )
    dt = time.time() - t0
    print(f"[strip w={w}] done in {dt:.2f}s", flush=True)
    return parse_bc(lo_p), parse_bc(hi_p)


def get_A_single(d, up, vec, label):
    in_p = os.path.join(WORK_DIR, f"in_{label}.txt")
    out_p = os.path.join(WORK_DIR, f"A{d}_{label}_{'hi' if up else 'lo'}.txt")
    if not os.path.exists(in_p):
        write_vec(in_p, vec)
    if not os.path.exists(out_p):
        t0 = time.time()
        subprocess.run(
            [KERNEL_BIN, str(d), str(G), str(Q_NEW), str(up), in_p, out_p, str(THREADS), WORK_DIR],
            check=True,
        )
        print(f"  [kernel d={d} up={up} {label}] {time.time() - t0:.2f}s", flush=True)
    return read_vec(out_p)


def run_kernel_batch(d, jobs):
    """jobs: list of (up, label, vec)."""
    todo = []
    for up, label, vec in jobs:
        in_p = os.path.join(WORK_DIR, f"in_{label}.txt")
        out_p = os.path.join(WORK_DIR, f"A{d}_{label}_{'hi' if up else 'lo'}.txt")
        if not os.path.exists(in_p):
            write_vec(in_p, vec)
        if not os.path.exists(out_p):
            todo.append((up, in_p, out_p, label))
    if not todo:
        print(f"[batch d={d}] all {len(jobs)} jobs cached", flush=True)
        return
    mf_p = os.path.join(WORK_DIR, f"manifest_d{d}.txt")
    with open(mf_p, "w") as f:
        for up, in_p, out_p, _ in todo:
            f.write(f"{up} {in_p} {out_p}\n")
    t0 = time.time()
    print(f"[batch d={d}] running {len(todo)} jobs...", flush=True)
    subprocess.run(
        [KERNEL_BIN, str(d), str(G), str(Q_NEW), "batch", mf_p, str(THREADS), WORK_DIR],
        check=True,
    )
    print(f"[batch d={d}] done in {time.time() - t0:.2f}s", flush=True)


def main():
    os.makedirs(WORK_DIR, exist_ok=True)
    os.makedirs(OUT_DIR, exist_ok=True)

    with gzip.open(BASE_GZ, "rb") as f:
        base = json.loads(f.read().decode("ascii"))
    U = base["U"]

    # 1. Compute B_w, C_w for w = 1..W_MAX
    B_lo, B_hi = {}, {}
    C_lo, C_hi = {}, {}
    for w in range(1, W_MAX + 1):
        (b_l, c_l), (b_h, c_h) = run_strip(w)
        B_lo[w], C_lo[w] = b_l, c_l
        B_hi[w], C_hi[w] = b_h, c_h

    # 2. Compute I_lo, I_hi, F_lo, F_hi for w = 1..W_MAX
    I_lo, I_hi = {}, {}
    F_lo, F_hi = {}, {}
    for w in range(1, W_MAX + 1):
        sh = 0
        sl = 0
        for j in range(1, w):
            sh += mul_S_hi(I_hi[j], B_hi[w - j])
            sl += mul_S_lo(I_lo[j], B_lo[w - j])
        I_lo[w] = sub_lo(B_lo[w], sh)
        I_hi[w] = sub_lo(B_hi[w], sl)
        if I_lo[w] > I_hi[w]:
            raise RuntimeError(f"I_{w} lo > hi")

        fl = [0] * N
        fh = [0] * N
        for idx in range(N):
            csh = 0
            csl = 0
            for j in range(1, w):
                csh += mul_S_hi(I_hi[j], C_hi[w - j][idx])
                csl += mul_S_lo(I_lo[j], C_lo[w - j][idx])
            fl[idx] = sub_lo(C_lo[w][idx], csh)
            fh[idx] = sub_lo(C_hi[w][idx], csl)
            if fl[idx] > fh[idx]:
                raise RuntimeError(f"F_{w} lo > hi at {idx}")
        F_lo[w], F_hi[w] = fl, fh
    print(f"[strips] I_lo..I_hi and F_lo..F_hi computed for w=1..{W_MAX}", flush=True)

    # 3. Phase 1: V_4..V_12 and KU_1..KU_8 (all use d <= 8)
    V_lo, V_hi = {}, {}
    KU_lo, KU_hi = {}, {}

    def compute_V(i, need_hi):
        vl = list(F_lo[i])
        vh = list(F_hi[i]) if need_hi else None
        for j in range(S_MIN, i):
            d = i - j
            a_hi = get_A_single(d, 1, V_hi[j], f"V{j}_hi")
            sub_t_lo = [0] * N
            for r in range(1, d):
                sc_lo = pair_dot_lo(V_lo[j], F_lo[r])
                c_rem = C_lo[d - r]
                for idx in range(N):
                    sub_t_lo[idx] += mul_S_lo(sc_lo, c_rem[idx])
            for idx in range(N):
                vl[idx] = sub_lo(vl[idx], sub_lo(a_hi[idx], sub_t_lo[idx]))
            if need_hi:
                a_lo = get_A_single(d, 0, V_lo[j], f"V{j}_lo")
                sub_t_hi = [0] * N
                for r in range(1, d):
                    sc_hi = pair_dot_hi(V_hi[j], F_hi[r])
                    c_rem = C_hi[d - r]
                    for idx in range(N):
                        sub_t_hi[idx] += mul_S_hi(sc_hi, c_rem[idx])
                for idx in range(N):
                    vh[idx] = sub_lo(vh[idx], sub_lo(a_lo[idx], sub_t_hi[idx]))
        V_lo[i] = vl
        if need_hi:
            for idx in range(N):
                if vl[idx] > vh[idx]:
                    raise RuntimeError(f"V_{i} lo > hi at {idx}")
            V_hi[i] = vh
        print(f"[V_{i}] done (need_hi={need_hi})", flush=True)

    def compute_KU(d, need_hi):
        au_lo = get_A_single(d, 0, U, "U")
        sub_h = [0] * N
        for r in range(1, d):
            sc_hi = pair_dot_hi(U, F_hi[r])
            c_rem = C_hi[d - r]
            for idx in range(N):
                sub_h[idx] += mul_S_hi(sc_hi, c_rem[idx])
        ku_l = [sub_lo(au_lo[idx], sub_h[idx]) for idx in range(N)]
        for i in range(1, d):
            step = d - i
            aki_hi = get_A_single(step, 1, KU_hi[i], f"K{i}U_hi")
            st_lo = [0] * N
            for r in range(1, step):
                sc_lo = pair_dot_lo(KU_lo[i], F_lo[r])
                c_rem = C_lo[step - r]
                for idx in range(N):
                    st_lo[idx] += mul_S_lo(sc_lo, c_rem[idx])
            for idx in range(N):
                ku_l[idx] = sub_lo(ku_l[idx], sub_lo(aki_hi[idx], st_lo[idx]))
        KU_lo[d] = ku_l
        if need_hi:
            au_hi = get_A_single(d, 1, U, "U")
            sub_l = [0] * N
            for r in range(1, d):
                sc_lo = pair_dot_lo(U, F_lo[r])
                c_rem = C_lo[d - r]
                for idx in range(N):
                    sub_l[idx] += mul_S_lo(sc_lo, c_rem[idx])
            ku_h = [sub_lo(au_hi[idx], sub_l[idx]) for idx in range(N)]
            for i in range(1, d):
                step = d - i
                aki_lo = get_A_single(step, 0, KU_lo[i], f"K{i}U_lo")
                st_hi = [0] * N
                for r in range(1, step):
                    sc_hi = pair_dot_hi(KU_hi[i], F_hi[r])
                    c_rem = C_hi[step - r]
                    for idx in range(N):
                        st_hi[idx] += mul_S_hi(sc_hi, c_rem[idx])
                for idx in range(N):
                    ku_h[idx] = sub_lo(ku_h[idx], sub_lo(aki_lo[idx], st_hi[idx]))
            for idx in range(N):
                if ku_l[idx] > ku_h[idx]:
                    raise RuntimeError(f"KU_{d} lo > hi at {idx}")
            KU_hi[d] = ku_h
        print(f"[KU_{d}] done (need_hi={need_hi})", flush=True)

    for i in range(S_MIN, 13):
        compute_V(i, need_hi=True)
    for d in range(1, 9):
        compute_KU(d, need_hi=True)

    # 4. Phase 2: Batch-run d = 9, 10, 11, 12 (one kernel_a_stream invocation per d)
    run_kernel_batch(9, [
        (0, "U", U),
        (0, "K1U_lo", KU_lo[1]), (0, "K2U_lo", KU_lo[2]),
        (0, "V4_lo", V_lo[4]), (0, "V5_lo", V_lo[5]), (0, "V6_lo", V_lo[6]),
        (1, "U", U),
        (1, "K1U_hi", KU_hi[1]), (1, "K2U_hi", KU_hi[2]), (1, "K3U_hi", KU_hi[3]),
        (1, "V4_hi", V_hi[4]), (1, "V5_hi", V_hi[5]), (1, "V6_hi", V_hi[6]), (1, "V7_hi", V_hi[7]),
    ])
    run_kernel_batch(10, [
        (0, "U", U),
        (0, "K1U_lo", KU_lo[1]),
        (0, "V4_lo", V_lo[4]), (0, "V5_lo", V_lo[5]),
        (1, "U", U),
        (1, "K1U_hi", KU_hi[1]), (1, "K2U_hi", KU_hi[2]),
        (1, "V4_hi", V_hi[4]), (1, "V5_hi", V_hi[5]), (1, "V6_hi", V_hi[6]),
    ])
    run_kernel_batch(11, [
        (0, "U", U),
        (0, "V4_lo", V_lo[4]),
        (1, "U", U),
        (1, "K1U_hi", KU_hi[1]),
        (1, "V4_hi", V_hi[4]), (1, "V5_hi", V_hi[5]),
    ])
    run_kernel_batch(12, [
        (0, "U", U),
        (1, "V4_hi", V_hi[4]),
    ])

    # 5. Phase 3: Finish V_13..V_16 and KU_9..KU_12
    for i in range(13, WV_MAX + 1):
        compute_V(i, need_hi=(i < WV_MAX))
    for d in range(9, E_MAX + 1):
        compute_KU(d, need_hi=(d < E_MAX))

    # 6. Write fresh_v2.json.gz
    fresh_out = {
        "q": Q_NEW,
        "w": W_MAX,
        "e": E_MAX,
        "wv": WV_MAX,
        "B1_hi": B_hi[1],
        "I_lo": {str(w): I_lo[w] for w in range(1, W_MAX + 1)},
        "F_lo": {str(w): F_lo[w] for w in range(1, W_MAX + 1)},
        "F_hi": {str(w): F_hi[w] for w in range(1, W_MAX + 1)},
        "V_lo": {str(w): V_lo[w] for w in range(S_MIN, WV_MAX + 1)},
        "KU_lo": {str(d): KU_lo[d] for d in range(1, E_MAX + 1)},
    }
    fresh_path = os.path.join(OUT_DIR, "fresh_v2.json.gz")
    raw = json.dumps(fresh_out, separators=(",", ":")).encode("ascii")
    with gzip.open(fresh_path, "wb", compresslevel=9) as f:
        f.write(raw)
    sha = hashlib.sha256(open(fresh_path, "rb").read()).hexdigest()
    print(f"WROTE {fresh_path} ({os.path.getsize(fresh_path)} bytes, sha256={sha})", flush=True)


if __name__ == "__main__":
    main()
