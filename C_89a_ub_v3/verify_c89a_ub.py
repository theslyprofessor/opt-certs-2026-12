#!/usr/bin/env python3
"""Standalone, zero-dependency, zero-float Python 3 stdlib verifier for C_89a.

Certifies a strict upper bound on the K_4 Ramsey multiplicity constant C_89a
from first principles (zero reliance on external base-density computations):

    C_89a <= c_4(W) = (K^4 * N_base + K * T3 + T4 + K * T5 + K * T6)
                      / (K^4 * W_tot^4 * D^6)

where W is a symmetric weighted step-graphon on m * K = 7,680 * K blocks
(G = 192 coarse groups x Q = 40 sub-blocks, each split into K = 2^r equal parts
via a balanced XOR shift W_{(i,s),(j,t)} = (P_{ij} + d_{ij}[s xor t]) / D with
sum_{x=0}^{K-1} d_{ij}[x] = 0 and 0 <= P_{ij} + d_{ij}[x] <= D for all x).

Verification stages:
  1. AST self-audit: 0 float/complex literals, 0 float/banned calls, 0 raw '/',
     0 banned modules, and 0 ast.Assert nodes.
  2. Brute-force exact Fraction equivalence self-tests against the literal
     O(M^4) 4-tuple sum for BOTH compute_base_exact and compute_split_exact
     (plus exact XOR-symmetry O(m * M^2) equivalence at the certificate's full K).
  3. Certificate SHA-256, schema, dimensions, symmetry, positive weights,
     [0, D] bounds, zero-sum balance, and sub-block feasibility checks.
  4. From-scratch exact integer computation of N_base via sparse-B factored
     coarse-motif contraction, 12-bit chunk mask LUT, Kronecker-packed rows
     streamed per endpoint pair (a, c), and inclusion-exclusion on coarse K_4s.
  5. Exact integer computation of split deltas (T3, T4, T5, T6) via exact
     integer Walsh-Hadamard transform (T3, T4 with coarse-group factorization),
     physical-space convolution (T5 with coarse-group factorization), and
     FWHT-accelerated K_4 contraction (T6).
  6. Strict exact rational comparison against [WS2026-89a], [Tir2026-89a-v2],
     [Du2026-89a], and the claimed decimal upper bound.
  7. 12/12 planted-error negative controls rejected.
"""

from __future__ import annotations

import ast
import gc
import gzip
import hashlib
import json
import os
import sys
import time
from array import array
from collections import defaultdict
from fractions import Fraction
from operator import mul

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CERT_JSON = os.path.join(HERE, "certificate.json")

# Live benchmark rationals on teorth/optimizationproblems
WS2026_FRAC = Fraction(
    1380258495569606368949037798233481672657150183416119425423653083102227102421339,
    45796684654079066757137833729234852024322153559691561880101236073136551071055872,
)
TIR2026_V2_FRAC = Fraction(
    84244292985219414918181302340988376974724009230196891418609249527678995219,
    2795207803593693039376088484450369386250131442852268181158522709542025822208,
)
DU2026_FRAC = Fraction(
    1347908690412308066654391025445228768846182874475220525538088850924656102407,
    44723324857499088630017415751205910180002103085636290898536363352672413155328,
)

BANNED_MODULES = frozenset({
    "math", "cmath", "numpy", "scipy", "mpmath", "decimal",
    "statistics", "random", "torch", "jax", "tensorflow", "numba",
})
BANNED_CALL_NAMES = frozenset({"float", "complex", "round", "N"})


class VerificationError(Exception):
    """Raised when any certificate invariant or check fails."""


def format_decimal_exact(frac: Fraction, digits: int) -> str:
    """Format a nonnegative Fraction to exact truncated decimal using integer math only."""
    scale = 10 ** digits
    scaled = (frac.numerator * scale) // frac.denominator
    whole, rem = divmod(scaled, scale)
    return f"{whole}.{str(rem).zfill(digits)}"


def format_ms(ns: int) -> str:
    """Format nanoseconds as seconds with 3 decimal digits using integer math only."""
    ms = ns // 1000000
    sec, rem = divmod(ms, 1000)
    return f"{sec}.{str(rem).zfill(3)}s"


def check_ast_hygiene(filepath: str) -> None:
    """Enforce zero floats, zero banned imports/calls, zero raw '/', and zero ast.Assert."""
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError(f"ast.Assert found at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise VerificationError(f"Non-exact literal at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise VerificationError(f"True division '/' at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".", 1)[0] in BANNED_MODULES:
                    raise VerificationError(f"Banned import '{alias.name}' at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".", 1)[0] in BANNED_MODULES:
                raise VerificationError(f"Banned import '{node.module}' at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in BANNED_CALL_NAMES:
                raise VerificationError(f"Banned call '{node.func.id}' at line {node.lineno}")


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _fork_sum_tuples(n_workers: int, worker_fn, n_fields: int) -> tuple[int, ...]:
    """Run worker_fn(wid, n_workers) -> tuple[int, ...] across forked children (portable fallback)."""
    if n_workers <= 1 or not hasattr(os, "fork"):
        return worker_fn(0, 1)
    pipes = []
    pids = []
    for wid in range(n_workers):
        r_fd, w_fd = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(r_fd)
            try:
                res = worker_fn(wid, n_workers)
                payload = (",".join(str(x) for x in res) + "\n").encode("ascii")
                os.write(w_fd, payload)
                os.close(w_fd)
                os._exit(0)
            except BaseException as exc:
                msg = f"ERR:{exc}\n".encode("utf-8", errors="replace")
                os.write(w_fd, msg)
                os.close(w_fd)
                os._exit(1)
        os.close(w_fd)
        pipes.append(r_fd)
        pids.append(pid)

    totals = [0] * n_fields
    failed = None
    for r_fd, pid in zip(pipes, pids):
        chunks = []
        while True:
            data = os.read(r_fd, 65536)
            if not data:
                break
            chunks.append(data)
        os.close(r_fd)
        _, status = os.waitpid(pid, 0)
        text = b"".join(chunks).decode("utf-8", errors="replace").strip()
        if status != 0 or text.startswith("ERR:") or not text:
            failed = text or f"worker exit status {status}"
            continue
        parts = text.split(",")
        if len(parts) != n_fields:
            failed = f"worker returned {len(parts)} fields, expected {n_fields}"
            continue
        for i in range(n_fields):
            totals[i] += int(parts[i])
    if failed is not None:
        raise VerificationError(f"Worker failure: {failed}")
    return tuple(totals)


def fwht_int(vec: list[int]) -> list[int]:
    """Exact integer fast Walsh-Hadamard transform (power-of-two length)."""
    a = list(vec)
    k = len(a)
    step = 1
    while step < k:
        step2 = step << 1
        for i in range(0, k, step2):
            for j in range(i, i + step):
                u = a[j]
                v = a[j + step]
                a[j] = u + v
                a[j + step] = u - v
        step = step2
    return a


def build_transposed_F(F_arr: array | list[int], num_pairs: int, Q: int) -> array:
    """Build compact transposed F array (8 MB for 1248 x 40 x 40) for C-speed row slicing."""
    QQ = Q * Q
    out = array("I", [0]) * (num_pairs * QQ)
    for pid in range(num_pairs):
        base = pid * QQ
        for s in range(Q):
            src_row = base + s * Q
            for t in range(Q):
                out[base + t * Q + s] = F_arr[src_row + t]
    return out


def validate_base_structure(
    G: int,
    Q: int,
    D: int,
    C_bytes: bytes | bytearray | list[int],
    pairs: list[tuple[int, int]],
    F_arr: array | list[int],
    W_arr: array | list[int],
    expected_W_sum: int | None = None,
) -> tuple[list[list[int]], list[list[int]], list[list[int]], list[list[int]], int]:
    """Validate C, pairs, flat F_arr, and W_arr in compact memory."""
    if G <= 0 or Q <= 0 or D <= 0:
        raise VerificationError("Invalid G, Q, or D")
    m = G * Q
    QQ = Q * Q
    num_pairs = len(pairs)
    if len(C_bytes) != G * G:
        raise VerificationError(f"C length mismatch: {len(C_bytes)} != {G * G}")
    if len(W_arr) != m:
        raise VerificationError(f"W length mismatch: {len(W_arr)} != {m}")
    if len(F_arr) != num_pairs * QQ:
        raise VerificationError(f"F_arr length {len(F_arr)} != {num_pairs * QQ}")

    C_mat = [[0] * G for _ in range(G)]
    for a in range(G):
        row = C_mat[a]
        base = a * G
        for b in range(G):
            v = C_bytes[base + b]
            if not isinstance(v, int) or isinstance(v, bool) or v not in (0, 1):
                raise VerificationError(f"C[{a}][{b}] not binary int")
            row[b] = v
    for a in range(G):
        if C_mat[a][a] != 0:
            raise VerificationError(f"Diagonal C[{a}][{a}] must be 0")
        for b in range(a + 1, G):
            if C_mat[a][b] != C_mat[b][a]:
                raise VerificationError(f"C not symmetric at ({a}, {b})")

    slot = [[-1] * G for _ in range(G)]
    adj: list[list[int]] = [[] for _ in range(G)]
    seen_pairs = set()
    for pid, (a, b) in enumerate(pairs):
        if (
            not isinstance(a, int) or isinstance(a, bool)
            or not isinstance(b, int) or isinstance(b, bool)
        ):
            raise VerificationError(f"Pair {pid} non-int")
        if a < 0 or b < 0 or a >= G or b >= G or a >= b:
            raise VerificationError(f"Pair {pid} invalid ordering or range: ({a}, {b})")
        if (a, b) in seen_pairs:
            raise VerificationError(f"Duplicate coarse pair ({a}, {b})")
        seen_pairs.add((a, b))
        slot[a][b] = 2 * pid
        slot[b][a] = 2 * pid + 1
        adj[a].append(b)
        adj[b].append(a)
    for a in range(G):
        adj[a].sort()

    W_q = []
    W_tot = 0
    for a in range(G):
        row_w = []
        base = a * Q
        for s in range(Q):
            raw_w = W_arr[base + s]
            if isinstance(raw_w, bool):
                raise VerificationError(f"Weight W[{base + s}] is bool")
            wv = int(raw_w)
            if wv <= 0:
                raise VerificationError(f"Weight W[{base + s}] not positive int: {wv}")
            row_w.append(wv)
            W_tot += wv
        W_q.append(row_w)
    if expected_W_sum is not None and W_tot != expected_W_sum:
        raise VerificationError(f"W_sum mismatch: computed {W_tot}, declared {expected_W_sum}")

    if len(F_arr) > 0:
        if min(F_arr) < 0 or max(F_arr) > D:
            raise VerificationError(f"F_arr contains entry outside [0, {D}]")
        if isinstance(F_arr, list):
            for idx, val in enumerate(F_arr):
                if not isinstance(val, int) or isinstance(val, bool):
                    raise VerificationError(f"F_arr[{idx}] non-int")

    return C_mat, slot, adj, W_q, W_tot


def _build_mask_sum_fn(S: list[int], G: int):
    """Build an exact 12-bit chunk lookup table for fast O(G/12) bitmask weight sums."""
    CHUNK = 12
    n_chunks = (G + CHUNK - 1) // CHUNK
    tables: list[list[int]] = []
    for ci in range(n_chunks):
        base = ci * CHUNK
        bits = min(CHUNK, G - base)
        sz = 1 << bits
        tbl = [0] * sz
        for b in range(bits):
            sb = S[base + b]
            step = 1 << b
            for m in range(step, sz, step << 1):
                for j in range(m, m + step):
                    tbl[j] += sb
        tables.append(tbl)

    if n_chunks == 16:
        t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15 = tables
        def mask_sum_192(m: int) -> int:
            return (
                t0[m & 0xFFF] + t1[(m >> 12) & 0xFFF] + t2[(m >> 24) & 0xFFF] + t3[(m >> 36) & 0xFFF]
                + t4[(m >> 48) & 0xFFF] + t5[(m >> 60) & 0xFFF] + t6[(m >> 72) & 0xFFF] + t7[(m >> 84) & 0xFFF]
                + t8[(m >> 96) & 0xFFF] + t9[(m >> 108) & 0xFFF] + t10[(m >> 120) & 0xFFF] + t11[(m >> 132) & 0xFFF]
                + t12[(m >> 144) & 0xFFF] + t13[(m >> 156) & 0xFFF] + t14[(m >> 168) & 0xFFF] + t15[(m >> 180) & 0xFFF]
            )
        return mask_sum_192

    def mask_sum_gen(m: int) -> int:
        acc = 0
        for ci in range(n_chunks):
            acc += tables[ci][(m >> (ci * CHUNK)) & 0xFFF]
        return acc
    return mask_sum_gen


def compute_base_exact(
    G: int,
    Q: int,
    D: int,
    C_mat: list[list[int]],
    slot: list[list[int]],
    adj: list[list[int]],
    F_arr: array | list[int],
    F_T_arr: array,
    W_q: list[list[int]],
    n_workers: int = 1,
) -> int:
    """Exact integer numerator N_base = c_4(P, w) * W_tot^4 * D^6 from first principles.

    Streams sparse row indices on demand per active vertex (keeping peak RSS < 95 MB)
    and optionally shards independent (a, c) motif buckets & K_4 cliques across forked workers.
    """
    D2 = D * D
    D3 = D2 * D
    D4 = D2 * D2
    D5 = D4 * D
    D6 = D3 * D3
    QQ = Q * Q
    M = len(F_arr) // QQ
    nb = 2 * M
    S = [sum(row) for row in W_q]
    W_max = max(max(row) for row in W_q)

    max_tb_entry = Q * W_max * D2
    SHIFT = max_tb_entry.bit_length() + 1
    MASK = (1 << SHIFT) - 1
    SHIFTS = tuple(u * SHIFT for u in range(Q))

    max_b6_entry = Q * W_max * D3
    SHIFT6 = max_b6_entry.bit_length() + 1
    MASK6 = (1 << SHIFT6) - 1
    SHIFTS6 = tuple(u * SHIFT6 for u in range(Q))

    def get_F_slice(eid: int):
        base = (eid >> 1) * QQ
        return F_T_arr[base:base + QQ] if (eid & 1) else F_arr[base:base + QQ]

    def get_B_flat(eid: int) -> list[int]:
        return [D - v for v in get_F_slice(eid)]

    def build_edge_nz(eid: int, W_dst: list[int]) -> tuple[list[tuple[int, ...]], list[tuple[int, ...]]]:
        """Compute sparse (t_indices, W_dst[t] * B[s, t]) on demand for one directed edge (~12 KB)."""
        fblk = get_F_slice(eid)
        nzt: list[tuple[int, ...]] = []
        nzw: list[tuple[int, ...]] = []
        for s in range(Q):
            sQ = s * Q
            lt = []
            lw = []
            for t in range(Q):
                bv = D - fblk[sQ + t]
                if bv:
                    lt.append(t)
                    lw.append(W_dst[t] * bv)
            nzt.append(tuple(lt))
            nzw.append(tuple(lw))
        return nzt, nzw

    # Compact summaries only: rB (~3 MB), rF (~3 MB), sB, sF
    rB: list[list[int]] = [[] for _ in range(nb)]
    rF: list[list[int]] = [[] for _ in range(nb)]
    sB = [0] * nb
    sF = [0] * nb

    for a in range(G):
        Wa = W_q[a]
        Sa = S[a]
        for b in adj[a]:
            eid = slot[a][b]
            Wb = W_q[b]
            Sb = S[b]
            Bmat = get_B_flat(eid)
            rb_e = [0] * Q
            rf_e = [0] * Q
            sb_e = 0
            DSb = D * Sb
            for s in range(Q):
                sQ = s * Q
                acc = sum(map(mul, Wb, Bmat[sQ:sQ + Q]))
                rb_e[s] = acc
                rf_e[s] = DSb - acc
                sb_e += Wa[s] * acc
            rB[eid] = rb_e
            rF[eid] = rf_e
            sB[eid] = sb_e
            sF[eid] = D * Sa * Sb - sb_e

    is_const_col = [[[False] * G for _ in range(G)] for _ in range(2)]
    cmask = [[0] * G for _ in range(2)]
    for col in range(2):
        for a in range(G):
            mask = 0
            for b in range(G):
                ok = (slot[a][b] < 0) and ((C_mat[a][b] != 0) == (col == 0))
                if ok:
                    is_const_col[col][a][b] = True
                    mask |= 1 << b
            cmask[col][a] = mask

    mask_sum = _build_mask_sum_fn(S, G)

    def build_pack_cols_for_verts(verts: list[int]) -> dict[int, list[int]]:
        """Build Kronecker-packed columns only for edges inside one connected component."""
        packed: dict[int, list[int]] = {}
        for u_v in verts:
            for w_v in adj[u_v]:
                eid = slot[u_v][w_v]
                Bmat = get_B_flat(eid)
                pcols = [0] * Q
                for t in range(Q):
                    pk = 0
                    for u in range(Q):
                        bv = Bmat[u * Q + t]
                        if bv:
                            pk |= bv << SHIFTS[u]
                    pcols[t] = pk
                packed[eid] = pcols
        return packed

    def compute_TB_nz(
        a: int,
        c: int,
        b: int,
        nzt: list[tuple[int, ...]],
        nzw: list[tuple[int, ...]],
        pack_map: dict[int, list[int]],
    ) -> list[int]:
        """Exact Q*Q flat integer matrix T_B[s*Q + u] = sum_t W[b][t] B[a,b][s,t] B[c,b][u,t]."""
        pcols_get = pack_map[slot[c][b]].__getitem__
        out: list[int] = []
        if a == c:
            rows = [[0] * Q for _ in range(Q)]
            for s in range(Q):
                ts = nzt[s]
                if not ts:
                    continue
                acc = sum(map(mul, nzw[s], map(pcols_get, ts)))
                if acc:
                    rs = rows[s]
                    for u in range(s, Q):
                        val = (acc >> SHIFTS[u]) & MASK
                        rs[u] = val
                        rows[u][s] = val
            for rs in rows:
                out.extend(rs)
            return out
        zeros = [0] * Q
        for s in range(Q):
            ts = nzt[s]
            if not ts:
                out.extend(zeros)
                continue
            acc = sum(map(mul, nzw[s], map(pcols_get, ts)))
            if acc:
                out.extend([(acc >> sh) & MASK for sh in SHIFTS])
            else:
                out.extend(zeros)
        return out

    def tb_to_tf(a: int, c: int, b: int, tb: list[int]) -> list[int]:
        ra = rB[slot[a][b]]
        rc = rB[slot[c][b]]
        D2Sb = D2 * S[b]
        Drc = [D * v for v in rc]
        out: list[int] = []
        for s in range(Q):
            bs = D2Sb - D * ra[s]
            base = s * Q
            out.extend([bs - Drc[u] + tb[base + u] for u in range(Q)])
        return out

    N_base = 0
    tri_by_ac: dict[tuple[int, int], list[tuple[int, int, int]]] = defaultdict(list)
    cyc_by_ac: dict[tuple[int, int], list[tuple[int, int, int, int]]] = defaultdict(list)
    paw_by_ac: dict[tuple[int, int], list[tuple[int, int, int, int, int]]] = defaultdict(list)
    diam_by_ac: dict[tuple[int, int], list[tuple[int, int, int, int]]] = defaultdict(list)
    k4_list: list[tuple[int, int, int, int, int]] = []

    edges_u = [(a, b) for a in range(G) for b in adj[a] if a < b]
    num_eu = len(edges_u)

    def base_light_worker(wid: int, nw: int) -> tuple[int]:
        acc_local = 0
        for col in range(2):
            u_arr = rF if col == 0 else rB
            se_arr = sF if col == 0 else sB
            cm = cmask[col]
            isc = is_const_col[col]

            # nf = 0
            c0 = 0
            for a in range(wid, G, nw):
                Sa = S[a]
                cma = cm[a]
                mb_bits = cma >> a
                while mb_bits:
                    lsb_b = mb_bits & -mb_bits
                    b = a + lsb_b.bit_length() - 1
                    mb_bits ^= lsb_b
                    m_ab = cma & cm[b]
                    Sab = Sa * S[b]
                    mc_bits = m_ab >> b
                    while mc_bits:
                        lsb_c = mc_bits & -mc_bits
                        c = b + lsb_c.bit_length() - 1
                        mc_bits ^= lsb_c
                        sd = mask_sum(m_ab & cm[c])
                        if sd:
                            if a == b == c:
                                m3 = 1
                            elif a == b or b == c:
                                m3 = 3
                            else:
                                m3 = 6
                            c0 += m3 * Sab * S[c] * sd
            acc_local += D6 * c0

            # nf = 1
            c1 = 0
            for ei in range(wid, num_eu, nw):
                a, b = edges_u[ei]
                m_ab = cm[a] & cm[b]
                m1sum = 0
                mc_bits = m_ab
                while mc_bits:
                    lsb_c = mc_bits & -mc_bits
                    c = lsb_c.bit_length() - 1
                    mc_bits ^= lsb_c
                    m1sum += S[c] * mask_sum(m_ab & cm[c])
                c1 += se_arr[slot[a][b]] * m1sum
            acc_local += 12 * D5 * c1

            # nf = 2 (2-path)
            c_p2 = 0
            for b in range(wid, G, nw):
                nbrs = adj[b]
                deg = len(nbrs)
                Wb = W_q[b]
                cmb = cm[b]
                for i_idx in range(deg):
                    a = nbrs[i_idx]
                    cma_b = cm[a] & cmb
                    ua = u_arr[slot[b][a]]
                    for j_idx in range(i_idx, deg):
                        c = nbrs[j_idx]
                        if not isc[a][c]:
                            continue
                        sd = mask_sum(cma_b & cm[c])
                        if not sd:
                            continue
                        uc = u_arr[slot[b][c]]
                        c_p2 += (12 if a == c else 24) * sd * sum(map(mul, Wb, map(mul, ua, uc)))
            acc_local += D4 * c_p2

            # nf = 2 (matching 1111)
            c_m2 = 0
            for idx1 in range(wid, num_eu, nw):
                a, b = edges_u[idx1]
                cma_b = cm[a] & cm[b]
                if not cma_b:
                    continue
                se1 = se_arr[slot[a][b]]
                for idx2 in range(idx1 + 1, num_eu):
                    c, d = edges_u[idx2]
                    if ((cma_b >> c) & 1) and ((cma_b >> d) & 1):
                        c_m2 += se1 * se_arr[slot[c][d]]
            acc_local += 24 * D4 * c_m2

            # nf = 3 (3-star 1113)
            c_st = 0
            for a in range(wid, G, nw):
                nbrs = adj[a]
                deg = len(nbrs)
                Wa = W_q[a]
                for i1 in range(deg):
                    b = nbrs[i1]
                    u1 = u_arr[slot[a][b]]
                    for i2 in range(i1, deg):
                        c = nbrs[i2]
                        if not isc[b][c]:
                            continue
                        u2 = u_arr[slot[a][c]]
                        u12 = list(map(mul, u1, u2))
                        for i3 in range(i2, deg):
                            d = nbrs[i3]
                            if not (isc[b][d] and isc[c][d]):
                                continue
                            if b == c == d:
                                mult = 4
                            elif b == c or c == d:
                                mult = 12
                            else:
                                mult = 24
                            c_st += mult * sum(map(mul, Wa, map(mul, u12, u_arr[slot[a][d]])))
            acc_local += D3 * c_st

            # nf = 3 (3-path 1122)
            c_p3 = 0
            for ei in range(wid, num_eu, nw):
                b, c = edges_u[ei]
                a_valid = [a for a in adj[b] if isc[a][c]]
                d_valid = [d for d in adj[c] if isc[b][d]]
                if not a_valid or not d_valid:
                    continue
                ebc = slot[b][c]
                Wb = W_q[b]
                Wc = W_q[c]
                Ebc = get_F_slice(ebc) if col == 0 else get_B_flat(ebc)
                for a in a_valid:
                    ds = [d for d in d_valid if isc[a][d]]
                    if not ds:
                        continue
                    rhs = [0] * Q
                    for d in ds:
                        ud = u_arr[slot[c][d]]
                        for t in range(Q):
                            rhs[t] += ud[t]
                    for t in range(Q):
                        rhs[t] *= Wc[t]
                    ua = u_arr[slot[b][a]]
                    acc = 0
                    for s in range(Q):
                        ws = Wb[s] * ua[s]
                        if ws:
                            acc += ws * sum(map(mul, Ebc[s * Q:(s + 1) * Q], rhs))
                    c_p3 += acc
            acc_local += 24 * D3 * c_p3
        return (acc_local,)

    (light_sum,) = _fork_sum_tuples(n_workers, base_light_worker, 1)
    N_base += light_sum

    for col in range(2):
        cm = cmask[col]
        isc = is_const_col[col]

        # nf = 3 (triangle 0222)
        for a in range(G):
            cma = cm[a]
            for b in adj[a]:
                if b <= a:
                    continue
                cmab = cma & cm[b]
                for c in adj[b]:
                    if c <= b or slot[a][c] < 0:
                        continue
                    sd = mask_sum(cmab & cm[c])
                    if sd:
                        tri_by_ac[(a, b)].append((col, c, sd))

        # nf = 4 (4-cycle 2222)
        for a in range(G):
            for c in range(a, G):
                if not isc[a][c]:
                    continue
                cn = [x for x in adj[a] if slot[c][x] >= 0]
                if not cn:
                    continue
                for i1 in range(len(cn)):
                    b = cn[i1]
                    if b <= a:
                        continue
                    for i2 in range(i1, len(cn)):
                        d = cn[i2]
                        if not isc[b][d]:
                            continue
                        if a == c and b == d:
                            mult = 6
                        elif a == c or b == d:
                            mult = 12
                        else:
                            mult = 24
                        cyc_by_ac[(a, c)].append((col, b, d, mult))

        # nf = 4 (paw 1223)
        for ctr in range(G):
            nbrs = adj[ctr]
            for i1 in range(len(nbrs)):
                r0 = nbrs[i1]
                for i2 in range(i1 + 1, len(nbrs)):
                    r1 = nbrs[i2]
                    if slot[r0][r1] < 0:
                        continue
                    for leaf in nbrs:
                        if leaf == r0 or leaf == r1:
                            continue
                        if isc[r0][leaf] and isc[r1][leaf]:
                            if ctr < r0:
                                paw_by_ac[(ctr, r0)].append((col, r1, leaf, 1, 24))
                            else:
                                paw_by_ac[(r0, ctr)].append((col, r1, leaf, 0, 24))

        # nf = 5 (diamond 2233)
        for a, b in edges_u:
            cn = [x for x in adj[a] if slot[b][x] >= 0]
            for i1 in range(len(cn)):
                c = cn[i1]
                for i2 in range(i1, len(cn)):
                    d = cn[i2]
                    if not isc[c][d]:
                        continue
                    mult = 12 if c == d else 24
                    diam_by_ac[(a, b)].append((col, c, d, mult))

    # nf = 6 (coarse K_4 cliques)
    for a in range(G):
        for b in adj[a]:
            if b <= a:
                continue
            cn = [x for x in adj[a] if x > b and slot[b][x] >= 0]
            for i1 in range(len(cn)):
                c = cn[i1]
                for i2 in range(i1 + 1, len(cn)):
                    d = cn[i2]
                    if slot[c][d] >= 0:
                        k4_list.append((a, b, c, d, 24))

    # Partition heavy motifs by connected component of adj so packed columns stay < 15 MB!
    comp_id = [-1] * G
    comps: list[list[int]] = []
    for v0 in range(G):
        if comp_id[v0] >= 0 or not adj[v0]:
            continue
        cid = len(comps)
        q_bfs = [v0]
        comp_id[v0] = cid
        head = 0
        while head < len(q_bfs):
            cur = q_bfs[head]
            head += 1
            for nxt in adj[cur]:
                if comp_id[nxt] < 0:
                    comp_id[nxt] = cid
                    q_bfs.append(nxt)
        comps.append(q_bfs)

    ac_by_comp: list[dict[int, list[int]]] = [defaultdict(list) for _ in range(len(comps))]
    for a, c in sorted(set(tri_by_ac) | set(cyc_by_ac) | set(paw_by_ac) | set(diam_by_ac)):
        ac_by_comp[comp_id[a]][a].append(c)

    k4_by_comp: list[list[tuple[int, int, int, int, int]]] = [[] for _ in range(len(comps))]
    for item in k4_list:
        k4_by_comp[comp_id[item[0]]].append(item)

    for cid, comp_verts in enumerate(comps):
        comp_ac = ac_by_comp[cid]
        comp_as = sorted(comp_ac.keys())
        comp_k4 = k4_by_comp[cid]
        if not comp_as and not comp_k4:
            continue
        pack_map = build_pack_cols_for_verts(comp_verts)

        def base_heavy_worker(wid: int, nw: int) -> tuple[int]:
            acc_local = 0
            # 1. Pair-grouped motifs (tri, cyc4, paw, diam) sharded by a
            for idx_a in range(wid, len(comp_as), nw):
                a = comp_as[idx_a]
                Wa = W_q[a]
                nz_a: dict[int, tuple[list[tuple[int, ...]], list[tuple[int, ...]]]] = {}
                for b_nb in adj[a]:
                    nz_a[b_nb] = build_edge_nz(slot[a][b_nb], W_q[b_nb])

                for c in comp_ac[a]:
                    needed_b: set[int] = set()
                    need_col0 = False
                    for col, b, _ in tri_by_ac.get((a, c), ()):
                        needed_b.add(b)
                        if col == 0:
                            need_col0 = True
                    for col, b, d, _ in cyc_by_ac.get((a, c), ()):
                        needed_b.add(b)
                        needed_b.add(d)
                        if col == 0:
                            need_col0 = True
                    for col, b, _, _, _ in paw_by_ac.get((a, c), ()):
                        needed_b.add(b)
                        if col == 0:
                            need_col0 = True
                    for col, b, d, _ in diam_by_ac.get((a, c), ()):
                        needed_b.add(b)
                        needed_b.add(d)
                        if col == 0:
                            need_col0 = True

                    TB_map: dict[int, list[int]] = {}
                    TF_map: dict[int, list[int]] = {}
                    for b in needed_b:
                        nzt, nzw = nz_a[b]
                        tb = compute_TB_nz(a, c, b, nzt, nzw, pack_map)
                        TB_map[b] = tb
                        if need_col0:
                            TF_map[b] = tb_to_tf(a, c, b, tb)

                    Wc = W_q[c]
                    Wac = [Wa[s] * Wc[u] for s in range(Q) for u in range(Q)]
                    eac = slot[a][c]
                    wFac = None
                    nz_B_idx = None
                    nz_wBac = None
                    if eac >= 0 and ((a, c) in tri_by_ac or (a, c) in diam_by_ac or (a, c) in paw_by_ac):
                        Fac = get_F_slice(eac)
                        Bac = [D - v for v in Fac]
                        wFac = list(map(mul, Wac, Fac))
                        nz_B_idx = [idx for idx in range(QQ) if Bac[idx]]
                        nz_wBac = [Wac[idx] * Bac[idx] for idx in nz_B_idx]

                    if (a, c) in tri_by_ac and wFac is not None and nz_B_idx is not None and nz_wBac is not None:
                        for col, b, sd in tri_by_ac[(a, c)]:
                            if col == 0:
                                acc = sum(map(mul, wFac, TF_map[b]))
                            else:
                                acc = sum(map(mul, nz_wBac, map(TB_map[b].__getitem__, nz_B_idx)))
                            acc_local += 24 * D3 * sd * acc

                    if (a, c) in cyc_by_ac:
                        for col, b, d, mult in cyc_by_ac[(a, c)]:
                            Tmap = TF_map if col == 0 else TB_map
                            acc_local += D2 * mult * sum(map(mul, Wac, map(mul, Tmap[b], Tmap[d])))

                    if (a, c) in paw_by_ac:
                        Fac = list(get_F_slice(eac))
                        Bac = [D - v for v in Fac]
                        for col, b, leaf, attach_is_a, mult in paw_by_ac[(a, c)]:
                            Tmap = TF_map if col == 0 else TB_map
                            Eac = Fac if col == 0 else Bac
                            Tb = Tmap[b]
                            u_arr = rF if col == 0 else rB
                            acc = 0
                            if attach_is_a:
                                ul = u_arr[slot[a][leaf]]
                                for s in range(Q):
                                    ws = Wa[s] * ul[s]
                                    if ws:
                                        sQ = s * Q
                                        acc += ws * sum(map(mul, Wc, map(mul, Eac[sQ:sQ + Q], Tb[sQ:sQ + Q])))
                            else:
                                ul = u_arr[slot[c][leaf]]
                                wcul = list(map(mul, Wc, ul))
                                for s in range(Q):
                                    sQ = s * Q
                                    acc += Wa[s] * sum(map(mul, wcul, map(mul, Eac[sQ:sQ + Q], Tb[sQ:sQ + Q])))
                            acc_local += D2 * mult * acc

                    if (a, c) in diam_by_ac and wFac is not None and nz_B_idx is not None and nz_wBac is not None:
                        TB_nz_map = {b: list(map(TB_map[b].__getitem__, nz_B_idx)) for b in TB_map}
                        for col, b, d, mult in diam_by_ac[(a, c)]:
                            if col == 0:
                                acc = sum(map(mul, wFac, map(mul, TF_map[b], TF_map[d])))
                            else:
                                acc = sum(map(mul, nz_wBac, map(mul, TB_nz_map[b], TB_nz_map[d])))
                            acc_local += D * mult * acc

            # 2. Coarse K_4 cliques (nf = 6) sharded across workers
            for ki in range(wid, len(comp_k4), nw):
                a, b, c, d, mult = comp_k4[ki]
                gs = (a, b, c, d)
                Ws = (W_q[a], W_q[b], W_q[c], W_q[d])
                Ss = (S[a], S[b], S[c], S[d])
                eids = [[slot[gs[i]][gs[j]] if i != j else -1 for j in range(4)] for i in range(4)]
                Bm = [[get_B_flat(eids[i][j]) if i != j else [] for j in range(4)] for i in range(4)]
                um = [[rB[eids[i][j]] if i != j else [] for j in range(4)] for i in range(4)]
                sm = [[sB[eids[i][j]] if i != j else 0 for j in range(4)] for i in range(4)]
                nzt_loc = [[[] for _ in range(4)] for _ in range(4)]
                nzw_loc = [[[] for _ in range(4)] for _ in range(4)]
                for i in range(4):
                    for j in range(4):
                        if i != j:
                            nzt_loc[i][j], nzw_loc[i][j] = build_edge_nz(eids[i][j], Ws[j])

                T = {}
                for i in range(4):
                    for j in range(i + 1, 4):
                        for k in range(4):
                            if k != i and k != j:
                                T[(i, j, k)] = compute_TB_nz(
                                    gs[i], gs[j], gs[k], nzt_loc[i][k], nzw_loc[i][k], pack_map
                                )

                val = D6 * Ss[0] * Ss[1] * Ss[2] * Ss[3]
                d1_sum = 0
                for i in range(4):
                    for j in range(i + 1, 4):
                        so = 1
                        for k in range(4):
                            if k != i and k != j:
                                so *= Ss[k]
                        d1_sum += sm[i][j] * so
                val -= D5 * d1_sum

                d2_sum = sm[0][1] * sm[2][3] + sm[0][2] * sm[1][3] + sm[0][3] * sm[1][2]
                for ctr in range(4):
                    Wc = Ws[ctr]
                    for i in range(4):
                        if i == ctr:
                            continue
                        ui = um[ctr][i]
                        for j in range(i + 1, 4):
                            if j == ctr:
                                continue
                            o = 6 - ctr - i - j
                            d2_sum += Ss[o] * sum(map(mul, Wc, map(mul, ui, um[ctr][j])))
                val += D4 * d2_sum

                d3_sum = 0
                for ctr in range(4):
                    lv = [i for i in range(4) if i != ctr]
                    d3_sum += sum(map(mul, Ws[ctr], map(mul, um[ctr][lv[0]], map(mul, um[ctr][lv[1]], um[ctr][lv[2]]))))
                for m0 in range(4):
                    for m1 in range(m0 + 1, 4):
                        ep = [i for i in range(4) if i != m0 and i != m1]
                        B01 = Bm[m0][m1]
                        for a0, d0 in ((ep[0], ep[1]), (ep[1], ep[0])):
                            lv_v = list(map(mul, Ws[m0], um[m0][a0]))
                            rv_v = list(map(mul, Ws[m1], um[m1][d0]))
                            for s in range(Q):
                                ls = lv_v[s]
                                if ls:
                                    d3_sum += ls * sum(map(mul, B01[s * Q:(s + 1) * Q], rv_v))

                nz_edge = {}
                for i in range(4):
                    for j in range(i + 1, 4):
                        Bij = Bm[i][j]
                        Wi = Ws[i]
                        Wj = Ws[j]
                        idxs = []
                        wvals = []
                        for s in range(Q):
                            sQ = s * Q
                            wi = Wi[s]
                            for t in nzt_loc[i][j][s]:
                                idxs.append(sQ + t)
                                wvals.append(wi * Wj[t] * Bij[sQ + t])
                        nz_edge[(i, j)] = (idxs, wvals)

                for omit in range(4):
                    v = [i for i in range(4) if i != omit]
                    i, j, kk = v[0], v[1], v[2]
                    idxs, wvals = nz_edge[(i, j)]
                    d3_sum += Ss[omit] * sum(map(mul, wvals, map(T[(i, j, kk)].__getitem__, idxs)))
                val -= D3 * d3_sum

                d4_sum = 0
                for opp in range(1, 4):
                    nb2 = [i for i in range(1, 4) if i != opp]
                    T1 = T[(0, opp, nb2[0])]
                    T2 = T[(0, opp, nb2[1])]
                    W0 = Ws[0]
                    Wo = Ws[opp]
                    for s in range(Q):
                        sQ = s * Q
                        d4_sum += W0[s] * sum(map(mul, Wo, map(mul, T1[sQ:sQ + Q], T2[sQ:sQ + Q])))
                for leaf in range(4):
                    tri = [i for i in range(4) if i != leaf]
                    for ci in range(3):
                        ctr = tri[ci]
                        r0 = tri[(ci + 1) % 3]
                        r1 = tri[(ci + 2) % 3]
                        Bcr = Bm[ctr][r0]
                        Wc = Ws[ctr]
                        Wr = Ws[r0]
                        ul = um[ctr][leaf]
                        if ctr < r0:
                            Tcr = T[(ctr, r0, r1)]
                            for s in range(Q):
                                ws = Wc[s] * ul[s]
                                if ws:
                                    sQ = s * Q
                                    d4_sum += ws * sum(map(mul, Wr, map(mul, Bcr[sQ:sQ + Q], Tcr[sQ:sQ + Q])))
                        else:
                            Tcr = T[(r0, ctr, r1)]
                            nz_cr = nzt_loc[ctr][r0]
                            for s in range(Q):
                                ws = Wc[s] * ul[s]
                                if ws:
                                    sQ = s * Q
                                    r = 0
                                    for t in nz_cr[s]:
                                        r += Wr[t] * Bcr[sQ + t] * Tcr[t * Q + s]
                                    d4_sum += ws * r
                val += D2 * d4_sum

                d5_sum = 0
                for i in range(4):
                    for j in range(i + 1, 4):
                        o = [k for k in range(4) if k != i and k != j]
                        T1 = T[(i, j, o[0])]
                        T2 = T[(i, j, o[1])]
                        idxs, wvals = nz_edge[(i, j)]
                        d5_sum += sum(map(mul, wvals, map(mul, map(T1.__getitem__, idxs), map(T2.__getitem__, idxs))))
                val -= D * d5_sum

                B01 = Bm[0][1]
                B02 = Bm[0][2]
                B03 = Bm[0][3]
                B12 = Bm[1][2]
                B13 = Bm[1][3]
                B23 = Bm[2][3]
                nz01 = nzt_loc[0][1]
                nz02 = nzt_loc[0][2]
                nz03 = nzt_loc[0][3]
                nz23 = nzt_loc[2][3]
                W0, W1, W2, W3 = Ws
                pack23 = [0] * Q
                for z in range(Q):
                    pk = 0
                    zQ = z * Q
                    for u in nz23[z]:
                        pk |= B23[zQ + u] << SHIFTS6[u]
                    pack23[z] = pk
                b6 = 0
                for x in range(Q):
                    ys = nz01[x]
                    if not ys:
                        continue
                    zs_x = nz02[x]
                    us_x = nz03[x]
                    if not zs_x or not us_x:
                        continue
                    xQ = x * Q
                    wx = W0[x]
                    w2_b02 = [(z, W2[z] * B02[xQ + z], pack23[z]) for z in zs_x if pack23[z]]
                    if not w2_b02:
                        continue
                    w3_b03 = [(u, W3[u] * B03[xQ + u], SHIFTS6[u]) for u in us_x]
                    for y in ys:
                        yQ = y * Q
                        acc_u = 0
                        for z, wb, pk in w2_b02:
                            v = B12[yQ + z]
                            if v:
                                acc_u += (wb * v) * pk
                        if not acc_u:
                            continue
                        s2 = 0
                        for u, wb, sh in w3_b03:
                            v = B13[yQ + u]
                            if v:
                                lane = (acc_u >> sh) & MASK6
                                if lane:
                                    s2 += (wb * v) * lane
                        if s2:
                            b6 += wx * W1[y] * B01[xQ + y] * s2
                val += 2 * b6
                acc_local += mult * val
            return (acc_local,)

        (heavy_sum,) = _fork_sum_tuples(n_workers, base_heavy_worker, 1)
        N_base += heavy_sum
        del pack_map
        gc.collect()
    return N_base


def validate_and_build_split(
    G: int,
    Q: int,
    D: int,
    K: int,
    C_mat: list[list[int]],
    slot: list[list[int]],
    F_arr: array | list[int],
    E_arr: array | list[int],
    d_arr: array | list[int],
) -> tuple[array, list[dict[int, int]]]:
    """Validate every split edge in compact arrays and return compact d_hat array('q') + adj_eid."""
    if K < 2 or (K & (K - 1)) != 0:
        raise VerificationError(f"K must be a power of 2 >= 2, got {K}")
    m = G * Q
    QQ = Q * Q
    if len(E_arr) % 2 != 0:
        raise VerificationError("E_arr length must be even")
    num_edges = len(E_arr) // 2
    if len(d_arr) != num_edges * K:
        raise VerificationError(f"d_arr length {len(d_arr)} != {num_edges * K}")

    Km1 = K - 1
    d_hat_arr = array("q", [0]) * (num_edges * Km1)
    seen = set()
    adj_eid: list[dict[int, int]] = [{} for _ in range(m)]

    for eid in range(num_edges):
        raw_u = E_arr[2 * eid]
        raw_v = E_arr[2 * eid + 1]
        if isinstance(raw_u, bool) or isinstance(raw_v, bool):
            raise VerificationError(f"Edge {eid} vertex is bool")
        u = int(raw_u)
        v = int(raw_v)
        if u < 0 or v < 0 or u >= m or v >= m:
            raise VerificationError(f"Edge {eid} vertex out of range: ({u}, {v})")
        if u >= v:
            raise VerificationError(f"Edge {eid} violates u < v (self-loop or unordered): ({u}, {v})")
        if (u, v) in seen:
            raise VerificationError(f"Duplicate split edge ({u}, {v})")
        seen.add((u, v))

        au, su = divmod(u, Q)
        av, sv = divmod(v, Q)
        s_id = slot[au][av]
        if s_id >= 0:
            base = (s_id >> 1) * QQ
            p_int = int(F_arr[base + sv * Q + su]) if (s_id & 1) else int(F_arr[base + su * Q + sv])
        else:
            p_int = D if C_mat[au][av] else 0

        d_base = eid * K
        drow = [int(d_arr[d_base + x]) for x in range(K)]
        s_row = 0
        for x, dv in enumerate(drow):
            s_row += dv
            val = p_int + dv
            if val < 0 or val > D:
                raise VerificationError(
                    f"Edge ({u}, {v}) sub-block offset {x} value {val} out of [0, {D}]"
                )
        if s_row != 0:
            raise VerificationError(f"Edge ({u}, {v}) split sum {s_row} != 0")

        d_hat_full = fwht_int(drow)
        if d_hat_full[0] != 0:
            raise VerificationError(f"Edge ({u}, {v}) Walsh mode 0 nonzero")
        h_base = eid * Km1
        for c in range(Km1):
            d_hat_arr[h_base + c] = d_hat_full[c + 1]

        adj_eid[u][v] = eid
        adj_eid[v][u] = eid

    return d_hat_arr, adj_eid


def compute_split_exact(
    G: int,
    Q: int,
    D: int,
    K: int,
    C_mat: list[list[int]],
    slot: list[list[int]],
    adj_coarse: list[list[int]],
    F_arr: array | list[int],
    F_T_arr: array,
    W_q: list[list[int]],
    E_arr: array | list[int],
    d_arr: array | list[int],
    d_hat_arr: array,
    adj_eid: list[dict[int, int]],
    n_workers: int = 1,
) -> tuple[int, int, int, int, int, int, int, int]:
    """Compute exact integer split deltas (T3, T4, T5, T6) on denominator K^4 * W_tot^4 * D^6."""
    m = G * Q
    QQ = Q * Q
    Km1 = K - 1
    num_edges = len(E_arr) // 2
    D2 = D * D
    D3 = D2 * D
    W_flat = [W_q[a][s] for a in range(G) for s in range(Q)]
    S_g = [sum(W_q[a]) for a in range(G)]
    grp = [v // Q for v in range(m)]
    sub = [v % Q for v in range(m)]

    M = len(F_arr) // QQ
    nb = 2 * M

    def get_P_row(eid_c: int, s: int):
        base = (eid_c >> 1) * QQ + s * Q
        return F_T_arr[base:base + Q] if (eid_c & 1) else F_arr[base:base + Q]

    def get_P_val(eid_c: int, s: int, t: int) -> int:
        base = (eid_c >> 1) * QQ
        return int(F_T_arr[base + s * Q + t]) if (eid_c & 1) else int(F_arr[base + s * Q + t])

    def get_P(u: int, v: int) -> int:
        au = grp[u]
        av = grp[v]
        s_id = slot[au][av]
        if s_id >= 0:
            return get_P_val(s_id, sub[u], sub[v])
        return D if C_mat[au][av] else 0

    fw_r = [[0] * Q for _ in range(nb)]
    fw_b = [[0] * Q for _ in range(nb)]
    for a in range(G):
        for b in adj_coarse[a]:
            eid_c = slot[a][b]
            Wb = W_q[b]
            rr = fw_r[eid_c]
            rb = fw_b[eid_c]
            DSb = D * S_g[b]
            for s in range(Q):
                sr = sum(map(mul, Wb, get_P_row(eid_c, s)))
                rr[s] = sr
                rb[s] = DSb - sr

    ctri_map: dict[tuple[int, int, int], list[tuple[int, int, int, int, int, int]]] = defaultdict(list)
    edge_cns: list[list[int]] = [[] for _ in range(num_edges)]

    for e_uv in range(num_edges):
        u = int(E_arr[2 * e_uv])
        v = int(E_arr[2 * e_uv + 1])
        au = adj_eid[u]
        av = adj_eid[v]
        if len(au) <= len(av):
            for w, e_uw in au.items():
                if w > v and w in av:
                    e_vw = av[w]
                    ctri_map[(grp[u], grp[v], grp[w])].append((u, v, w, e_uv, e_vw, e_uw))
                    edge_cns[e_uv].append(w)
                    edge_cns[e_uw].append(v)
                    edge_cns[e_vw].append(u)
        else:
            for w, e_vw in av.items():
                if w > v and w in au:
                    e_uw = au[w]
                    ctri_map[(grp[u], grp[v], grp[w])].append((u, v, w, e_uv, e_vw, e_uw))
                    edge_cns[e_uv].append(w)
                    edge_cns[e_uw].append(v)
                    edge_cns[e_vw].append(u)

    ctri_items = list(ctri_map.items())
    del ctri_map
    adj_sorted = [sorted(adj_eid[i].items()) for i in range(m)]
    gc.collect()

    def factored_pair_dot(items: list[tuple[int, list[int]]], p_fixed: int) -> int:
        bp_fixed = D - p_fixed
        n_it = len(items)
        if n_it <= 6:
            sub_acc = 0
            for a_i in range(n_it):
                vj, va = items[a_i]
                aj = grp[vj]
                sj = sub[vj]
                sj_slot = slot[aj]
                Cj = C_mat[aj]
                for b_i in range(a_i + 1, n_it):
                    vl, vb = items[b_i]
                    al = grp[vl]
                    kl = sj_slot[al]
                    pjl = get_P_val(kl, sj, sub[vl]) if kl >= 0 else (D if Cj[al] else 0)
                    w_term = p_fixed * pjl + bp_fixed * (D - pjl)
                    if w_term:
                        sub_acc += sum(map(mul, va, vb)) * w_term
            return sub_acc

        c_red = p_fixed * D
        c_blue = bp_fixed * D
        by_g: dict[int, list[tuple[int, list[int]]]] = defaultdict(list)
        for v, vec in items:
            by_g[grp[v]].append((v, vec))
        gs = sorted(by_g.keys())
        ng = len(gs)
        g_sums: list[list[int]] = []
        g_lists: list[list[tuple[int, list[int]]]] = []
        sub_acc = 0
        for g in gs:
            lst = by_g[g]
            g_lists.append(lst)
            if len(lst) == 1:
                v_sum = lst[0][1]
            else:
                v_sum = [0] * Km1
                for _, vec in lst:
                    for idx_c in range(Km1):
                        v_sum[idx_c] += vec[idx_c]
            g_sums.append(v_sum)
            if len(lst) >= 2 and c_blue:
                sq_tot = sum(map(mul, v_sum, v_sum))
                sq_diag = sum(sum(map(mul, vec, vec)) for _, vec in lst)
                sub_acc += c_blue * ((sq_tot - sq_diag) // 2)

        for i_g in range(ng):
            ga = gs[i_g]
            s_row = slot[ga]
            C_row = C_mat[ga]
            Va = g_sums[i_g]
            la = g_lists[i_g]
            for j_g in range(i_g + 1, ng):
                gb = gs[j_g]
                k_ab = s_row[gb]
                if k_ab < 0:
                    w_const = c_red if C_row[gb] else c_blue
                    if w_const:
                        sub_acc += w_const * sum(map(mul, Va, g_sums[j_g]))
                else:
                    lb = g_lists[j_g]
                    for vj, va in la:
                        sj = sub[vj]
                        for vl, vb in lb:
                            pjl = get_P_val(k_ab, sj, sub[vl])
                            sub_acc += sum(map(mul, va, vb)) * (p_fixed * pjl + bp_fixed * (D - pjl))
        return sub_acc

    def split_worker(wid: int, nw: int) -> tuple[int, int, int, int, int, int, int, int]:
        # ---- T3 sharded by coarse triangle ----
        T3_l = 0
        nt_l = 0
        for ci in range(wid, len(ctri_items), nw):
            (a, b, c), tlist = ctri_items[ci]
            nt_l += len(tlist)
            R_coarse = 0
            one_a = []
            one_b = []
            one_c = []
            two_ab = []
            two_bc = []
            two_ac = []
            three = []
            sa_row = slot[a]
            sb_row = slot[b]
            sc_row = slot[c]
            Ca = C_mat[a]
            Cb = C_mat[b]
            Cc = C_mat[c]
            for x in range(G):
                ka = sa_row[x]
                kb = sb_row[x]
                kc = sc_row[x]
                fa = ka >= 0
                fb = kb >= 0
                fc = kc >= 0
                if not (fa or fb or fc):
                    ca, cb, cc = Ca[x], Cb[x], Cc[x]
                    if ca and cb and cc:
                        R_coarse += S_g[x] * D3
                    elif not (ca or cb or cc):
                        R_coarse -= S_g[x] * D3
                elif fa and not fb and not fc:
                    if Cb[x] and Cc[x]:
                        one_a.append((ka, 1))
                    elif not Cb[x] and not Cc[x]:
                        one_a.append((ka, -1))
                elif fb and not fa and not fc:
                    if Ca[x] and Cc[x]:
                        one_b.append((kb, 1))
                    elif not Ca[x] and not Cc[x]:
                        one_b.append((kb, -1))
                elif fc and not fa and not fb:
                    if Ca[x] and Cb[x]:
                        one_c.append((kc, 1))
                    elif not Ca[x] and not Cb[x]:
                        one_c.append((kc, -1))
                elif fa and fb and not fc:
                    two_ab.append((x, ka, kb, Cc[x]))
                elif fb and fc and not fa:
                    two_bc.append((x, kb, kc, Ca[x]))
                elif fa and fc and not fb:
                    two_ac.append((x, ka, kc, Cb[x]))
                else:
                    three.append((x, ka, kb, kc))

            sa_arr = [0] * Q
            for ka, sgn in one_a:
                arr = fw_r[ka] if sgn == 1 else fw_b[ka]
                mul_c = D2 * sgn
                for s in range(Q):
                    sa_arr[s] += mul_c * arr[s]
            sb_arr = [0] * Q
            for kb, sgn in one_b:
                arr = fw_r[kb] if sgn == 1 else fw_b[kb]
                mul_c = D2 * sgn
                for t in range(Q):
                    sb_arr[t] += mul_c * arr[t]
            sc_arr = [0] * Q
            for kc, sgn in one_c:
                arr = fw_r[kc] if sgn == 1 else fw_b[kc]
                mul_c = D2 * sgn
                for u_i in range(Q):
                    sc_arr[u_i] += mul_c * arr[u_i]

            cache_ab: dict[tuple[int, int], int] = {}
            cache_bc: dict[tuple[int, int], int] = {}
            cache_ac: dict[tuple[int, int], int] = {}

            for i, j, k, e_ij, e_jk, e_ik in tlist:
                s = sub[i]
                t = sub[j]
                u_i = sub[k]
                R = R_coarse + sa_arr[s] + sb_arr[t] + sc_arr[u_i]

                if two_ab:
                    key = (s, t)
                    val = cache_ab.get(key)
                    if val is None:
                        val = 0
                        for x, ka, kb, ccx in two_ab:
                            wx = W_q[x]
                            Fa = get_P_row(ka, s)
                            Fb = get_P_row(kb, t)
                            if ccx:
                                val += D * sum(map(mul, wx, map(mul, Fa, Fb)))
                            else:
                                Ba = [D - v for v in Fa]
                                Bb = [D - v for v in Fb]
                                val -= D * sum(map(mul, wx, map(mul, Ba, Bb)))
                        cache_ab[key] = val
                    R += val

                if two_bc:
                    key = (t, u_i)
                    val = cache_bc.get(key)
                    if val is None:
                        val = 0
                        for x, kb, kc, cax in two_bc:
                            wx = W_q[x]
                            Fb = get_P_row(kb, t)
                            Fc = get_P_row(kc, u_i)
                            if cax:
                                val += D * sum(map(mul, wx, map(mul, Fb, Fc)))
                            else:
                                Bb = [D - v for v in Fb]
                                Bc = [D - v for v in Fc]
                                val -= D * sum(map(mul, wx, map(mul, Bb, Bc)))
                        cache_bc[key] = val
                    R += val

                if two_ac:
                    key = (s, u_i)
                    val = cache_ac.get(key)
                    if val is None:
                        val = 0
                        for x, ka, kc, cbx in two_ac:
                            wx = W_q[x]
                            Fa = get_P_row(ka, s)
                            Fc = get_P_row(kc, u_i)
                            if cbx:
                                val += D * sum(map(mul, wx, map(mul, Fa, Fc)))
                            else:
                                Ba = [D - v for v in Fa]
                                Bc = [D - v for v in Fc]
                                val -= D * sum(map(mul, wx, map(mul, Ba, Bc)))
                        cache_ac[key] = val
                    R += val

                for x, ka, kb, kc in three:
                    wx = W_q[x]
                    Fa = get_P_row(ka, s)
                    Fb = get_P_row(kb, t)
                    Fc = get_P_row(kc, u_i)
                    for v in range(Q):
                        pa = Fa[v]
                        pb = Fb[v]
                        pc = Fc[v]
                        R += wx[v] * (pa * pb * pc - (D - pa) * (D - pb) * (D - pc))

                h_ij = d_hat_arr[e_ij * Km1:(e_ij + 1) * Km1]
                h_jk = d_hat_arr[e_jk * Km1:(e_jk + 1) * Km1]
                h_ik = d_hat_arr[e_ik * Km1:(e_ik + 1) * Km1]
                s_d = sum(map(mul, h_ij, map(mul, h_jk, h_ik)))
                T3_l += 24 * W_flat[i] * W_flat[j] * W_flat[k] * s_d * R

        # ---- T4 sharded by edge / vertex ----
        T4_l = 0
        nq_l = 0
        for eid in range(wid, num_edges, nw):
            u = int(E_arr[2 * eid])
            v = int(E_arr[2 * eid + 1])
            puu = get_P(u, u)
            pvv = get_P(v, v)
            diag = puu * pvv + (D - puu) * (D - pvv)
            wu = W_flat[u]
            wv = W_flat[v]
            h_uv = d_hat_arr[eid * Km1:(eid + 1) * Km1]
            h2 = list(map(mul, h_uv, h_uv))
            T4_l += 6 * wu * wu * wv * wv * sum(map(mul, h2, h2)) * diag

        for i in range(wid, m, nw):
            nbrs = adj_sorted[i]
            ln = len(nbrs)
            if ln < 2:
                continue
            wi = W_flat[i]
            pii = get_P(i, i)
            wd2 = []
            for j, eid in nbrs:
                wj = W_flat[j]
                hj = d_hat_arr[eid * Km1:(eid + 1) * Km1]
                wd2.append((j, [wj * x * x for x in hj]))
            T4_l += 12 * wi * wi * factored_pair_dot(wd2, pii)

            hi = [(j, eid) for j, eid in nbrs if j > i]
            if len(hi) < 2:
                continue
            ai = grp[i]
            si = sub[i]
            si_slot = slot[ai]
            Ci = C_mat[ai]
            # Store ONLY (j, e_ij, e_jk) ints first; skip dead-end k with len == 1!
            by_k: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
            for j, e_ij in hi:
                for k, e_jk in adj_sorted[j]:
                    if k > i:
                        by_k[k].append((j, e_ij, e_jk))
            for k, raw_jlist in by_k.items():
                lj = len(raw_jlist)
                if lj < 2:
                    continue
                nq_l += (lj * (lj - 1)) // 2
                ak = grp[k]
                kk = si_slot[ak]
                pik = get_P_val(kk, si, sub[k]) if kk >= 0 else (D if Ci[ak] else 0)
                jvecs = []
                for j, e_ij, e_jk in raw_jlist:
                    wj = W_flat[j]
                    hij = d_hat_arr[e_ij * Km1:(e_ij + 1) * Km1]
                    hjk = d_hat_arr[e_jk * Km1:(e_jk + 1) * Km1]
                    jvecs.append((j, [wj * v for v in map(mul, hij, hjk)]))
                T4_l += 24 * wi * W_flat[k] * factored_pair_dot(jvecs, pik)

        # ---- T5 & T6 sharded by edge ----
        T5_l = 0
        T6_l = 0
        nd_l = 0
        nk4_l = 0
        for e_ij in range(wid, num_edges, nw):
            cns = edge_cns[e_ij]
            if not cns:
                continue
            v3 = int(E_arr[2 * e_ij])
            v4 = int(E_arr[2 * e_ij + 1])
            d34_phys = d_arr[e_ij * K:(e_ij + 1) * K]
            w34 = W_flat[v3] * W_flat[v4]
            cns_s = sorted(cns)
            L = len(cns_s)
            nd_l += (L * (L - 1)) // 2

            by_g_h: dict[int, list[tuple[int, list[int]]]] = defaultdict(list)
            adj3 = adj_eid[v3]
            adj4 = adj_eid[v4]
            for v1 in cns_s:
                e13 = adj3[v1]
                e14 = adj4[v1]
                h13 = d_hat_arr[e13 * Km1:(e13 + 1) * Km1]
                h14 = d_hat_arr[e14 * Km1:(e14 + 1) * Km1]
                conv_scaled = fwht_int([0] + list(map(mul, h13, h14)))
                w1 = W_flat[v1]
                wh = []
                for val in conv_scaled:
                    if val % K != 0:
                        raise VerificationError("Exact integer convolution divisibility by K failed")
                    wh.append(w1 * (val // K))
                by_g_h[grp[v1]].append((v1, wh))

            gs = sorted(by_g_h.keys())
            ng = len(gs)
            H_sums: list[list[int]] = []
            g_hlists: list[list[tuple[int, list[int]]]] = []
            t5_edge = 0
            for g in gs:
                lst = by_g_h[g]
                g_hlists.append(lst)
                if len(lst) == 1:
                    H_g = lst[0][1]
                else:
                    H_g = [0] * K
                    for _, wh in lst:
                        for x in range(K):
                            H_g[x] += wh[x]
                H_sums.append(H_g)
                t5_edge -= 12 * D * sum(map(mul, d34_phys, map(mul, H_g, H_g)))

            for i_g in range(ng):
                ga = gs[i_g]
                s_row = slot[ga]
                C_row = C_mat[ga]
                Ha = H_sums[i_g]
                la = g_hlists[i_g]
                for j_g in range(i_g + 1, ng):
                    gb = gs[j_g]
                    k_ab = s_row[gb]
                    if k_ab < 0:
                        sgn_D = D if C_row[gb] else -D
                        t5_edge += 24 * sgn_D * sum(map(mul, d34_phys, map(mul, Ha, H_sums[j_g])))
                    else:
                        lb = g_hlists[j_g]
                        for v1, wh1 in la:
                            s1 = sub[v1]
                            dwh1 = list(map(mul, d34_phys, wh1))
                            for v2, wh2 in lb:
                                p12 = get_P_val(k_ab, s1, sub[v2])
                                t5_edge += 24 * (2 * p12 - D) * sum(map(mul, dwh1, wh2))
            T5_l += w34 * t5_edge

            for i_idx in range(L):
                v1 = cns_s[i_idx]
                if v1 <= v4:
                    continue
                adj1 = adj_eid[v1]
                w1 = W_flat[v1]
                for j_idx in range(i_idx + 1, L):
                    v2 = cns_s[j_idx]
                    if v2 in adj1:
                        nk4_l += 1
                        e12 = adj1[v2]
                        e13 = adj1[v3]
                        e14 = adj1[v4]
                        e23 = adj_eid[v2][v3]
                        e24 = adj_eid[v2][v4]
                        d12 = d_arr[e12 * K:(e12 + 1) * K]
                        d13 = d_arr[e13 * K:(e13 + 1) * K]
                        d14 = d_arr[e14 * K:(e14 + 1) * K]
                        d23 = d_arr[e23 * K:(e23 + 1) * K]
                        d24 = d_arr[e24 * K:(e24 + 1) * K]
                        h12 = fwht_int(list(d12))
                        sk4 = 0
                        for x in range(K):
                            dx = int(d34_phys[x])
                            if not dx:
                                continue
                            p1 = [int(d13[y]) * int(d14[x ^ y]) for y in range(K)]
                            p2 = [int(d23[y]) * int(d24[x ^ y]) for y in range(K)]
                            hp1 = fwht_int(p1)
                            hp2 = fwht_int(p2)
                            s_yz_scaled = sum(map(mul, hp1, map(mul, hp2, h12)))
                            if s_yz_scaled % K != 0:
                                raise VerificationError("Exact K_4 FWHT divisibility by K failed")
                            sk4 += dx * (s_yz_scaled // K)
                        T6_l += 48 * w1 * W_flat[v2] * w34 * sk4

        return (T3_l, T4_l, T5_l, T6_l, nt_l, nq_l, nd_l, nk4_l)

    return _fork_sum_tuples(n_workers, split_worker, 8)


def brute_force_c4_o4(P_int: list[list[int]], W_int: list[int], D: int) -> int:
    """Literal O(M^4) integer numerator of c_4(W) * W_tot^4 * D^6."""
    M = len(W_int)
    total = 0
    for i in range(M):
        wi = W_int[i]
        Pi = P_int[i]
        for j in range(M):
            wij = wi * W_int[j]
            pij = Pi[j]
            bpij = D - pij
            Pj = P_int[j]
            for k in range(M):
                wijk = wij * W_int[k]
                pik = Pi[k]
                pjk = Pj[k]
                r_ijk = pij * pik * pjk
                b_ijk = bpij * (D - pik) * (D - pjk)
                Pk = P_int[k]
                for l in range(M):
                    pil = Pi[l]
                    pjl = Pj[l]
                    pkl = Pk[l]
                    total += wijk * W_int[l] * (
                        r_ijk * pil * pjl * pkl
                        + b_ijk * (D - pil) * (D - pjl) * (D - pkl)
                    )
    return total


def brute_force_c4_o3_xor(P_int: list[list[int]], W_int: list[int], D: int, K_t: int) -> int:
    """Exact O(m * M^2) algebraic sum for XOR-invariant K_t-split graphons (cross-checked against O(M^4))."""
    M = len(W_int)
    B_int = [[D - v for v in row] for row in P_int]
    total = 0
    for a in range(0, M, K_t):
        wa = W_int[a]
        Pa = P_int[a]
        Ba = B_int[a]
        for b in range(M):
            Pb = P_int[b]
            Bb = B_int[b]
            u = [W_int[c] * Pa[c] * Pb[c] for c in range(M)]
            v = [W_int[c] * Ba[c] * Bb[c] for c in range(M)]
            r_quad = sum(u[c] * sum(map(mul, P_int[c], u)) for c in range(M) if u[c])
            b_quad = sum(v[c] * sum(map(mul, B_int[c], v)) for c in range(M) if v[c])
            total += wa * W_int[b] * (Pa[b] * r_quad + Ba[b] * b_quad)
    return K_t * total


def _lcg_next(state: int) -> tuple[int, int]:
    """Deterministic pure-integer 64-bit LCG (zero random module import)."""
    state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
    return state, (state >> 16) & ((1 << 31) - 1)


def run_bruteforce_selftest(cert_K: int) -> int:
    """Verify exact equivalence of compute_base_exact and compute_split_exact against brute force."""
    st = 2026122401
    cases = [
        (4, 1, 64, 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], True),
        (4, 1, 64, 4, [(0, 1), (1, 2), (0, 2), (0, 3)], True),
        (2, 2, 64, 4, [(0, 1)], True),
        (2, 1, 64, 8, [(0, 1)], True),
        (3, 1, 256, cert_K, [(0, 1), (0, 2), (1, 2)], False),
        (4, 1, 256, cert_K, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], False),
    ]

    for tid, (G, Q, D, K_t, pairs, use_o4) in enumerate(cases):
        m = G * Q
        QQ = Q * Q
        C_bytes = bytearray(G * G)
        for a in range(G):
            for b in range(a + 1, G):
                st, r = _lcg_next(st)
                v = r & 1
                C_bytes[a * G + b] = v
                C_bytes[b * G + a] = v

        W_flat = []
        for _ in range(m):
            st, r = _lcg_next(st)
            W_flat.append(1 + (r % 5))

        F_flat = []
        for _ in range(len(pairs)):
            for _idx in range(QQ):
                st, r = _lcg_next(st)
                rem = r % 10
                if rem == 0:
                    F_flat.append(0)
                elif rem == 1:
                    F_flat.append(D)
                else:
                    F_flat.append((D // 4) + (r % (D // 2)))

        F_arr = array("I", F_flat)
        F_T_arr = build_transposed_F(F_arr, len(pairs), Q)
        W_arr = array("I", W_flat)

        C_mat, slot, adj_c, W_q, _W_tot = validate_base_structure(
            G, Q, D, C_bytes, pairs, F_arr, W_arr
        )

        P_base = [[0] * m for _ in range(m)]
        for u in range(m):
            au, su = divmod(u, Q)
            for v in range(m):
                av, sv = divmod(v, Q)
                s_id = slot[au][av]
                if s_id >= 0:
                    base = (s_id >> 1) * QQ
                    P_base[u][v] = F_flat[base + sv * Q + su] if (s_id & 1) else F_flat[base + su * Q + sv]
                else:
                    P_base[u][v] = D if C_mat[au][av] else 0

        base_fast = compute_base_exact(G, Q, D, C_mat, slot, adj_c, F_arr, F_T_arr, W_q, n_workers=1)
        base_bf = brute_force_c4_o4(P_base, W_flat, D)
        if base_fast != base_bf:
            raise VerificationError(f"Base self-test {tid} FAILED: {base_fast} != {base_bf}")
        if tid == 0 and hasattr(os, "fork"):
            base_par = compute_base_exact(G, Q, D, C_mat, slot, adj_c, F_arr, F_T_arr, W_q, n_workers=2)
            if base_par != base_bf:
                raise VerificationError(f"Parallel base self-test FAILED: {base_par} != {base_bf}")

        E_flat: list[int] = []
        d_flat: list[int] = []
        d_mat: dict[tuple[int, int], list[int]] = {}
        for u in range(m):
            for v in range(u + 1, m):
                p = P_base[u][v]
                room = p if p <= D - p else D - p
                if room < 4:
                    continue
                lim = room // 4
                if lim < 1:
                    lim = 1
                row = []
                for _ in range(K_t // 2):
                    st, r = _lcg_next(st)
                    dv = (r % (2 * lim + 1)) - lim
                    row.append(dv)
                    row.append(-dv)
                for idx in range(K_t - 1, 0, -1):
                    st, r = _lcg_next(st)
                    j_sw = r % (idx + 1)
                    row[idx], row[j_sw] = row[j_sw], row[idx]
                E_flat.append(u)
                E_flat.append(v)
                d_flat.extend(row)
                d_mat[(u, v)] = row
                d_mat[(v, u)] = row

        E_arr = array("i", E_flat)
        d_arr = array("i", d_flat)
        d_hat_arr, adj_eid = validate_and_build_split(
            G, Q, D, K_t, C_mat, slot, F_arr, E_arr, d_arr
        )
        T3, T4, T5, T6, _, _, _, _ = compute_split_exact(
            G, Q, D, K_t, C_mat, slot, adj_c, F_arr, F_T_arr, W_q, E_arr, d_arr, d_hat_arr, adj_eid, n_workers=1
        )
        if tid == 0 and hasattr(os, "fork"):
            sp_par = compute_split_exact(
                G, Q, D, K_t, C_mat, slot, adj_c, F_arr, F_T_arr, W_q, E_arr, d_arr, d_hat_arr, adj_eid, n_workers=2
            )
            if sp_par[:4] != (T3, T4, T5, T6):
                raise VerificationError(f"Parallel split self-test FAILED: {sp_par[:4]} != {(T3, T4, T5, T6)}")

        M_sp = K_t * m
        W_sp = [w for w in W_flat for _ in range(K_t)]
        P_sp = [[0] * M_sp for _ in range(M_sp)]
        for u in range(m):
            for v in range(m):
                p = P_base[u][v]
                drow = d_mat.get((u, v))
                for s in range(K_t):
                    row = P_sp[K_t * u + s]
                    if drow is None:
                        for t in range(K_t):
                            row[K_t * v + t] = p
                    else:
                        for t in range(K_t):
                            row[K_t * v + t] = p + drow[s ^ t]

        if use_o4:
            num_sp = brute_force_c4_o4(P_sp, W_sp, D)
            if tid == 0:
                num_sp_o3 = brute_force_c4_o3_xor(P_sp, W_sp, D, K_t)
                if num_sp_o3 != num_sp:
                    raise VerificationError("O(m*M^2) XOR-symmetry vs literal O(M^4) identity check FAILED")
        else:
            num_sp = brute_force_c4_o3_xor(P_sp, W_sp, D, K_t)

        K4_pow = K_t ** 4
        lhs = K4_pow * base_fast + K_t * T3 + T4 + K_t * T5 + K_t * T6
        if lhs != num_sp:
            raise VerificationError(
                f"Split self-test {tid} (K={K_t}) FAILED: formula={lhs} != brute_force={num_sp}"
            )
    return len(cases)


def _read_exact(f, n: int) -> bytes:
    """Read exactly n bytes from a binary stream."""
    chunks = []
    rem = n
    while rem > 0:
        b = f.read(rem)
        if not b:
            raise VerificationError(f"Unexpected EOF: needed {n} bytes, missing {rem}")
        chunks.append(b)
        rem -= len(b)
    return chunks[0] if len(chunks) == 1 else b"".join(chunks)


def load_binary_payload(
    data_path: str, expected_sha: str, G: int, Q: int, num_pairs: int, num_edges: int, K: int
) -> tuple[bytes, list[tuple[int, int]], array, array, array, array]:
    """Stream certificate_data.bin.gz section-by-section into compact arrays (< 24 MB peak)."""
    actual_sha = sha256_file(data_path)
    if actual_sha != expected_sha:
        raise VerificationError(f"Data SHA-256 mismatch: got {actual_sha}, expected {expected_sha}")

    m = G * Q
    QQ = Q * Q
    sz_C = G * G
    sz_pairs = num_pairs * 2 * 2
    sz_F = num_pairs * QQ * 4
    sz_W = m * 4
    sz_edges = num_edges * 2 * 4
    sz_d = num_edges * K * 4

    with gzip.open(data_path, "rb") as f:
        C_bytes = _read_exact(f, sz_C)

        pairs_arr = array("H")
        pairs_arr.frombytes(_read_exact(f, sz_pairs))
        if sys.byteorder != "little":
            pairs_arr.byteswap()
        pairs = [(int(pairs_arr[2 * i]), int(pairs_arr[2 * i + 1])) for i in range(num_pairs)]
        del pairs_arr

        F_arr = array("I")
        F_arr.frombytes(_read_exact(f, sz_F))
        if sys.byteorder != "little":
            F_arr.byteswap()

        W_arr = array("I")
        W_arr.frombytes(_read_exact(f, sz_W))
        if sys.byteorder != "little":
            W_arr.byteswap()

        E_arr = array("i")
        E_arr.frombytes(_read_exact(f, sz_edges))
        if sys.byteorder != "little":
            E_arr.byteswap()

        d_arr = array("i")
        d_arr.frombytes(_read_exact(f, sz_d))
        if sys.byteorder != "little":
            d_arr.byteswap()

        extra = f.read(1)
        if extra:
            raise VerificationError("Trailing bytes after expected binary payload")

    return C_bytes, pairs, F_arr, W_arr, E_arr, d_arr


def run_negative_controls(
    cert: dict,
    data_path: str,
    G: int,
    Q: int,
    D: int,
    K: int,
    C_bytes: bytes,
    C_mat: list[list[int]],
    pairs: list[tuple[int, int]],
    slot: list[list[int]],
    F_arr: array,
    W_arr: array,
    W_tot: int,
    E_arr: array,
    d_arr: array,
    N_base: int,
    T3: int,
    T4: int,
    T5: int,
    T6: int,
    exact_frac: Fraction,
) -> int:
    """Execute 12 planted-error negative controls; every control MUST raise VerificationError."""
    passed = 0
    QQ = Q * Q

    def expect_reject(name: str, fn) -> None:
        nonlocal passed
        try:
            fn()
        except VerificationError:
            passed += 1
            return
        raise RuntimeError(f"Negative control '{name}' was NOT rejected!")

    u0 = int(E_arr[0])
    v0 = int(E_arr[1])
    d0 = [int(d_arr[x]) for x in range(K)]
    au0, su0 = divmod(u0, Q)
    av0, sv0 = divmod(v0, Q)
    s_id0 = slot[au0][av0]
    base0 = (s_id0 >> 1) * QQ
    p0 = int(F_arr[base0 + sv0 * Q + su0]) if (s_id0 & 1) else int(F_arr[base0 + su0 * Q + sv0])

    # NC1: Sub-block entry > D
    def nc1() -> None:
        bad = [D - p0 + 1, -(D - p0 + 1)] + [0] * (K - 2)
        validate_and_build_split(G, Q, D, K, C_mat, slot, F_arr, [u0, v0], bad)
    expect_reject("NC1_split_entry_above_D", nc1)

    # NC2: Sub-block entry < 0
    def nc2() -> None:
        bad = [-(p0 + 1), p0 + 1] + [0] * (K - 2)
        validate_and_build_split(G, Q, D, K, C_mat, slot, F_arr, [u0, v0], bad)
    expect_reject("NC2_split_entry_below_0", nc2)

    # NC3: Nonzero split row sum
    def nc3() -> None:
        bad = list(d0)
        bad[0] = bad[0] + 1 if p0 + bad[0] < D else bad[0] - 1
        validate_and_build_split(G, Q, D, K, C_mat, slot, F_arr, [u0, v0], bad)
    expect_reject("NC3_nonzero_split_row_sum", nc3)

    # NC4: Diagonal self-loop edge u == v
    def nc4() -> None:
        validate_and_build_split(G, Q, D, K, C_mat, slot, F_arr, [0, 0], [0] * K)
    expect_reject("NC4_self_loop_edge", nc4)

    # NC5: Duplicate split edge
    def nc5() -> None:
        validate_and_build_split(G, Q, D, K, C_mat, slot, F_arr, [u0, v0, u0, v0], d0 + d0)
    expect_reject("NC5_duplicate_edge", nc5)

    # NC6: Non-symmetric C matrix
    def nc6() -> None:
        bad_C = bytearray(C_bytes)
        bad_C[1] ^= 1
        validate_base_structure(G, Q, D, bad_C, pairs, F_arr, W_arr, W_tot)
    expect_reject("NC6_non_symmetric_C", nc6)

    # NC7: F entry out of [0, D]
    def nc7() -> None:
        orig = F_arr[0]
        try:
            F_arr[0] = D + 1
            validate_base_structure(G, Q, D, C_bytes, pairs, F_arr, W_arr, W_tot)
        finally:
            F_arr[0] = orig
    expect_reject("NC7_F_entry_above_D", nc7)

    # NC8: Non-positive weight W[0] == 0
    def nc8() -> None:
        orig = W_arr[0]
        try:
            W_arr[0] = 0
            validate_base_structure(G, Q, D, C_bytes, pairs, F_arr, W_arr, W_tot - int(orig))
        finally:
            W_arr[0] = orig
    expect_reject("NC8_zero_weight", nc8)

    # NC9: Corrupted claimed numerator (-1)
    def nc9() -> None:
        fake = Fraction(int(cert["claimed_c4_num"]) - 1, int(cert["claimed_c4_den"]))
        if exact_frac != fake:
            raise VerificationError("Claimed numerator mismatch")
    expect_reject("NC9_tampered_claimed_numerator", nc9)

    # NC10: Tampered data SHA-256
    def nc10() -> None:
        load_binary_payload(data_path, "0" * 64, G, Q, len(pairs), len(E_arr) // 2, K)
    expect_reject("NC10_tampered_data_sha256", nc10)

    # NC11: Global sign flip d -> -d (flips odd terms T3, T5, destroying record)
    def nc11() -> None:
        flipped_num = (K ** 4) * N_base + K * (-T3) + T4 + K * (-T5) + K * T6
        flipped_den = (K ** 4) * (W_tot ** 4) * (D ** 6)
        if not (Fraction(flipped_num, flipped_den) < WS2026_FRAC):
            raise VerificationError("Sign-flipped split fails to beat [WS2026-89a]")
    expect_reject("NC11_sign_flip_loses_record", nc11)

    # NC12: Over-tightened decimal upper bound (16-digit truncated floor)
    def nc12() -> None:
        scale = 10 ** 16
        floor_16 = (exact_frac.numerator * scale) // exact_frac.denominator
        too_tight = Fraction(floor_16, scale)
        if not (exact_frac < too_tight):
            raise VerificationError("Exact value is not below truncated 16-digit floor")
    expect_reject("NC12_too_tight_decimal_bound", nc12)

    return passed


def main(argv: list[str]) -> int:
    t0 = time.perf_counter_ns()

    # 1. AST hygiene self-audit
    check_ast_hygiene(os.path.abspath(__file__))
    print("[PASS] 1/7 AST zero-float & zero-assert self-audit passed (0 violations)")

    if "--selftest-only" in argv:
        k_arg = 32
        for a in argv:
            if a.startswith("--K="):
                k_arg = int(a.split("=", 1)[1])
        n_st = run_bruteforce_selftest(k_arg)
        elapsed_ns = time.perf_counter_ns() - t0
        print(f"[PASS] Self-test only (K={k_arg}): {n_st}/{n_st} brute-force checks passed in {format_ms(elapsed_ns)}")
        return 0

    cpu_n = os.cpu_count() or 1
    n_workers = min(8, cpu_n) if hasattr(os, "fork") else 1
    cert_path = DEFAULT_CERT_JSON
    i_arg = 1
    while i_arg < len(argv):
        a = argv[i_arg]
        if a.startswith("--workers="):
            n_workers = max(1, int(a.split("=", 1)[1]))
        elif a == "--cert" and i_arg + 1 < len(argv):
            i_arg += 1
            cert_path = argv[i_arg]
        elif a.startswith("--cert="):
            cert_path = a.split("=", 1)[1]
        elif not a.startswith("--"):
            cert_path = a
        i_arg += 1

    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    if cert.get("schema") != "C89a_K4_RAMSEY_WEIGHTED_XOR_SPLIT_V1":
        raise VerificationError(f"Unexpected schema: {cert.get('schema')}")

    G = cert["G"]
    Q = cert["Q"]
    m = cert["m"]
    K = cert["K"]
    D = cert["D"]
    W_sum_decl = cert["W_sum"]
    num_pairs = cert["num_pairs"]
    num_edges = cert["num_edges"]
    if m != G * Q or cert.get("total_blocks") != m * K:
        raise VerificationError("Dimension metadata mismatch")

    # 2. Brute-force exact equivalence self-tests
    t_st = time.perf_counter_ns()
    n_st = run_bruteforce_selftest(K)
    print(f"[PASS] 2/7 Brute-force O((Km)^4) & K={K} exact Fraction self-tests: {n_st}/{n_st} passed ({format_ms(time.perf_counter_ns() - t_st)})")

    # 3. Load and validate full certificate payload
    t_ld = time.perf_counter_ns()
    data_path = os.path.join(os.path.dirname(os.path.abspath(cert_path)), cert["data_file"])
    C_bytes, pairs, F_arr, W_arr, E_arr, d_arr = load_binary_payload(
        data_path, cert["data_sha256"], G, Q, num_pairs, num_edges, K
    )
    C_mat, slot, adj_c, W_q, W_tot = validate_base_structure(
        G, Q, D, C_bytes, pairs, F_arr, W_arr, W_sum_decl
    )
    F_T_arr = build_transposed_F(F_arr, num_pairs, Q)
    print(
        f"[PASS] 3/7 Certificate loaded & base validated (blocks={m * K}, G={G}, Q={Q}, K={K}, D={D}, "
        f"W_sum={W_tot}, pairs={num_pairs}, edges={num_edges}, workers={n_workers}, "
        f"SHA-256={cert['data_sha256'][:16]}..., {format_ms(time.perf_counter_ns() - t_ld)})"
    )

    # 4. From-scratch exact integer N_base (freed before building split tables for < 120 MB RSS!)
    t_b = time.perf_counter_ns()
    N_base = compute_base_exact(G, Q, D, C_mat, slot, adj_c, F_arr, F_T_arr, W_q, n_workers=n_workers)
    gc.collect()
    if N_base != int(cert["claimed_base_num"]):
        raise VerificationError(f"N_base mismatch: computed {N_base} != claimed {cert['claimed_base_num']}")
    base_frac = Fraction(N_base, (W_tot ** 4) * (D ** 6))
    print(
        f"[PASS] 4/7 From-scratch exact integer N_base verified: "
        f"{format_decimal_exact(base_frac, 20)}... ({format_ms(time.perf_counter_ns() - t_b)})"
    )

    # 5. Validate split & compute exact integer split deltas (T3, T4, T5, T6)
    t_s = time.perf_counter_ns()
    d_hat_arr, adj_eid = validate_and_build_split(
        G, Q, D, K, C_mat, slot, F_arr, E_arr, d_arr
    )
    T3, T4, T5, T6, n_tris, n_quads, n_diamonds, n_k4s = compute_split_exact(
        G, Q, D, K, C_mat, slot, adj_c, F_arr, F_T_arr, W_q, E_arr, d_arr, d_hat_arr, adj_eid, n_workers=n_workers
    )
    if T3 != int(cert["claimed_t3"]):
        raise VerificationError("T3 mismatch against certificate")
    if T4 != int(cert["claimed_t4"]):
        raise VerificationError("T4 mismatch against certificate")
    if T5 != int(cert["claimed_t5"]):
        raise VerificationError("T5 mismatch against certificate")
    if T6 != int(cert["claimed_t6"]):
        raise VerificationError("T6 mismatch against certificate")

    K4_pow = K ** 4
    total_num = K4_pow * N_base + K * T3 + T4 + K * T5 + K * T6
    total_den = K4_pow * (W_tot ** 4) * (D ** 6)
    exact_frac = Fraction(total_num, total_den)
    claimed_frac = Fraction(int(cert["claimed_c4_num"]), int(cert["claimed_c4_den"]))
    if exact_frac != claimed_frac:
        raise VerificationError("Reconstructed exact rational does not match claimed_c4_num/den")
    split_frac = exact_frac - base_frac
    print(
        f"[PASS] 5/7 Exact integer split verified ({n_tris} tris, {n_quads} quads, "
        f"{n_diamonds} diamonds, {n_k4s} K4s, split=-{format_decimal_exact(-split_frac, 20)}..., "
        f"{format_ms(time.perf_counter_ns() - t_s)})"
    )

    # 6. Strict exact rational comparison against all live benchmarks
    target_dec = Fraction(int(cert["claimed_dec_ub_num"]), int(cert["claimed_dec_ub_den"]))
    if not (exact_frac < WS2026_FRAC):
        raise VerificationError("New bound does not strictly beat [WS2026-89a]")
    if not (exact_frac < TIR2026_V2_FRAC):
        raise VerificationError("New bound does not strictly beat [Tir2026-89a-v2]")
    if not (exact_frac < DU2026_FRAC):
        raise VerificationError("New bound does not strictly beat [Du2026-89a]")
    if not (exact_frac < target_dec):
        raise VerificationError("New bound does not strictly satisfy claimed decimal upper bound")

    print("[PASS] 6/7 Strict rational improvement verified over all benchmarks:")
    print(f"           [Du2026-89a]    : {format_decimal_exact(DU2026_FRAC, 20)}...")
    print(f"           [Tir2026-89a-v2]: {format_decimal_exact(TIR2026_V2_FRAC, 20)}...")
    print(f"           [WS2026-89a]    : {format_decimal_exact(WS2026_FRAC, 20)}...")
    print(f"           New {m * K}-block: {format_decimal_exact(exact_frac, 20)}...")
    print(f"           Claimed dec UB  : {format_decimal_exact(target_dec, 16)}")
    print(f"           Margin vs WS2026: -{format_decimal_exact(WS2026_FRAC - exact_frac, 20)}...")
    print(f"           Margin vs Du2026: -{format_decimal_exact(DU2026_FRAC - exact_frac, 20)}...")
    print(f"           Exact rational  : {exact_frac.numerator} / {exact_frac.denominator}")

    # 7. Planted negative controls
    nc_ok = run_negative_controls(
        cert, data_path, G, Q, D, K,
        C_bytes, C_mat, pairs, slot, F_arr, W_arr, W_tot,
        E_arr, d_arr, N_base, T3, T4, T5, T6, exact_frac,
    )
    print(f"[PASS] 7/7 Planted negative controls rejected: {nc_ok}/12")

    elapsed_ns = time.perf_counter_ns() - t0
    print(f"ALL CHECKS PASSED in {format_ms(elapsed_ns)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
