#!/usr/bin/env python3
"""Standalone, zero-dependency, zero-float Python 3 stdlib verifier for C_89a (v2).

Certifies the strict upper bound on the K_4 Ramsey multiplicity constant C_89a:
    C_89a <= 84244292985219414918181302340988376974724009230196891418609249527678995219
           / 2795207803593693039376088484450369386250131442852268181158522709542025822208
          = 0.03013883006369319343... < 0.0301388300636932
strictly improving on:
    - Live [Du2026-89a] (0.03013883012291950177...) by 5.9226308338...e-11
    - Prior PR #1067    (0.03013883007553985460...) by 1.1846661165...e-11
    - Open PR #1064     (0.0301388300755015873*   ) by 1.180839...e-11

Construction:
    A 61,440-block unequal-weight symmetric step-graphon W^(8m) obtained by a
    3-bit (8-way) balanced Walsh-Hadamard split refinement of the 7,680-block
    [Du2026-89a] step-graphon W^(m):
        W^(8m)_{(i, s), (j, t)} = P_{ij} + sum_{c=1}^{7} chi_c(s xor t) * d^{(c)}_{ij},
        w_{(i, s)} = w_i / 8,   s, t in {0, ..., 7},
    where chi_c(k) = (-1)^popcount(c & k) are the 7 nontrivial Walsh characters on F_2^3,
    and every sub-block entry is an exact integer multiple of 1/D in [0, 1] (D = 2^24).

Verification scope:
    1. AST zero-float self-audit of this verifier source file.
    2. Base [Du2026-89a] certificate SHA-256, schema, reciprocity, weight, and symmetry checks.
    3. 3/3 exact O((8m)^4) brute-force Fraction equivalence self-tests of the 3-bit
       Walsh-Hadamard identity c_4(W^(8m)) - c_4(W^(m)) = (N_3 + N_4 + N_5 + N_6) / (W_tot^4 * D^6).
    4. Exact integer computation of N_3, N_4, N_5, N_6 on the full 61,440-block certificate.
    5. Exact rational inequality checks against [Du2026-89a], PR #1067, PR #1064, and target bound.
    6. 8/8 planted negative controls rejected.
"""

from __future__ import annotations

import ast
import gzip
import hashlib
import json
import os
import random
import sys
import time
from collections import defaultdict
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_BASE_CERT = os.path.join(HERE, "base_du2026_cert.json.gz")
DEFAULT_SPLIT_CERT = os.path.join(HERE, "walsh3_amplitudes.json.gz")

DU2026_SHA256 = "e4d5bdc7354c459ba86031847f290802dabd7769ef77b91ee63004b6ac0e8222"
DU2026_FRAC = Fraction(
    1347908690412308066654391025445228768846182874475220525538088850924656102407,
    44723324857499088630017415751205910180002103085636290898536363352672413155328,
)
PR1067_FRAC = Fraction(
    84244293018333294654424870091355579491869356513533780104166649848818797689,
    2795207803593693039376088484450369386250131442852268181158522709542025822208,
)
PR1064_DEC = Fraction(301388300755015873, 10000000000000000000)
TARGET_DEC_UB = Fraction(301388300636932, 10000000000000000)

# Precomputed 7 nontrivial Walsh characters chi_c(k) for c in 1..7, k in 0..7
CHI = tuple(
    tuple(-1 if bin(c & k).count("1") % 2 else 1 for k in range(8))
    for c in range(1, 8)
)

# All 210 valid K_4 character 6-tuples (c34, c12, c13, c24, c14, c23) in 0..6
K4_TUPLES = tuple(
    ((b ^ c) - 1, a - 1, b - 1, (a ^ c) - 1, (a ^ b) - 1, c - 1)
    for a in range(1, 8)
    for b in range(1, 8)
    if b != a
    for c in range(1, 8)
    if c != a and c != b
)


class VerificationError(Exception):
    """Raised when any certificate check or invariant fails."""


def format_decimal_exact(frac: Fraction, digits: int) -> str:
    """Format a nonnegative Fraction to exact truncated decimal string using integer math only."""
    scale = 10 ** digits
    scaled = (frac.numerator * scale) // frac.denominator
    whole, rem = divmod(scaled, scale)
    return f"{whole}.{str(rem).zfill(digits)}"


def format_ms(ns: int) -> str:
    """Format nanoseconds as seconds with 3 decimal places using integer math only."""
    ms = ns // 1000000
    sec, rem = divmod(ms, 1000)
    return f"{sec}.{str(rem).zfill(3)}s"


def check_ast_zero_float(filepath: str) -> None:
    """Verify this script contains zero float literals, float() calls, or '/' true divisions."""
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationError(f"Float literal found at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise VerificationError(f"True division '/' found at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise VerificationError(f"float() call found at line {node.lineno}")


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_base_cert(
    cert: dict, expected_sha: str, actual_sha: str
) -> tuple[int, int, int, int, int, int, list, list, list, list, list]:
    """Validate all structural, symmetry, and bound invariants of the base Du2026-89a certificate."""
    if actual_sha != expected_sha:
        raise VerificationError(f"Base cert SHA-256 mismatch: got {actual_sha}, expected {expected_sha}")
    if cert.get("schema") != "C89a_K4_RAMSEY_WEIGHTED_GRAPHON_V1":
        raise VerificationError(f"Unexpected base schema: {cert.get('schema')}")

    n = cert["n"]
    K = cert["K"]
    q = cert["q"]
    m = cert["m"]
    D = cert["D"]
    W_tot = cert["W_sum"]
    if m != n * q or n <= 0 or K < 0 or q <= 0 or D <= 0:
        raise VerificationError("Invalid base dimensions")

    Cc_r = cert["Cc_r"]
    nb = cert["nb"]
    W_q = cert["W_q"]
    F_q = cert["F_q"]

    if len(Cc_r) != n or len(nb) != n or len(W_q) != n or len(F_q) != n:
        raise VerificationError("Base array outer dimension mismatch")

    for a in range(n):
        row = Cc_r[a]
        if len(row) != n:
            raise VerificationError(f"Cc_r row {a} length mismatch")
        for b in range(a, n):
            v = row[b]
            if not isinstance(v, int) or isinstance(v, bool) or v not in (0, 1):
                raise VerificationError(f"Cc_r[{a}][{b}] not binary int")
            if Cc_r[b][a] != v:
                raise VerificationError(f"Cc_r not symmetric at ({a}, {b})")

    nb_pos = [[-1] * n for _ in range(n)]
    for a in range(n):
        row = nb[a]
        if len(row) != K:
            raise VerificationError(f"nb row {a} length mismatch")
        for k in range(K):
            b = row[k]
            if not isinstance(b, int) or isinstance(b, bool) or b < 0 or b >= n:
                raise VerificationError(f"nb[{a}][{k}] out of range")
            if nb_pos[a][b] != -1:
                raise VerificationError(f"Duplicate neighbor {b} in nb[{a}]")
            nb_pos[a][b] = k
    for a in range(n):
        for k in range(K):
            b = nb[a][k]
            if nb_pos[b][a] < 0:
                raise VerificationError(f"Non-reciprocal neighbor ({a}, {b})")

    w_sum_chk = 0
    for a in range(n):
        row = W_q[a]
        if len(row) != q:
            raise VerificationError(f"W_q row {a} length mismatch")
        for s in range(q):
            wv = row[s]
            if not isinstance(wv, int) or isinstance(wv, bool) or wv <= 0:
                raise VerificationError(f"W_q[{a}][{s}] not positive int")
            w_sum_chk += wv
    if w_sum_chk != W_tot:
        raise VerificationError(f"W_sum mismatch: sum={w_sum_chk}, declared={W_tot}")

    for a in range(n):
        Fa = F_q[a]
        if len(Fa) != K:
            raise VerificationError(f"F_q[{a}] length mismatch")
        for k in range(K):
            b = nb[a][k]
            rk = nb_pos[b][a]
            mat_ab = Fa[k]
            mat_ba = F_q[b][rk]
            if len(mat_ab) != q:
                raise VerificationError(f"F_q[{a}][{k}] row count mismatch")
            if a <= b:
                for s in range(q):
                    row_s = mat_ab[s]
                    if len(row_s) != q:
                        raise VerificationError(f"F_q[{a}][{k}][{s}] col count mismatch")
                    for t in range(q):
                        val = row_s[t]
                        if not isinstance(val, int) or isinstance(val, bool) or val < 0 or val > D:
                            raise VerificationError(f"F_q[{a}][{k}][{s}][{t}] out of [0, D]")
                        if mat_ba[t][s] != val:
                            raise VerificationError(f"F_q transpose symmetry violated at ({a},{k},{s},{t})")

    base_frac = Fraction(int(cert["claimed_c4_num"]), int(cert["claimed_c4_den"]))
    if base_frac != DU2026_FRAC:
        raise VerificationError("Base certificate claimed rational does not match [Du2026-89a]")

    return n, K, q, m, D, W_tot, Cc_r, nb, nb_pos, W_q, F_q


def validate_and_build_walsh3_graph(
    edges_raw: list,
    n: int,
    q: int,
    m: int,
    D: int,
    Cc_r: list,
    nb_pos: list,
    F_q: list,
) -> tuple[list[tuple[int, int, tuple[int, int, int, int, int, int, int]]], list[dict[int, tuple[int, int, int, int, int, int, int]]]]:
    """Validate every sparse 3-bit Walsh amplitude edge (u, v, d1..d7) and check all 8 sub-block entries in [0, D]."""
    seen = set()
    edges: list[tuple[int, int, tuple[int, int, int, int, int, int, int]]] = []
    adj: list[dict[int, tuple[int, int, int, int, int, int, int]]] = [{} for _ in range(m)]

    c0, c1, c2, c3, c4, c5, c6 = CHI

    for idx, item in enumerate(edges_raw):
        if not isinstance(item, list) or len(item) != 9:
            raise VerificationError(f"Edge {idx} is not a 9-element list [u, v, d1..d7]")
        u = item[0]
        v = item[1]
        if (
            not isinstance(u, int) or isinstance(u, bool)
            or not isinstance(v, int) or isinstance(v, bool)
        ):
            raise VerificationError(f"Edge {idx} vertex is not an int")
        if u < 0 or v < 0 or u >= m or v >= m:
            raise VerificationError(f"Edge {idx} vertex out of range: ({u}, {v})")
        if u >= v:
            raise VerificationError(f"Edge {idx} must satisfy u < v (no self-loops or reverse order): ({u}, {v})")
        if (u, v) in seen:
            raise VerificationError(f"Duplicate edge ({u}, {v})")
        seen.add((u, v))

        d0 = item[2]
        d1 = item[3]
        d2 = item[4]
        d3 = item[5]
        d4 = item[6]
        d5 = item[7]
        d6 = item[8]
        for dv in (d0, d1, d2, d3, d4, d5, d6):
            if not isinstance(dv, int) or isinstance(dv, bool):
                raise VerificationError(f"Edge {idx} amplitude is not an int")
        if d0 == 0 and d1 == 0 and d2 == 0 and d3 == 0 and d4 == 0 and d5 == 0 and d6 == 0:
            raise VerificationError(f"Edge {idx} has all-zero amplitudes")

        au, su = divmod(u, q)
        av, sv = divmod(v, q)
        k_nb = nb_pos[au][av]
        p_int = F_q[au][k_nb][su][sv] if k_nb >= 0 else (D if Cc_r[au][av] else 0)

        # Check all 8 Walsh-Hadamard sub-block values P + sum_{c=1}^7 chi_c(k) * d_c in [0, D]
        for k in range(8):
            val = (
                p_int
                + c0[k] * d0 + c1[k] * d1 + c2[k] * d2
                + c3[k] * d3 + c4[k] * d4 + c5[k] * d5 + c6[k] * d6
            )
            if val < 0 or val > D:
                raise VerificationError(
                    f"Edge ({u}, {v}) sub-block offset {k} value {val} out of [0, {D}]"
                )

        ds = (d0, d1, d2, d3, d4, d5, d6)
        edges.append((u, v, ds))
        adj[u][v] = ds
        adj[v][u] = ds

    return edges, adj


def compute_exact_walsh3_deltas(
    n: int,
    K: int,
    q: int,
    m: int,
    D: int,
    Cc_r: list,
    nb: list,
    nb_pos: list,
    W_q: list,
    F_q: list,
    edges: list[tuple[int, int, tuple[int, int, int, int, int, int, int]]],
    adj: list[dict[int, tuple[int, int, int, int, int, int, int]]],
) -> tuple[int, int, int, int, int, int, int, int]:
    """Compute exact integers (N3, N4, N5, N6, n_tris, n_quads, n_diamonds, n_k4s)."""
    D2 = D * D
    D3 = D2 * D
    W_flat = [W_q[a][s] for a in range(n) for s in range(q)]
    ps = [sum(W_q[a]) for a in range(n)]

    fw_r = [[[0] * q for _ in range(K)] for _ in range(n)]
    fw_b = [[[0] * q for _ in range(K)] for _ in range(n)]
    for a in range(n):
        for k in range(K):
            wx = W_q[nb[a][k]]
            Fk = F_q[a][k]
            r_row = fw_r[a][k]
            b_row = fw_b[a][k]
            for s in range(q):
                Fs = Fk[s]
                sr = 0
                sb = 0
                for v in range(q):
                    fv = Fs[v]
                    wv = wx[v]
                    sr += wv * fv
                    sb += wv * (D - fv)
                r_row[s] = sr
                b_row[s] = sb

    # Group all triangles (i < j < k) by coarse triple and index common neighbors per edge
    ctri_map: dict[tuple[int, int, int], list] = defaultdict(list)
    edge_cns: dict[tuple[int, int], list] = defaultdict(list)
    for u, v, d_uv in edges:
        au = adj[u]
        av = adj[v]
        if len(au) <= len(av):
            for w, d_uw in au.items():
                if w > v and w in av:
                    d_vw = av[w]
                    ctri_map[(u // q, v // q, w // q)].append((u, v, w, d_uv, d_vw, d_uw))
                    edge_cns[(u, v)].append((w, d_uw, d_vw))
                    edge_cns[(u, w)].append((v, d_uv, d_vw))
                    edge_cns[(v, w)].append((u, d_uv, d_uw))
        else:
            for w, d_vw in av.items():
                if w > v and w in au:
                    d_uw = au[w]
                    ctri_map[(u // q, v // q, w // q)].append((u, v, w, d_uv, d_vw, d_uw))
                    edge_cns[(u, v)].append((w, d_uw, d_vw))
                    edge_cns[(u, w)].append((v, d_uv, d_vw))
                    edge_cns[(v, w)].append((u, d_uv, d_uw))

    N3 = 0
    n_tris = 0
    for (a, b, c), tlist in ctri_map.items():
        n_tris += len(tlist)
        R_coarse = 0
        one_a = []
        one_b = []
        one_c = []
        two_ab = []
        two_bc = []
        two_ac = []
        three = []
        npa = nb_pos[a]
        npb = nb_pos[b]
        npc = nb_pos[c]
        Ca = Cc_r[a]
        Cb = Cc_r[b]
        Cc = Cc_r[c]
        for x in range(n):
            ka = npa[x]
            kb = npb[x]
            kc = npc[x]
            fa = ka >= 0
            fb = kb >= 0
            fc = kc >= 0
            if not (fa or fb or fc):
                ca, cb, cc = Ca[x], Cb[x], Cc[x]
                if ca and cb and cc:
                    R_coarse += ps[x] * D3
                elif not (ca or cb or cc):
                    R_coarse -= ps[x] * D3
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

        sa_arr = [0] * q
        for ka, sgn in one_a:
            arr = fw_r[a][ka] if sgn == 1 else fw_b[a][ka]
            mul = D2 * sgn
            for s in range(q):
                sa_arr[s] += mul * arr[s]
        sb_arr = [0] * q
        for kb, sgn in one_b:
            arr = fw_r[b][kb] if sgn == 1 else fw_b[b][kb]
            mul = D2 * sgn
            for t in range(q):
                sb_arr[t] += mul * arr[t]
        sc_arr = [0] * q
        for kc, sgn in one_c:
            arr = fw_r[c][kc] if sgn == 1 else fw_b[c][kc]
            mul = D2 * sgn
            for u_idx in range(q):
                sc_arr[u_idx] += mul * arr[u_idx]

        cache_ab: dict[tuple[int, int], int] = {}
        cache_bc: dict[tuple[int, int], int] = {}
        cache_ac: dict[tuple[int, int], int] = {}

        for i, j, k, d_ij, d_jk, d_ik in tlist:
            s = i % q
            t = j % q
            u_idx = k % q
            R = R_coarse + sa_arr[s] + sb_arr[t] + sc_arr[u_idx]

            if two_ab:
                key = (s, t)
                val = cache_ab.get(key)
                if val is None:
                    val = 0
                    for x, ka, kb, ccx in two_ab:
                        wx = W_q[x]
                        Fa = F_q[a][ka][s]
                        Fb = F_q[b][kb][t]
                        acc = 0
                        if ccx:
                            for v in range(q):
                                acc += wx[v] * Fa[v] * Fb[v]
                            val += D * acc
                        else:
                            for v in range(q):
                                acc += wx[v] * (D - Fa[v]) * (D - Fb[v])
                            val -= D * acc
                    cache_ab[key] = val
                R += val

            if two_bc:
                key = (t, u_idx)
                val = cache_bc.get(key)
                if val is None:
                    val = 0
                    for x, kb, kc, cax in two_bc:
                        wx = W_q[x]
                        Fb = F_q[b][kb][t]
                        Fc = F_q[c][kc][u_idx]
                        acc = 0
                        if cax:
                            for v in range(q):
                                acc += wx[v] * Fb[v] * Fc[v]
                            val += D * acc
                        else:
                            for v in range(q):
                                acc += wx[v] * (D - Fb[v]) * (D - Fc[v])
                            val -= D * acc
                    cache_bc[key] = val
                R += val

            if two_ac:
                key = (s, u_idx)
                val = cache_ac.get(key)
                if val is None:
                    val = 0
                    for x, ka, kc, cbx in two_ac:
                        wx = W_q[x]
                        Fa = F_q[a][ka][s]
                        Fc = F_q[c][kc][u_idx]
                        acc = 0
                        if cbx:
                            for v in range(q):
                                acc += wx[v] * Fa[v] * Fc[v]
                            val += D * acc
                        else:
                            for v in range(q):
                                acc += wx[v] * (D - Fa[v]) * (D - Fc[v])
                            val -= D * acc
                    cache_ac[key] = val
                R += val

            for x, ka, kb, kc in three:
                wx = W_q[x]
                Fa = F_q[a][ka][s]
                Fb = F_q[b][kb][t]
                Fc = F_q[c][kc][u_idx]
                for v in range(q):
                    pa = Fa[v]
                    pb = Fb[v]
                    pc = Fc[v]
                    R += wx[v] * (pa * pb * pc - (D - pa) * (D - pb) * (D - pc))

            s_d = (
                d_ij[0] * d_jk[0] * d_ik[0]
                + d_ij[1] * d_jk[1] * d_ik[1]
                + d_ij[2] * d_jk[2] * d_ik[2]
                + d_ij[3] * d_jk[3] * d_ik[3]
                + d_ij[4] * d_jk[4] * d_ik[4]
                + d_ij[5] * d_jk[5] * d_ik[5]
                + d_ij[6] * d_jk[6] * d_ik[6]
            )
            N3 += 24 * W_flat[i] * W_flat[j] * W_flat[k] * s_d * R

    def get_P(u: int, v: int) -> int:
        au, su = divmod(u, q)
        av, sv = divmod(v, q)
        k_nb = nb_pos[au][av]
        if k_nb >= 0:
            return F_q[au][k_nb][su][sv]
        return D if Cc_r[au][av] else 0

    # N4 Case 3: single edges (i=k, j=l)
    N4_1e = 0
    for u, v, ds in edges:
        puu = get_P(u, u)
        pvv = get_P(v, v)
        diag = puu * pvv + (D - puu) * (D - pvv)
        wu = W_flat[u]
        wv = W_flat[v]
        s4 = (
            ds[0] ** 4 + ds[1] ** 4 + ds[2] ** 4 + ds[3] ** 4
            + ds[4] ** 4 + ds[5] ** 4 + ds[6] ** 4
        )
        N4_1e += 6 * wu * wu * wv * wv * s4 * diag

    # N4 Case 2: 2-paths (i=k, j!=l or j=l, i!=k)
    N4_2p = 0
    adj_list = [sorted(adj[i].items()) for i in range(m)]
    for i in range(m):
        nbrs = adj_list[i]
        ln = len(nbrs)
        if ln < 2:
            continue
        wi = W_flat[i]
        pii = get_P(i, i)
        bpii = D - pii
        wd2 = [
            (
                W_flat[j] * d[0] * d[0], W_flat[j] * d[1] * d[1], W_flat[j] * d[2] * d[2],
                W_flat[j] * d[3] * d[3], W_flat[j] * d[4] * d[4], W_flat[j] * d[5] * d[5],
                W_flat[j] * d[6] * d[6],
            )
            for j, d in nbrs
        ]
        sub = 0
        for a_idx in range(ln):
            j = nbrs[a_idx][0]
            w0, w1, w2, w3, w4, w5, w6 = wd2[a_idx]
            aj, sj = divmod(j, q)
            npj = nb_pos[aj]
            Cj = Cc_r[aj]
            Fj = F_q[aj]
            for b_idx in range(a_idx + 1, ln):
                l = nbrs[b_idx][0]
                al, sl = divmod(l, q)
                kl = npj[al]
                pjl = Fj[kl][sj][sl] if kl >= 0 else (D if Cj[al] else 0)
                u0, u1, u2, u3, u4, u5, u6 = wd2[b_idx]
                s_sq = w0 * u0 + w1 * u1 + w2 * u2 + w3 * u3 + w4 * u4 + w5 * u5 + w6 * u6
                sub += s_sq * (pii * pjl + bpii * (D - pjl))
        N4_2p += 12 * wi * wi * sub

    # N4 Case 1: distinct-vertex 4-cycles
    N4_nd = 0
    n_quads = 0
    for i in range(m):
        hi = [(j, d_ij) for j, d_ij in adj_list[i] if j > i]
        if len(hi) < 2:
            continue
        wi = W_flat[i]
        ai, si = divmod(i, q)
        npi = nb_pos[ai]
        Ci = Cc_r[ai]
        Fi = F_q[ai]
        by_k: dict[int, list] = defaultdict(list)
        for j, d_ij in hi:
            wj = W_flat[j]
            a0 = wj * d_ij[0]
            a1 = wj * d_ij[1]
            a2 = wj * d_ij[2]
            a3 = wj * d_ij[3]
            a4 = wj * d_ij[4]
            a5 = wj * d_ij[5]
            a6 = wj * d_ij[6]
            for k, d_jk in adj_list[j]:
                if k > i:
                    by_k[k].append((
                        j,
                        a0 * d_jk[0], a1 * d_jk[1], a2 * d_jk[2],
                        a3 * d_jk[3], a4 * d_jk[4], a5 * d_jk[5], a6 * d_jk[6],
                    ))
        for k, jlist in by_k.items():
            lj = len(jlist)
            if lj < 2:
                continue
            ak, sk = divmod(k, q)
            kk = npi[ak]
            pik = Fi[kk][si][sk] if kk >= 0 else (D if Ci[ak] else 0)
            bpik = D - pik
            sub = 0
            for a_idx in range(lj):
                j, v0, v1, v2, v3, v4, v5, v6 = jlist[a_idx]
                aj, sj = divmod(j, q)
                npj = nb_pos[aj]
                Cj = Cc_r[aj]
                Fj = F_q[aj]
                for b_idx in range(a_idx + 1, lj):
                    l, u0, u1, u2, u3, u4, u5, u6 = jlist[b_idx]
                    al, sl = divmod(l, q)
                    kl = npj[al]
                    pjl = Fj[kl][sj][sl] if kl >= 0 else (D if Cj[al] else 0)
                    s4 = v0 * u0 + v1 * u1 + v2 * u2 + v3 * u3 + v4 * u4 + v5 * u5 + v6 * u6
                    sub += s4 * (pik * pjl + bpik * (D - pjl))
            n_quads += (lj * (lj - 1)) // 2
            N4_nd += 24 * wi * W_flat[k] * sub

    # N5 (diamonds K_4 - e, including degenerate v1 == v2) and N6 (K_4)
    N5 = 0
    N6 = 0
    n_diamonds = 0
    n_k4s = 0
    for (v3, v4), cns in edge_cns.items():
        d34 = adj[v3][v4]
        c0, c1, c2, c3, c4, c5, c6 = d34
        w34 = W_flat[v3] * W_flat[v4]
        cns.sort()
        L = len(cns)
        pas = [
            (
                v1, W_flat[v1],
                d13[0] * d14[0], d13[1] * d14[1], d13[2] * d14[2],
                d13[3] * d14[3], d13[4] * d14[4], d13[5] * d14[5], d13[6] * d14[6],
            )
            for v1, d13, d14 in cns
        ]
        for i in range(L):
            v1, w1, a0, a1, a2, a3, a4, a5, a6 = pas[i]
            s_deg = 2 * (
                c0 * (a1 * a2 + a3 * a4 + a5 * a6)
                + c1 * (a0 * a2 + a3 * a5 + a4 * a6)
                + c2 * (a0 * a1 + a3 * a6 + a4 * a5)
                + c3 * (a0 * a4 + a1 * a5 + a2 * a6)
                + c4 * (a0 * a3 + a1 * a6 + a2 * a5)
                + c5 * (a0 * a6 + a1 * a3 + a2 * a4)
                + c6 * (a0 * a5 + a1 * a4 + a2 * a3)
            )
            p11 = get_P(v1, v1)
            N5 += 12 * w1 * w1 * w34 * (2 * p11 - D) * s_deg

            av1, sv1 = divmod(v1, q)
            np1 = nb_pos[av1]
            C1 = Cc_r[av1]
            F1 = F_q[av1]
            adj1 = adj[v1]
            for j in range(i + 1, L):
                v2, w2, b0, b1, b2, b3, b4, b5, b6 = pas[j]
                s_dist = (
                    c0 * (a1 * b2 + a2 * b1 + a3 * b4 + a4 * b3 + a5 * b6 + a6 * b5)
                    + c1 * (a0 * b2 + a2 * b0 + a3 * b5 + a5 * b3 + a4 * b6 + a6 * b4)
                    + c2 * (a0 * b1 + a1 * b0 + a3 * b6 + a6 * b3 + a4 * b5 + a5 * b4)
                    + c3 * (a0 * b4 + a4 * b0 + a1 * b5 + a5 * b1 + a2 * b6 + a6 * b2)
                    + c4 * (a0 * b3 + a3 * b0 + a1 * b6 + a6 * b1 + a2 * b5 + a5 * b2)
                    + c5 * (a0 * b6 + a6 * b0 + a1 * b3 + a3 * b1 + a2 * b4 + a4 * b2)
                    + c6 * (a0 * b5 + a5 * b0 + a1 * b4 + a4 * b1 + a2 * b3 + a3 * b2)
                )
                av2, sv2 = divmod(v2, q)
                k2 = np1[av2]
                p12 = F1[k2][sv1][sv2] if k2 >= 0 else (D if C1[av2] else 0)
                N5 += 24 * w1 * w2 * w34 * (2 * p12 - D) * s_dist
                n_diamonds += 1

                if v3 < v4 < v1 < v2 and v2 in adj1:
                    n_k4s += 1
                    d12 = adj1[v2]
                    d13 = adj1[v3]
                    d14 = adj1[v4]
                    d23 = adj[v2][v3]
                    d24 = adj[v2][v4]
                    sk4 = 0
                    for c34_i, c12_i, c13_i, c24_i, c14_i, c23_i in K4_TUPLES:
                        sk4 += (
                            d34[c34_i] * d12[c12_i] * d13[c13_i]
                            * d24[c24_i] * d14[c14_i] * d23[c23_i]
                        )
                    N6 += 48 * w1 * w2 * w34 * sk4

    return N3, N4_1e + N4_2p + N4_nd, N5, N6, n_tris, n_quads, n_diamonds, n_k4s


def brute_force_c4_int_num(P_int: list[list[int]], W_int: list[int], D: int) -> int:
    """Direct O(M^4) integer numerator of c_4(W) * W_tot^4 * D^6."""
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
                bpik = D - pik
                bpjk = D - pjk
                Pk = P_int[k]
                r_ijk = pij * pik * pjk
                b_ijk = bpij * bpik * bpjk
                for l in range(M):
                    pil = Pi[l]
                    pjl = Pj[l]
                    pkl = Pk[l]
                    red = r_ijk * pil * pjl * pkl
                    blue = b_ijk * (D - pil) * (D - pjl) * (D - pkl)
                    total += wijk * W_int[l] * (red + blue)
    return total


def run_bruteforce_selftest() -> None:
    """Verify exact O((8m)^4) equivalence of c_4(W^(8m)) - c_4(W^(m)) == (N3+N4+N5+N6) / (W_tot^4 * D^6)."""
    rng = random.Random(20261218)
    configs = [
        # (n, K, q, D, nb): exercises all 0/1/2/3-frac, triangles, 2-paths, 4-cycles, diamonds, K_4s
        (4, 3, 1, 32, [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]),
        (2, 1, 2, 32, [[1], [0]]),
        (4, 2, 1, 32, [[1, 2], [0, 3], [0, 3], [1, 2]]),
    ]
    for trial, (n, K, q, D, nb) in enumerate(configs):
        m = n * q
        nb_pos = [[-1] * n for _ in range(n)]
        for a in range(n):
            for k in range(K):
                nb_pos[a][nb[a][k]] = k

        Cc_r = [[0] * n for _ in range(n)]
        for a in range(n):
            for b in range(a, n):
                v = rng.randint(0, 1)
                Cc_r[a][b] = Cc_r[b][a] = v
        W_q = [[rng.randint(1, 5) for _ in range(q)] for _ in range(n)]
        F_q = [[[[0] * q for _ in range(q)] for _ in range(K)] for _ in range(n)]
        for a in range(n):
            for k in range(K):
                b = nb[a][k]
                if a < b:
                    rk = nb_pos[b][a]
                    for s in range(q):
                        for t in range(q):
                            v = rng.randint(4, D - 4)
                            F_q[a][k][s][t] = v
                            F_q[b][rk][t][s] = v

        W_flat = [W_q[a][s] for a in range(n) for s in range(q)]
        W_tot = sum(W_flat)
        P_base = [[0] * m for _ in range(m)]
        for u in range(m):
            au, su = divmod(u, q)
            for v in range(m):
                av, sv = divmod(v, q)
                k = nb_pos[au][av]
                P_base[u][v] = F_q[au][k][su][sv] if k >= 0 else (D if Cc_r[au][av] else 0)

        edges_raw = []
        d_mat = [[(0, 0, 0, 0, 0, 0, 0)] * m for _ in range(m)]
        for u in range(m):
            for v in range(u + 1, m):
                p = P_base[u][v]
                for _ in range(100):
                    ds = tuple(rng.randint(-2, 2) for _ in range(7))
                    if any(ds) and all(
                        0 <= p + sum(CHI[c][k] * ds[c] for c in range(7)) <= D
                        for k in range(8)
                    ):
                        edges_raw.append([u, v] + list(ds))
                        d_mat[u][v] = d_mat[v][u] = ds
                        break

        edges, adj = validate_and_build_walsh3_graph(edges_raw, n, q, m, D, Cc_r, nb_pos, F_q)
        N3, N4, N5, N6, _, _, _, _ = compute_exact_walsh3_deltas(
            n, K, q, m, D, Cc_r, nb, nb_pos, W_q, F_q, edges, adj
        )

        # Build explicit 8m x 8m Walsh-Hadamard split graphon W^(8m)
        W_split = [w for w in W_flat for _ in range(8)]
        M8 = 8 * m
        P_split = [[0] * M8 for _ in range(M8)]
        for u in range(m):
            for v in range(m):
                p = P_base[u][v]
                ds = d_mat[u][v]
                for s in range(8):
                    row = P_split[8 * u + s]
                    for t in range(8):
                        k = s ^ t
                        val = p + sum(CHI[c][k] * ds[c] for c in range(7))
                        if val < 0 or val > D:
                            raise VerificationError("Self-test split entry out of [0, D]")
                        row[8 * v + t] = val

        num_base = brute_force_c4_int_num(P_base, W_flat, D)
        num_split = brute_force_c4_int_num(P_split, W_split, D)
        f_base = Fraction(num_base, (W_tot ** 4) * (D ** 6))
        f_split = Fraction(num_split, ((8 * W_tot) ** 4) * (D ** 6))
        f_delta = Fraction(N3 + N4 + N5 + N6, (W_tot ** 4) * (D ** 6))

        if f_split - f_base != f_delta:
            raise VerificationError(
                f"Brute-force self-test {trial} FAILED: {f_split - f_base} != {f_delta}"
            )


def run_negative_controls(
    base_cert: dict,
    base_sha: str,
    split_cert: dict,
    n: int,
    q: int,
    m: int,
    D: int,
    Cc_r: list,
    nb: list,
    nb_pos: list,
    F_q: list,
    N3: int,
    N4: int,
    N5: int,
    N6: int,
    new_frac: Fraction,
) -> int:
    """Run 8 planted negative controls and verify every single one is rejected."""
    controls_passed = 0

    def expect_fail(name: str, fn) -> None:
        nonlocal controls_passed
        try:
            fn()
        except VerificationError:
            controls_passed += 1
            return
        raise AssertionError(f"Negative control '{name}' was NOT rejected!")

    edges_raw = split_cert["edges"]
    e0 = edges_raw[0]
    u0, v0 = e0[0], e0[1]
    au0, su0 = divmod(u0, q)
    av0, sv0 = divmod(v0, q)
    p0 = F_q[au0][nb_pos[au0][av0]][su0][sv0]
    amax0 = p0 if p0 <= D - p0 else D - p0

    # NC1: Sub-block amplitude out of [0, D] by 1
    def nc1() -> None:
        bad = [[u0, v0, amax0 + 1, 0, 0, 0, 0, 0, 0]]
        validate_and_build_walsh3_graph(bad, n, q, m, D, Cc_r, nb_pos, F_q)
    expect_fail("NC1_out_of_bounds_amplitude", nc1)

    # NC2: Diagonal self-loop edge (u == v)
    def nc2() -> None:
        bad = [[0, 0, 1, 0, 0, 0, 0, 0, 0]]
        validate_and_build_walsh3_graph(bad, n, q, m, D, Cc_r, nb_pos, F_q)
    expect_fail("NC2_diagonal_self_loop", nc2)

    # NC3: Duplicate edge
    def nc3() -> None:
        bad = [e0, e0]
        validate_and_build_walsh3_graph(bad, n, q, m, D, Cc_r, nb_pos, F_q)
    expect_fail("NC3_duplicate_edge", nc3)

    # NC4: Global sign flip d -> -d (flips odd-degree N3 + N5 -> -(N3 + N5) > 0, worse than base)
    def nc4() -> None:
        if (-(N3 + N5)) + N4 + N6 < 0:
            return
        raise VerificationError("Flipped sign gives positive delta (no improvement)")
    expect_fail("NC4_global_sign_flip_no_improvement", nc4)

    # NC5: Claimed numerator lowered by 1
    def nc5() -> None:
        fake = Fraction(int(split_cert["claimed_c4_num"]) - 1, int(split_cert["claimed_c4_den"]))
        if new_frac != fake:
            raise VerificationError("Claimed numerator mismatch")
    expect_fail("NC5_tampered_claimed_numerator", nc5)

    # NC6: Too-tight decimal upper bound below exact value (0.03013883006369319)
    def nc6() -> None:
        too_tight = Fraction(3013883006369319, 100000000000000000)
        if not (new_frac < too_tight):
            raise VerificationError("Exact value is not below too-tight target")
    expect_fail("NC6_too_tight_decimal_bound", nc6)

    # NC7: Tampered base certificate SHA-256
    def nc7() -> None:
        verify_base_cert(base_cert, DU2026_SHA256, "0" * 64)
    expect_fail("NC7_tampered_base_sha256", nc7)

    # NC8: Broken F_q transpose symmetry on base certificate
    def nc8() -> None:
        a = 0
        orig = F_q[a][0][0][0]
        try:
            F_q[a][0][0][0] = orig - 1 if orig > 0 else orig + 1
            verify_base_cert(base_cert, DU2026_SHA256, base_sha)
        finally:
            F_q[a][0][0][0] = orig
    expect_fail("NC8_broken_base_symmetry", nc8)

    return controls_passed


def main() -> int:
    t0 = time.perf_counter_ns()

    # 1. AST zero-float self-audit
    check_ast_zero_float(os.path.abspath(__file__))
    print("[PASS] 1/6 AST zero-float audit: 0 float literals, 0 float() calls, 0 '/' divisions")

    # 2. Load and audit base Du2026-89a certificate
    base_sha = sha256_file(DEFAULT_BASE_CERT)
    with gzip.open(DEFAULT_BASE_CERT, "rt", encoding="utf-8") as f:
        base_cert = json.load(f)
    n, K, q, m, D, W_tot, Cc_r, nb, nb_pos, W_q, F_q = verify_base_cert(
        base_cert, DU2026_SHA256, base_sha
    )
    print(
        f"[PASS] 2/6 Base [Du2026-89a] certificate verified "
        f"(m={m}, D={D}, W_sum={W_tot}, SHA-256={base_sha[:16]}...)"
    )

    # 3. Exact O((8m)^4) brute-force Fraction self-test
    run_bruteforce_selftest()
    print("[PASS] 3/6 Brute-force O((8m)^4) exact Fraction equivalence self-test: 3/3 passed")

    # 4. Load and validate sparse 3-bit Walsh amplitude certificate + exact integer N3, N4, N5, N6
    split_sha = sha256_file(DEFAULT_SPLIT_CERT)
    with gzip.open(DEFAULT_SPLIT_CERT, "rt", encoding="utf-8") as f:
        split_cert = json.load(f)
    if split_cert.get("schema") != "C89a_K4_RAMSEY_WALSH3_SPLIT_V1":
        raise VerificationError(f"Unexpected split schema: {split_cert.get('schema')}")
    if split_cert.get("base_cert_sha256") != DU2026_SHA256:
        raise VerificationError("Split cert base_cert_sha256 mismatch")
    if (
        split_cert.get("walsh_bits") != 3
        or split_cert.get("split_m") != 8 * m
        or split_cert.get("D") != D
        or split_cert.get("W_sum") != W_tot
    ):
        raise VerificationError("Split cert metadata mismatch")

    edges, adj = validate_and_build_walsh3_graph(
        split_cert["edges"], n, q, m, D, Cc_r, nb_pos, F_q
    )
    N3, N4, N5, N6, n_tris, n_quads, n_diamonds, n_k4s = compute_exact_walsh3_deltas(
        n, K, q, m, D, Cc_r, nb, nb_pos, W_q, F_q, edges, adj
    )
    if N3 != int(split_cert["claimed_n3"]):
        raise VerificationError("N3 mismatch against split certificate")
    if N4 != int(split_cert["claimed_n4"]):
        raise VerificationError("N4 mismatch against split certificate")
    if N5 != int(split_cert["claimed_n5"]):
        raise VerificationError("N5 mismatch against split certificate")
    if N6 != int(split_cert["claimed_n6"]):
        raise VerificationError("N6 mismatch against split certificate")
    N_tot = N3 + N4 + N5 + N6
    if N_tot >= 0:
        raise VerificationError("N3 + N4 + N5 + N6 is not strictly negative")

    denom_full = (W_tot ** 4) * (D ** 6)
    delta_frac = Fraction(N_tot, denom_full)
    new_frac = DU2026_FRAC + delta_frac
    claimed_frac = Fraction(int(split_cert["claimed_c4_num"]), int(split_cert["claimed_c4_den"]))
    if new_frac != claimed_frac:
        raise VerificationError("Reconstructed exact rational does not match claimed_c4_num/den")
    print(
        f"[PASS] 4/6 Exact integer N3+N4+N5+N6 computed "
        f"({len(edges)} edges, {n_tris} tris, {n_quads} quads, {n_diamonds} diamonds, {n_k4s} K4s, "
        f"SHA-256={split_sha[:16]}...)"
    )

    # 5. Strict rational improvement checks
    if not (new_frac < DU2026_FRAC):
        raise VerificationError("New bound is not strictly smaller than [Du2026-89a]")
    if not (new_frac < PR1067_FRAC):
        raise VerificationError("New bound is not strictly smaller than PR #1067")
    if not (new_frac < PR1064_DEC):
        raise VerificationError("New bound is not strictly smaller than PR #1064")
    if not (new_frac < TARGET_DEC_UB):
        raise VerificationError("New bound is not strictly smaller than target decimal upper bound")
    print("[PASS] 5/6 Strict improvement over [Du2026-89a], PR #1067, and PR #1064 verified:")
    print(f"           Live [Du2026-89a]: {format_decimal_exact(DU2026_FRAC, 20)}...")
    print(f"           Prior PR #1067:    {format_decimal_exact(PR1067_FRAC, 20)}...")
    print(f"           Open  PR #1064:    {format_decimal_exact(PR1064_DEC, 20)}...")
    print(f"           New 61440-block:   {format_decimal_exact(new_frac, 20)}...")
    print(f"           Gain vs Du2026:    -{format_decimal_exact(-delta_frac, 20)}...")
    print(f"           Gain vs PR #1064:  -{format_decimal_exact(PR1064_DEC - new_frac, 20)}...")
    print(f"           Reduced rational:  {new_frac.numerator} / {new_frac.denominator}")

    # 6. Planted negative controls
    nc_ok = run_negative_controls(
        base_cert, base_sha, split_cert,
        n, q, m, D, Cc_r, nb, nb_pos, F_q,
        N3, N4, N5, N6, new_frac,
    )
    print(f"[PASS] 6/6 Planted negative controls rejected: {nc_ok}/8")

    elapsed_ns = time.perf_counter_ns() - t0
    print(f"ALL CHECKS PASSED in {format_ms(elapsed_ns)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
