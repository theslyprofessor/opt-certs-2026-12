#!/usr/bin/env python3
"""
Exact zero-float pure-stdlib streaming verifier for C_59a (bidisc Bohr radius K_2) lower bound.

Certifies a swap-symmetric sparse Agler-Herglotz SDP / matrix-cube certificate
at base radius r0 = p0 / q0 with exact dyadic weight majorization, exact integer
Gram-residual Cholesky PD proofs (Gershgorin strict diagonal dominance), exact
Newman discrete-Parseval tail bound, and exact Kirschenman rescaling to s >= r0.

Streams valid RFC 8259 JSON line-by-line from certificate.json.gz so peak memory
remains compact (< 50 MB RSS on Apple Silicon) while verifying all PD blocks in
exact Python int and fractions.Fraction arithmetic.

Zero float literals, zero float calls, zero math imports, zero assert statements.
"""

import gzip
import json
import operator
import pathlib
import sys
import time
from fractions import Fraction


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def strict_int(v, ctx):
    if type(v) is not int:
        raise ValueError(f"Non-integer value in {ctx}: {v!r}")
    return v


def exact_isqrt(n):
    """Exact floor(sqrt(n)) in pure Python int without importing math."""
    require(type(n) is int and n >= 0, "exact_isqrt requires non-negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            require(x * x <= n and (x + 1) * (x + 1) > n, "exact_isqrt invariant failed")
            return x
        x = y


def exact_sqrt_upper(n, prec_pow10=24):
    """Exact rational upper bound ceil(sqrt(n) * 10^p) / 10^p using exact_isqrt."""
    require(type(n) is int and n >= 0, "exact_sqrt_upper requires non-negative integer")
    scale = 10 ** prec_pow10
    target = n * scale * scale
    root = exact_isqrt(target)
    if root * root < target:
        root += 1
    require(root * root >= target, "sqrt upper bound invariant failed")
    return Fraction(root, scale)


def exact_dyadic_weight_upper(r_num, r_den, dm, wbits, override_wd=None):
    """Compute and certify integer wd such that wd / 2^wbits >= (r_num / r_den)^dm."""
    num = (r_num ** dm) << wbits
    den_dm = r_den ** dm
    wd = ((num + den_dm - 1) // den_dm) if override_wd is None else strict_int(override_wd, "override_wd")
    require(wd > 0 and wd * den_dm >= num, f"weight majorization failed for degree {dm}")
    return wd


def exact_newman_tail_upper(K, r_frac, n_cut=80, include_tail=True):
    """
    Rigorous rational upper bound on T_{K+1}(r) = 2 * sum_{n >= K+1} sqrt(n) * r^n.
    Uses exact_isqrt ceiling for K+1 <= n <= n_cut, and 2*sqrt(n) <= n + 1 for n > n_cut
    with closed-form sum_{n >= M} (n + 1) r^n = r^M * ((M + 1)/(1 - r) + r/(1 - r)^2).
    """
    require(include_tail, "Newman tail cannot be omitted")
    require(Fraction(0, 1) < r_frac < Fraction(1, 1), "r must be in (0, 1)")
    require(n_cut >= K + 1, "n_cut must be >= K + 1")
    tot = Fraction(0, 1)
    r_pow = r_frac ** (K + 1)
    for n in range(K + 1, n_cut + 1):
        tot += 2 * exact_sqrt_upper(n) * r_pow
        r_pow *= r_frac
    M = n_cut + 1
    require(4 * M <= (M + 1) * (M + 1), "tail bound inequality 2*sqrt(M) <= M + 1 failed")
    om = Fraction(1, 1) - r_frac
    rem = r_pow * (Fraction(M + 1, 1) / om + r_frac / (om * om))
    return tot + rem


def canon_monomials(K):
    return [(a, n - a) for n in range(K + 1) for a in range(n, -1, -1)]


def unpack_lower(lower, n, ctx):
    require(type(lower) is list and len(lower) == n, f"{ctx}: bad row count")
    mat = [[0] * n for _ in range(n)]
    for i in range(n):
        row = lower[i]
        require(type(row) is list and len(row) == i + 1, f"{ctx}: bad row {i} length")
        for j in range(i + 1):
            v = strict_int(row[j], f"{ctx}[{i}][{j}]")
            mat[i][j] = v
            mat[j][i] = v
    return mat


def verify_pd_gram_residual(Aint, witness, ctx):
    """
    Prove symmetric integer matrix Aint is strictly positive definite via:
        R = 2^(2*t) * (Lambda Aint Lambda) - 2^(sh) * (L L^T)
    where Lambda = diag(2^k_i), k_i >= 0, t >= 0, sh >= 0 even, L lower-triangular int.
    Strict diagonal dominance of R implies R > 0 by Gershgorin's theorem, hence
    2^(2*t) * Lambda Aint Lambda = 2^sh L L^T + R > 0, hence Aint > 0.
    """
    n = len(Aint)
    require(n > 0, f"{ctx}: empty matrix")
    require(type(witness) is dict, f"{ctx}: witness must be dict")
    k = witness.get("k")
    t = strict_int(witness.get("t"), f"{ctx}.t")
    sh = strict_int(witness.get("sh"), f"{ctx}.sh")
    L = witness.get("L")
    require(t >= 0 and sh >= 0 and (sh & 1) == 0, f"{ctx}: invalid t={t}, sh={sh}")
    require(type(k) is list and len(k) == n, f"{ctx}: bad k length")
    require(type(L) is list and len(L) == n, f"{ctx}: bad L length")

    k_int = [strict_int(ki, f"{ctx}.k[{i}]") for i, ki in enumerate(k)]
    for i, ki in enumerate(k_int):
        require(ki >= 0, f"{ctx}: negative k[{i}]")
        require(Aint[i][i] > 0, f"{ctx}: non-positive diagonal at {i}")

    L_rows = []
    for i in range(n):
        row = L[i]
        require(type(row) is list and len(row) == i + 1, f"{ctx}: bad L[{i}] length")
        L_rows.append([strict_int(v, f"{ctx}.L[{i}][{j}]") for j, v in enumerate(row)])

    mul = operator.mul
    two_t = 2 * t
    off_sums = [0] * n
    diag_r = [0] * n
    for i in range(n):
        ki = k_int[i]
        Li = L_rows[i]
        Arow = Aint[i]
        dot_ii = sum(map(mul, Li, Li))
        d_val = (Arow[i] << (2 * ki + two_t)) - (dot_ii << sh)
        require(d_val > 0, f"{ctx}: non-positive residual diagonal at row {i}")
        diag_r[i] = d_val
        for j in range(i):
            Lj = L_rows[j]
            dot_ij = sum(map(mul, Li, Lj))
            r_ij = (Arow[j] << (ki + k_int[j] + two_t)) - (dot_ij << sh)
            a_ij = -r_ij if r_ij < 0 else r_ij
            off_sums[i] += a_ij
            off_sums[j] += a_ij

    for i in range(n):
        require(
            diag_r[i] > off_sums[i],
            f"{ctx}: strict diagonal dominance failed at row {i} (diag={diag_r[i]}, off={off_sums[i]})",
        )


def _read_kv_line(f, expected_key):
    raw = f.readline()
    require(raw != "", f"unexpected EOF waiting for key {expected_key!r}")
    s = raw.strip()
    if s.endswith(","):
        s = s[:-1]
    prefix = f'"{expected_key}":'
    require(s.startswith(prefix), f"expected key {expected_key!r}, got {s[:40]!r}")
    return json.loads(s[len(prefix):])


def verify_cert_stream(cert_path, skip_cubes=False, mut=None):
    """
    Stream and verify certificate.json.gz line-by-line (valid RFC 8259 JSON).
    Optional `mut` dict is used ONLY by planted-error negative controls to inject
    a targeted mutation without holding a duplicate copy of the certificate in RAM.
    """
    mcfg = {} if mut is None else mut

    with gzip.open(cert_path, "rt", encoding="ascii") as f:
        open_brace = f.readline().strip()
        require(open_brace == "{", "certificate JSON must start with '{' on line 1")

        fmt = _read_kv_line(f, "format")
        require(fmt == "c59a-swap-sparse-agler-v3", f"unexpected certificate format: {fmt!r}")
        K = strict_int(_read_kv_line(f, "K"), "K")
        sbits = strict_int(_read_kv_line(f, "sbits"), "sbits")
        wbits = strict_int(_read_kv_line(f, "wbits"), "wbits")
        require(K >= 2 and sbits >= 2 and wbits >= 1, "invalid K/sbits/wbits")
        den = 1 << sbits
        half_den = den >> 1
        require(2 * half_den == den, "sbits parity check failed")

        r0_pair = _read_kv_line(f, "r0")
        B_pair = _read_kv_line(f, "B")
        s_pair = _read_kv_line(f, "s_rescaled")

        if "r0" in mcfg:
            r0_pair = mcfg["r0"]
        if "B" in mcfg:
            B_pair = mcfg["B"]
        if "s_rescaled" in mcfg:
            s_pair = mcfg["s_rescaled"]
        if mcfg.get("r0_bump"):
            bump = max(1, r0_pair[1] // (10 ** 9))
            r0_pair = [r0_pair[0] + bump, r0_pair[1]]
            s_pair = list(r0_pair)
        if mcfg.get("B_drop"):
            B_pair = [B_pair[0] - (1 << 32), B_pair[1]]
        if mcfg.get("s_nudge"):
            s_pair = [s_pair[0] + 1, s_pair[1]]
        if mcfg.get("s_below_r0"):
            s_pair = [r0_pair[0] - 1, r0_pair[1]]

        require(type(r0_pair) is list and len(r0_pair) == 2, "bad r0")
        require(type(B_pair) is list and len(B_pair) == 2, "bad B")
        require(type(s_pair) is list and len(s_pair) == 2, "bad s_rescaled")

        r_num = strict_int(r0_pair[0], "r0[0]")
        r_den = strict_int(r0_pair[1], "r0[1]")
        B_num = strict_int(B_pair[0], "B[0]")
        B_den = strict_int(B_pair[1], "B[1]")
        s_num = strict_int(s_pair[0], "s[0]")
        s_den = strict_int(s_pair[1], "s[1]")

        require(0 < r_num < r_den, "r0 out of (0, 1)")
        require(B_num > 0 and B_den == den, "B must be positive with denominator 2^sbits")
        require(0 < s_num < s_den, "s_rescaled out of (0, 1)")

        r0 = Fraction(r_num, r_den)
        B_frac = Fraction(B_num, B_den)
        s_frac = Fraction(s_num, s_den)
        require(s_frac >= r0, "s_rescaled must be >= r0")

        # Exact base radius Newman tail budget + Kirschenman rescaling budget
        include_tail = not mcfg.get("omit_tail", False)
        tail_r0 = exact_newman_tail_upper(K, r0, include_tail=include_tail)
        slack_r0 = Fraction(1, 1) - B_frac - tail_r0
        require(slack_r0 > Fraction(0, 1), f"base radius r0 budget failed: 1 - B - T = {slack_r0}")

        rescaled_sum = (s_frac / r0) * B_frac
        for n in range(2, K + 1):
            diff_pow = (s_frac ** n) - s_frac * (r0 ** (n - 1))
            require(diff_pow >= Fraction(0, 1), "rescaling monotonicity failed")
            rescaled_sum += 2 * exact_sqrt_upper(n) * diff_pow
        tail_s = exact_newman_tail_upper(K, s_frac, include_tail=include_tail)
        rescaled_sum += tail_s
        slack_s = Fraction(1, 1) - rescaled_sum
        require(slack_s > Fraction(0, 1), f"rescaled radius s budget failed: 1 - RHS = {slack_s}")

        # Precompute monomial index structures and exact dyadic weights w_d >= r0^d
        mons = canon_monomials(K)
        N = len(mons)
        idx = {m: i for i, m in enumerate(mons)}
        deg = [a + b for a, b in mons]
        sw = [idx[(b, a)] for a, b in mons]
        sh1 = [idx.get((a + 1, b), -1) for a, b in mons]
        e1 = idx[(1, 0)]
        e2 = idx[(0, 1)]

        w_num = {}
        for dm in range(2, K + 1):
            ov = None
            if mcfg.get("weight_underbound") and dm == 2:
                ov = exact_dyadic_weight_upper(r_num, r_den, 2, wbits) - 1
            w_num[dm] = exact_dyadic_weight_upper(r_num, r_den, dm, wbits, override_wd=ov)

        # 1. Read and verify Z0_lower, build D1(Z0) into M1_int, then immediately free Z0
        Z0_raw = _read_kv_line(f, "Z0_lower")
        if mcfg.get("Z0_border_nonzero"):
            Z0_raw[1][0] = 1
        if mcfg.get("Z0_swap_broken"):
            Z0_raw[1][1] += 1
        Z0 = unpack_lower(Z0_raw, N, "Z0")
        del Z0_raw
        for a in range(N):
            require(Z0[a][0] == 0 and Z0[0][a] == 0, f"Z0 border placeholder nonzero at {a}")
            sa = sw[a]
            for b in range(a + 1):
                require(Z0[a][b] == Z0[sa][sw[b]], f"Z0 swap symmetry failed at ({a}, {b})")

        M1_int = [[0] * N for _ in range(N)]
        f_z0 = (2 * r_den) << wbits
        for a in range(N):
            sa = sh1[a]
            for b in range(N):
                sb = sh1[b]
                vi = -Z0[a][b]
                if sa != -1 and sb != -1:
                    vi += Z0[sa][sb]
                if vi != 0:
                    M1_int[a][b] = vi * f_z0
        del Z0

        M1_int[0][0] += B_num * (r_den << wbits)
        b_edge = r_num << (sbits + wbits)
        M1_int[e1][0] -= b_edge
        M1_int[0][e1] -= b_edge
        M1_int[e2][0] -= b_edge
        M1_int[0][e2] -= b_edge

        # 2. Stream cube array line-by-line: verify each block PD immediately and discard!
        cube_hdr = f.readline().strip()
        require(cube_hdr == '"cube":[', f"expected '\"cube\":[' line, got {cube_hdr!r}")
        expected_ms = [i for i in range(N) if deg[i] >= 2]
        Zm_dicts = {}
        f_pq = 2 * r_den

        while True:
            raw = f.readline()
            require(raw != "", "unexpected EOF inside cube array")
            s = raw.strip()
            if s in ("]", "],"):
                break
            if s.endswith(","):
                s = s[:-1]
            cb = json.loads(s)
            require(type(cb) is dict, "cube entry must be dict")
            m_idx = strict_int(cb.get("m"), "cube.m")

            if mcfg.get("drop_last_cube") and m_idx == expected_ms[-1]:
                continue
            require(m_idx not in Zm_dicts, f"duplicate cube entry for m={m_idx}")
            require(0 <= m_idx < N and deg[m_idx] >= 2, f"invalid cube monomial m={m_idx}")

            if mcfg.get("Zm_swap_broken") and m_idx == expected_ms[0]:
                cb["Z"][0][2] += 1
            if mcfg.get("cube_P_nonpos") and m_idx == expected_ms[0]:
                cb["P_lower"][0][0] = -abs(cb["P_lower"][0][0]) - 1
            if mcfg.get("H3a_support_drop") and m_idx == expected_ms[0]:
                cb["Rd"] = cb["Rd"][:-1]
                cb["P_lower"] = cb["P_lower"][:-1]
            if mcfg.get("cube_sh_odd") and m_idx == expected_ms[0]:
                cb["w"]["sh"] += 1

            z_entries = cb.get("Z")
            require(type(z_entries) is list, f"cube[{m_idx}].Z not list")
            zd = {}
            for entry in z_entries:
                require(type(entry) is list and len(entry) == 3, f"bad Z entry in m={m_idx}")
                a = strict_int(entry[0], f"Z[{m_idx}].a")
                b = strict_int(entry[1], f"Z[{m_idx}].b")
                v = strict_int(entry[2], f"Z[{m_idx}].v")
                require(1 <= a < N and 1 <= b < N, f"Z index out of range in m={m_idx}: ({a},{b})")
                require((a, b) not in zd, f"duplicate Z entry in m={m_idx}: ({a},{b})")
                if v != 0:
                    zd[(a, b)] = v
            Zm_dicts[m_idx] = zd

            rd_raw = cb.get("Rd")
            cd_raw = cb.get("Cd")
            require(type(rd_raw) is list and type(cd_raw) is list, f"bad Rd/Cd at m={m_idx}")
            rd = [strict_int(x, f"Rd[{m_idx}]") for x in rd_raw]
            cd = [strict_int(x, f"Cd[{m_idx}]") for x in cd_raw]
            nr = len(rd)
            nc = len(cd)
            require(len(set(rd)) == nr and all(0 <= x < N for x in rd), f"invalid Rd at m={m_idx}")
            require(len(set(cd)) == nc and all(0 <= x < N for x in cd), f"invalid Cd at m={m_idx}")

            P_int = unpack_lower(cb.get("P_lower"), nr, f"P[{m_idx}]")
            Q_int = unpack_lower(cb.get("Q_lower"), nc, f"Q[{m_idx}]")

            wm = w_num[deg[m_idx]] * f_pq
            for i in range(nr):
                ga = rd[i]
                rowP = P_int[i]
                rowM = M1_int[ga]
                for j in range(nr):
                    rowM[rd[j]] -= wm * rowP[j]
            for i in range(nc):
                ga = cd[i]
                rowQ = Q_int[i]
                rowM = M1_int[ga]
                for j in range(nc):
                    rowM[cd[j]] -= wm * rowQ[j]

            if not skip_cubes:
                D1 = {}
                for (x, yv), v in zd.items():
                    D1[(x, yv)] = D1.get((x, yv), 0) - v
                    mx = mons[x]
                    my = mons[yv]
                    if mx[0] >= 1 and my[0] >= 1:
                        px = idx[(mx[0] - 1, mx[1])]
                        py = idx[(my[0] - 1, my[1])]
                        D1[(px, py)] = D1.get((px, py), 0) + v
                D1[(m_idx, 0)] = D1.get((m_idx, 0), 0) - half_den

                r_pos = {g: i for i, g in enumerate(rd)}
                c_pos = {g: i for i, g in enumerate(cd)}
                ntot = nr + nc
                C_int = [[0] * ntot for _ in range(ntot)]
                for i in range(nr):
                    rowP = P_int[i]
                    rowC = C_int[i]
                    for j in range(nr):
                        rowC[j] = rowP[j]
                for i in range(nc):
                    rowQ = Q_int[i]
                    rowC = C_int[nr + i]
                    for j in range(nc):
                        rowC[nr + j] = rowQ[j]

                for (a, b), v in D1.items():
                    if v == 0:
                        continue
                    require(
                        a in r_pos and b in c_pos,
                        f"H3a support violation at m={mons[m_idx]}: D_1(Z_m)[{mons[a]}, {mons[b]}] = {v} != 0",
                    )
                    ri = r_pos[a]
                    ci = c_pos[b]
                    C_int[ri][nr + ci] = v
                    C_int[nr + ci][ri] = v

                verify_pd_gram_residual(C_int, cb.get("w"), f"cube[{m_idx}]")
                del C_int, D1
            del P_int, Q_int, cb

        # 3. Verify cube completeness and exact swap equivariance Z_{sw[m]} == S Z_m S
        require(len(Zm_dicts) == len(expected_ms), "bad cube count")
        require(sorted(Zm_dicts.keys()) == expected_ms, "cube monomial set mismatch")
        for m_idx in expected_ms:
            sm = sw[m_idx]
            z1 = Zm_dicts[m_idx]
            z2 = Zm_dicts[sm]
            require(len(z1) == len(z2), f"Z swap size mismatch at m={m_idx}")
            for (a, b), v in z1.items():
                require(z2.get((sw[a], sw[b])) == v, f"Z swap equivariance failed at m={m_idx}, ({a},{b})")
        del Zm_dicts

        # 4. Read M1_witness and certify main LMI M1_tilde > 0 (H4)
        M1_witness = _read_kv_line(f, "M1_witness")
        if mcfg.get("M1_L_corrupt"):
            M1_witness["L"][0][0] += 1 << 44
        verify_pd_gram_residual(M1_int, M1_witness, "M1")
        del M1_int, M1_witness

        close_brace = f.readline().strip()
        require(close_brace == "}", f"expected closing '}}', got {close_brace!r}")
        trailing = f.read().strip()
        require(trailing == "", "unexpected trailing content after JSON root")

    return {
        "K": K,
        "N": N,
        "num_cubes": len(expected_ms),
        "r0": r0,
        "B": B_frac,
        "s": s_frac,
        "tail_r0": tail_r0,
        "slack_r0": slack_r0,
        "tail_s": tail_s,
        "slack_s": slack_s,
    }


def fmt_dec(frac, digits=16):
    """Exact decimal formatting of a Fraction without using float()."""
    neg = frac < Fraction(0, 1)
    f = -frac if neg else frac
    scale = 10 ** digits
    scaled = (f.numerator * scale) // f.denominator
    int_part = scaled // scale
    frac_part = scaled % scale
    sign = "-" if neg else ""
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


def run_negative_controls(cert_path):
    """Run 15/15 planted-error negative controls via streaming verifier (zero deepcopy)."""
    controls = [
        ("NC01_s_above_live_UB", {"s_rescaled": [302825279491, 10 ** 12]}, True),
        ("NC02_s_nudge_breaks_slack", {"s_nudge": True}, True),
        ("NC03_r0_too_high", {"r0_bump": True}, True),
        ("NC04_B_too_small", {"B_drop": True}, True),
        ("NC05_Z0_border_nonzero", {"Z0_border_nonzero": True}, True),
        ("NC06_Z0_swap_broken", {"Z0_swap_broken": True}, True),
        ("NC07_Zm_swap_broken", {"Zm_swap_broken": True}, True),
        ("NC08_cube_block_dropped", {"drop_last_cube": True}, True),
        ("NC09_cube_P_nonpos", {"cube_P_nonpos": True}, False),
        ("NC10_H3a_support_drop", {"H3a_support_drop": True}, False),
        ("NC11_M1_witness_corrupt", {"M1_L_corrupt": True}, True),
        ("NC12_cube_witness_sh_odd", {"cube_sh_odd": True}, False),
        ("NC13_rescaling_s_below_r0", {"s_below_r0": True}, True),
        ("NC14_weight_majorization_underbound", {"weight_underbound": True}, True),
        ("NC15_newman_tail_omitted", {"omit_tail": True}, True),
    ]
    passed = 0
    for name, mut, fast_skip in controls:
        rejected = False
        reason = ""
        try:
            verify_cert_stream(cert_path, skip_cubes=fast_skip, mut=mut)
        except Exception as exc:
            rejected = True
            reason = str(exc)
        require(rejected, f"NEGATIVE CONTROL FAILED (unexpectedly accepted): {name}")
        passed += 1
        print(f"  [PASS] {name}: rejected ({reason[:76]})")
    return passed, len(controls)


def main():
    t0 = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve().parent
    cert_path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else here / "certificate.json.gz"

    res = verify_cert_stream(cert_path, skip_cubes=False)
    t_cert = (time.monotonic_ns() - t0) // 1_000_000
    print(f"ACCEPT: C_59a (K_2) >= {res['s'].numerator}/{res['s'].denominator} = {fmt_dec(res['s'], 15)}")
    print(f"  Degree K = {res['K']} (N = {res['N']} monomials, 1 Main LMI + {res['num_cubes']} sparse cube blocks = {1 + res['num_cubes']} PD blocks)")
    print(f"  Base radius r0 = {res['r0'].numerator}/{res['r0'].denominator} = {fmt_dec(res['r0'], 16)}")
    print(f"  Truncation bound B = {res['B'].numerator}/{res['B'].denominator} = {fmt_dec(res['B'], 16)}")
    print(f"  Base tail T_{res['K'] + 1}(r0) <= {fmt_dec(res['tail_r0'], 16)}, base slack = {fmt_dec(res['slack_r0'], 16)}")
    print(f"  Rescaled radius s  = {res['s'].numerator}/{res['s'].denominator} = {fmt_dec(res['s'], 16)}, rescaled slack = {fmt_dec(res['slack_s'], 16)}")
    print(f"  Certificate verification time: {t_cert} ms")

    print("Running planted-error negative controls:")
    nc_pass, nc_total = run_negative_controls(cert_path)
    t_tot = (time.monotonic_ns() - t0) // 1_000_000
    print(f"ALL CHECKS PASSED ({nc_pass}/{nc_total} negative controls rejected, total time {t_tot} ms)")


if __name__ == "__main__":
    main()
