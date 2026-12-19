#!/usr/bin/env python3
"""Verify block [1, 2] in 128 parallel closed rational subintervals."""

from fractions import Fraction
import json
import multiprocessing as mp
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_c93a_lb_v1 as v

NSPLIT = 128
M_FR = Fraction(1, 1_000_000)
YT_FR = Fraction(1000)


def run_sub(k):
    cert = v._get_cert(v.BANDS[0][1])
    lo = Fraction(1) + Fraction(k, NSPLIT)
    hi = Fraction(1) + Fraction(k + 1, NSPLIT)
    m_arb = v.A(M_FR)
    stack = [(lo, hi, 0)]
    worst = None
    evals = 0
    while stack:
        a, b, dep = stack.pop()
        y0 = (a + b) / 2
        eta = v.A((b - a) / 2)
        w0, w1 = cert.W_01(v.A(y0))
        w2half = cert.W_2half(v.ball(a, b))
        lb = (w0 - abs(w1) * eta - abs(w2half) * eta * eta).lower()
        evals += 1
        if lb >= m_arb:
            val = float(lb)
            worst = val if worst is None else min(worst, val)
            continue
        if dep >= 27:
            return (k, False, float(lb), evals, (float(a), float(b)))
        mid = (a + b) / 2
        stack.append((a, mid, dep + 1))
        stack.append((mid, b, dep + 1))
    return (k, True, worst, evals, None)


def main():
    base = Path(__file__).resolve().parent
    cert_path = base / "cert_c93a_lb_v1.json"
    receipt_dir = base / "receipts_m1e6"
    data_dict = json.loads(cert_path.read_bytes())
    binding = json.loads((receipt_dir / "global.json").read_text())["binding"]
    split_dir = receipt_dir / "block1_splits"
    split_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    ctx_mp = mp.get_context("spawn")
    total_evals = 0
    worst_W = None
    done = 0
    with ctx_mp.Pool(8, initializer=v._init_worker, initargs=(data_dict, YT_FR, v.DEFAULT_ELLIPSE)) as pool:
        for k, passed, val, evals, bad in pool.imap_unordered(run_sub, range(NSPLIT), chunksize=1):
            done += 1
            total_evals += evals
            if not passed:
                print(f"FAIL sub {k}: lb={val} at {bad}", flush=True)
                return 1
            worst_W = val if worst_W is None else min(worst_W, val)
            v._write_json_atomic(split_dir / f"{k:03d}.json", {
                "sub": k, "passed": True, "worst_W": val, "evals": evals
            })
            if done % 16 == 0 or done == NSPLIT:
                print(f"  sub {done}/{NSPLIT} ({time.monotonic() - t0:.1f}s) evals={total_evals} worst_W={worst_W:.6e}", flush=True)
    v._write_json_atomic(receipt_dir / "0001.json", {
        "block": 1, "passed": True, "worst_W": worst_W, "evals": total_evals,
        "subintervals": NSPLIT, "binding": binding,
    })
    print(f"BLOCK 1 PROVED in {time.monotonic() - t0:.1f}s: evals={total_evals}, worst_W={worst_W:.6e}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
