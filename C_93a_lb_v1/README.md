# C_93a Lower Bound World Record Candidate (`v1`)

Strict lower bound on the squared positive-sign uncertainty constant in dimension one:

- **Strict radius:** `A_+(1) > 55041/100000 = 0.55041`
- **Strict bound:** `C_93a = A_+(1)^2 > 3029511681/10000000000 = 0.3029511681`
- **Live record `[Feng2026f]`:** `r = 2752003/5000000 = 0.5504006`, `C_93a > 7573520512009/25000000000000 = 0.30294082048036`
- **Exact gain in radius:** `+47/5000000 = +9.4e-6`
- **Exact gain in `C_93a`:** `+258690491/25000000000000 = +0.00001034761964` (`15.67x` larger than `[Feng2026f]`'s gain of `16512009/25000000000000` over `[AF2026b]`)

## Construction

Re-optimizes the exact rational dual witness certificate in the `[Tom2026]` v6 anti-self-dual Fourier format starting from `[Feng2026f]`'s pinned certificate (`dddf49a4e1e131b4ac1a3d1bd2c6fec9c4978f280bc5167bf327efa2716333f0`):

- Keeps all `1,130` Gaussian pair centers and widths `(a_j, s_j)` unchanged (`a_j in [2, 2048]`, `s_j in [0.2, 75]`).
- Moves the single point mass and matching cosine term to `beta = r = 55041/100000` with weight `d = 199/200`.
- Solves an L1-minimum-perturbation cutting-plane LP (`opt_l1.py`, HiGHS dual simplex via `scipy.optimize.linprog`) on a dense grid with parabolic minimum refinement to lift `W(y)` above `m = 1/1000000` with tiny perturbation `||dc||_1 = 0.229`, `max |dc_j| = 0.012`.
- Refits the degree-40 even polynomial `psi(x) = sum_{k=0}^{20} q_k x^{2k}` via Nystrom solve of `(I - K) phi = 1 - v_ac` and stores all parameters as exact rational strings (zero JSON floats).

## Rigorous Verification (Standalone `python-flint` Arb)

Verified with `verify_c93a_lb_v1.py` (standalone, does not import Tomar's checker, `ast.Assert` count = `0`, 128-bit outward-rounded `python-flint` Arb ball arithmetic, macOS-safe `spawn` multiprocessing pool, atomic per-block receipts):

- **Target parameters:** `m = 1/1000000`, `e = 1/50000000`, `YT = 1000`, Bernstein ellipse `rho_e = 11/10`, `nibp = 8`, `tail_cells = 2048`
- **Global proof:** `PASS`
  - `kappa = sqrt(2 r^2 + Si(4 pi r^2)/(2 pi)) <= [0.94400706227144064920268388426896187569 +/- 2.91e-39] < 1`
  - `sup_{[0, r]} |rho| <= [1.6194689993348828988778037564519609269e-8 +/- 9.00e-47] < e = 2e-8`
  - `2 r e / (1 - kappa) <= [3.9319958718241131070887952310775954006e-7 +/- 1.08e-45] < m = 1e-6` (`2.54x` slack)
  - `inf_{[1000, inf)} W >= [0.0022914805035427507127066969386533265924 +/- 3.07e-41] > m = 1e-6` (`2291x` slack)
- **Compact domain `[55041/100000, 1000]`:** `PASS`
  - `1,000 / 1,000` contiguous blocks verified with atomic JSON receipts under `receipts_m1e6/`
  - Block `[1, 2]` verified across `128 / 128` closed rational subintervals (`split_block1.py`, receipts under `receipts_m1e6/block1_splits/`)
  - Three quadrature/precision bands: `(100, 320)`, `(400, 620)`, `(1000, 1250)`
  - Total certified interval evaluations: `798,531`
  - Smallest certified lower bound across all intervals: `1.00004798733646e-06 >= 1/1000000`
  - Runtime: `~368s` for blocks `0, 2..999` (8 workers) + `474.5s` for block `1` split 128 ways (8 workers) + `50.7s` for `--combine --negative-controls`
- **Planted negative controls:** `8 / 8` rejected
  1. `negative_gauss_width` (`a_0 = -2`)
  2. `pm_beta_below_r` (`beta = 1/2 < r`)
  3. `corrupted_psi_rho_violation` (`psi[0] += 1/1000`)
  4. `inflated_pm_tail_violation` (`d = 1001/1000`)
  5. `m_below_rhs_threshold` (`m = 1/10000000`)
  6. `float_in_cert_r` (`r` encoded as JSON float)
  7. `overclaimed_r_kappa_ge_1` (`r = 7/10`)
  8. `planted_W_dip_block_1_2` (`c_0 += 1`)

## Artifacts & SHA-256

| File | SHA-256 |
| ---- | ------- |
| `cert_c93a_lb_v1.json` | `f2afb04b58fac1bb94f3846ac557f250e08b24831b03004519e869f4eb471a5d` |
| `verify_c93a_lb_v1.py` | `9425535c43449d33ba4a95e4ef0fc16002688ee0ce82e9a299168d5920bb7723` |
| `split_block1.py` | `78c778919883db14eb4aa94d0c25fee7c1335bde93430818be1cdd02e8a47266` |
| `receipt_c93a_lb_v1.json` | `f360d4041e6a253ac34278a0417a37522a42aaf11e12a564bde084796a6d5ef4` |
| `opt_l1.py` | `36fbb9b1367d682e2c5cd3b182828a47f054f434c81fb191117c49cc4dede387` |

## Reproduce

```sh
PY=/Users/ntiruviluamala/math-wave/C_36a_v1/.venv/bin/python
$PY verify_c93a_lb_v1.py cert_c93a_lb_v1.json --m 1/1000000 --e 2/100000000 --workers 8 --receipt-dir receipts_m1e6
$PY split_block1.py
$PY verify_c93a_lb_v1.py cert_c93a_lb_v1.json --m 1/1000000 --e 2/100000000 --receipt-dir receipts_m1e6 --combine --negative-controls --receipt receipt_c93a_lb_v1.json
```
