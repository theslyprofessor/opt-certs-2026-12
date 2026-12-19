#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <Accelerate/Accelerate.h>

#define N_CELLS 3506176
#define M_FFT   8388608
#define LOG2M   23
#define LBFGS_M 25
#define D_DENOM (1LL << 53)

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* ---------- Exact 3-prime 60-bit NTT/CRT ---------- */
static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
}
static uint64_t pow_mod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    while (e) {
        if (e & 1) r = mul_mod(r, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return r;
}
static void ntt(int n, uint64_t *a, uint64_t mod, uint64_t prim, int inv) {
    for (int i = 1, j = 0; i < n; i++) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) { uint64_t t = a[i]; a[i] = a[j]; a[j] = t; }
    }
    for (int len = 2; len <= n; len <<= 1) {
        uint64_t wlen = pow_mod(prim, (mod - 1) / len, mod);
        if (inv) wlen = pow_mod(wlen, mod - 2, mod);
        int half = len >> 1;
        for (int i = 0; i < n; i += len) {
            uint64_t w = 1;
            for (int j = 0; j < half; j++) {
                uint64_t u = a[i + j];
                uint64_t v = mul_mod(a[i + j + half], w, mod);
                uint64_t x = u + v; if (x >= mod) x -= mod;
                uint64_t y = (u >= v) ? (u - v) : (u + mod - v);
                a[i + j] = x; a[i + j + half] = y;
                w = mul_mod(w, wlen, mod);
            }
        }
    }
    if (inv) {
        uint64_t inv_n = pow_mod(n, mod - 2, mod);
        for (int i = 0; i < n; i++) a[i] = mul_mod(a[i], inv_n, mod);
    }
}

static void print_u128(__uint128_t x) {
    if (x == 0) { putchar('0'); return; }
    char buf[64]; int p = 0;
    while (x > 0) { buf[p++] = '0' + (int)(x % 10); x /= 10; }
    while (p--) putchar(buf[p]);
}

typedef struct {
    __uint128_t maxM;
    int best_m;
    int best_kT; /* k in T(k) = sum H_i (D - H_{i-k}); m = N-1+k_T, k_S = -k_T */
    int ties;
    double Q;
} ExactResult;

static ExactResult exact_xcorr(const int64_t *H, __uint128_t *c_out) {
    const uint64_t P1 = 4179340454199820289ULL; /* 29 * 2^57 + 1, g=3 */
    const uint64_t P2 = 1945555039024054273ULL; /* 27 * 2^56 + 1, g=5 */
    const uint64_t P3 = 469762049ULL;           /*  7 * 2^26 + 1, g=3 */

    uint64_t *a = (uint64_t *)calloc(M_FFT, sizeof(uint64_t));
    uint64_t *b = (uint64_t *)calloc(M_FFT, sizeof(uint64_t));
    uint64_t *r1_arr = (uint64_t *)malloc((2 * N_CELLS - 1) * sizeof(uint64_t));
    uint64_t *r2_arr = (uint64_t *)malloc((2 * N_CELLS - 1) * sizeof(uint64_t));
    uint64_t *r3_arr = (uint64_t *)malloc((2 * N_CELLS - 1) * sizeof(uint64_t));

    /* Prime 1 */
    for (int i = 0; i < N_CELLS; i++) {
        a[i] = (uint64_t)H[i] % P1;
        b[i] = (uint64_t)(D_DENOM - H[N_CELLS - 1 - i]) % P1;
    }
    ntt(M_FFT, a, P1, 3, 0); ntt(M_FFT, b, P1, 3, 0);
    for (int i = 0; i < M_FFT; i++) a[i] = mul_mod(a[i], b[i], P1);
    ntt(M_FFT, a, P1, 3, 1);
    memcpy(r1_arr, a, (2 * N_CELLS - 1) * sizeof(uint64_t));

    /* Prime 2 */
    memset(a, 0, M_FFT * sizeof(uint64_t));
    memset(b, 0, M_FFT * sizeof(uint64_t));
    for (int i = 0; i < N_CELLS; i++) {
        a[i] = (uint64_t)H[i] % P2;
        b[i] = (uint64_t)(D_DENOM - H[N_CELLS - 1 - i]) % P2;
    }
    ntt(M_FFT, a, P2, 5, 0); ntt(M_FFT, b, P2, 5, 0);
    for (int i = 0; i < M_FFT; i++) a[i] = mul_mod(a[i], b[i], P2);
    ntt(M_FFT, a, P2, 5, 1);
    memcpy(r2_arr, a, (2 * N_CELLS - 1) * sizeof(uint64_t));

    /* Prime 3 */
    memset(a, 0, M_FFT * sizeof(uint64_t));
    memset(b, 0, M_FFT * sizeof(uint64_t));
    for (int i = 0; i < N_CELLS; i++) {
        a[i] = (uint64_t)H[i] % P3;
        b[i] = (uint64_t)(D_DENOM - H[N_CELLS - 1 - i]) % P3;
    }
    ntt(M_FFT, a, P3, 3, 0); ntt(M_FFT, b, P3, 3, 0);
    for (int i = 0; i < M_FFT; i++) a[i] = mul_mod(a[i], b[i], P3);
    ntt(M_FFT, a, P3, 3, 1);
    memcpy(r3_arr, a, (2 * N_CELLS - 1) * sizeof(uint64_t));

    free(a); free(b);

    uint64_t inv12 = pow_mod(P1 % P2, P2 - 2, P2);
    __uint128_t P12 = (__uint128_t)P1 * P2;
    uint64_t inv12_3 = pow_mod((uint64_t)(P12 % P3), P3 - 2, P3);

    __uint128_t maxM = 0;
    int best_m = 0, ties = 0;
    for (int m = 0; m < 2 * N_CELLS - 1; m++) {
        uint64_t r1 = r1_arr[m], r2 = r2_arr[m], r3 = r3_arr[m];
        uint64_t t2 = mul_mod((r2 + P2 - (r1 % P2)) % P2, inv12, P2);
        __uint128_t x12 = (__uint128_t)r1 + (__uint128_t)t2 * P1;
        uint64_t x12_mod3 = (uint64_t)(x12 % P3);
        uint64_t t3 = mul_mod((r3 + P3 - x12_mod3) % P3, inv12_3, P3);
        __uint128_t val = x12 + (__uint128_t)t3 * P12;
        if (c_out) c_out[m] = val;
        if (val > maxM) { maxM = val; best_m = m; ties = 1; }
        else if (val == maxM) { ties++; }
    }
    free(r1_arr); free(r2_arr); free(r3_arr);

    ExactResult res;
    res.maxM = maxM;
    res.best_m = best_m;
    res.best_kT = best_m - (N_CELLS - 1);
    res.ties = ties;
    double denom = 0.5 * (double)N_CELLS * (double)D_DENOM * (double)D_DENOM;
    res.Q = (double)maxM / denom;
    return res;
}

/* ---------- Accelerate RFFT helpers ---------- */
static FFTSetupD g_fft;
static double *g_buf;
static DSPDoubleSplitComplex g_C;
static double g_scale_conv;

static void init_fft(void) {
    g_fft = vDSP_create_fftsetupD(LOG2M, kFFTRadix2);
    g_buf = (double *)calloc(M_FFT, sizeof(double));
    g_C.realp = (double *)calloc(M_FFT / 2, sizeof(double));
    g_C.imagp = (double *)calloc(M_FFT / 2, sizeof(double));

    DSPDoubleSplitComplex tmp;
    tmp.realp = (double *)calloc(M_FFT / 2, sizeof(double));
    tmp.imagp = (double *)calloc(M_FFT / 2, sizeof(double));
    memset(g_buf, 0, M_FFT * sizeof(double));
    g_buf[0] = 1.0;
    vDSP_ctozD((const DSPDoubleComplex *)g_buf, 2, &tmp, 1, M_FFT / 2);
    vDSP_fft_zripD(g_fft, &tmp, 1, LOG2M, kFFTDirection_Forward);
    g_C.realp[0] = tmp.realp[0] * tmp.realp[0];
    g_C.imagp[0] = tmp.imagp[0] * tmp.imagp[0];
    for (int k = 1; k < M_FFT / 2; k++) {
        double ar = tmp.realp[k], ai = tmp.imagp[k];
        g_C.realp[k] = ar * ar - ai * ai;
        g_C.imagp[k] = 2.0 * ar * ai;
    }
    vDSP_fft_zripD(g_fft, &g_C, 1, LOG2M, kFFTDirection_Inverse);
    vDSP_ztocD(&g_C, 1, (DSPDoubleComplex *)g_buf, 2, M_FFT / 2);
    g_scale_conv = 1.0 / g_buf[0];
    free(tmp.realp); free(tmp.imagp);
    printf("FFT calibrated: raw[0]=%.1f, scale=%.12e\n", g_buf[0], g_scale_conv);
}

static void rfft_forward(const double *x, int len, DSPDoubleSplitComplex *out) {
    memcpy(g_buf, x, (size_t)len * sizeof(double));
    if (len < M_FFT) memset(g_buf + len, 0, (size_t)(M_FFT - len) * sizeof(double));
    vDSP_ctozD((const DSPDoubleComplex *)g_buf, 2, out, 1, M_FFT / 2);
    vDSP_fft_zripD(g_fft, out, 1, LOG2M, kFFTDirection_Forward);
}

static void rfft_forward_rev(const double *x, int len, DSPDoubleSplitComplex *out) {
    for (int i = 0; i < len; i++) g_buf[i] = x[len - 1 - i];
    if (len < M_FFT) memset(g_buf + len, 0, (size_t)(M_FFT - len) * sizeof(double));
    vDSP_ctozD((const DSPDoubleComplex *)g_buf, 2, out, 1, M_FFT / 2);
    vDSP_fft_zripD(g_fft, out, 1, LOG2M, kFFTDirection_Forward);
}

/* Compute corr[i] = sum_{m=i}^{i+N-1} p[m] * v[m-i] for i = 0..N-1 */
static void compute_corr(const DSPDoubleSplitComplex *P_hat,
                         const DSPDoubleSplitComplex *V_hat,
                         double *out_n) {
    g_C.realp[0] = P_hat->realp[0] * V_hat->realp[0];
    g_C.imagp[0] = P_hat->imagp[0] * V_hat->imagp[0];
    for (int k = 1; k < M_FFT / 2; k++) {
        double pr = P_hat->realp[k], pi = P_hat->imagp[k];
        double vr = V_hat->realp[k], vi = V_hat->imagp[k];
        g_C.realp[k] = pr * vr + pi * vi;
        g_C.imagp[k] = pi * vr - pr * vi;
    }
    vDSP_fft_zripD(g_fft, &g_C, 1, LOG2M, kFFTDirection_Inverse);
    vDSP_ztocD(&g_C, 1, (DSPDoubleComplex *)g_buf, 2, M_FFT / 2);
    vDSP_vsmulD(g_buf, 1, &g_scale_conv, out_n, 1, N_CELLS);
}

/* ---------- Problem state ---------- */
typedef struct {
    double *h0;
    double *lb;
    double *ub;
    double *rho0;
    double Q0;
    DSPDoubleSplitComplex H0_hat;
    DSPDoubleSplitComplex RG0_hat;
    DSPDoubleSplitComplex D_hat;
    DSPDoubleSplitComplex RD_hat;
    DSPDoubleSplitComplex P_hat;
    DSPDoubleSplitComplex TMP_hat;
    double *u_buf;
    double *p_buf;
    double *corr1;
    double *corr2;
} Problem;

static double eval_fg(Problem *prob, const double *d, double beta,
                      double *grad, double *true_delta_out) {
    rfft_forward(d, N_CELLS, &prob->D_hat);
    rfft_forward_rev(d, N_CELLS, &prob->RD_hat);

    /* Delta_hat = D_hat * RG0_hat - (H0_hat + D_hat) * RD_hat */
    g_C.realp[0] = prob->D_hat.realp[0] * prob->RG0_hat.realp[0]
                 - (prob->H0_hat.realp[0] + prob->D_hat.realp[0]) * prob->RD_hat.realp[0];
    g_C.imagp[0] = prob->D_hat.imagp[0] * prob->RG0_hat.imagp[0]
                 - (prob->H0_hat.imagp[0] + prob->D_hat.imagp[0]) * prob->RD_hat.imagp[0];
    for (int k = 1; k < M_FFT / 2; k++) {
        double dr = prob->D_hat.realp[k], di = prob->D_hat.imagp[k];
        double rgr = prob->RG0_hat.realp[k], rgi = prob->RG0_hat.imagp[k];
        double hr = prob->H0_hat.realp[k] + dr, hi = prob->H0_hat.imagp[k] + di;
        double rdr = prob->RD_hat.realp[k], rdi = prob->RD_hat.imagp[k];
        g_C.realp[k] = (dr * rgr - di * rgi) - (hr * rdr - hi * rdi);
        g_C.imagp[k] = (dr * rgi + di * rgr) - (hr * rdi + hi * rdr);
    }
    vDSP_fft_zripD(g_fft, &g_C, 1, LOG2M, kFFTDirection_Inverse);
    vDSP_ztocD(&g_C, 1, (DSPDoubleComplex *)prob->u_buf, 2, M_FFT / 2);

    double scale = (2.0 / (double)N_CELLS) * g_scale_conv;
    double umax = -1e300;
    const double *rho0 = prob->rho0;
    double *u = prob->u_buf;
    int num_m = 2 * N_CELLS - 1;
    for (int m = 0; m < num_m; m++) {
        double um = rho0[m] + scale * u[m];
        u[m] = um;
        if (um > umax) umax = um;
    }
    if (true_delta_out) *true_delta_out = umax;

    double sum_exp = 0.0;
    double *p = prob->p_buf;
    for (int m = 0; m < num_m; m++) {
        double z = beta * (u[m] - umax);
        double e = (z > -700.0) ? exp(z) : 0.0;
        p[m] = e;
        sum_exp += e;
    }
    double fval = umax + log(sum_exp) / beta;

    if (grad) {
        double inv_sum = 1.0 / sum_exp;
        vDSP_vsmulD(p, 1, &inv_sum, p, 1, num_m);
        rfft_forward(p, num_m, &prob->P_hat);

        /* TMP_hat = R_hat = RG0_hat - RD_hat */
        for (int k = 0; k < M_FFT / 2; k++) {
            prob->TMP_hat.realp[k] = prob->RG0_hat.realp[k] - prob->RD_hat.realp[k];
            prob->TMP_hat.imagp[k] = prob->RG0_hat.imagp[k] - prob->RD_hat.imagp[k];
        }
        compute_corr(&prob->P_hat, &prob->TMP_hat, prob->corr1);

        /* TMP_hat = H_hat = H0_hat + D_hat */
        for (int k = 0; k < M_FFT / 2; k++) {
            prob->TMP_hat.realp[k] = prob->H0_hat.realp[k] + prob->D_hat.realp[k];
            prob->TMP_hat.imagp[k] = prob->H0_hat.imagp[k] + prob->D_hat.imagp[k];
        }
        compute_corr(&prob->P_hat, &prob->TMP_hat, prob->corr2);

        double gscale = 2.0 / (double)N_CELLS;
        const double *c1 = prob->corr1, *c2 = prob->corr2;
        for (int i = 0; i < N_CELLS; i++) {
            grad[i] = gscale * (c1[i] - c2[N_CELLS - 1 - i]);
        }
    }
    return fval;
}

/* Exact projection onto {d : lb[i] <= d[i] <= ub[i], sum(d) == 0} */
static void project_capped_simplex(const Problem *prob, double *d) {
    const double *lb = prob->lb, *ub = prob->ub;
    double lo = 1e300, hi = -1e300;
    double sum0 = 0.0;
    for (int i = 0; i < N_CELLS; i++) {
        double a = d[i] - ub[i];
        double b = d[i] - lb[i];
        if (a < lo) lo = a;
        if (b > hi) hi = b;
        sum0 += d[i];
    }
    double lam = sum0 / (double)N_CELLS;
    if (lam < lo) lam = lo;
    if (lam > hi) lam = hi;

    for (int it = 0; it < 60; it++) {
        double s = 0.0, c_kahan = 0.0;
        int nfree = 0;
        for (int i = 0; i < N_CELLS; i++) {
            double v = d[i] - lam;
            double term;
            if (v <= lb[i]) term = lb[i];
            else if (v >= ub[i]) term = ub[i];
            else { term = v; nfree++; }
            double y = term - c_kahan;
            double t = s + y;
            c_kahan = (t - s) - y;
            s = t;
        }
        if (fabs(s) < 1e-18) break;
        if (s > 0.0) lo = lam;
        else hi = lam;
        double next_lam;
        if (nfree > 0) {
            next_lam = lam + s / (double)nfree;
            if (next_lam <= lo || next_lam >= hi) next_lam = 0.5 * (lo + hi);
        } else {
            next_lam = 0.5 * (lo + hi);
        }
        if (fabs(next_lam - lam) <= 1e-20 * (1.0 + fabs(lam))) { lam = next_lam; break; }
        lam = next_lam;
    }
    for (int i = 0; i < N_CELLS; i++) {
        double v = d[i] - lam;
        if (v < lb[i]) v = lb[i];
        else if (v > ub[i]) v = ub[i];
        d[i] = v;
    }
}

/* Compute projected gradient on tangent cone of capped simplex */
static double compute_proj_grad(const Problem *prob, const double *d, const double *g, double *pg) {
    const double *lb = prob->lb, *ub = prob->ub;
    double sum_g = 0.0;
    int nfree = 0;
    for (int i = 0; i < N_CELLS; i++) {
        if (d[i] > lb[i] + 1e-18 && d[i] < ub[i] - 1e-18) {
            sum_g += g[i];
            nfree++;
        }
    }
    double mu = (nfree > 0) ? (sum_g / (double)nfree) : 0.0;
    /* One refinement pass including bound coords with inward-pointing reduced grad */
    sum_g = 0.0; nfree = 0;
    for (int i = 0; i < N_CELLS; i++) {
        double rg = g[i] - mu;
        if ((d[i] <= lb[i] + 1e-18 && rg > 0.0) || (d[i] >= ub[i] - 1e-18 && rg < 0.0)) {
            pg[i] = 0.0;
        } else {
            pg[i] = 1.0; /* mark free */
            sum_g += g[i];
            nfree++;
        }
    }
    mu = (nfree > 0) ? (sum_g / (double)nfree) : 0.0;
    double pgnorm2 = 0.0;
    for (int i = 0; i < N_CELLS; i++) {
        if (pg[i] != 0.0) {
            double v = g[i] - mu;
            pg[i] = v;
            pgnorm2 += v * v;
        }
    }
    return pgnorm2;
}

static void run_lbfgs(Problem *prob, double *d, double beta, int max_iters,
                      double *best_d, double *best_true_delta) {
    double *g = (double *)malloc(N_CELLS * sizeof(double));
    double *pg = (double *)malloc(N_CELLS * sizeof(double));
    double *dir = (double *)malloc(N_CELLS * sizeof(double));
    double *d_new = (double *)malloc(N_CELLS * sizeof(double));
    double *g_new = (double *)malloc(N_CELLS * sizeof(double));

    double *S_hist[LBFGS_M], *Y_hist[LBFGS_M];
    double rho[LBFGS_M], alpha_buf[LBFGS_M];
    for (int m = 0; m < LBFGS_M; m++) {
        S_hist[m] = (double *)malloc(N_CELLS * sizeof(double));
        Y_hist[m] = (double *)malloc(N_CELLS * sizeof(double));
    }
    int hist_len = 0, hist_head = 0;

    double true_delta = 0.0;
    double f = eval_fg(prob, d, beta, g, &true_delta);
    if (true_delta < *best_true_delta) {
        *best_true_delta = true_delta;
        memcpy(best_d, d, N_CELLS * sizeof(double));
    }
    printf("  [beta=%.2e] iter=0 f=%.12e true_Q=%.18f (dQ=%.6e)\n",
           beta, f, prob->Q0 + true_delta, true_delta);

    for (int iter = 1; iter <= max_iters; iter++) {
        double pgnorm2 = compute_proj_grad(prob, d, g, pg);
        if (pgnorm2 < 1e-40) break;

        memcpy(dir, pg, N_CELLS * sizeof(double));
        for (int k = hist_len - 1; k >= 0; k--) {
            int idx = (hist_head - 1 - (hist_len - 1 - k) + LBFGS_M) % LBFGS_M;
            double dot = 0.0;
            const double *sk = S_hist[idx];
            for (int i = 0; i < N_CELLS; i++) dot += sk[i] * dir[i];
            alpha_buf[k] = rho[idx] * dot;
            const double *yk = Y_hist[idx];
            double a = alpha_buf[k];
            for (int i = 0; i < N_CELLS; i++) dir[i] -= a * yk[i];
        }
        double gamma = 1.0;
        if (hist_len > 0) {
            int last = (hist_head - 1 + LBFGS_M) % LBFGS_M;
            double sy = 0.0, yy = 0.0;
            const double *sl = S_hist[last], *yl = Y_hist[last];
            for (int i = 0; i < N_CELLS; i++) { sy += sl[i] * yl[i]; yy += yl[i] * yl[i]; }
            if (yy > 1e-40 && sy > 0.0) gamma = sy / yy;
            else gamma = (0.1 / beta) / (sqrt(pgnorm2) + 1e-30);
        } else {
            gamma = (0.2 / beta) / (sqrt(pgnorm2) + 1e-30);
        }
        for (int i = 0; i < N_CELLS; i++) dir[i] *= gamma;
        for (int k = 0; k < hist_len; k++) {
            int idx = (hist_head - 1 - (hist_len - 1 - k) + LBFGS_M) % LBFGS_M;
            double dot = 0.0;
            const double *yk = Y_hist[idx];
            for (int i = 0; i < N_CELLS; i++) dot += yk[i] * dir[i];
            double b = rho[idx] * dot;
            double diff = alpha_buf[k] - b;
            const double *sk = S_hist[idx];
            for (int i = 0; i < N_CELLS; i++) dir[i] += sk[i] * diff;
        }

        /* Negate, mask active bounds, zero-mean over free set */
        double sum_dir = 0.0; int nfree = 0;
        const double *lb = prob->lb, *ub = prob->ub;
        for (int i = 0; i < N_CELLS; i++) {
            dir[i] = -dir[i];
            if ((d[i] <= lb[i] + 1e-18 && dir[i] < 0.0) || (d[i] >= ub[i] - 1e-18 && dir[i] > 0.0)) {
                dir[i] = 0.0;
            } else {
                sum_dir += dir[i];
                nfree++;
            }
        }
        double mean_dir = (nfree > 0) ? (sum_dir / (double)nfree) : 0.0;
        double gdotd = 0.0;
        for (int i = 0; i < N_CELLS; i++) {
            if (dir[i] != 0.0) dir[i] -= mean_dir;
            gdotd += g[i] * dir[i];
        }
        if (gdotd >= 0.0) {
            hist_len = 0;
            double sc = (0.1 / beta) / (sqrt(pgnorm2) + 1e-30);
            gdotd = 0.0;
            for (int i = 0; i < N_CELLS; i++) {
                dir[i] = -sc * pg[i];
                gdotd += g[i] * dir[i];
            }
        }

        double step = 1.0;
        int accepted = 0;
        double f_new = f, td_new = true_delta;
        for (int ls = 0; ls < 40; ls++) {
            for (int i = 0; i < N_CELLS; i++) d_new[i] = d[i] + step * dir[i];
            project_capped_simplex(prob, d_new);
            f_new = eval_fg(prob, d_new, beta, g_new, &td_new);
            if (f_new <= f + 1e-4 * step * gdotd) {
                accepted = 1;
                break;
            }
            step *= 0.5;
        }
        if (!accepted) {
            if (hist_len > 0) { hist_len = 0; continue; }
            printf("  [beta=%.2e] iter=%d line search stalled\n", beta, iter);
            break;
        }

        double sy = 0.0;
        double *sh = S_hist[hist_head], *yh = Y_hist[hist_head];
        for (int i = 0; i < N_CELLS; i++) {
            double si = d_new[i] - d[i];
            double yi = g_new[i] - g[i];
            sh[i] = si; yh[i] = yi;
            sy += si * yi;
        }
        if (sy > 1e-40) {
            rho[hist_head] = 1.0 / sy;
            hist_head = (hist_head + 1) % LBFGS_M;
            if (hist_len < LBFGS_M) hist_len++;
        }

        memcpy(d, d_new, N_CELLS * sizeof(double));
        memcpy(g, g_new, N_CELLS * sizeof(double));
        f = f_new;
        true_delta = td_new;
        if (true_delta < *best_true_delta) {
            *best_true_delta = true_delta;
            memcpy(best_d, d, N_CELLS * sizeof(double));
        }

        if (iter % 20 == 0 || iter == max_iters) {
            printf("  [beta=%.2e] iter=%d f=%.12e true_Q=%.18f (best_dQ=%.6e, step=%.2e)\n",
                   beta, iter, f, prob->Q0 + true_delta, *best_true_delta, step);
        }
    }

    free(g); free(pg); free(dir); free(d_new); free(g_new);
    for (int m = 0; m < LBFGS_M; m++) { free(S_hist[m]); free(Y_hist[m]); }
}

/* Exact mass-preserving integer rounding */
static void round_exact_mass(const int64_t *H, const double *best_d, int64_t *H_cand,
                             int *changed_out, int64_t *min_di_out, int64_t *max_di_out) {
    __int128 sum = 0;
    __int128 target = (__int128)(N_CELLS / 2) * (__int128)D_DENOM;
    double *frac_err = (double *)malloc(N_CELLS * sizeof(double));
    for (int i = 0; i < N_CELLS; i++) {
        double di_f = best_d[i] * (double)D_DENOM;
        int64_t di = (int64_t)llround(di_f);
        int64_t nw = H[i] + di;
        if (nw < 0) { nw = 0; frac_err[i] = 0.0; }
        else if (nw > D_DENOM) { nw = D_DENOM; frac_err[i] = 0.0; }
        else { frac_err[i] = di_f - (double)di; }
        H_cand[i] = nw;
        sum += nw;
    }
    int64_t rem = (int64_t)(target - sum);
    printf("  Rounding initial mass defect: %lld\n", (long long)rem);
    /* Fix defect greedily on interior cells with largest matching fractional error */
    while (rem != 0) {
        int dir_sign = (rem > 0) ? 1 : -1;
        /* Pick threshold to fix all at once if possible, or do passes */
        for (int i = 0; i < N_CELLS && rem != 0; i++) {
            if (dir_sign > 0 && H_cand[i] < D_DENOM && frac_err[i] > 0.25) {
                H_cand[i]++; frac_err[i] -= 1.0; rem--;
            } else if (dir_sign < 0 && H_cand[i] > 0 && frac_err[i] < -0.25) {
                H_cand[i]--; frac_err[i] += 1.0; rem++;
            }
        }
        if (rem != 0) {
            for (int i = 0; i < N_CELLS && rem != 0; i++) {
                if (dir_sign > 0 && H_cand[i] < D_DENOM) {
                    H_cand[i]++; rem--;
                } else if (dir_sign < 0 && H_cand[i] > 0) {
                    H_cand[i]--; rem++;
                }
            }
        }
    }
    free(frac_err);

    int changed = 0;
    int64_t min_di = 0, max_di = 0;
    for (int i = 0; i < N_CELLS; i++) {
        int64_t di = H_cand[i] - H[i];
        if (di != 0) changed++;
        if (di < min_di) min_di = di;
        if (di > max_di) max_di = di;
    }
    *changed_out = changed;
    *min_di_out = min_di;
    *max_di_out = max_di;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    const char *in_path  = (argc > 1) ? argv[1] : "/tmp/c1b_work/sam2026n.i64le";
    const char *out_path = (argc > 2) ? argv[2] : "/tmp/c1b_work/opt_3p5m.i64le";
    int num_passes = (argc > 3) ? atoi(argv[3]) : 3;

    int64_t *H = (int64_t *)malloc(N_CELLS * sizeof(int64_t));
    FILE *fp = fopen(in_path, "rb");
    if (!fp) { perror("fopen in"); return 1; }
    if (fread(H, sizeof(int64_t), N_CELLS, fp) != N_CELLS) { perror("fread"); return 1; }
    fclose(fp);

    init_fft();

    __uint128_t *c0 = (__uint128_t *)malloc((2 * N_CELLS - 1) * sizeof(__uint128_t));
    Problem prob;
    prob.h0   = (double *)malloc(N_CELLS * sizeof(double));
    prob.lb   = (double *)malloc(N_CELLS * sizeof(double));
    prob.ub   = (double *)malloc(N_CELLS * sizeof(double));
    prob.rho0 = (double *)malloc((2 * N_CELLS - 1) * sizeof(double));
    prob.u_buf = (double *)malloc(M_FFT * sizeof(double));
    prob.p_buf = (double *)malloc(M_FFT * sizeof(double));
    prob.corr1 = (double *)malloc(N_CELLS * sizeof(double));
    prob.corr2 = (double *)malloc(N_CELLS * sizeof(double));

    prob.H0_hat.realp  = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.H0_hat.imagp  = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.RG0_hat.realp = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.RG0_hat.imagp = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.D_hat.realp   = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.D_hat.imagp   = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.RD_hat.realp  = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.RD_hat.imagp  = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.P_hat.realp   = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.P_hat.imagp   = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.TMP_hat.realp = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.TMP_hat.imagp = (double *)malloc((M_FFT / 2) * sizeof(double));

    double *d = (double *)calloc(N_CELLS, sizeof(double));
    double *best_d = (double *)calloc(N_CELLS, sizeof(double));
    int64_t *H_cand = (int64_t *)malloc(N_CELLS * sizeof(int64_t));

    double t_start = now_sec();
    ExactResult best_exact = exact_xcorr(H, c0);
    printf("Initial exact Q = %.18f (kT=%d, ties=%d, elapsed=%.2fs)\n",
           best_exact.Q, best_exact.best_kT, best_exact.ties, now_sec() - t_start);
    printf("Initial exact M = "); print_u128(best_exact.maxM); printf("\n");

    double betas_pass[3][6] = {
        {1e15, 3e15, 1e16, 3e16, 1e17, 3e17},
        {3e15, 1e16, 3e16, 1e17, 3e17, 1e18},
        {1e16, 3e16, 1e17, 3e17, 1e18, 3e18}
    };
    int iters_pass[3][6] = {
        {50, 60, 60, 70, 70, 70},
        {50, 60, 60, 70, 70, 70},
        {50, 60, 60, 70, 70, 70}
    };

    double invD = 1.0 / (double)D_DENOM;
    double inv_denom_exact = 2.0 / ((double)N_CELLS * (double)D_DENOM * (double)D_DENOM);

    for (int pass = 0; pass < num_passes; pass++) {
        printf("\n=== PASS %d (base exact Q = %.18f) ===\n", pass + 1, best_exact.Q);
        prob.Q0 = best_exact.Q;
        for (int i = 0; i < N_CELLS; i++) {
            double hi = (double)H[i] * invD;
            prob.h0[i] = hi;
            prob.lb[i] = -hi;
            prob.ub[i] = 1.0 - hi;
        }
        for (int m = 0; m < 2 * N_CELLS - 1; m++) {
            prob.rho0[m] = -((double)(best_exact.maxM - c0[m])) * inv_denom_exact;
        }
        rfft_forward(prob.h0, N_CELLS, &prob.H0_hat);
        double *g0 = (double *)malloc(N_CELLS * sizeof(double));
        for (int i = 0; i < N_CELLS; i++) g0[i] = 1.0 - prob.h0[i];
        rfft_forward_rev(g0, N_CELLS, &prob.RG0_hat);
        free(g0);

        memset(d, 0, N_CELLS * sizeof(double));
        memset(best_d, 0, N_CELLS * sizeof(double));
        double best_true_delta = 0.0;

        /* Finite-difference gradient check on pass 0 */
        if (pass == 0) {
            double *gchk = (double *)malloc(N_CELLS * sizeof(double));
            eval_fg(&prob, d, 1e10, gchk, NULL);
            int idxs[3] = {12345, 1000000, 2500000};
            for (int ti = 0; ti < 3; ti++) {
                int idx = idxs[ti];
                double eps = 1e-10;
                d[idx] = eps; double fp = eval_fg(&prob, d, 1e10, NULL, NULL);
                d[idx] = -eps; double fm = eval_fg(&prob, d, 1e10, NULL, NULL);
                d[idx] = 0.0;
                double fd = (fp - fm) / (2.0 * eps);
                printf("Grad check idx=%d (h0=%.4f): analytic=%.10e, fd=%.10e, ratio=%.8f\n",
                       idx, prob.h0[idx], gchk[idx], fd, gchk[idx] / fd);
            }
            free(gchk);
        }

        int p_idx = (pass < 3) ? pass : 2;
        for (int s = 0; s < 6; s++) {
            run_lbfgs(&prob, d, betas_pass[p_idx][s], iters_pass[p_idx][s],
                      best_d, &best_true_delta);
        }

        int changed = 0;
        int64_t min_di = 0, max_di = 0;
        round_exact_mass(H, best_d, H_cand, &changed, &min_di, &max_di);

        __uint128_t *c_new = (__uint128_t *)malloc((2 * N_CELLS - 1) * sizeof(__uint128_t));
        ExactResult er = exact_xcorr(H_cand, c_new);
        printf("PASS %d rounded exact Q = %.18f (dQ = %.6e, kT=%d, ties=%d, changed=%d, d_range=[%lld, %lld])\n",
               pass + 1, er.Q, er.Q - best_exact.Q, er.best_kT, er.ties, changed,
               (long long)min_di, (long long)max_di);
        printf("PASS %d exact M = ", pass + 1); print_u128(er.maxM); printf("\n");

        if (er.maxM < best_exact.maxM) {
            memcpy(H, H_cand, N_CELLS * sizeof(int64_t));
            memcpy(c0, c_new, (2 * N_CELLS - 1) * sizeof(__uint128_t));
            best_exact = er;
            FILE *fout = fopen(out_path, "wb");
            if (fout) {
                fwrite(H, sizeof(int64_t), N_CELLS, fout);
                fclose(fout);
                printf("Saved improved witness to %s\n", out_path);
            }
        } else {
            printf("No exact improvement in pass %d; stopping.\n", pass + 1);
            free(c_new);
            break;
        }
        free(c_new);
    }

    printf("\nFINAL EXACT M = "); print_u128(best_exact.maxM);
    printf("\nFINAL kT = %d, ties = %d, Q = %.18f (total %.2fs)\n",
           best_exact.best_kT, best_exact.ties, best_exact.Q, now_sec() - t_start);
    return 0;
}
