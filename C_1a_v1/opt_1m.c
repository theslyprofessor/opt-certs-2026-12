#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <Accelerate/Accelerate.h>

#define N_CELLS 1048576
#define M_FFT   (2 * N_CELLS)
#define LOG2M   21
#define LBFGS_M 30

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
    __uint128_t S;
    __uint128_t maxM;
    int bestk;
    int ties;
    double Q;
} ExactResult;

static ExactResult exact_autoconv(const int64_t *w, __uint128_t *c_out) {
    const uint64_t P1 = 4179340454199820289ULL; /* 29 * 2^57 + 1, g=3 */
    const uint64_t P2 = 1945555039024054273ULL; /* 27 * 2^56 + 1, g=5 */
    const uint64_t P3 = 469762049ULL;           /*  7 * 2^26 + 1, g=3 */

    uint64_t *a1 = (uint64_t *)calloc(M_FFT, sizeof(uint64_t));
    uint64_t *a2 = (uint64_t *)calloc(M_FFT, sizeof(uint64_t));
    uint64_t *a3 = (uint64_t *)calloc(M_FFT, sizeof(uint64_t));
    __uint128_t S = 0;
    for (int i = 0; i < N_CELLS; i++) {
        uint64_t v = (uint64_t)w[i];
        S += v;
        a1[i] = v % P1;
        a2[i] = v % P2;
        a3[i] = v % P3;
    }
    ntt(M_FFT, a1, P1, 3, 0); for (int i = 0; i < M_FFT; i++) a1[i] = mul_mod(a1[i], a1[i], P1); ntt(M_FFT, a1, P1, 3, 1);
    ntt(M_FFT, a2, P2, 5, 0); for (int i = 0; i < M_FFT; i++) a2[i] = mul_mod(a2[i], a2[i], P2); ntt(M_FFT, a2, P2, 5, 1);
    ntt(M_FFT, a3, P3, 3, 0); for (int i = 0; i < M_FFT; i++) a3[i] = mul_mod(a3[i], a3[i], P3); ntt(M_FFT, a3, P3, 3, 1);

    uint64_t inv12 = pow_mod(P1 % P2, P2 - 2, P2);
    __uint128_t P12 = (__uint128_t)P1 * P2;
    uint64_t inv12_3 = pow_mod((uint64_t)(P12 % P3), P3 - 2, P3);

    __uint128_t maxM = 0;
    int bestk = 0, ties = 0;
    for (int k = 0; k < 2 * N_CELLS - 1; k++) {
        uint64_t r1 = a1[k], r2 = a2[k], r3 = a3[k];
        uint64_t t2 = mul_mod((r2 + P2 - (r1 % P2)) % P2, inv12, P2);
        __uint128_t x12 = (__uint128_t)r1 + (__uint128_t)t2 * P1;
        uint64_t x12_mod3 = (uint64_t)(x12 % P3);
        uint64_t t3 = mul_mod((r3 + P3 - x12_mod3) % P3, inv12_3, P3);
        __uint128_t val = x12 + (__uint128_t)t3 * P12;
        if (c_out) c_out[k] = val;
        if (val > maxM) { maxM = val; bestk = k; ties = 1; }
        else if (val == maxM) { ties++; }
    }
    free(a1); free(a2); free(a3);

    ExactResult res;
    res.S = S;
    res.maxM = maxM;
    res.bestk = bestk;
    res.ties = ties;
    res.Q = (2.0 * (double)N_CELLS * (double)maxM) / ((double)S * (double)S);
    return res;
}

/* ---------- Accelerate RFFT helpers ---------- */
static FFTSetupD g_fft;
static double *g_buf;
static DSPDoubleSplitComplex g_A, g_B, g_C;
static double g_scale_conv;

static void init_fft(void) {
    g_fft = vDSP_create_fftsetupD(LOG2M, kFFTRadix2);
    g_buf = (double *)calloc(M_FFT, sizeof(double));
    g_A.realp = (double *)calloc(M_FFT / 2, sizeof(double));
    g_A.imagp = (double *)calloc(M_FFT / 2, sizeof(double));
    g_B.realp = (double *)calloc(M_FFT / 2, sizeof(double));
    g_B.imagp = (double *)calloc(M_FFT / 2, sizeof(double));
    g_C.realp = (double *)calloc(M_FFT / 2, sizeof(double));
    g_C.imagp = (double *)calloc(M_FFT / 2, sizeof(double));
    /* Calibrate scale factor using impulse [1, 0, ...] * [1, 0, ...] */
    memset(g_buf, 0, M_FFT * sizeof(double));
    g_buf[0] = 1.0;
    vDSP_ctozD((const DSPDoubleComplex *)g_buf, 2, &g_A, 1, M_FFT / 2);
    vDSP_fft_zripD(g_fft, &g_A, 1, LOG2M, kFFTDirection_Forward);
    g_C.realp[0] = g_A.realp[0] * g_A.realp[0];
    g_C.imagp[0] = g_A.imagp[0] * g_A.imagp[0];
    for (int k = 1; k < M_FFT / 2; k++) {
        double ar = g_A.realp[k], ai = g_A.imagp[k];
        g_C.realp[k] = ar * ar - ai * ai;
        g_C.imagp[k] = 2.0 * ar * ai;
    }
    vDSP_fft_zripD(g_fft, &g_C, 1, LOG2M, kFFTDirection_Inverse);
    vDSP_ztocD(&g_C, 1, (DSPDoubleComplex *)g_buf, 2, M_FFT / 2);
    g_scale_conv = 1.0 / g_buf[0];
    printf("FFT calibrated: raw[0]=%.1f, scale=%.12e\n", g_buf[0], g_scale_conv);
}

static void rfft_forward(const double *x, int len, DSPDoubleSplitComplex *out) {
    memcpy(g_buf, x, (size_t)len * sizeof(double));
    if (len < M_FFT) memset(g_buf + len, 0, (size_t)(M_FFT - len) * sizeof(double));
    vDSP_ctozD((const DSPDoubleComplex *)g_buf, 2, out, 1, M_FFT / 2);
    vDSP_fft_zripD(g_fft, out, 1, LOG2M, kFFTDirection_Forward);
}

/* Compute out = (2*W0*D + D*D) where W0_hat is precomputed forward FFT of w0_norm,
   and D_hat is forward FFT of delta. */
static void compute_delta_conv(const DSPDoubleSplitComplex *W0_hat,
                               const DSPDoubleSplitComplex *D_hat,
                               double *out_2n) {
    g_C.realp[0] = (2.0 * W0_hat->realp[0] + D_hat->realp[0]) * D_hat->realp[0];
    g_C.imagp[0] = (2.0 * W0_hat->imagp[0] + D_hat->imagp[0]) * D_hat->imagp[0];
    for (int k = 1; k < M_FFT / 2; k++) {
        double ar = 2.0 * W0_hat->realp[k] + D_hat->realp[k];
        double ai = 2.0 * W0_hat->imagp[k] + D_hat->imagp[k];
        double br = D_hat->realp[k];
        double bi = D_hat->imagp[k];
        g_C.realp[k] = ar * br - ai * bi;
        g_C.imagp[k] = ar * bi + ai * br;
    }
    vDSP_fft_zripD(g_fft, &g_C, 1, LOG2M, kFFTDirection_Inverse);
    vDSP_ztocD(&g_C, 1, (DSPDoubleComplex *)out_2n, 2, M_FFT / 2);
    vDSP_vsmulD(out_2n, 1, &g_scale_conv, out_2n, 1, 2 * N_CELLS - 1);
}

/* Compute corr[i] = sum_{k=i}^{i+N-1} p[k] * w[k-i] for i = 0..N-1
   given P_hat = FFT(p) and W_hat = FFT(w) */
static void compute_corr(const DSPDoubleSplitComplex *P_hat,
                         const DSPDoubleSplitComplex *W_hat,
                         double *out_n) {
    g_C.realp[0] = P_hat->realp[0] * W_hat->realp[0];
    g_C.imagp[0] = P_hat->imagp[0] * W_hat->imagp[0];
    for (int k = 1; k < M_FFT / 2; k++) {
        double pr = P_hat->realp[k], pi = P_hat->imagp[k];
        double wr = W_hat->realp[k], wi = W_hat->imagp[k];
        g_C.realp[k] = pr * wr + pi * wi;
        g_C.imagp[k] = pi * wr - pr * wi;
    }
    vDSP_fft_zripD(g_fft, &g_C, 1, LOG2M, kFFTDirection_Inverse);
    vDSP_ztocD(&g_C, 1, (DSPDoubleComplex *)g_buf, 2, M_FFT / 2);
    vDSP_vsmulD(g_buf, 1, &g_scale_conv, out_n, 1, N_CELLS);
}

/* ---------- Residual-space objective + gradient ---------- */
typedef struct {
    double *w0_norm;
    double *r0;
    DSPDoubleSplitComplex W0_hat;
    double Q0;
    double coeff_scale; /* 2*N / Q0 */
    double *u_buf;
    double *p_buf;
    DSPDoubleSplitComplex D_hat;
    DSPDoubleSplitComplex W_hat;
    DSPDoubleSplitComplex P_hat;
} Problem;

static double eval_fg(Problem *prob, const double *d, double beta,
                      double *grad, double *true_rel_out) {
    double eta = 0.0;
    for (int i = 0; i < N_CELLS; i++) eta += d[i];

    rfft_forward(d, N_CELLS, &prob->D_hat);
    compute_delta_conv(&prob->W0_hat, &prob->D_hat, prob->u_buf);

    double umax = -1e300;
    double cs = prob->coeff_scale;
    const double *r0 = prob->r0;
    double *u = prob->u_buf;
    for (int k = 0; k < 2 * N_CELLS - 1; k++) {
        double uk = r0[k] + cs * u[k];
        u[k] = uk;
        if (uk > umax) umax = uk;
    }

    double denom = (1.0 + eta) * (1.0 + eta);
    if (true_rel_out) *true_rel_out = (umax - eta * (2.0 + eta)) / denom;

    double sum_exp = 0.0;
    double *p = prob->p_buf;
    for (int k = 0; k < 2 * N_CELLS - 1; k++) {
        double z = beta * (u[k] - umax);
        double e = (z > -700.0) ? exp(z) : 0.0;
        p[k] = e;
        sum_exp += e;
    }
    p[2 * N_CELLS - 1] = 0.0;
    double inv_sum = 1.0 / sum_exp;
    double L = umax + log(sum_exp) / beta;
    double fval = (L - eta * (2.0 + eta)) / denom;

    if (grad) {
        vDSP_vsmulD(p, 1, &inv_sum, p, 1, 2 * N_CELLS - 1);
        rfft_forward(p, 2 * N_CELLS - 1, &prob->P_hat);
        /* W_hat = W0_hat + D_hat */
        for (int k = 0; k < M_FFT / 2; k++) {
            prob->W_hat.realp[k] = prob->W0_hat.realp[k] + prob->D_hat.realp[k];
            prob->W_hat.imagp[k] = prob->W0_hat.imagp[k] + prob->D_hat.imagp[k];
        }
        compute_corr(&prob->P_hat, &prob->W_hat, grad);
        double gscale = (2.0 * cs) / denom;
        double gshift = -2.0 * (1.0 + L) / (denom * (1.0 + eta));
        for (int i = 0; i < N_CELLS; i++) {
            grad[i] = gscale * grad[i] + gshift;
        }
    }
    return fval;
}

static void project_d(const Problem *prob, double *d) {
    const double *w0 = prob->w0_norm;
    for (int i = 0; i < N_CELLS; i++) {
        if (d[i] < -w0[i]) d[i] = -w0[i];
    }
}

/* Projected L-BFGS stage; updates d in-place for continuation, also updates best_d/best_true_rel */
static void run_lbfgs(Problem *prob, double *d, double beta, int max_iters,
                      double *best_d, double *best_true_rel) {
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

    double true_rel = 0.0;
    double f = eval_fg(prob, d, beta, g, &true_rel);
    if (true_rel < *best_true_rel) {
        *best_true_rel = true_rel;
        memcpy(best_d, d, N_CELLS * sizeof(double));
    }

    printf("  [beta=%.2e] iter=0 f=%.12e true_Q=%.18f (rel=%.6e)\n",
           beta, f, prob->Q0 * (1.0 + true_rel), true_rel);

    for (int iter = 1; iter <= max_iters; iter++) {
        /* Active-set projected gradient */
        double pgnorm2 = 0.0;
        for (int i = 0; i < N_CELLS; i++) {
            if (d[i] <= -prob->w0_norm[i] + 1e-18 && g[i] > 0.0) pg[i] = 0.0;
            else pg[i] = g[i];
            pgnorm2 += pg[i] * pg[i];
        }
        if (pgnorm2 < 1e-36) break;

        /* Two-loop L-BFGS recursion on projected gradient */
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
            if (yy > 1e-36 && sy > 0.0) gamma = sy / yy;
            else gamma = (0.1 / beta) / (sqrt(pgnorm2) + 1e-30);
        } else {
            double gnorm = sqrt(pgnorm2);
            gamma = (0.2 / beta) / (gnorm + 1e-30);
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
        /* Negate for descent and mask active set */
        double gdotd = 0.0;
        for (int i = 0; i < N_CELLS; i++) {
            dir[i] = -dir[i];
            if (d[i] <= -prob->w0_norm[i] + 1e-18 && dir[i] < 0.0) dir[i] = 0.0;
            gdotd += g[i] * dir[i];
        }
        if (gdotd >= 0.0) {
            hist_len = 0;
            double gnorm = sqrt(pgnorm2);
            double sc = (0.1 / beta) / (gnorm + 1e-30);
            gdotd = 0.0;
            for (int i = 0; i < N_CELLS; i++) {
                dir[i] = -sc * pg[i];
                gdotd += g[i] * dir[i];
            }
        }

        /* Backtracking Armijo line search */
        double step = 1.0;
        int accepted = 0;
        double f_new = f, rel_new = true_rel;
        for (int ls = 0; ls < 30; ls++) {
            for (int i = 0; i < N_CELLS; i++) d_new[i] = d[i] + step * dir[i];
            project_d(prob, d_new);
            f_new = eval_fg(prob, d_new, beta, g_new, &rel_new);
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

        /* Update L-BFGS history */
        double sy = 0.0;
        double *sh = S_hist[hist_head], *yh = Y_hist[hist_head];
        for (int i = 0; i < N_CELLS; i++) {
            double si = d_new[i] - d[i];
            double yi = g_new[i] - g[i];
            sh[i] = si; yh[i] = yi;
            sy += si * yi;
        }
        if (sy > 1e-36) {
            rho[hist_head] = 1.0 / sy;
            hist_head = (hist_head + 1) % LBFGS_M;
            if (hist_len < LBFGS_M) hist_len++;
        }

        memcpy(d, d_new, N_CELLS * sizeof(double));
        memcpy(g, g_new, N_CELLS * sizeof(double));
        f = f_new;
        true_rel = rel_new;
        if (true_rel < *best_true_rel) {
            *best_true_rel = true_rel;
            memcpy(best_d, d, N_CELLS * sizeof(double));
        }

        if (iter % 25 == 0 || iter == max_iters) {
            printf("  [beta=%.2e] iter=%d f=%.12e true_Q=%.18f (best_Q=%.18f, step=%.2e)\n",
                   beta, iter, f, prob->Q0 * (1.0 + true_rel),
                   prob->Q0 * (1.0 + *best_true_rel), step);
        }
    }

    free(g); free(pg); free(dir); free(d_new); free(g_new);
    for (int m = 0; m < LBFGS_M; m++) { free(S_hist[m]); free(Y_hist[m]); }
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    const char *in_path  = (argc > 1) ? argv[1] : "/Users/ntiruviluamala/math-wave/C_1a_v1/base_1m.bin";
    const char *out_path = (argc > 2) ? argv[2] : "/Users/ntiruviluamala/math-wave/C_1a_v1/opt_1m.bin";
    int num_passes = (argc > 3) ? atoi(argv[3]) : 3;

    int64_t *w = (int64_t *)malloc(N_CELLS * sizeof(int64_t));
    FILE *fp = fopen(in_path, "rb");
    if (!fp) { perror("fopen in"); return 1; }
    if (fread(w, sizeof(int64_t), N_CELLS, fp) != N_CELLS) { perror("fread"); return 1; }
    fclose(fp);

    init_fft();

    __uint128_t *c0 = (__uint128_t *)malloc((2 * N_CELLS - 1) * sizeof(__uint128_t));
    Problem prob;
    prob.w0_norm = (double *)malloc(N_CELLS * sizeof(double));
    prob.r0 = (double *)malloc((2 * N_CELLS - 1) * sizeof(double));
    prob.u_buf = (double *)malloc(M_FFT * sizeof(double));
    prob.p_buf = (double *)malloc(M_FFT * sizeof(double));
    prob.W0_hat.realp = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.W0_hat.imagp = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.D_hat.realp  = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.D_hat.imagp  = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.W_hat.realp  = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.W_hat.imagp  = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.P_hat.realp  = (double *)malloc((M_FFT / 2) * sizeof(double));
    prob.P_hat.imagp  = (double *)malloc((M_FFT / 2) * sizeof(double));

    double *d = (double *)calloc(N_CELLS, sizeof(double));
    double *best_d = (double *)calloc(N_CELLS, sizeof(double));
    int64_t *w_cand = (int64_t *)malloc(N_CELLS * sizeof(int64_t));

    double t_start = now_sec();
    ExactResult best_exact = exact_autoconv(w, c0);
    printf("Initial exact Q = %.18f (k=%d, ties=%d, elapsed=%.2fs)\n",
           best_exact.Q, best_exact.bestk, best_exact.ties, now_sec() - t_start);

    double betas_pass[3][6] = {
        {5e10, 2e11, 1e12, 5e12, 2e13, 1e14},
        {2e11, 1e12, 5e12, 2e13, 1e14, 5e14},
        {1e12, 5e12, 2e13, 1e14, 5e14, 2e15}
    };
    int iters_pass[3][6] = {
        {100, 120, 150, 150, 150, 150},
        {100, 120, 150, 150, 150, 150},
        {100, 120, 150, 150, 150, 150}
    };

    for (int pass = 0; pass < num_passes; pass++) {
        printf("\n=== PASS %d (base exact Q = %.18f) ===\n", pass + 1, best_exact.Q);
        double S0_d = (double)best_exact.S;
        double M0_d = (double)best_exact.maxM;
        prob.Q0 = best_exact.Q;
        prob.coeff_scale = (2.0 * (double)N_CELLS) / prob.Q0;
        for (int i = 0; i < N_CELLS; i++) prob.w0_norm[i] = (double)w[i] / S0_d;
        for (int k = 0; k < 2 * N_CELLS - 1; k++) {
            prob.r0[k] = -((double)(best_exact.maxM - c0[k])) / M0_d;
        }
        rfft_forward(prob.w0_norm, N_CELLS, &prob.W0_hat);
        memset(d, 0, N_CELLS * sizeof(double));
        memset(best_d, 0, N_CELLS * sizeof(double));
        double best_true_rel = 0.0;

        /* Quick gradient finite-difference check on pass 0 */
        if (pass == 0) {
            double *gchk = (double *)malloc(N_CELLS * sizeof(double));
            double f0 = eval_fg(&prob, d, 1e7, gchk, NULL);
            for (int ti = 0; ti < 3; ti++) {
                int idx = (ti == 0) ? 12345 : (ti == 1 ? 200000 : 500000);
                double eps = 1e-12;
                d[idx] = eps; double fp = eval_fg(&prob, d, 1e7, NULL, NULL);
                d[idx] = -eps; double fm = eval_fg(&prob, d, 1e7, NULL, NULL);
                d[idx] = 0.0;
                double fd = (fp - fm) / (2.0 * eps);
                printf("Grad check idx=%d (w0=%.3e): analytic=%.10e, fd=%.10e, ratio=%.8f\n",
                       idx, prob.w0_norm[idx], gchk[idx], fd, gchk[idx] / fd);
            }
            free(gchk);
        }

        int p_idx = (pass < 3) ? pass : 2;
        for (int s = 0; s < 6; s++) {
            run_lbfgs(&prob, d, betas_pass[p_idx][s], iters_pass[p_idx][s],
                      best_d, &best_true_rel);
        }

        /* Round best_d to exact int64_t and check via 3-prime NTT/CRT */
        int64_t min_delta = 0, max_delta = 0;
        int changed = 0;
        for (int i = 0; i < N_CELLS; i++) {
            int64_t di = (int64_t)llround(best_d[i] * S0_d);
            int64_t nw = w[i] + di;
            if (nw < 0) { nw = 0; di = -w[i]; }
            w_cand[i] = nw;
            if (di != 0) changed++;
            if (di < min_delta) min_delta = di;
            if (di > max_delta) max_delta = di;
        }
        __uint128_t *c_new = (__uint128_t *)malloc((2 * N_CELLS - 1) * sizeof(__uint128_t));
        ExactResult er = exact_autoconv(w_cand, c_new);
        printf("PASS %d rounded exact Q = %.18f (delta_Q = %.6e, k=%d, ties=%d, changed=%d, d_range=[%lld, %lld])\n",
               pass + 1, er.Q, er.Q - best_exact.Q, er.bestk, er.ties, changed,
               (long long)min_delta, (long long)max_delta);
        if (er.Q < best_exact.Q) {
            memcpy(w, w_cand, N_CELLS * sizeof(int64_t));
            memcpy(c0, c_new, (2 * N_CELLS - 1) * sizeof(__uint128_t));
            best_exact = er;
            FILE *fout = fopen(out_path, "wb");
            if (fout) {
                fwrite(w, sizeof(int64_t), N_CELLS, fout);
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

    printf("\nFINAL EXACT S = "); print_u128(best_exact.S);
    printf("\nFINAL EXACT M = "); print_u128(best_exact.maxM);
    printf("\nFINAL k = %d, ties = %d, Q = %.18f (total %.2fs)\n",
           best_exact.bestk, best_exact.ties, best_exact.Q, now_sec() - t_start);
    return 0;
}
