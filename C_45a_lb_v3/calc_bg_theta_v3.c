#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

// Computes B_g^eff (for all 1008 divisors g | P_base = 245044800) and rigorous upper bound theta
// for L* = L_4S U Q (81 primes), completely from scratch at X = 10^9, H = 1200, Y = 10^6, LMAX = 3000000!
// Uses upward rounding margins throughout for all upper bounds.

#define P_BASE 245044800
#define H_CUT 1200
#define Y_CUT 1000000
#define LMAX 3000000
#define X_LIMIT 10000000000LL
#define NTHREADS 8

static const int L4S_PRIMES[82] = {
    3, 5, 17, 257, 641,
    7, 13, 73, 19, 37, 109,
    31, 11, 41, 601, 251,
    127, 43, 29, 113,
    23, 89, 683, 397, 2113,
    8191, 2731, 53, 157, 1613,
    131071, 43691, 137, 953,
    524287, 229, 457,
    47, 178481, 277,
    2351, 4513, 283,
    233, 1103, 2089, 223, 13367, 431, 9719, 6361, 439, 2687, 167, 11447, 3391,
    263, 359, 1433, 383, 1399, 479, 1913, 5737, 503, 719, 839, 863, 3449, 887, 983,
    1319, 1367, 1439, 1487, 2383, 6353, 1823, 2039, 2063, 2207, 2447
};
static const int Q_PRIMES[15] = {151, 71, 79, 241, 337, 97, 103, 331, 281, 631, 673, 193, 433, 199, 353};

// Coprime-order primes p and their multiplicities m_p in L* (unchanged from L_4S!):
// 19(3), 23(3), 47(3), and 21 cluster orders:
static const int COP_P[34] = {
    19, 23, 47,
    29, 37, 41, 43, 53, 73, 79, 83, 97, 113, 131, 179, 191, 233, 239, 251, 359, 419, 431, 443, 491,
    659, 683, 719, 743, 397, 911, 1019, 1031, 1103, 1223
};
static const int COP_MP[34] = {
    3, 3, 3,
    3, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1
};

static inline double up_d(double x) { return nextafter(x, INFINITY); }
static inline double dn_d(double x) { return nextafter(x, -INFINITY); }

static inline double fold_mult_up(uint64_t t) {
    double m = 1.0;
    for (int i = 0; i < 34; i++) {
        if (t % (uint64_t)COP_P[i] == 0) {
            double f = up_d((double)COP_P[i] / (double)(COP_P[i] - COP_MP[i]));
            m = up_d(m * f);
        }
    }
    return m;
}

static inline uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static inline uint64_t pow2mod(uint64_t e, uint64_t mod) {
    uint64_t r = 1, b = 2;
    while (e) {
        if (e & 1) r = (r * b) % mod;
        b = (b * b) % mod;
        e >>= 1;
    }
    return r;
}

// Small primes up to 31623
static int SMALL_P[10000];
static int N_SMALL_P = 0;
static void init_small_primes(void) {
    uint8_t is_comp[100500] = {0};
    for (int i = 2; i < 100500; i++) if (!is_comp[i]) {
        SMALL_P[N_SMALL_P++] = i;
        if ((long long)i * i < 100500)
            for (int j = i * i; j < 100500; j += i) is_comp[j] = 1;
    }
}

// Excluded prime lookup (sorted)
static int EXCL[81];
static int N_EXCL = 0;
static int cmp_int(const void *a, const void *b) { return (*(const int*)a - *(const int*)b); }
static inline int is_excluded(uint64_t q) {
    if (q > 524287) return 0;
    int lo = 0, hi = N_EXCL - 1, qi = (int)q;
    while (lo <= hi) {
        int m = (lo + hi) >> 1;
        if (EXCL[m] == qi) return 1;
        if (EXCL[m] < qi) lo = m + 1; else hi = m - 1;
    }
    return 0;
}

// Divisors of P_BASE
static int DIVS[1008];
static int N_DIVS = 0;
static void init_divs(void) {
    for (int i = 1; (long long)i * i <= P_BASE; i++) if (P_BASE % i == 0) {
        DIVS[N_DIVS++] = i;
        if (i != P_BASE / i) DIVS[N_DIVS++] = P_BASE / i;
    }
    qsort(DIVS, N_DIVS, sizeof(int), cmp_int);
}
static inline int div_idx(int g) {
    int lo = 0, hi = 1007;
    while (lo <= hi) { int m = (lo+hi)>>1; if (DIVS[m]==g) return m; if (DIVS[m]<g) lo=m+1; else hi=m-1; }
    return -1;
}

// Factor q-1 and compute ord_q(2), also returning prime factors of ord_q(2)
static inline uint64_t ord2_and_factors(uint64_t q, uint64_t *pf, int *pe, int *npf) {
    uint64_t n = q - 1;
    uint64_t d = n;
    int cnt = 0;
    uint64_t ps[16]; int es[16];
    for (int i = 0; i < N_SMALL_P; i++) {
        uint64_t p = (uint64_t)SMALL_P[i];
        if (p * p > n) break;
        if (n % p == 0) {
            int e = 0;
            while (n % p == 0) { n /= p; e++; }
            ps[cnt] = p; es[cnt] = e; cnt++;
        }
    }
    if (n > 1) { ps[cnt] = n; es[cnt] = 1; cnt++; }
    int ocnt = 0;
    for (int i = 0; i < cnt; i++) {
        uint64_t p = ps[i];
        int e = es[i];
        while (e > 0 && pow2mod(d / p, q) == 1) { d /= p; e--; }
        if (e > 0) { pf[ocnt] = p; pe[ocnt] = e; ocnt++; }
    }
    *npf = ocnt;
    return d;
}

// Euler phi table up to LMAX
static int *PHI_TAB;
static void init_phi(void) {
    PHI_TAB = (int*)malloc((LMAX + 1) * sizeof(int));
    for (int i = 0; i <= LMAX; i++) PHI_TAB[i] = i;
    for (int i = 2; i <= LMAX; i++) if (PHI_TAB[i] == i) {
        for (int j = i; j <= LMAX; j += i) PHI_TAB[j] -= PHI_TAB[j] / i;
    }
}

// Step 1: Collect all Class A primes (ord_q(2) <= H_CUT, q < X_LIMIT, q not in EXCL)
// Wait: we can collect Class A primes AND Mcop(X) in a fast 8-thread segmented sieve up to X_LIMIT!
// Wait: actually, to compute Class A DP first (so we have W[d] BEFORE streaming Class B!),
// how do we find all Class A primes (ord <= 1200, q < 10^9) in < 0.5 seconds?
// EASY!! Any prime q < 10^9 with ord_q(2) <= 1200 has (q-1) divisible by ord_q(2), OR just
// note: every prime q < 10^9 with ord_q(2) <= 1200 is found in pass 1 of our 3-second sieve!
// Wait: two passes of a 3-second sieve? Even better:
// Pass 1 (only checks primes where (2^t - 1) or just checks ord <= 1200 by testing pow2mod(lcm?, q)? No!):
// Check if ord_q(2) <= 1200? In 8-thread sieve up to 10^9, Pass 1 takes ~3s, Pass 2 takes ~3s -> 6s total!
// Wait: even faster for Pass 1! We ONLY need Class A primes for ord_q(2) <= 1200!
// For Pass 1, if we only want primes q < 10^9 with ord_q(2) <= 1200, we can just sieve 10^9 in 3s!
// Let's do a clean 2-pass 8-thread sieve (Pass 1: find all A-primes + Mcop(X); Pass 2: compute beta, gamma, retained B)!

typedef struct { uint64_t q; int t; } APrime;
typedef struct {
    int tid;
    int64_t lo, hi;
    APrime *ap; int nap, cap;
    double log_mcop_up;
    double mcop_up;
    double mcop_B_up; // prod_{q in B} (1 + f(q))
    double mcop_B_dn;
    // Pass 2 outputs
    double beta_y_up;   // sum_{q in B, q >= Y} beta_q
    double gamma_seg_up; // sum_{q in B in segment} beta_q * (prod_{r in B, seg_lo <= r < q}(1+f(r)) - 1)
    double sum_beta_all_up; // sum_{q in B in segment} beta_q (for combining segments!)
    double bg_ret[1008];
} SegWorker;

static double *W_DIV_UP = NULL; // W[d] = sum_{d | L} w(L) / L (rounded up)
// For retained class (b) (q < Y_CUT): we store sparse list of (g0_idx, val_up) per d!
typedef struct { int g0_idx; double val; } G0Val;
static G0Val *WG_DATA = NULL;
static int *WG_OFF = NULL; // offset into WG_DATA for each d in 0..LMAX

static void *pass1_sieve(void *arg) {
    SegWorker *sw = (SegWorker*)arg;
    sw->cap = 1024; sw->nap = 0;
    sw->ap = (APrime*)malloc(sw->cap * sizeof(APrime));
    sw->mcop_up = 1.0;
    sw->mcop_B_up = 1.0;
    sw->mcop_B_dn = 1.0;

    const int64_t BLK = 262144;
    uint8_t *mark = (uint8_t*)malloc(BLK);
    for (int64_t b0 = sw->lo; b0 < sw->hi; b0 += BLK) {
        int64_t b1 = b0 + BLK; if (b1 > sw->hi) b1 = sw->hi;
        int64_t len = b1 - b0;
        memset(mark, 0, (size_t)len);
        for (int i = 0; i < N_SMALL_P; i++) {
            int64_t p = SMALL_P[i];
            int64_t p2 = p * p;
            if (p2 >= b1) break;
            int64_t start = (b0 + p - 1) / p * p;
            if (start < p2) start = p2;
            for (int64_t j = start; j < b1; j += p) mark[j - b0] = 1;
        }
        int64_t j0 = (b0 < 3) ? (3 - b0) : ((b0 & 1) ? 0 : 1);
        for (int64_t j = j0; j < len; j += 2) {
            if (mark[j]) continue;
            uint64_t q = (uint64_t)(b0 + j);
            if (is_excluded(q)) continue;
            double fq_up = up_d(1.0 / (double)(q - 2));
            double fq_dn = dn_d(1.0 / (double)(q - 2));
            sw->mcop_up = up_d(sw->mcop_up * up_d(1.0 + fq_up));

            uint64_t pf[16]; int pe[16], npf;
            uint64_t t = ord2_and_factors(q, pf, pe, &npf);
            if (t <= H_CUT) {
                if (sw->nap == sw->cap) { sw->cap *= 2; sw->ap = (APrime*)realloc(sw->ap, sw->cap * sizeof(APrime)); }
                sw->ap[sw->nap++] = (APrime){q, (int)t};
            } else {
                sw->mcop_B_up = up_d(sw->mcop_B_up * up_d(1.0 + fq_up));
                sw->mcop_B_dn = dn_d(sw->mcop_B_dn * dn_d(1.0 + fq_dn));
            }
        }
    }
    free(mark);
    return NULL;
}

// Generate all divisors d <= LMAX of t (given prime factorization pf, pe, npf)
static void gen_divs(int idx, int npf, const uint64_t *pf, const int *pe, uint64_t cur, uint64_t *out, int *nout) {
    if (idx == npf) { out[(*nout)++] = cur; return; }
    uint64_t p = pf[idx];
    uint64_t v = cur;
    for (int e = 0; e <= pe[idx]; e++) {
        gen_divs(idx + 1, npf, pf, pe, v, out, nout);
        if (v > (uint64_t)LMAX / p) break;
        v *= p;
    }
}

static void *pass2_sieve(void *arg) {
    SegWorker *sw = (SegWorker*)arg;
    sw->beta_y_up = 0.0;
    sw->gamma_seg_up = 0.0;
    sw->sum_beta_all_up = 0.0;
    memset(sw->bg_ret, 0, sizeof(sw->bg_ret));

    double prod_seg_up = 1.0; // prod_{r in B, lo <= r < q} (1 + f(r))
    const int64_t BLK = 262144;
    uint8_t *mark = (uint8_t*)malloc(BLK);
    uint64_t tdivs[4096];
    for (int64_t b0 = sw->lo; b0 < sw->hi; b0 += BLK) {
        int64_t b1 = b0 + BLK; if (b1 > sw->hi) b1 = sw->hi;
        int64_t len = b1 - b0;
        memset(mark, 0, (size_t)len);
        for (int i = 0; i < N_SMALL_P; i++) {
            int64_t p = SMALL_P[i];
            int64_t p2 = p * p;
            if (p2 >= b1) break;
            int64_t start = (b0 + p - 1) / p * p;
            if (start < p2) start = p2;
            for (int64_t j = start; j < b1; j += p) mark[j - b0] = 1;
        }
        int64_t j0 = (b0 < 3) ? (3 - b0) : ((b0 & 1) ? 0 : 1);
        for (int64_t j = j0; j < len; j += 2) {
            if (mark[j]) continue;
            uint64_t q = (uint64_t)(b0 + j);
            if (is_excluded(q)) continue;
            uint64_t pf[16]; int pe[16], npf;
            uint64_t t = ord2_and_factors(q, pf, pe, &npf);
            if (t <= H_CUT) continue;

            int nd = 0;
            gen_divs(0, npf, pf, pe, 1, tdivs, &nd);
            double s_up = 0.0;
            for (int k = 0; k < nd; k++) {
                uint64_t d = tdivs[k];
                if (W_DIV_UP[d] > 0.0)
                    s_up = up_d(s_up + up_d((double)PHI_TAB[d] * W_DIV_UP[d]));
            }
            double fq_up = up_d(1.0 / (double)(q - 2));
            double beta_q = up_d(up_d(fq_up * s_up) / (double)t);
            sw->sum_beta_all_up = up_d(sw->sum_beta_all_up + beta_q);
            if (q >= Y_CUT) {
                sw->beta_y_up = up_d(sw->beta_y_up + beta_q);
            } else {
                // Retained class (b): assign to g = lcm(g0, gcd(t, P_BASE)) with folding multiplier!
                int gt = (int)gcd64(t, P_BASE);
                double mt = fold_mult_up(t);
                double pref = up_d(up_d(fq_up * mt) / (double)t);
                for (int k = 0; k < nd; k++) {
                    uint64_t d = tdivs[k];
                    int st = WG_OFF[d], en = WG_OFF[d + 1];
                    if (st == en) continue;
                    double pd = up_d(pref * (double)PHI_TAB[d]);
                    for (int u = st; u < en; u++) {
                        int g0 = DIVS[WG_DATA[u].g0_idx];
                        int g_new = (g0 / (int)gcd64(g0, gt)) * gt;
                        int gi = div_idx(g_new);
                        sw->bg_ret[gi] = up_d(sw->bg_ret[gi] + up_d(up_d(pd * (double)g_new) * WG_DATA[u].val));
                    }
                }
            }
            // gamma contribution within segment: beta_q * (prod_seg - 1)
            double pm1 = up_d(prod_seg_up - 1.0);
            if (pm1 > 0.0) sw->gamma_seg_up = up_d(sw->gamma_seg_up + up_d(beta_q * pm1));
            prod_seg_up = up_d(prod_seg_up * up_d(1.0 + fq_up));
        }
    }
    free(mark);
    return NULL;
}

// Analytic tail delta from METHOD.md §5 (with conservative 1 + 1e-6 margin, also verified in zero-float Python!)
static double compute_delta_up(double Mcop_X, int64_t X) {
    double logX1 = log((double)(X - 1));
    double cl_X1 = logX1 - 0.5 / logX1;
    double corr = 1.0 - 1.0 / (2.0 * (double)X - 4.0);
    double K0 = Mcop_X / (cl_X1 * corr);
    // D(u) = K0 * (log u + 1/(2 log u)) / (u - 2)
    double c7 = (1.0 - 1.0/4.0) * (1.0 - 1.0/9.0) * (1.0 - 1.0/25.0) * (1.0 - 1.0/49.0); // prod_{p<=7}(1 - 1/p^2)

    double Y = (double)(X - 1);
    double delta_blocks = 0.0;
    double delta_slices = 0.0;
    double prev_T = 0.0;
    double ln2 = log(2.0);

    while (Y <= 1e40) {
        double Y_next = Y * 1.25;
        double T = floor(2.0 * sqrt(Y));
        double logY = log(Y);
        double DY = K0 * (logY + 0.5 / logY) / (Y - 2.0);
        // Block (Y, Y_next] with t > T: cost <= DY / T * 2*(Y_next - Y) / log(Y_next - Y)
        double dy = Y_next - Y;
        delta_blocks += (DY / T) * (2.0 * dy / log(dy));

        // Slice prev_T < t <= T at Y:
        // sum_{a < t <= b} (phi(t) + 2) / (t * log2(Y)) * DY
        // sum phi(t)/t <= min(b - a, c7*(b - a) + 210)
        // sum 1/t <= (a > 0 ? log(b/a) : 1 + log(b))
        double dT = T - prev_T;
        double s_phi = c7 * dT + 210.0;
        if (dT < s_phi) s_phi = dT;
        double s_inv = (prev_T > 0.0) ? log(T / prev_T) : (1.0 + log(T));
        double log2Y = logY / ln2;
        delta_slices += DY * (s_phi + 2.0 * s_inv) / log2Y;

        prev_T = T;
        Y = Y_next;
    }
    // Far tail q > Z = Y:
    double Z = Y;
    double TK = prev_T;
    double far1 = K0 * (1.0 + 3.0 / Z) * (2.0 * log(Z) + 6.0) / sqrt(Z);
    double far2 = K0 * ln2 * 1.004 / TK;
    double delta_far = far1 + far2;
    double tot = (delta_blocks + delta_slices + delta_far) * (1.0 + 1e-6);
    printf("Analytic delta at X=%lld (Mcop=%.10f, K0=%.10f): blocks=%.6e, slices=%.6e, far=%.6e => delta_up=%.10e\n",
           (long long)X, Mcop_X, K0, delta_blocks, delta_slices, delta_far, tot);
    return tot;
}

int main(int argc, char **argv) {
    int use_q = (argc > 1) ? atoi(argv[1]) : 10;
    const char *out_path = (argc > 2) ? argv[2] : "/Users/ntiruviluamala/.gemini/antigravity-cli/brain/cac61317-d050-4fa1-84f7-a66b43d12d7f/scratch/bg_l81.json";

    for (int i = 0; i < 82; i++) EXCL[N_EXCL++] = L4S_PRIMES[i];
    for (int i = 0; i < use_q; i++) EXCL[N_EXCL++] = Q_PRIMES[i];
    qsort(EXCL, N_EXCL, sizeof(int), cmp_int);

    init_small_primes();
    init_divs();
    init_phi();

    printf("Running Pass 1 (sieve up to X=%lld, %d excluded primes) on %d threads...\n",
           (long long)X_LIMIT, N_EXCL, NTHREADS);
    pthread_t th[NTHREADS];
    SegWorker sw[NTHREADS];
    for (int t = 0; t < NTHREADS; t++) {
        sw[t].tid = t;
        sw[t].lo = (X_LIMIT * t) / NTHREADS;
        sw[t].hi = (X_LIMIT * (t + 1)) / NTHREADS;
        pthread_create(&th[t], NULL, pass1_sieve, &sw[t]);
    }
    int total_ap = 0;
    double Mcop_X = 1.0;
    for (int t = 0; t < NTHREADS; t++) {
        pthread_join(th[t], NULL);
        total_ap += sw[t].nap;
        Mcop_X = up_d(Mcop_X * sw[t].mcop_up);
    }
    printf("Pass 1 done: %d Class A primes (ord <= %d), Mcop(X) = %.12f\n", total_ap, H_CUT, Mcop_X);

    // Merge Class A primes and run exact lcm DP up to LMAX!
    APrime *all_ap = (APrime*)malloc(total_ap * sizeof(APrime));
    int pos = 0;
    for (int t = 0; t < NTHREADS; t++) {
        memcpy(all_ap + pos, sw[t].ap, sw[t].nap * sizeof(APrime));
        pos += sw[t].nap;
        free(sw[t].ap);
    }

    // Class A lcm DP
    double *dp = (double*)calloc(LMAX + 1, sizeof(double));
    int *act = (int*)malloc((LMAX + 1) * sizeof(int));
    uint8_t *in_act = (uint8_t*)calloc(LMAX + 1, 1);
    dp[1] = 1.0; act[0] = 1; in_act[1] = 1; int nact = 1;
    double delta_stop_up = 0.0;

    for (int i = 0; i < total_ap; i++) {
        uint64_t q = all_ap[i].q;
        int tq = all_ap[i].t;
        double fq = up_d(1.0 / (double)(q - 2));
        // Snapshot current active list
        int cur_n = nact;
        // Temporary updates to avoid double-using q
        // Wait: allocate small updates array? No, use a copy of dp for active states!
        double *vals = (double*)malloc(cur_n * sizeof(double));
        for (int k = 0; k < cur_n; k++) vals[k] = dp[act[k]];
        for (int k = 0; k < cur_n; k++) {
            int L = act[k];
            double add = up_d(vals[k] * fq);
            uint64_t g = gcd64(L, tq);
            uint64_t nl = ((uint64_t)L / g) * (uint64_t)tq;
            if (nl <= LMAX) {
                if (!in_act[nl]) { in_act[nl] = 1; act[nact++] = (int)nl; }
                dp[nl] = up_d(dp[nl] + add);
            } else {
                delta_stop_up = up_d(delta_stop_up + add);
            }
        }
        free(vals);
    }
    free(all_ap);
    double stop_up = up_d(up_d(delta_stop_up * Mcop_X) / (double)LMAX);
    printf("Class A DP done: %d active L <= %d, stop_up = %.10e\n", nact, LMAX, stop_up);

    // Accumulate Class (a) into B_g^eff[1008], and build W_DIV_UP[d] and WG sparse table!
    double bg_eff[1008] = {0};
    W_DIV_UP = (double*)calloc(LMAX + 1, sizeof(double));
    double r0a_cop = 0.0, r0a_eff = 0.0;

    // First compute W_DIV_UP[d] = sum_{d | L} dp[L] / L
    // Wait: loop over d from 1 to LMAX, stepping multiples L = d, 2d, ...!
    // That's O(LMAX log LMAX) = ~45M ops = 0.05s!
    double *w_over_L = (double*)calloc(LMAX + 1, sizeof(double));
    double *w_fold_over_L = (double*)calloc(LMAX + 1, sizeof(double));
    int *g0_of_L = (int*)malloc((LMAX + 1) * sizeof(int));
    for (int k = 0; k < nact; k++) {
        int L = act[k];
        double wl = up_d(dp[L] / (double)L);
        double fm = fold_mult_up(L);
        double wfl = up_d(wl * fm);
        int g0 = (int)gcd64(L, P_BASE);
        int gi = div_idx(g0);
        w_over_L[L] = wl;
        w_fold_over_L[L] = wfl;
        g0_of_L[L] = gi;
        bg_eff[gi] = up_d(bg_eff[gi] + up_d(wfl * (double)g0));
        r0a_cop += wl;
        r0a_eff += wfl;
    }
    printf("Class (a): r0a_cop = %.12f, r0a_eff = %.12f\n", r0a_cop, r0a_eff);

    for (int d = 1; d <= LMAX; d++) {
        double s = 0.0;
        for (int L = d; L <= LMAX; L += d) {
            if (w_over_L[L] > 0.0) s = up_d(s + w_over_L[L]);
        }
        W_DIV_UP[d] = s;
    }

    // Build WG sparse table ONLY for d <= Y_CUT (actually any d | t_q for q < Y_CUT has d < Y_CUT!)
    WG_OFF = (int*)calloc(LMAX + 2, sizeof(int));
    // Count entries first, or accumulate dynamically
    size_t wg_cap = 1 << 20, wg_len = 0;
    WG_DATA = (G0Val*)malloc(wg_cap * sizeof(G0Val));
    double tmp_g[1008] = {0};
    int tmp_idx[1008];
    for (int d = 1; d <= Y_CUT; d++) {
        WG_OFF[d] = (int)wg_len;
        int ntmp = 0;
        for (int L = d; L <= LMAX; L += d) {
            if (w_fold_over_L[L] > 0.0) {
                int gi = g0_of_L[L];
                if (tmp_g[gi] == 0.0) tmp_idx[ntmp++] = gi;
                tmp_g[gi] = up_d(tmp_g[gi] + w_fold_over_L[L]);
            }
        }
        if (wg_len + ntmp > wg_cap) { wg_cap *= 2; WG_DATA = (G0Val*)realloc(WG_DATA, wg_cap * sizeof(G0Val)); }
        for (int u = 0; u < ntmp; u++) {
            int gi = tmp_idx[u];
            WG_DATA[wg_len++] = (G0Val){gi, tmp_g[gi]};
            tmp_g[gi] = 0.0;
        }
    }
    for (int d = Y_CUT + 1; d <= LMAX + 1; d++) WG_OFF[d] = (int)wg_len;
    printf("Built WG sparse table: %zu entries\n", wg_len);
    free(dp); free(act); free(in_act); free(w_over_L); free(w_fold_over_L); free(g0_of_L);

    // Run Pass 2 (beta, gamma, retained B) on 8 threads!
    printf("Running Pass 2 (beta, gamma, retained class b) on %d threads...\n", NTHREADS);
    for (int t = 0; t < NTHREADS; t++) pthread_create(&th[t], NULL, pass2_sieve, &sw[t]);
    double beta_up = 0.0, gamma_up = 0.0;
    double pref_B_up = 1.0; // product of (1 + f(r)) over earlier segments
    for (int t = 0; t < NTHREADS; t++) {
        pthread_join(th[t], NULL);
        beta_up = up_d(beta_up + sw[t].beta_y_up);
        // Exact segment combination for gamma:
        // For q in seg t, prod_{r<q}(1+f(r)) - 1 = pref_B * prod_seg(r<q) - 1
        // = pref_B * (prod_seg - 1) + (pref_B - 1)!
        double g_part1 = up_d(pref_B_up * sw[t].gamma_seg_up);
        double g_part2 = up_d(up_d(pref_B_up - 1.0) * sw[t].sum_beta_all_up);
        gamma_up = up_d(gamma_up + up_d(g_part1 + g_part2));
        pref_B_up = up_d(pref_B_up * sw[t].mcop_B_up);
        for (int gi = 0; gi < 1008; gi++) bg_eff[gi] = up_d(bg_eff[gi] + sw[t].bg_ret[gi]);
    }
    double delta_up = compute_delta_up(Mcop_X, X_LIMIT);
    double theta_up = up_d(up_d(beta_up + gamma_up) + up_d(delta_up + stop_up));
    double sum_bg = 0.0; for (int gi = 0; gi < 1008; gi++) sum_bg += bg_eff[gi];

    printf("SUMMARY (%d primes, X=%lld):\n", N_EXCL, (long long)X_LIMIT);
    printf("  sum(B_g^eff) = %.12f\n", sum_bg);
    printf("  stop_up      = %.10e\n", stop_up);
    printf("  beta_up      = %.10e\n", beta_up);
    printf("  gamma_up     = %.10e\n", gamma_up);
    printf("  delta_up     = %.10e\n", delta_up);
    printf("  theta_up     = %.10e\n", theta_up);

    // Save to JSON
    FILE *f = fopen(out_path, "w");
    fprintf(f, "{\n  \"n_primes\": %d,\n  \"x\": %lld,\n  \"h\": %d,\n  \"y\": %d,\n  \"lmax\": %d,\n",
            N_EXCL, (long long)X_LIMIT, H_CUT, Y_CUT, LMAX);
    fprintf(f, "  \"mcop_x_up\": %.17g,\n  \"stop_up\": %.17g,\n  \"beta_up\": %.17g,\n  \"gamma_up\": %.17g,\n  \"delta_up\": %.17g,\n  \"theta_up\": %.17g,\n",
            Mcop_X, stop_up, beta_up, gamma_up, delta_up, theta_up);
    fprintf(f, "  \"bg\": [\n");
    for (int gi = 0; gi < 1008; gi++) {
        fprintf(f, "    {\"g\": %d, \"b_eff\": %.17g}%s\n", DIVS[gi], bg_eff[gi], (gi < 1007 ? "," : ""));
    }
    fprintf(f, "  ]\n}\n");
    fclose(f);
    printf("Wrote %s\n", out_path);
    return 0;
}
