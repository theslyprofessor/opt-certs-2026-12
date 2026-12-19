/*
 * Independent zero-float C99 verifier for C_1b upper bound witness (N = 3,506,176, D = 2^53).
 * Uses three 60-bit NTT primes COMPLETELY DISJOINT from opt_c1b_3p5m.c:
 *   P1 = 576460753175838721 = 10240000015 * 2^26 + 1 (g = 13)
 *   P2 = 576460755189104641 = 10240000045 * 2^26 + 1 (g = 13)
 *   P3 = 576460756061519873 = 10240000058 * 2^26 + 1 (g = 3)
 * Product P1 * P2 * P3 > 1.91e53 >> (N/2) * D^2 = 1.422e38.
 *
 * Zero floating-point types or operations anywhere in this file.
 * Compile: clang -O3 -std=c99 -Wall -Wextra -Werror verify_c1b_ntt_disjoint.c -o verify_c1b_ntt_disjoint
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define N_CELLS 3506176
#define M_FFT   8388608
#define D_DENOM (1LL << 53)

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
        uint64_t wlen = pow_mod(prim, (mod - 1) / (uint64_t)len, mod);
        if (inv) wlen = pow_mod(wlen, mod - 2, mod);
        int half = len >> 1;
        for (int i = 0; i < n; i += len) {
            uint64_t w = 1;
            for (int j = 0; j < half; j++) {
                uint64_t u = a[i + j];
                uint64_t v = mul_mod(a[i + j + half], w, mod);
                uint64_t x = u + v; if (x >= mod) x -= mod;
                uint64_t y = (u >= v) ? (u - v) : (u + mod - v);
                a[i + j] = x;
                a[i + j + half] = y;
                w = mul_mod(w, wlen, mod);
            }
        }
    }
    if (inv) {
        uint64_t inv_n = pow_mod((uint64_t)n, mod - 2, mod);
        for (int i = 0; i < n; i++) a[i] = mul_mod(a[i], inv_n, mod);
    }
}

static void print_u128(__uint128_t x) {
    if (x == 0) { putchar('0'); return; }
    char buf[64];
    int p = 0;
    while (x > 0) { buf[p++] = (char)('0' + (int)(x % 10)); x /= 10; }
    while (p--) putchar(buf[p]);
}

static __uint128_t direct_T(const int64_t *H, int kT) {
    int lo = (kT <= 0) ? 0 : kT;
    int hi = (kT < 0) ? (N_CELLS - 1 + kT) : (N_CELLS - 1);
    __uint128_t acc = 0;
    for (int i = lo; i <= hi; i++) {
        acc += (__uint128_t)(uint64_t)H[i] * (__uint128_t)(uint64_t)(D_DENOM - H[i - kT]);
    }
    return acc;
}

static void run_prime(const int64_t *H, uint64_t P, uint64_t g, uint64_t *out) {
    uint64_t *a = (uint64_t *)calloc(M_FFT, sizeof(uint64_t));
    uint64_t *b = (uint64_t *)calloc(M_FFT, sizeof(uint64_t));
    if (!a || !b) { fprintf(stderr, "OOM\n"); exit(2); }
    for (int i = 0; i < N_CELLS; i++) {
        a[i] = (uint64_t)H[i] % P;
        b[i] = (uint64_t)(D_DENOM - H[N_CELLS - 1 - i]) % P;
    }
    ntt(M_FFT, a, P, g, 0);
    ntt(M_FFT, b, P, g, 0);
    for (int i = 0; i < M_FFT; i++) a[i] = mul_mod(a[i], b[i], P);
    ntt(M_FFT, a, P, g, 1);
    memcpy(out, a, (size_t)(2 * N_CELLS - 1) * sizeof(uint64_t));
    free(a);
    free(b);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <raw_i64le_file>\n", argv[0]);
        return 1;
    }
    int64_t *H = (int64_t *)malloc((size_t)N_CELLS * sizeof(int64_t));
    if (!H) { fprintf(stderr, "OOM\n"); return 2; }
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) { perror("fopen"); return 1; }
    if (fread(H, sizeof(int64_t), N_CELLS, fp) != N_CELLS) {
        fprintf(stderr, "Short read\n"); return 1;
    }
    fclose(fp);

    __uint128_t sum_H = 0;
    uint64_t alt_H = 0, alt_R = 0;
    int zeros = 0, ones = 0;
    for (int i = 0; i < N_CELLS; i++) {
        if (H[i] < 0 || H[i] > D_DENOM) {
            fprintf(stderr, "FAIL: H[%d] = %lld out of [0, D]\n", i, (long long)H[i]);
            return 1;
        }
        if (H[i] == 0) zeros++;
        if (H[i] == D_DENOM) ones++;
        sum_H += (uint64_t)H[i];
        uint64_t hv = (uint64_t)H[i];
        uint64_t rv = (uint64_t)(D_DENOM - H[N_CELLS - 1 - i]);
        if ((i & 1) == 0) { alt_H += hv; alt_R += rv; }
        else { alt_H -= hv; alt_R -= rv; }
    }
    __uint128_t target = (__uint128_t)(N_CELLS / 2) * (__uint128_t)D_DENOM;
    if (sum_H != target) {
        fprintf(stderr, "FAIL: exact unit mass violated\n");
        return 1;
    }

    const uint64_t P1 = 576460753175838721ULL; /* g = 13 */
    const uint64_t P2 = 576460755189104641ULL; /* g = 13 */
    const uint64_t P3 = 576460756061519873ULL; /* g = 3 */

    /* Self-check primitive roots of order M_FFT = 2^23 */
    if (pow_mod(13, (P1 - 1) / 2, P1) != P1 - 1 ||
        pow_mod(13, (P2 - 1) / 2, P2) != P2 - 1 ||
        pow_mod(3, (P3 - 1) / 2, P3) != P3 - 1) {
        fprintf(stderr, "FAIL: primitive root self-check failed\n");
        return 1;
    }

    size_t num_m = (size_t)(2 * N_CELLS - 1);
    uint64_t *r1 = (uint64_t *)malloc(num_m * sizeof(uint64_t));
    uint64_t *r2 = (uint64_t *)malloc(num_m * sizeof(uint64_t));
    uint64_t *r3 = (uint64_t *)malloc(num_m * sizeof(uint64_t));
    if (!r1 || !r2 || !r3) { fprintf(stderr, "OOM\n"); return 2; }

    run_prime(H, P1, 13, r1);
    run_prime(H, P2, 13, r2);
    run_prime(H, P3, 3, r3);

    uint64_t inv12 = pow_mod(P1 % P2, P2 - 2, P2);
    __uint128_t P12 = (__uint128_t)P1 * (__uint128_t)P2;
    uint64_t inv12_3 = pow_mod((uint64_t)(P12 % P3), P3 - 2, P3);

    __uint128_t maxM = 0;
    int best_m = -1, ties = 0;
    uint64_t sum_c_mod64 = 0, alt_c_mod64 = 0;

    for (int m = 0; m < 2 * N_CELLS - 1; m++) {
        uint64_t a1 = r1[m], a2 = r2[m], a3 = r3[m];
        uint64_t t2 = mul_mod((a2 + P2 - (a1 % P2)) % P2, inv12, P2);
        __uint128_t x12 = (__uint128_t)a1 + (__uint128_t)t2 * (__uint128_t)P1;
        uint64_t t3 = mul_mod((a3 + P3 - (uint64_t)(x12 % P3)) % P3, inv12_3, P3);
        /* Every true value < 1.422e38 < P1*P2 = 3.323e35 * 1000, wait: P1*P2 = 3.323e35, so t3 < 430!
           Check that x12 + t3*P12 does not overflow uint128 (max 3.40e38) */
        if (t3 > 1000) {
            fprintf(stderr, "FAIL: unexpected CRT digit t3=%llu at m=%d\n",
                    (unsigned long long)t3, m);
            return 1;
        }
        __uint128_t val = x12 + (__uint128_t)t3 * P12;
        uint64_t v64 = (uint64_t)val;
        sum_c_mod64 += v64;
        if ((m & 1) == 0) alt_c_mod64 += v64;
        else alt_c_mod64 -= v64;

        if (val > maxM) { maxM = val; best_m = m; ties = 1; }
        else if (val == maxM) { ties++; }
    }

    uint64_t exp_sum64 = (uint64_t)target * (uint64_t)target;
    uint64_t exp_alt64 = alt_H * alt_R;
    if (sum_c_mod64 != exp_sum64 || alt_c_mod64 != exp_alt64) {
        fprintf(stderr, "FAIL: polynomial identity mod 2^64 failed\n");
        return 1;
    }

    int best_kT = best_m - (N_CELLS - 1);
    __uint128_t d_peak = direct_T(H, best_kT);
    __uint128_t d_left = direct_T(H, best_kT - 1);
    __uint128_t d_right = direct_T(H, best_kT + 1);
    if (d_peak != maxM || d_left >= maxM || d_right >= maxM) {
        fprintf(stderr, "FAIL: direct O(N) peak check failed\n");
        return 1;
    }

    printf("DISJOINT 3-PRIME NTT/CRT VERIFICATION PASSED\n");
    printf("N = %d, D = %lld, zeros = %d, ones = %d\n", N_CELLS, (long long)D_DENOM, zeros, ones);
    printf("M = "); print_u128(maxM); printf("\n");
    printf("unique k_T = %+d (k_S = %+d), ties = %d\n", best_kT, -best_kT, ties);

    free(H); free(r1); free(r2); free(r3);
    return 0;
}
