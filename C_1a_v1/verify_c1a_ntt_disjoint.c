#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Independent zero-float C99 3-prime 60-bit NTT/CRT full-knot verifier for C_1a
 * at N = 1,048,576 (M_FFT = 2,097,152 = 2^21).
 *
 * Primes (completely disjoint from optimizer's 4179340454199820289, 1945555039024054273, 469762049):
 *   Q1 = 576460753175838721 (2^24 | Q1-1, w21 = 43775580388642716)
 *   Q2 = 576460755189104641 (2^24 | Q2-1, w21 = 343655551936718682)
 *   Q3 = 576460756061519873 (2^24 | Q3-1, w21 = 455708031105737486)
 *
 * Product Q1 * Q2 > 3.32e35 > max(w*w) ~ 2.415e34; Q1 * Q2 * Q3 > 1.91e53.
 * Zero floating-point types or operations anywhere in this file.
 */

#define N_CELLS 1048576
#define M_FFT   2097152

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

static void ntt_2m(uint64_t *a, uint64_t mod, uint64_t w_full, int inv) {
    for (int i = 1, j = 0; i < M_FFT; i++) {
        int bit = M_FFT >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) { uint64_t t = a[i]; a[i] = a[j]; a[j] = t; }
    }
    uint64_t root_base = inv ? pow_mod(w_full, mod - 2, mod) : w_full;
    for (int len = 2; len <= M_FFT; len <<= 1) {
        uint64_t wlen = pow_mod(root_base, (uint64_t)(M_FFT / len), mod);
        int half = len >> 1;
        for (int i = 0; i < M_FFT; i += len) {
            uint64_t w = 1;
            for (int j = 0; j < half; j++) {
                uint64_t u = a[i + j];
                uint64_t v = mul_mod(a[i + j + half], w, mod);
                uint64_t x = u + v;
                if (x >= mod) x -= mod;
                uint64_t y = (u >= v) ? (u - v) : (u + mod - v);
                a[i + j] = x;
                a[i + j + half] = y;
                w = mul_mod(w, wlen, mod);
            }
        }
    }
    if (inv) {
        uint64_t inv_m = pow_mod(M_FFT, mod - 2, mod);
        for (int i = 0; i < M_FFT; i++) a[i] = mul_mod(a[i], inv_m, mod);
    }
}

static void print_u128(__uint128_t x) {
    if (x == 0) { putchar('0'); return; }
    char buf[64];
    int p = 0;
    while (x > 0) {
        buf[p++] = (char)('0' + (int)(x % 10));
        x /= 10;
    }
    while (p--) putchar(buf[p]);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <witness.i64le>\n", argv[0]);
        return 2;
    }
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) { perror("fopen"); return 1; }
    int64_t *w = (int64_t *)malloc((size_t)N_CELLS * sizeof(int64_t));
    if (!w) { fclose(fp); return 1; }
    size_t got = fread(w, sizeof(int64_t), N_CELLS, fp);
    int extra = fgetc(fp);
    fclose(fp);
    if (got != N_CELLS || extra != EOF) {
        fprintf(stderr, "FAIL: expected exact %d int64le entries\n", N_CELLS);
        free(w);
        return 1;
    }

    const uint64_t Q1 = 576460753175838721ULL;
    const uint64_t Q2 = 576460755189104641ULL;
    const uint64_t Q3 = 576460756061519873ULL;
    const uint64_t W1 = 43775580388642716ULL;
    const uint64_t W2 = 343655551936718682ULL;
    const uint64_t W3 = 455708031105737486ULL;

    /* Verify primitive 2^21-th roots of unity */
    if (pow_mod(W1, M_FFT / 2, Q1) != Q1 - 1 ||
        pow_mod(W2, M_FFT / 2, Q2) != Q2 - 1 ||
        pow_mod(W3, M_FFT / 2, Q3) != Q3 - 1) {
        fprintf(stderr, "FAIL: invalid NTT root\n");
        free(w);
        return 1;
    }

    uint64_t *a1 = (uint64_t *)calloc(M_FFT, sizeof(uint64_t));
    uint64_t *a2 = (uint64_t *)calloc(M_FFT, sizeof(uint64_t));
    uint64_t *a3 = (uint64_t *)calloc(M_FFT, sizeof(uint64_t));

    int64_t min_w = w[0], max_w = w[0];
    int zeros = 0;
    __uint128_t S = 0;
    uint64_t S_mod64 = 0, Salt_mod64 = 0;
    for (int i = 0; i < N_CELLS; i++) {
        if (w[i] < 0) {
            fprintf(stderr, "FAIL: negative height w[%d] = %lld\n", i, (long long)w[i]);
            return 1;
        }
        if (w[i] < min_w) min_w = w[i];
        if (w[i] > max_w) max_w = w[i];
        if (w[i] == 0) zeros++;
        uint64_t v = (uint64_t)w[i];
        S += v;
        S_mod64 += v;
        if (i & 1) Salt_mod64 -= v;
        else Salt_mod64 += v;
        a1[i] = v % Q1;
        a2[i] = v % Q2;
        a3[i] = v % Q3;
    }

    ntt_2m(a1, Q1, W1, 0); for (int i = 0; i < M_FFT; i++) a1[i] = mul_mod(a1[i], a1[i], Q1); ntt_2m(a1, Q1, W1, 1);
    ntt_2m(a2, Q2, W2, 0); for (int i = 0; i < M_FFT; i++) a2[i] = mul_mod(a2[i], a2[i], Q2); ntt_2m(a2, Q2, W2, 1);
    ntt_2m(a3, Q3, W3, 0); for (int i = 0; i < M_FFT; i++) a3[i] = mul_mod(a3[i], a3[i], Q3); ntt_2m(a3, Q3, W3, 1);

    uint64_t inv12 = pow_mod(Q1 % Q2, Q2 - 2, Q2);
    __uint128_t Q12 = (__uint128_t)Q1 * Q2;
    uint64_t inv12_3 = pow_mod((uint64_t)(Q12 % Q3), Q3 - 2, Q3);

    __uint128_t maxM = 0;
    int bestk = -1, ties = 0;
    uint64_t sum_c_mod64 = 0, alt_c_mod64 = 0;
    for (int k = 0; k < 2 * N_CELLS - 1; k++) {
        uint64_t r1 = a1[k], r2 = a2[k], r3 = a3[k];
        uint64_t t2 = mul_mod((r2 + Q2 - (r1 % Q2)) % Q2, inv12, Q2);
        __uint128_t x12 = (__uint128_t)r1 + (__uint128_t)t2 * Q1;
        uint64_t x12_mod3 = (uint64_t)(x12 % Q3);
        uint64_t t3 = mul_mod((r3 + Q3 - x12_mod3) % Q3, inv12_3, Q3);
        if (t3 != 0) {
            fprintf(stderr, "FAIL: coefficient overflow past Q1*Q2 at k=%d\n", k);
            return 1;
        }
        uint64_t lo64 = (uint64_t)x12;
        sum_c_mod64 += lo64;
        if (k & 1) alt_c_mod64 -= lo64;
        else alt_c_mod64 += lo64;
        if (x12 > maxM) { maxM = x12; bestk = k; ties = 1; }
        else if (x12 == maxM) { ties++; }
    }

    if (sum_c_mod64 != S_mod64 * S_mod64 || alt_c_mod64 != Salt_mod64 * Salt_mod64) {
        fprintf(stderr, "FAIL: polynomial identity mismatch mod 2^64\n");
        return 1;
    }

    /* Direct O(N) 128-bit recomputation at bestk */
    int lo = (bestk >= N_CELLS) ? (bestk - N_CELLS + 1) : 0;
    int hi = (bestk < N_CELLS) ? bestk : (N_CELLS - 1);
    __uint128_t directM = 0;
    for (int i = lo; i <= hi; i++) {
        directM += (__uint128_t)(uint64_t)w[i] * (__uint128_t)(uint64_t)w[bestk - i];
    }
    if (directM != maxM) {
        fprintf(stderr, "FAIL: direct O(N) peak mismatch\n");
        return 1;
    }

    printf("DISJOINT_NTT3_PASS\n");
    printf("N = %d\n", N_CELLS);
    printf("min_w = %lld, max_w = %lld, zeros = %d\n", (long long)min_w, (long long)max_w, zeros);
    printf("S = "); print_u128(S); printf("\n");
    printf("M = "); print_u128(maxM); printf("\n");
    printf("k = %d, ties = %d\n", bestk, ties);
    printf("direct_peak_match = 1, poly_identities_mod64 = 1\n");

    free(a1); free(a2); free(a3); free(w);
    return 0;
}
