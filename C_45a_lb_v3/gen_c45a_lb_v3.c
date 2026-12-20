#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

// Production certificate generator for C_45a lower bound (Tier 1, Selberg constant 8, unconditional).
// Modulus L*: Eriksson's 71-prime L_4S + 10 phase-averaged primes Q = {151,71,79,241,337,97,103,331,281,631}
// (81 primes total, all Q orders divide P_base = 245044800).
// Reads from-scratch B_g^eff and theta (X = 10^9) from bg_l81.json, contracts the 10 slice groups
// via 4D weighted-variance kd-tree (depth=15, 32768 cells) + exact G1 (9889 states), applies the
// exact Phase-Averaged Multiplier Theorem over all 2^10 = 1024 events of Q, and exports 4096
// strictly outward-rounded exact-integer cells (scale S = 10^15) + 64 cluster bins.

typedef struct { uint64_t w[3]; } Mask192;
static inline int mask_eq(Mask192 a, Mask192 b) { return a.w[0]==b.w[0] && a.w[1]==b.w[1] && a.w[2]==b.w[2]; }
static inline Mask192 mask_and(Mask192 a, Mask192 b) { Mask192 r = {{a.w[0]&b.w[0], a.w[1]&b.w[1], a.w[2]&b.w[2]}}; return r; }
static inline int mask_bit(Mask192 a, int b) { return (int)((a.w[b>>6] >> (b&63)) & 1ULL); }
static inline void mask_set(Mask192 *a, int b) { a->w[b>>6] |= (1ULL << (b&63)); }
static inline uint64_t mask_hash(Mask192 a) {
    uint64_t h = a.w[0]*0x9e3779b97f4a7c15ULL ^ a.w[1]*0xbf58476d1ce4e5b9ULL ^ a.w[2]*0x94d049bb133111ebULL;
    h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 27; return h;
}
static Mask192 mask_canon(Mask192 a, int m) {
    int n = m / 4;
    Mask192 best = a;
    for (int s = 1; s < n; s++) {
        int sh = 4 * s;
        Mask192 cur = {{0,0,0}};
        for (int b = 0; b < m; b++) if (mask_bit(a, b)) {
            int nb = b + sh; if (nb >= m) nb -= m;
            mask_set(&cur, nb);
        }
        if (cur.w[2]<best.w[2] || (cur.w[2]==best.w[2] && (cur.w[1]<best.w[1] || (cur.w[1]==best.w[1] && cur.w[0]<best.w[0]))))
            best = cur;
    }
    return best;
}

typedef struct { Mask192 key; unsigned __int128 w128; int used; } MEntry;
typedef struct { MEntry *tab; size_t cap, len; } MMap;
static void mmap_init(MMap *mp, size_t cap) { mp->cap = cap; mp->len = 0; mp->tab = (MEntry*)calloc(cap, sizeof(MEntry)); }
static void mmap_free(MMap *mp) { free(mp->tab); }
static void mmap_add(MMap *mp, Mask192 key, unsigned __int128 w) {
    if (mp->len * 2 >= mp->cap) {
        size_t ncap = mp->cap * 2;
        MEntry *ntab = (MEntry*)calloc(ncap, sizeof(MEntry));
        for (size_t i = 0; i < mp->cap; i++) if (mp->tab[i].used) {
            size_t idx = mask_hash(mp->tab[i].key) & (ncap - 1);
            while (ntab[idx].used) idx = (idx + 1) & (ncap - 1);
            ntab[idx] = mp->tab[i];
        }
        free(mp->tab); mp->tab = ntab; mp->cap = ncap;
    }
    size_t idx = mask_hash(key) & (mp->cap - 1);
    while (mp->tab[idx].used) {
        if (mask_eq(mp->tab[idx].key, key)) { mp->tab[idx].w128 += w; return; }
        idx = (idx + 1) & (mp->cap - 1);
    }
    mp->tab[idx].key = key; mp->tab[idx].w128 = w; mp->tab[idx].used = 1; mp->len++;
}

static int gcd_i(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }
static int ord2(int q) {
    int m = q - 1, best = m;
    for (int i = 1; i * i <= m; i++) if (m % i == 0) {
        int ds[2] = {i, m/i};
        for (int k = 0; k < 2; k++) {
            int d = ds[k]; long long r = 1, b = 2; int e = d;
            while (e) { if (e & 1) r = (r * b) % q; b = (b * b) % q; e >>= 1; }
            if (r == 1 && d < best) best = d;
        }
    }
    return best;
}

typedef struct { int n, m, cop, np; int ps[8]; } GroupDef;
static GroupDef GROUPS[10] = {
    {16, 64, 0, 5, {3, 5, 17, 257, 641}},
    {9,  36, 0, 6, {7, 13, 73, 19, 37, 109}},
    {25, 100,0, 5, {31, 11, 41, 601, 251}},
    {7,  28, 0, 4, {127, 43, 29, 113}},
    {11, 44, 0, 5, {23, 89, 683, 397, 2113}},
    {13, 52, 0, 5, {8191, 2731, 53, 157, 1613}},
    {17, 68, 0, 4, {131071, 43691, 137, 953}},
    {19, 76, 1, 3, {524287, 229, 457}},
    {23, 92, 1, 3, {47, 178481, 277}},
    {47, 188,1, 3, {2351, 4513, 283}},
};

static const int P20_D4[20] = {1,1,1,1,1,1,1,1,1,1, 2,2,2,2,2,2, 4,4,4,4};
static const int P20_R1[20] = {0,0,0,0,1,1,1,2,2,3, 0,0,2,1,1,3, 0,1,2,3};
static const int P20_R2[20] = {0,1,2,3,1,2,3,2,3,3, 0,2,2,1,3,3, 0,1,2,3};
static const int P20_MULT[20]={1,2,2,2,1,2,2,1,2,1, 1,2,1,1,2,1, 1,1,1,1};

typedef struct { double prob; double sr[4]; int nd_odd; int d_odd[4]; double c[128]; } GState;
typedef struct { GState *st; int len; int nd_odd; int d_odd[4]; } GroupStates;
typedef struct { uint64_t h; int sig_len; int sig[132]; unsigned __int128 w128; int used; } SEntry;

static GroupStates build_group(int g) {
    GroupDef *G = &GROUPS[g];
    Mask192 full = {{0,0,0}};
    for (int b = 0; b < G->m; b++) mask_set(&full, b);
    MMap dp; mmap_init(&dp, 1024); mmap_add(&dp, full, 1);
    unsigned __int128 prod_q = 1;
    for (int pi = 0; pi < G->np; pi++) {
        int q = G->ps[pi]; prod_q *= (unsigned __int128)q;
        int t = ord2(q);
        Mask192 kmasks[200];
        for (int c = 0; c < t; c++) {
            Mask192 km = full;
            for (int a = c; a < G->m; a += t) km.w[a>>6] &= ~(1ULL << (a&63));
            kmasks[c] = km;
        }
        MMap ndp; mmap_init(&ndp, dp.cap * 2);
        unsigned __int128 miss = (unsigned __int128)(q - t);
        for (size_t i = 0; i < dp.cap; i++) if (dp.tab[i].used) {
            Mask192 m0 = dp.tab[i].key; unsigned __int128 w0 = dp.tab[i].w128;
            mmap_add(&ndp, m0, w0 * miss);
            for (int c = 0; c < t; c++) {
                Mask192 nm = mask_and(m0, kmasks[c]);
                if (pi >= 1) nm = mask_canon(nm, G->m);
                mmap_add(&ndp, nm, w0);
            }
        }
        mmap_free(&dp); dp = ndp;
    }

    GroupStates gs; memset(&gs, 0, sizeof(gs));
    if (g == 0 || G->cop) { gs.nd_odd = 1; gs.d_odd[0] = 1; }
    else { for (int d = 1; d <= G->n; d++) if (G->n % d == 0) gs.d_odd[gs.nd_odd++] = d; }

    int sig_len = (g == 0) ? (4 + 36) : (4 + gs.nd_odd * 20);
    size_t scap = 1024; while (scap < dp.len * 2) scap *= 2;
    SEntry *stab = (SEntry*)calloc(scap, sizeof(SEntry));
    size_t slen = 0;

    for (size_t i = 0; i < dp.cap; i++) if (dp.tab[i].used) {
        Mask192 mk = dp.tab[i].key;
        int S[4][50], sl[4] = {0,0,0,0};
        for (int r = 0; r < 4; r++)
            for (int a = r; a < G->m; a += 4)
                if (mask_bit(mk, a)) S[r][sl[r]++] = a;
        int sig[132];
        for (int r = 0; r < 4; r++) sig[r] = sl[r];
        if (g == 0) {
            for (int p = 0; p < 20; p++) sig[4 + p] = sl[P20_R1[p]] * sl[P20_R2[p]];
            int d2s[4] = {8, 16, 32, 64};
            for (int di = 0; di < 4; di++) {
                int d = d2s[di];
                for (int r = 0; r < 4; r++) {
                    int cnt[64] = {0};
                    for (int k = 0; k < sl[r]; k++) cnt[S[r][k] % d]++;
                    int c = 0; for (int x = 0; x < d; x++) c += cnt[x] * cnt[x];
                    sig[4 + 20 + di*4 + r] = c;
                }
            }
        } else {
            for (int di = 0; di < gs.nd_odd; di++) {
                int d_o = gs.d_odd[di];
                for (int p = 0; p < 20; p++) {
                    int d = P20_D4[p] * d_o;
                    int r1 = P20_R1[p], r2 = P20_R2[p];
                    int cnt1[200] = {0};
                    for (int k = 0; k < sl[r1]; k++) cnt1[S[r1][k] % d]++;
                    int c = 0;
                    if (r1 == r2) { for (int k = 0; k < sl[r1]; k++) c += cnt1[S[r1][k] % d]; }
                    else { for (int k = 0; k < sl[r2]; k++) c += cnt1[S[r2][k] % d]; }
                    sig[4 + di*20 + p] = c;
                }
            }
        }
        uint64_t h = 1469598103934665603ULL;
        for (int k = 0; k < sig_len; k++) { h ^= (uint64_t)(sig[k] + 1); h *= 1099511628211ULL; }
        size_t idx = h & (scap - 1);
        while (stab[idx].used) {
            if (stab[idx].h == h && memcmp(stab[idx].sig, sig, sig_len * sizeof(int)) == 0) {
                stab[idx].w128 += dp.tab[i].w128; break;
            }
            idx = (idx + 1) & (scap - 1);
        }
        if (!stab[idx].used) {
            stab[idx].used = 1; stab[idx].h = h; stab[idx].sig_len = sig_len;
            memcpy(stab[idx].sig, sig, sig_len * sizeof(int));
            stab[idx].w128 = dp.tab[i].w128; slen++;
        }
    }
    mmap_free(&dp);
    gs.len = (int)slen;
    gs.st = (GState*)calloc(slen, sizeof(GState));
    double inv_pq = 1.0 / (double)prod_q, inv_n = 1.0 / (double)G->n, inv_n2 = inv_n * inv_n;
    int pos = 0;
    for (size_t i = 0; i < scap; i++) if (stab[i].used) {
        GState *s = &gs.st[pos++];
        s->prob = (double)stab[i].w128 * inv_pq;
        for (int r = 0; r < 4; r++) s->sr[r] = (double)stab[i].sig[r] * inv_n;
        s->nd_odd = gs.nd_odd; memcpy(s->d_odd, gs.d_odd, sizeof(gs.d_odd));
        int nc = (g == 0) ? 36 : (gs.nd_odd * 20);
        for (int k = 0; k < nc; k++) s->c[k] = (double)stab[i].sig[4 + k] * inv_n2;
    }
    free(stab);
    return gs;
}

static const int CLUSTER_P[31] = {29,37,41,43,53,73,79,83,97,113,131,179,191,233,239,251,359,419,431,443,491,659,683,719,743,397,911,1019,1031,1103,1223};
static const int CLUSTER_N[31] = {3,1,1,2,1,1,1,1,1,1,1,2,1,1,3,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1};
static const int CLUSTER_Q[31][3] = {
    {233,1103,2089},{223},{13367},{431,9719},{6361},{439},{2687},{167},{11447},{3391},
    {263},{359,1433},{383},{1399},{479,1913,5737},{503},{719},{839},{863,3449},{887},{983},
    {1319},{1367},{1439},{1487},{2383,6353},{1823},{2039},{2063},{2207},{2447}
};

typedef struct { double p, m1, m2; } CopBin;
static int cmp_cop(const void *a, const void *b) {
    double x = ((const CopBin*)a)->m1, y = ((const CopBin*)b)->m1;
    return (x < y) ? -1 : (x > y) ? 1 : 0;
}
static CopBin *build_cop_bins(int K, int *out_k) {
    int len = 1;
    CopBin *cur = (CopBin*)malloc(sizeof(CopBin));
    cur[0] = (CopBin){1.0, 1.0, 1.0};
    for (int ci = 0; ci < 31; ci++) {
        int p = CLUSTER_P[ci], nq = CLUSTER_N[ci];
        double w[4] = {1.0,0,0,0}, pq = 1.0;
        for (int j = 0; j < nq; j++) {
            int q = CLUSTER_Q[ci][j]; pq *= q;
            double nw[4] = {0,0,0,0};
            for (int r = 0; r <= j; r++) { nw[r] += w[r]*(q-p+r); nw[r+1] += w[r]*(p-r); }
            memcpy(w, nw, sizeof(w));
        }
        CopBin *nxt = (CopBin*)malloc(len * (nq + 1) * sizeof(CopBin));
        int pos = 0;
        for (int i = 0; i < len; i++)
            for (int r = 0; r <= nq; r++) {
                double pr = w[r] / pq; if (pr == 0.0) continue;
                double f = (double)(p - r) / (double)p;
                nxt[pos++] = (CopBin){cur[i].p * pr, cur[i].m1 * f, cur[i].m2 * f * f};
            }
        free(cur); qsort(nxt, pos, sizeof(CopBin), cmp_cop);
        if (pos > K) {
            CopBin *binned = (CopBin*)calloc(K, sizeof(CopBin));
            double cum = 0.0; int b = 0;
            for (int i = 0; i < pos; i++) {
                if (b < K - 1 && cum >= (double)(b + 1) / (double)K) b++;
                binned[b].p += nxt[i].p; binned[b].m1 += nxt[i].p * nxt[i].m1; binned[b].m2 += nxt[i].p * nxt[i].m2;
                cum += nxt[i].p;
            }
            int out = 0;
            for (int i = 0; i < K; i++) if (binned[i].p > 0) {
                binned[out] = (CopBin){binned[i].p, binned[i].m1/binned[i].p, binned[i].m2/binned[i].p}; out++;
            }
            free(nxt); cur = binned; len = out;
        } else { cur = nxt; len = pos; }
    }
    *out_k = len;
    return cur;
}

static int DIVS[1008];
static double BG_EFF_L81[1008];
static double MCOP_X_UP = 0.0, STOP_UP = 0.0, BETA_UP = 0.0, GAMMA_UP = 0.0, DELTA_UP = 0.0, THETA_UP = 0.0;

static int load_bg_l81(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) return -1;
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = (char*)malloc(sz + 1); fread(buf, 1, sz, f); buf[sz] = 0; fclose(f);
    char *p;
    if ((p = strstr(buf, "\"mcop_x_up\":"))) MCOP_X_UP = strtod(p + 12, NULL);
    if ((p = strstr(buf, "\"stop_up\":"))) STOP_UP = strtod(p + 10, NULL);
    if ((p = strstr(buf, "\"beta_up\":"))) BETA_UP = strtod(p + 10, NULL);
    if ((p = strstr(buf, "\"gamma_up\":"))) GAMMA_UP = strtod(p + 11, NULL);
    if ((p = strstr(buf, "\"delta_up\":"))) DELTA_UP = strtod(p + 11, NULL);
    if ((p = strstr(buf, "\"theta_up\":"))) THETA_UP = strtod(p + 11, NULL);
    int cnt = 0; p = buf;
    while ((p = strstr(p, "\"g\":")) != NULL) {
        int g = (int)strtol(p + 4, &p, 10);
        char *bp = strstr(p, "\"b_eff\":");
        double be = strtod(bp + 8, &p);
        DIVS[cnt] = g; BG_EFF_L81[cnt] = be; cnt++;
    }
    free(buf);
    return cnt;
}

static int div_idx(int g) {
    int lo = 0, hi = 1007;
    while (lo <= hi) { int mid = (lo+hi)/2; if (DIVS[mid]==g) return mid; if (DIVS[mid]<g) lo=mid+1; else hi=mid-1; }
    return -1;
}

static void apply_T(const double *in, double *out, int t) {
    double c1 = (double)(t - 2) / (double)t, c2 = 1.0 / (double)t;
    for (int i = 0; i < 1008; i++) out[i] = c1 * in[i];
    for (int i = 0; i < 1008; i++) {
        int g = DIVS[i];
        out[div_idx((g / gcd_i(g, t)) * t)] += c2 * in[i];
    }
}

typedef struct { double p; double s[4]; int i, j; } Cand;
static int KD_DIM = 0;
static int cmp_cand_dim(const void *a, const void *b) {
    double x = ((const Cand*)a)->s[KD_DIM], y = ((const Cand*)b)->s[KD_DIM];
    return (x < y) ? -1 : (x > y) ? 1 : 0;
}
typedef struct { int start, end; } Span;
static Span *KD_SPANS = NULL;
static int KD_NSPANS = 0;

static void kdtree_split(Cand *arr, int l, int r, int depth, int max_depth) {
    if (depth == max_depth || r - l <= 1) {
        KD_SPANS[KD_NSPANS++] = (Span){l, r};
        return;
    }
    double tot = 0.0, mu[4] = {0,0,0,0}, mu2[4] = {0,0,0,0};
    for (int k = l; k < r; k++) {
        double w = arr[k].p; tot += w;
        for (int d = 0; d < 4; d++) {
            double v = arr[k].s[d];
            mu[d] += w * v; mu2[d] += w * v * v;
        }
    }
    if (tot <= 0.0) { KD_SPANS[KD_NSPANS++] = (Span){l, r}; return; }
    int best_d = 0; double best_v = -1.0;
    for (int d = 0; d < 4; d++) {
        double m = mu[d] / tot, var = mu2[d] / tot - m * m;
        if (var > best_v) { best_v = var; best_d = d; }
    }
    if (best_v <= 1e-24) { KD_SPANS[KD_NSPANS++] = (Span){l, r}; return; }
    KD_DIM = best_d;
    qsort(arr + l, r - l, sizeof(Cand), cmp_cand_dim);
    double half = 0.5 * tot, acc = 0.0; int mid = l + 1;
    for (int k = l; k < r - 1; k++) { acc += arr[k].p; if (acc >= half) { mid = k + 1; break; } }
    if (mid <= l) mid = l + 1;
    if (mid >= r) mid = r - 1;
    kdtree_split(arr, l, mid, depth + 1, max_depth);
    kdtree_split(arr, mid, r, depth + 1, max_depth);
}

typedef struct { double p; double s[4]; double *v; } Cell;

#define NTHREADS 8
#define HBIN 65536
#define MF_BUCKETS 4096

static Cell *G_CELLS;
static int G_NCELLS;
static GroupStates *G_G1;
static double *G_V60;
static int *G_H2B;
static int G_MAP_DIV[48][3][7];

typedef struct {
    int tid;
    double *hp, *hs, *hq;
    double *bp, *bs, *bS;
} ThreadArg;

static void *pass1_worker(void *arg) {
    ThreadArg *ta = (ThreadArg*)arg;
    int tid = ta->tid;
    double *hp = ta->hp, *hs = ta->hs, *hq = ta->hq;
    int i0 = (G_NCELLS * tid) / NTHREADS, i1 = (G_NCELLS * (tid + 1)) / NTHREADS;
    int g1len = G_G1->len; const GState *g1st = G_G1->st;
    for (int i = i0; i < i1; i++) {
        const double *v60 = G_V60 + (size_t)i * 60;
        double cs0 = G_CELLS[i].s[0], cs1 = G_CELLS[i].s[1], cs2 = G_CELLS[i].s[2], cs3 = G_CELLS[i].s[3];
        double cp = G_CELLS[i].p;
        for (int j = 0; j < g1len; j++) {
            double w = cp * g1st[j].prob;
            const double *gs = g1st[j].sr;
            double s = 0.25 * (cs0*gs[0] + cs1*gs[1] + cs2*gs[2] + cs3*gs[3]);
            const double *gc = g1st[j].c;
            double q = 0.0;
            for (int k = 0; k < 60; k++) q += v60[k] * gc[k];
            int b;
            if (s <= 1e-18) b = HBIN - 1;
            else {
                double r = q / s;
                double u = r / (r + 0.3);
                b = (int)(u * (HBIN - 1));
                if (b < 0) b = 0; if (b >= HBIN - 1) b = HBIN - 2;
            }
            hp[b] += w; hs[b] += w * s; hq[b] += w * q;
        }
    }
    return NULL;
}

static void *pass2_worker(void *arg) {
    ThreadArg *ta = (ThreadArg*)arg;
    int tid = ta->tid;
    double *bp = ta->bp, *bs = ta->bs, *bS = ta->bS;
    int i0 = (G_NCELLS * tid) / NTHREADS, i1 = (G_NCELLS * (tid + 1)) / NTHREADS;
    int g1len = G_G1->len; const GState *g1st = G_G1->st;

    double *g1acc = (double*)calloc((size_t)MF_BUCKETS * 60, sizeof(double));
    int *active = (int*)malloc(MF_BUCKETS * sizeof(int));
    uint8_t *seen = (uint8_t*)calloc(MF_BUCKETS, 1);

    for (int i = i0; i < i1; i++) {
        const double *v60 = G_V60 + (size_t)i * 60;
        const double *cv = G_CELLS[i].v;
        double cs0 = G_CELLS[i].s[0], cs1 = G_CELLS[i].s[1], cs2 = G_CELLS[i].s[2], cs3 = G_CELLS[i].s[3];
        double cp = G_CELLS[i].p;
        int nact = 0;
        for (int j = 0; j < g1len; j++) {
            double pj = g1st[j].prob, w = cp * pj;
            const double *gs = g1st[j].sr;
            double s = 0.25 * (cs0*gs[0] + cs1*gs[1] + cs2*gs[2] + cs3*gs[3]);
            const double *gc = g1st[j].c;
            double q = 0.0;
            for (int k = 0; k < 60; k++) q += v60[k] * gc[k];
            int h;
            if (s <= 1e-18) h = HBIN - 1;
            else {
                double r = q / s;
                double u = r / (r + 0.3);
                h = (int)(u * (HBIN - 1));
                if (h < 0) h = 0; if (h >= HBIN - 1) h = HBIN - 2;
            }
            int b = G_H2B[h];
            bp[b] += w; bs[b] += w * s;
            if (!seen[b]) { seen[b] = 1; active[nact++] = b; }
            double *ga = g1acc + (size_t)b * 60;
            for (int k = 0; k < 60; k++) ga[k] += pj * gc[k];
        }
        double cp16 = cp * 0.0625;
        for (int ai = 0; ai < nact; ai++) {
            int b = active[ai];
            double *ga = g1acc + (size_t)b * 60;
            double *dst = bS + (size_t)b * 1008;
            for (int oi = 0; oi < 48; oi++) {
                const double *cvo = cv + oi * 36;
                for (int i3 = 0; i3 < 3; i3++) {
                    const double *g3 = ga + i3 * 20;
                    double s0 = 0.0, s1 = 0.0, s2 = 0.0, s3 = 0.0, s4 = 0.0, s5 = 0.0, s6 = 0.0;
                    for (int p = 0; p < 10; p++) s0 += P20_MULT[p] * cvo[p] * g3[p];
                    for (int p = 10; p < 16; p++) s1 += P20_MULT[p] * cvo[p] * g3[p];
                    for (int r = 0; r < 4; r++) {
                        double gr = g3[16 + r];
                        s2 += cvo[16 + r] * gr; s3 += cvo[20 + r] * gr; s4 += cvo[24 + r] * gr;
                        s5 += cvo[28 + r] * gr; s6 += cvo[32 + r] * gr;
                    }
                    dst[G_MAP_DIV[oi][i3][0]] += cp16 * s0;
                    dst[G_MAP_DIV[oi][i3][1]] += cp16 * s1;
                    dst[G_MAP_DIV[oi][i3][2]] += cp16 * s2;
                    dst[G_MAP_DIV[oi][i3][3]] += cp16 * s3;
                    dst[G_MAP_DIV[oi][i3][4]] += cp16 * s4;
                    dst[G_MAP_DIV[oi][i3][5]] += cp16 * s5;
                    dst[G_MAP_DIV[oi][i3][6]] += cp16 * s6;
                }
            }
            memset(ga, 0, 60 * sizeof(double));
            seen[b] = 0;
        }
    }
    free(g1acc); free(active); free(seen);
    return NULL;
}

static inline int64_t to_int_lb(double x, double rel_margin, double abs_margin) {
    double v = x * (1.0 - rel_margin) - abs_margin;
    if (v <= 0.0) return 0;
    return (int64_t)floor(v * 1e15);
}
static inline int64_t to_int_ub(double x, double rel_margin, double abs_margin) {
    double v = x * (1.0 + rel_margin) + abs_margin;
    if (v <= 0.0) return 0;
    return (int64_t)ceil(v * 1e15);
}


typedef struct {
    int tid, nE;
    const double *bp, *bs, *bS, *Ep, *Ef1, *EB;
    double *h2p, *h2s, *h2q;
} QWorkerArg;

static void *q_contract_worker(void *arg) {
    QWorkerArg *a = (QWorkerArg*)arg;
    for (int i = a->tid; i < MF_BUCKETS; i += NTHREADS) {
        if (a->bp[i] == 0.0) continue;
        const double *Si = a->bS + (size_t)i * 1008;
        double si = a->bs[i];
        double bpi = a->bp[i];
        for (int mask = 0; mask < a->nE; mask++) {
            double w = bpi * a->Ep[mask];
            if (w == 0.0) continue;
            const double *Be = a->EB + (size_t)mask * 1008;
            double qv = 0.0;
            for (int k = 0; k < 1008; k++) qv += Be[k] * Si[k];
            double sv = si * a->Ef1[mask];
            int h;
            if (sv <= 1e-18) h = HBIN - 1;
            else {
                double r = qv / sv;
                double u = r / (r + 0.3);
                h = (int)(u * (HBIN - 1));
                if (h < 0) h = 0; if (h >= HBIN - 1) h = HBIN - 2;
            }
            a->h2p[h] += w; a->h2s[h] += w * sv; a->h2q[h] += w * qv;
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    const char *bg_path = (argc > 1) ? argv[1] : "/Users/ntiruviluamala/.gemini/antigravity-cli/brain/cac61317-d050-4fa1-84f7-a66b43d12d7f/scratch/bg_l81.json";
    const char *out_path = (argc > 2) ? argv[2] : "/Users/ntiruviluamala/math-wave/records/C_45a_lb_v2/certificate_c45a_lb_v2.json";
    int max_depth = (argc > 3) ? atoi(argv[3]) : 15;

    if (load_bg_l81(bg_path) != 1008) { fprintf(stderr, "Failed to load bg_l81.json\n"); return 1; }
    printf("Loaded bg_l81.json: theta_up=%.12e, delta_up=%.12e\n", THETA_UP, DELTA_UP);

    GroupStates GS[10];
    for (int g = 0; g < 10; g++) GS[g] = build_group(g);
    int KC = 64, kc_actual = 0;
    CopBin *cop = build_cop_bins(KC, &kc_actual);

    int order[9] = {9, 8, 7, 6, 5, 4, 3, 2, 0};
    int max_cells = 1 << max_depth;
    KD_SPANS = (Span*)malloc(max_cells * 2 * sizeof(Span));

    int odd_divs[48]; int n_odd = 1; odd_divs[0] = 1;
    int ncells = 1;
    Cell *cells = (Cell*)calloc(1, sizeof(Cell));
    double *vpool = (double*)calloc(20, sizeof(double));
    cells[0].p = 1.0;
    for (int r = 0; r < 4; r++) cells[0].s[r] = 1.0;
    for (int p = 0; p < 20; p++) vpool[p] = 1.0;
    cells[0].v = vpool;

    for (int st = 0; st < 9; st++) {
        int g = order[st];
        GroupStates *G = &GS[g];
        int is_g0 = (g == 0);
        int old_n_odd = n_odd, new_n_odd = old_n_odd * G->nd_odd;
        int new_odd[48];
        for (int oi = 0; oi < old_n_odd; oi++)
            for (int di = 0; di < G->nd_odd; di++)
                new_odd[oi * G->nd_odd + di] = odd_divs[oi] * G->d_odd[di];
        int old_slots = 20, new_slots = is_g0 ? 36 : 20, new_vlen = new_n_odd * new_slots;

        long prod = (long)ncells * (long)G->len;
        Cand *cands = (Cand*)malloc(prod * sizeof(Cand));
        long idx = 0;
        for (int i = 0; i < ncells; i++)
            for (int j = 0; j < G->len; j++) {
                cands[idx].p = cells[i].p * G->st[j].prob;
                for (int r = 0; r < 4; r++) cands[idx].s[r] = cells[i].s[r] * G->st[j].sr[r];
                cands[idx].i = i; cands[idx].j = j; idx++;
            }
        KD_NSPANS = 0;
        if (prod <= max_cells) {
            for (long k = 0; k < prod; k++) KD_SPANS[KD_NSPANS++] = (Span){(int)k, (int)k + 1};
        } else {
            kdtree_split(cands, 0, (int)prod, 0, max_depth);
        }

        Cell *out = (Cell*)calloc(KD_NSPANS, sizeof(Cell));
        double *nvpool = (double*)calloc((size_t)KD_NSPANS * new_vlen, sizeof(double));
        int kout = 0;
        for (int sp = 0; sp < KD_NSPANS; sp++) {
            int l = KD_SPANS[sp].start, r = KD_SPANS[sp].end;
            double wp = 0.0; for (int k = l; k < r; k++) wp += cands[k].p;
            if (wp <= 0.0) continue;
            Cell *oc = &out[kout]; oc->p = wp; oc->v = nvpool + (size_t)kout * new_vlen;
            double inv = 1.0 / wp;
            for (int k = l; k < r; k++) {
                double w = cands[k].p; int ci = cands[k].i, gj = cands[k].j;
                for (int d = 0; d < 4; d++) oc->s[d] += w * cands[k].s[d];
                const double *cv = cells[ci].v, *gc = G->st[gj].c;
                if (!is_g0) {
                    for (int oi = 0; oi < old_n_odd; oi++) {
                        const double *cvo = cv + oi * old_slots;
                        for (int di = 0; di < G->nd_odd; di++) {
                            const double *gvd = gc + di * 20;
                            double *ov = oc->v + (oi * G->nd_odd + di) * 20;
                            for (int p = 0; p < 20; p++) ov[p] += w * cvo[p] * gvd[p];
                        }
                    }
                } else {
                    for (int oi = 0; oi < old_n_odd; oi++) {
                        const double *cvo = cv + oi * 20;
                        double *ov = oc->v + oi * 36;
                        for (int p = 0; p < 20; p++) ov[p] += w * cvo[p] * gc[p];
                        for (int d2 = 0; d2 < 4; d2++)
                            for (int rr = 0; rr < 4; rr++)
                                ov[20 + d2*4 + rr] += w * cvo[16 + rr] * gc[20 + d2*4 + rr];
                    }
                }
            }
            for (int d = 0; d < 4; d++) oc->s[d] *= inv;
            for (int k = 0; k < new_vlen; k++) oc->v[k] *= inv;
            kout++;
        }
        free(cands); free(vpool); free(cells);
        cells = out; vpool = nvpool; ncells = kout;
        memcpy(odd_divs, new_odd, new_n_odd * sizeof(int)); n_odd = new_n_odd;
    }
    printf("Finished 9-group 4D kd-tree (depth=%d): ncells=%d\n", max_depth, ncells);

    int d2s[7] = {1,2,4,8,16,32,64}, d3s[3] = {1,3,9};
    for (int oi = 0; oi < 48; oi++)
        for (int i3 = 0; i3 < 3; i3++)
            for (int i2 = 0; i2 < 7; i2++)
                G_MAP_DIV[oi][i3][i2] = div_idx(odd_divs[oi] * d3s[i3] * d2s[i2]);

    // Use BG_EFF_L81 (which is close to BG_EFF_L4S) for the bucket key Q/s in Pass 1!
    double *V60 = (double*)calloc((size_t)ncells * 60, sizeof(double));
    for (int i = 0; i < ncells; i++) {
        const double *cv = cells[i].v; double *v60 = V60 + (size_t)i * 60;
        for (int oi = 0; oi < 48; oi++) {
            const double *cvo = cv + oi * 36;
            for (int i3 = 0; i3 < 3; i3++) {
                double *dst = v60 + i3 * 20;
                double b0 = BG_EFF_L81[G_MAP_DIV[oi][i3][0]] * 0.0625, b1 = BG_EFF_L81[G_MAP_DIV[oi][i3][1]] * 0.0625;
                for (int p = 0; p < 10; p++) dst[p] += P20_MULT[p] * b0 * cvo[p];
                for (int p = 10; p < 16; p++) dst[p] += P20_MULT[p] * b1 * cvo[p];
                for (int r = 0; r < 4; r++) {
                    double acc = 0.0;
                    for (int k = 2; k < 7; k++) acc += BG_EFF_L81[G_MAP_DIV[oi][i3][k]] * cvo[16 + (k-2)*4 + r];
                    dst[16 + r] += acc * 0.0625;
                }
            }
        }
    }

    G_CELLS = cells; G_NCELLS = ncells; G_G1 = &GS[1]; G_V60 = V60;
    pthread_t th[NTHREADS]; ThreadArg ta[NTHREADS];
    for (int t = 0; t < NTHREADS; t++) {
        ta[t].tid = t;
        ta[t].hp = (double*)calloc(HBIN, sizeof(double));
        ta[t].hs = (double*)calloc(HBIN, sizeof(double));
        ta[t].hq = (double*)calloc(HBIN, sizeof(double));
        pthread_create(&th[t], NULL, pass1_worker, &ta[t]);
    }
    double *hp = (double*)calloc(HBIN, sizeof(double));
    for (int t = 0; t < NTHREADS; t++) {
        pthread_join(th[t], NULL);
        for (int h = 0; h < HBIN; h++) hp[h] += ta[t].hp[h];
        free(ta[t].hp); free(ta[t].hs); free(ta[t].hq);
    }

    int *h2b = (int*)malloc(HBIN * sizeof(int));
    double cum = 0.0; int cur_b = 0;
    for (int h = 0; h < HBIN; h++) {
        if (cur_b < MF_BUCKETS - 1 && cum >= (double)(cur_b + 1) / (double)MF_BUCKETS) cur_b++;
        h2b[h] = cur_b;
        cum += hp[h];
    }
    free(hp);

    // Pass 2: accumulate S[1008] per bucket on 8 threads!
    G_H2B = h2b;
    for (int t = 0; t < NTHREADS; t++) {
        ta[t].bp = (double*)calloc(MF_BUCKETS, sizeof(double));
        ta[t].bs = (double*)calloc(MF_BUCKETS, sizeof(double));
        ta[t].bS = (double*)calloc((size_t)MF_BUCKETS * 1008, sizeof(double));
        pthread_create(&th[t], NULL, pass2_worker, &ta[t]);
    }
    double *bp = (double*)calloc(MF_BUCKETS, sizeof(double));
    double *bs = (double*)calloc(MF_BUCKETS, sizeof(double));
    double *bS = (double*)calloc((size_t)MF_BUCKETS * 1008, sizeof(double));
    for (int t = 0; t < NTHREADS; t++) {
        pthread_join(th[t], NULL);
        for (int i = 0; i < MF_BUCKETS; i++) { bp[i] += ta[t].bp[i]; bs[i] += ta[t].bs[i]; }
        for (size_t k = 0; k < (size_t)MF_BUCKETS * 1008; k++) bS[k] += ta[t].bS[k];
        free(ta[t].bp); free(ta[t].bs); free(ta[t].bS);
    }
    for (int i = 0; i < MF_BUCKETS; i++) if (bp[i] > 0) {
        double inv = 1.0 / bp[i];
        bs[i] *= inv;
        double *ov = bS + (size_t)i * 1008;
        for (int k = 0; k < 1008; k++) ov[k] *= inv;
    }

    // Apply Phase-Averaged Multiplier Theorem for all 15 primes Q on 8 threads!
    int rQ = 15;
    int Q_primes[15] = {151, 71, 79, 241, 337, 97, 103, 331, 281, 631, 673, 193, 433, 199, 353};
    int Q_ords[15]   = { 15, 35, 39,  24,  21, 48,  51,  30,  70,  45,  48,  96,  72,  99,  88};
    int nE = 1 << rQ;
    double *Ep = (double*)malloc(nE * sizeof(double));
    double *Ef1 = (double*)malloc(nE * sizeof(double));
    double *EB = (double*)malloc((size_t)nE * 1008 * sizeof(double));
    // Fast incremental DP over mask!
    Ep[0] = 1.0; Ef1[0] = 1.0;
    memcpy(EB, BG_EFF_L81, 1008 * sizeof(double));
    for (int qi = 0; qi < rQ; qi++) {
        int q = Q_primes[qi], t = Q_ords[qi];
        double p1 = (double)t / (double)q, p0 = (double)(q - t) / (double)q;
        double f1 = (double)(t - 1) / (double)t;
        int bit = 1 << qi;
        for (int m = 0; m < bit; m++) {
            Ep[m | bit] = Ep[m] * p1;
            Ef1[m | bit] = Ef1[m] * f1;
            apply_T(EB + (size_t)m * 1008, EB + (size_t)(m | bit) * 1008, t);
            Ep[m] *= p0;
        }
    }

    QWorkerArg qa[NTHREADS];
    for (int t = 0; t < NTHREADS; t++) {
        qa[t] = (QWorkerArg){t, nE, bp, bs, bS, Ep, Ef1, EB,
            (double*)calloc(HBIN, sizeof(double)),
            (double*)calloc(HBIN, sizeof(double)),
            (double*)calloc(HBIN, sizeof(double))};
        pthread_create(&th[t], NULL, q_contract_worker, &qa[t]);
    }
    double *h2p = (double*)calloc(HBIN, sizeof(double));
    double *h2s = (double*)calloc(HBIN, sizeof(double));
    double *h2q = (double*)calloc(HBIN, sizeof(double));
    for (int t = 0; t < NTHREADS; t++) {
        pthread_join(th[t], NULL);
        for (int h = 0; h < HBIN; h++) {
            h2p[h] += qa[t].h2p[h]; h2s[h] += qa[t].h2s[h]; h2q[h] += qa[t].h2q[h];
        }
        free(qa[t].h2p); free(qa[t].h2s); free(qa[t].h2q);
    }

    int MF2 = 4096;
    double *fp = (double*)calloc(MF2, sizeof(double));
    double *fs = (double*)calloc(MF2, sizeof(double));
    double *fq = (double*)calloc(MF2, sizeof(double));
    double c2 = 0.0; int b2 = 0;
    for (int h = 0; h < HBIN; h++) {
        if (b2 < MF2 - 1 && c2 >= (double)(b2 + 1) / (double)MF2) b2++;
        fp[b2] += h2p[h]; fs[b2] += h2s[h]; fq[b2] += h2q[h];
        c2 += h2p[h];
    }
    free(h2p); free(h2s); free(h2q);

    // Export strictly outward-rounded exact-integer JSON certificate (ZERO floats in JSON!)
    // Safety margins: 1e-10 relative + 1e-12 absolute on s_lb (down) and q_ub (up);
    // 1e-11 relative + 1e-13 absolute downward on p_i so sum(p_i) <= 10^15 strictly!
    FILE *f = fopen(out_path, "w");
    fprintf(f, "{\n");
    fprintf(f, "  \"format\": \"c45a_lb_v2_exact_int_certificate\",\n");
    fprintf(f, "  \"scale\": 1000000000000000,\n");
    fprintf(f, "  \"selberg_constant\": 8,\n");
    fprintf(f, "  \"p_base\": 245044800,\n");
    fprintf(f, "  \"c0_ub_num\": 660161816,\n");
    fprintf(f, "  \"c0_ub_den\": 1000000000,\n");
    fprintf(f, "  \"target_claim_num\": 11146924,\n");
    fprintf(f, "  \"target_claim_den\": 100000000,\n");
    fprintf(f, "  \"groups\": [\n");
    for (int g = 0; g < 10; g++) {
        fprintf(f, "    {\"n\": %d, \"m\": %d, \"coprime\": %s, \"primes\": [",
                GROUPS[g].n, GROUPS[g].m, GROUPS[g].cop ? "true" : "false");
        for (int i = 0; i < GROUPS[g].np; i++) fprintf(f, "%d%s", GROUPS[g].ps[i], i < GROUPS[g].np - 1 ? ", " : "");
        fprintf(f, "]}%s\n", g < 9 ? "," : "");
    }
    fprintf(f, "  ],\n");
    fprintf(f, "  \"clusters\": [\n");
    for (int ci = 0; ci < 31; ci++) {
        fprintf(f, "    {\"order\": %d, \"primes\": [", CLUSTER_P[ci]);
        for (int i = 0; i < CLUSTER_N[ci]; i++) fprintf(f, "%d%s", CLUSTER_Q[ci][i], i < CLUSTER_N[ci] - 1 ? ", " : "");
        fprintf(f, "]}%s\n", ci < 30 ? "," : "");
    }
    fprintf(f, "  ],\n");
    fprintf(f, "  \"phase_averaged_primes\": [151, 71, 79, 241, 337, 97, 103, 331, 281, 631, 673, 193, 433, 199, 353],\n");

    int64_t mcop_i = to_int_ub(MCOP_X_UP, 1e-11, 1e-13);
    int64_t stop_i = to_int_ub(STOP_UP, 1e-9, 1e-14);
    int64_t beta_i = to_int_ub(BETA_UP, 1e-9, 1e-14);
    int64_t gamma_i = to_int_ub(GAMMA_UP, 1e-9, 1e-14);
    int64_t delta_i = to_int_ub(DELTA_UP, 1e-6, 1e-14);
    int64_t theta_i = stop_i + beta_i + gamma_i + delta_i;
    fprintf(f, "  \"singular_series\": {\n");
    fprintf(f, "    \"x\": 10000000000,\n");
    fprintf(f, "    \"h\": 1200,\n");
    fprintf(f, "    \"y\": 1000000,\n");
    fprintf(f, "    \"lmax\": 3000000,\n");
    fprintf(f, "    \"mcop_x_up_int\": %lld,\n", (long long)mcop_i);
    fprintf(f, "    \"stop_up_int\": %lld,\n", (long long)stop_i);
    fprintf(f, "    \"beta_up_int\": %lld,\n", (long long)beta_i);
    fprintf(f, "    \"gamma_up_int\": %lld,\n", (long long)gamma_i);
    fprintf(f, "    \"delta_up_int\": %lld,\n", (long long)delta_i);
    fprintf(f, "    \"theta_up_int\": %lld,\n", (long long)theta_i);
    // Compute exact integer sum of B_g^eff / g (lower bound, for Cauchy-Schwarz Q moment check!)
    double bg_over_g = 0.0;
    for (int i = 0; i < 1008; i++) bg_over_g += BG_EFF_L81[i] / (double)DIVS[i];
    int64_t bg_over_g_lb_i = to_int_lb(bg_over_g, 1e-9, 1e-12);
    fprintf(f, "    \"bg_over_g_lb_int\": %lld\n", (long long)bg_over_g_lb_i);
    fprintf(f, "  },\n");

    fprintf(f, "  \"cop_bins\": [\n");
    int nc_out = 0;
    for (int i = 0; i < kc_actual; i++) if (cop[i].p > 0.0) nc_out++;
    int ci_w = 0;
    for (int i = 0; i < kc_actual; i++) {
        if (cop[i].p <= 0.0) continue;
        int64_t pi = to_int_lb(cop[i].p, 1e-11, 1e-14);
        int64_t m1i = to_int_lb(cop[i].m1, 1e-10, 1e-12);
        int64_t m2i = to_int_ub(cop[i].m2, 1e-10, 1e-12);
        fprintf(f, "    [%lld, %lld, %lld]%s\n", (long long)pi, (long long)m1i, (long long)m2i, (++ci_w < nc_out ? "," : ""));
    }
    fprintf(f, "  ],\n");

    fprintf(f, "  \"base_cells\": [\n");
    int nb_out = 0;
    for (int i = 0; i < MF2; i++) if (fp[i] > 0.0) nb_out++;
    int bi_w = 0;
    for (int i = 0; i < MF2; i++) {
        if (fp[i] <= 0.0) continue;
        double s = fs[i] / fp[i], q = fq[i] / fp[i];
        int64_t pi = to_int_lb(fp[i], 1e-11, 1e-14);
        int64_t si = to_int_lb(s, 1e-10, 1e-12);
        int64_t qi = to_int_ub(q, 1e-10, 1e-12);
        fprintf(f, "    [%lld, %lld, %lld]%s\n", (long long)pi, (long long)si, (long long)qi, (++bi_w < nb_out ? "," : ""));
    }
    fprintf(f, "  ]\n}\n");
    fclose(f);
    printf("Wrote exact-integer certificate (%d base_cells, %d cop_bins) to %s\n", nb_out, nc_out, out_path);
    return 0;
}
