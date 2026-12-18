#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

using namespace std;

using i128 = __int128_t;
using u128 = __uint128_t;

static string to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    if (neg) x = -x;
    string s;
    while (x > 0) { s.push_back('0' + (int)(x % 10)); x /= 10; }
    if (neg) s.push_back('-');
    reverse(s.begin(), s.end());
    return s;
}

static constexpr int N0 = 3645;
static constexpr int64_t N = (int64_t)N0 * N0; // 13,286,025

struct Pt {
    int a0, a1, a2, b0, b1;
    int64_t w0;
    int idA, idB;
};

static bool qr19[19], qr23[23];
static void init_qr() {
    for (int i = 0; i < 19; ++i) qr19[i] = false;
    for (int t = 1; t < 19; ++t) qr19[(t * t) % 19] = true;
    for (int i = 0; i < 23; ++i) qr23[i] = false;
    for (int t = 1; t < 23; ++t) qr23[(t * t) % 23] = true;
}

static inline bool lt19(const Pt& u, const Pt& v) {
    if (u.a0 != v.a0) return qr19[(v.a0 - u.a0 + 19) % 19];
    if (u.a1 != v.a1) return qr19[(v.a1 - u.a1 + 19) % 19];
    if (u.a2 != v.a2) return qr19[(v.a2 - u.a2 + 19) % 19];
    return false;
}
static inline bool eq19(const Pt& u, const Pt& v) {
    return u.a0 == v.a0 && u.a1 == v.a1 && u.a2 == v.a2;
}
static inline bool lt23(const Pt& u, const Pt& v) {
    if (u.b0 != v.b0) return qr23[(v.b0 - u.b0 + 23) % 23];
    if (u.b1 != v.b1) return qr23[(v.b1 - u.b1 + 23) % 23];
    return false;
}
static inline bool eq23(const Pt& u, const Pt& v) {
    return u.b0 == v.b0 && u.b1 == v.b1;
}

struct DoubledQ437Exact {
    vector<Pt> pts;
    int nA = 0, nB = 0;
    vector<array<int, 3>> listA;
    vector<array<int, 2>> listB;

    vector<vector<int>> in_red, out_red;
    vector<vector<int>> in_strict, out_strict;
    vector<vector<int>> in_sameA, out_sameA;
    vector<vector<int>> in_sameB, out_sameB;
    vector<vector<int>> leqA_in, leqA_out;
    vector<vector<int>> leqB_in, leqB_out;

    void load(const char* path) {
        ifstream fin(path);
        int n;
        fin >> n;
        if (n != N0) { fprintf(stderr, "Expected %d points, got %d\n", N0, n); exit(1); }
        pts.resize(n);
        map<array<int, 3>, int> mapA;
        map<array<int, 2>, int> mapB;
        for (int i = 0; i < n; ++i) {
            fin >> pts[i].a0 >> pts[i].a1 >> pts[i].a2 >> pts[i].b0 >> pts[i].b1 >> pts[i].w0;
            array<int, 3> ka = {pts[i].a0, pts[i].a1, pts[i].a2};
            array<int, 2> kb = {pts[i].b0, pts[i].b1};
            if (!mapA.count(ka)) { mapA[ka] = nA++; listA.push_back(ka); }
            if (!mapB.count(kb)) { mapB[kb] = nB++; listB.push_back(kb); }
            pts[i].idA = mapA[ka];
            pts[i].idB = mapB[kb];
        }

        static constexpr int W = (N0 + 63) / 64;
        vector<array<uint64_t, W>> reach(N0);
        for (int i = 0; i < N0; ++i) reach[i].fill(0);

        in_strict.resize(N0); out_strict.resize(N0);
        in_sameA.resize(N0); out_sameA.resize(N0);
        in_sameB.resize(N0); out_sameB.resize(N0);

        for (int i = 0; i < N0; ++i) {
            for (int j = 0; j < i; ++j) {
                bool l19 = lt19(pts[j], pts[i]);
                bool e19 = eq19(pts[j], pts[i]);
                bool l23 = lt23(pts[j], pts[i]);
                bool e23 = eq23(pts[j], pts[i]);
                if ((l19 || e19) && (l23 || e23)) {
                    reach[i][j >> 6] |= (1ULL << (j & 63));
                    for (int w = 0; w <= (j >> 6); ++w) reach[i][w] |= reach[j][w];
                    if (l19 && l23) { in_strict[i].push_back(j); out_strict[j].push_back(i); }
                    else if (e19 && l23) { in_sameA[i].push_back(j); out_sameA[j].push_back(i); }
                    else if (l19 && e23) { in_sameB[i].push_back(j); out_sameB[j].push_back(i); }
                }
            }
        }

        in_red.resize(N0); out_red.resize(N0);
        array<uint64_t, W> ind;
        for (int i = 0; i < N0; ++i) {
            ind.fill(0);
            for (int w = 0; w < W; ++w) {
                uint64_t m = reach[i][w];
                while (m) {
                    int k = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    for (int t = 0; t <= (k >> 6); ++t) ind[t] |= reach[k][t];
                }
            }
            for (int w = 0; w < W; ++w) {
                uint64_t m = reach[i][w] & ~ind[w];
                while (m) {
                    int j = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    in_red[i].push_back(j);
                    out_red[j].push_back(i);
                }
            }
        }

        leqA_in.resize(nA); leqA_out.resize(nA);
        for (int a = 0; a < nA; ++a) {
            for (int b = 0; b < nA; ++b) {
                bool ok = (a == b);
                if (!ok) {
                    if (listA[a][0] != listA[b][0]) ok = qr19[(listA[b][0] - listA[a][0] + 19) % 19];
                    else if (listA[a][1] != listA[b][1]) ok = qr19[(listA[b][1] - listA[a][1] + 19) % 19];
                    else ok = qr19[(listA[b][2] - listA[a][2] + 19) % 19];
                }
                if (ok) { leqA_in[b].push_back(a); leqA_out[a].push_back(b); }
            }
        }
        leqB_in.resize(nB); leqB_out.resize(nB);
        for (int a = 0; a < nB; ++a) {
            for (int b = 0; b < nB; ++b) {
                bool ok = (a == b);
                if (!ok) {
                    if (listB[a][0] != listB[b][0]) ok = qr23[(listB[b][0] - listB[a][0] + 23) % 23];
                    else ok = qr23[(listB[b][1] - listB[a][1] + 23) % 23];
                }
                if (ok) { leqB_in[b].push_back(a); leqB_out[a].push_back(b); }
            }
        }
    }

    template <typename T>
    T earliest(const vector<T>& w, vector<T>& start) {
        start.assign(N, (T)0);
        vector<T> max_block(N0, (T)0);
        vector<vector<T>> maxA(N0, vector<T>(nA, (T)0));
        vector<vector<T>> maxB(N0, vector<T>(nB, (T)0));
        vector<T> prevA(nA), boundA(nA), prevB(nB), boundB(nB);

        T L = (T)0;
        for (int j1 = 0; j1 < N0; ++j1) {
            T base_st = (T)0;
            for (int i1 : in_strict[j1]) if (max_block[i1] > base_st) base_st = max_block[i1];

            bool hasA = !in_sameA[j1].empty();
            if (hasA) {
                fill(prevA.begin(), prevA.end(), (T)0);
                for (int i1 : in_sameA[j1]) {
                    const auto& mA = maxA[i1];
                    for (int a = 0; a < nA; ++a) if (mA[a] > prevA[a]) prevA[a] = mA[a];
                }
                for (int a2 = 0; a2 < nA; ++a2) {
                    T mx = (T)0;
                    for (int a1 : leqA_in[a2]) if (prevA[a1] > mx) mx = prevA[a1];
                    boundA[a2] = mx;
                }
            }

            bool hasB = !in_sameB[j1].empty();
            if (hasB) {
                fill(prevB.begin(), prevB.end(), (T)0);
                for (int i1 : in_sameB[j1]) {
                    const auto& mB = maxB[i1];
                    for (int b = 0; b < nB; ++b) if (mB[b] > prevB[b]) prevB[b] = mB[b];
                }
                for (int b2 = 0; b2 < nB; ++b2) {
                    T mx = (T)0;
                    for (int b1 : leqB_in[b2]) if (prevB[b1] > mx) mx = prevB[b1];
                    boundB[b2] = mx;
                }
            }

            int64_t off = (int64_t)j1 * N0;
            T blk_mx = (T)0;
            auto& curA = maxA[j1];
            auto& curB = maxB[j1];
            for (int j2 = 0; j2 < N0; ++j2) {
                T st = base_st;
                if (hasA) { T v = boundA[pts[j2].idA]; if (v > st) st = v; }
                if (hasB) { T v = boundB[pts[j2].idB]; if (v > st) st = v; }
                for (int i2 : in_red[j2]) {
                    T e = start[off + i2] + w[off + i2];
                    if (e > st) st = e;
                }
                start[off + j2] = st;
                T en = st + w[off + j2];
                if (en > blk_mx) blk_mx = en;
                if (en > curA[pts[j2].idA]) curA[pts[j2].idA] = en;
                if (en > curB[pts[j2].idB]) curB[pts[j2].idB] = en;
            }
            max_block[j1] = blk_mx;
            if (blk_mx > L) L = blk_mx;
        }
        return L;
    }

    template <typename T>
    T latest_from_right(const vector<T>& w, vector<T>& rdist) {
        rdist.assign(N, (T)0);
        vector<T> max_block(N0, (T)0);
        vector<vector<T>> maxA(N0, vector<T>(nA, (T)0));
        vector<vector<T>> maxB(N0, vector<T>(nB, (T)0));
        vector<T> nextA(nA), boundA(nA), nextB(nB), boundB(nB);

        T L = (T)0;
        for (int i1 = N0 - 1; i1 >= 0; --i1) {
            T base_rd = (T)0;
            for (int j1 : out_strict[i1]) if (max_block[j1] > base_rd) base_rd = max_block[j1];

            bool hasA = !out_sameA[i1].empty();
            if (hasA) {
                fill(nextA.begin(), nextA.end(), (T)0);
                for (int j1 : out_sameA[i1]) {
                    const auto& mA = maxA[j1];
                    for (int a = 0; a < nA; ++a) if (mA[a] > nextA[a]) nextA[a] = mA[a];
                }
                for (int a1 = 0; a1 < nA; ++a1) {
                    T mx = (T)0;
                    for (int a2 : leqA_out[a1]) if (nextA[a2] > mx) mx = nextA[a2];
                    boundA[a1] = mx;
                }
            }

            bool hasB = !out_sameB[i1].empty();
            if (hasB) {
                fill(nextB.begin(), nextB.end(), (T)0);
                for (int j1 : out_sameB[i1]) {
                    const auto& mB = maxB[j1];
                    for (int b = 0; b < nB; ++b) if (mB[b] > nextB[b]) nextB[b] = mB[b];
                }
                for (int b1 = 0; b1 < nB; ++b1) {
                    T mx = (T)0;
                    for (int b2 : leqB_out[b1]) if (nextB[b2] > mx) mx = nextB[b2];
                    boundB[b1] = mx;
                }
            }

            int64_t off = (int64_t)i1 * N0;
            T blk_mx = (T)0;
            auto& curA = maxA[i1];
            auto& curB = maxB[i1];
            for (int i2 = N0 - 1; i2 >= 0; --i2) {
                T rd = base_rd;
                if (hasA) { T v = boundA[pts[i2].idA]; if (v > rd) rd = v; }
                if (hasB) { T v = boundB[pts[i2].idB]; if (v > rd) rd = v; }
                for (int j2 : out_red[i2]) {
                    T e = rdist[off + j2] + w[off + j2];
                    if (e > rd) rd = e;
                }
                rdist[off + i2] = rd;
                T en = rd + w[off + i2];
                if (en > blk_mx) blk_mx = en;
                if (en > curA[pts[i2].idA]) curA[pts[i2].idA] = en;
                if (en > curB[pts[i2].idB]) curB[pts[i2].idB] = en;
            }
            max_block[i1] = blk_mx;
            if (blk_mx > L) L = blk_mx;
        }
        return L;
    }

    template <typename T>
    void tight_ends(const vector<T>& start, T L, vector<T>& ends) {
        ends.assign(N, L);
        vector<T> min_block(N0, L);
        vector<vector<T>> minA(N0, vector<T>(nA, L));
        vector<vector<T>> minB(N0, vector<T>(nB, L));
        vector<T> nextA(nA), boundA(nA), nextB(nB), boundB(nB);

        for (int i1 = N0 - 1; i1 >= 0; --i1) {
            T base_en = L;
            for (int j1 : out_strict[i1]) if (min_block[j1] < base_en) base_en = min_block[j1];

            bool hasA = !out_sameA[i1].empty();
            if (hasA) {
                fill(nextA.begin(), nextA.end(), L);
                for (int j1 : out_sameA[i1]) {
                    const auto& mA = minA[j1];
                    for (int a = 0; a < nA; ++a) if (mA[a] < nextA[a]) nextA[a] = mA[a];
                }
                for (int a1 = 0; a1 < nA; ++a1) {
                    T mn = L;
                    for (int a2 : leqA_out[a1]) if (nextA[a2] < mn) mn = nextA[a2];
                    boundA[a1] = mn;
                }
            }

            bool hasB = !out_sameB[i1].empty();
            if (hasB) {
                fill(nextB.begin(), nextB.end(), L);
                for (int j1 : out_sameB[i1]) {
                    const auto& mB = minB[j1];
                    for (int b = 0; b < nB; ++b) if (mB[b] < nextB[b]) nextB[b] = mB[b];
                }
                for (int b1 = 0; b1 < nB; ++b1) {
                    T mn = L;
                    for (int b2 : leqB_out[b1]) if (nextB[b2] < mn) mn = nextB[b2];
                    boundB[b1] = mn;
                }
            }

            int64_t off = (int64_t)i1 * N0;
            T blk_mn = L;
            auto& curA = minA[i1];
            auto& curB = minB[i1];
            for (int i2 = N0 - 1; i2 >= 0; --i2) {
                T en = base_en;
                if (hasA) { T v = boundA[pts[i2].idA]; if (v < en) en = v; }
                if (hasB) { T v = boundB[pts[i2].idB]; if (v < en) en = v; }
                for (int j2 : out_red[i2]) {
                    T s = start[off + j2];
                    if (s < en) en = s;
                }
                ends[off + i2] = en;
                T sc = start[off + i2];
                if (sc < blk_mn) blk_mn = sc;
                if (sc < curA[pts[i2].idA]) curA[pts[i2].idA] = sc;
                if (sc < curB[pts[i2].idB]) curB[pts[i2].idB] = sc;
            }
            min_block[i1] = blk_mn;
        }
    }

    template <typename T>
    void tight_starts(const vector<T>& ends, vector<T>& start) {
        start.assign(N, (T)0);
        vector<T> max_block(N0, (T)0);
        vector<vector<T>> maxA(N0, vector<T>(nA, (T)0));
        vector<vector<T>> maxB(N0, vector<T>(nB, (T)0));
        vector<T> prevA(nA), boundA(nA), prevB(nB), boundB(nB);

        for (int j1 = 0; j1 < N0; ++j1) {
            T base_st = (T)0;
            for (int i1 : in_strict[j1]) if (max_block[i1] > base_st) base_st = max_block[i1];

            bool hasA = !in_sameA[j1].empty();
            if (hasA) {
                fill(prevA.begin(), prevA.end(), (T)0);
                for (int i1 : in_sameA[j1]) {
                    const auto& mA = maxA[i1];
                    for (int a = 0; a < nA; ++a) if (mA[a] > prevA[a]) prevA[a] = mA[a];
                }
                for (int a2 = 0; a2 < nA; ++a2) {
                    T mx = (T)0;
                    for (int a1 : leqA_in[a2]) if (prevA[a1] > mx) mx = prevA[a1];
                    boundA[a2] = mx;
                }
            }

            bool hasB = !in_sameB[j1].empty();
            if (hasB) {
                fill(prevB.begin(), prevB.end(), (T)0);
                for (int i1 : in_sameB[j1]) {
                    const auto& mB = maxB[i1];
                    for (int b = 0; b < nB; ++b) if (mB[b] > prevB[b]) prevB[b] = mB[b];
                }
                for (int b2 = 0; b2 < nB; ++b2) {
                    T mx = (T)0;
                    for (int b1 : leqB_in[b2]) if (prevB[b1] > mx) mx = prevB[b1];
                    boundB[b2] = mx;
                }
            }

            int64_t off = (int64_t)j1 * N0;
            T blk_mx = (T)0;
            auto& curA = maxA[j1];
            auto& curB = maxB[j1];
            for (int j2 = 0; j2 < N0; ++j2) {
                T st = base_st;
                if (hasA) { T v = boundA[pts[j2].idA]; if (v > st) st = v; }
                if (hasB) { T v = boundB[pts[j2].idB]; if (v > st) st = v; }
                for (int i2 : in_red[j2]) {
                    T e = ends[off + i2];
                    if (e > st) st = e;
                }
                start[off + j2] = st;
                T en = ends[off + j2];
                if (en > blk_mx) blk_mx = en;
                if (en > curA[pts[j2].idA]) curA[pts[j2].idA] = en;
                if (en > curB[pts[j2].idB]) curB[pts[j2].idB] = en;
            }
            max_block[j1] = blk_mx;
        }
    }
};

int main(int argc, char** argv) {
    const char* in_path = (argc > 1) ? argv[1] : "/Users/ntiruviluamala/math-wave/records/C_4b_v2/q437_base_opt.txt";
    const char* out_path = (argc > 2) ? argv[2] : "/Users/ntiruviluamala/math-wave/records/C_4b_v2/chords_437_v2.txt";

    init_qr();
    DoubledQ437Exact G;
    G.load(in_path);

    const double f_pow = 0.0681334665904;
    const double chen_mom = 5910629.965211725794;

    // Step 1: Optimize in double for 30 rounds (fast guidance)
    vector<double> w(N);
    for (int i1 = 0; i1 < N0; ++i1) {
        double w1 = (double)G.pts[i1].w0 * 1e-16;
        for (int i2 = 0; i2 < N0; ++i2) {
            w[(int64_t)i1 * N0 + i2] = w1 * ((double)G.pts[i2].w0 * 1e-16);
        }
    }

    vector<double> left_s, rdist, starts(N), ends;
    for (int sw = 0; sw < 4; ++sw) {
        double Lf = G.earliest(w, left_s);
        G.latest_from_right(w, rdist);
        for (int64_t i = 0; i < N; ++i) starts[i] = 0.5 * (left_s[i] + (Lf - rdist[i] - w[i]));
        G.tight_ends(starts, Lf, ends);
        G.tight_starts(ends, starts);
        for (int64_t i = 0; i < N; ++i) w[i] = (ends[i] - starts[i]) / Lf;
    }

    const int M = 1 << 22;
    vector<double> cell_w(M), pref(M + 1), grad(M), diff(M + 1);
    for (int round = 0; round < 30; ++round) {
        double L = G.earliest(w, left_s);
        fill(cell_w.begin(), cell_w.end(), 1.0 / M);
        for (int it = 0; it < 15; ++it) {
            pref[0] = 0.0;
            for (int c = 0; c < M; ++c) pref[c + 1] = pref[c] + cell_w[c];
            fill(grad.begin(), grad.end(), 0.0);
            fill(diff.begin(), diff.end(), 0.0);
            for (int64_t i = 0; i < N; ++i) {
                double t0 = (left_s[i] / L) * M;
                double t1 = ((left_s[i] + w[i]) / L) * M;
                int c0 = min(M - 1, max(0, (int)floor(t0)));
                int c1 = min(M - 1, max(0, (int)floor(t1)));
                double f0 = t0 - c0, f1 = t1 - c1;
                double wi = (c0 == c1) ? (f1 - f0) * cell_w[c0]
                                       : (1.0 - f0) * cell_w[c0] + (pref[c1] - pref[c0 + 1]) + f1 * cell_w[c1];
                if (wi < 1e-22) wi = 1e-22;
                double dwi = f_pow * pow(wi, f_pow - 1.0);
                if (c0 == c1) {
                    grad[c0] += dwi * (f1 - f0);
                } else {
                    grad[c0] += dwi * (1.0 - f0);
                    if (c0 + 1 < c1) { diff[c0 + 1] += dwi; diff[c1] -= dwi; }
                    grad[c1] += dwi * f1;
                }
            }
            double acc = 0.0;
            for (int c = 0; c < M; ++c) { acc += diff[c]; grad[c] += acc; }
            double sum_gw = 0.0;
            for (int c = 0; c < M; ++c) sum_gw += grad[c] * cell_w[c];
            double sum_new = 0.0;
            for (int c = 0; c < M; ++c) {
                double ratio = (grad[c] > 0.0) ? (grad[c] / sum_gw) : 1e-6;
                cell_w[c] *= pow(ratio, 0.7);
                sum_new += cell_w[c];
            }
            for (int c = 0; c < M; ++c) cell_w[c] /= sum_new;
        }
        pref[0] = 0.0;
        for (int c = 0; c < M; ++c) pref[c + 1] = pref[c] + cell_w[c];
        for (int64_t i = 0; i < N; ++i) {
            double t0 = (left_s[i] / L) * M;
            double t1 = ((left_s[i] + w[i]) / L) * M;
            int c0 = min(M - 1, max(0, (int)floor(t0)));
            int c1 = min(M - 1, max(0, (int)floor(t1)));
            double f0 = t0 - c0, f1 = t1 - c1;
            double wi = (c0 == c1) ? (f1 - f0) * cell_w[c0]
                                   : (1.0 - f0) * cell_w[c0] + (pref[c1] - pref[c0 + 1]) + f1 * cell_w[c1];
            w[i] = max(wi, 1e-18);
        }
        double Lf = G.earliest(w, left_s);
        G.latest_from_right(w, rdist);
        for (int64_t i = 0; i < N; ++i) starts[i] = 0.5 * (left_s[i] + (Lf - rdist[i] - w[i]));
        G.tight_ends(starts, Lf, ends);
        G.tight_starts(ends, starts);
        for (int64_t i = 0; i < N; ++i) w[i] = (ends[i] - starts[i]) / Lf;

        if (round % 5 == 4) {
            double Lm = G.earliest(w, left_s);
            double mom = 0.0;
            for (int64_t i = 0; i < N; ++i) mom += pow(w[i] / Lm, f_pow);
            double ld = log(mom) - log(chen_mom);
            printf("round %2d: mom=%.6f (log_diff=%+.6e, est d(alpha)=%+.3e)\n",
                   round + 1, mom, ld, (ld / 11.851569) / 33.0);
            fflush(stdout);
        }
    }

    // Step 2: EXACT __int128 CERTIFICATION!
    // Quantize w to exact positive int64/i128 integers on scale 10^18 (well inside i128, max ~ 10^38),
    // then run exact i128 forward+backward midpoint widening + exact i128 span verification!
    const i128 SCALE18 = (i128)1000000000000000000LL; // 10^18
    vector<i128> Wint(N);
    double L_flt = G.earliest(w, left_s);
    for (int64_t i = 0; i < N; ++i) {
        int64_t wi = max<int64_t>(1, (int64_t)llround((w[i] / L_flt) * 1e18));
        Wint[i] = (i128)wi;
    }

    // Free double arrays to save RAM
    w.clear(); w.shrink_to_fit();
    left_s.clear(); left_s.shrink_to_fit();
    rdist.clear(); rdist.shrink_to_fit();
    starts.clear(); starts.shrink_to_fit();
    ends.clear(); ends.shrink_to_fit();

    vector<i128> istart, irdist, imid(N), iend;
    // 2 exact i128 midpoint widening passes to eliminate any quantization slack!
    for (int p = 0; p < 2; ++p) {
        i128 Lf = G.earliest(Wint, istart);
        i128 Lb = G.latest_from_right(Wint, irdist);
        if (Lf != Lb) {
            fprintf(stderr, "FATAL: exact i128 Lf != Lb!\n");
            exit(1);
        }
        for (int64_t i = 0; i < N; ++i) {
            imid[i] = (istart[i] + (Lf - irdist[i] - Wint[i])) / 2;
        }
        G.tight_ends(imid, Lf, iend);
        G.tight_starts(iend, imid);
        for (int64_t i = 0; i < N; ++i) {
            i128 nw = iend[i] - imid[i];
            if (nw <= 0) { fprintf(stderr, "FATAL: nonpositive i128 width!\n"); exit(1); }
            Wint[i] = nw;
        }
    }

    // Final exact i128 verification pass!
    i128 span_f = G.earliest(Wint, istart);
    i128 span_b = G.latest_from_right(Wint, irdist);
    if (span_f != span_b || span_f <= 0) {
        fprintf(stderr, "FATAL: final exact i128 span mismatch!\n");
        exit(1);
    }
    i128 min_w = Wint[0], max_w = Wint[0];
    double exact_mom = 0.0;
    for (int64_t i = 0; i < N; ++i) {
        if (Wint[i] <= 0) { fprintf(stderr, "FATAL: Wint[%lld] <= 0!\n", (long long)i); exit(1); }
        if (Wint[i] < min_w) min_w = Wint[i];
        if (Wint[i] > max_w) max_w = Wint[i];
        exact_mom += pow((double)Wint[i] / (double)span_f, f_pow);
    }
    printf("\nEXACT i128 CERTIFIED:\n");
    printf("  span      = %s\n", to_str(span_f).c_str());
    printf("  min_w     = %s\n", to_str(min_w).c_str());
    printf("  max_w     = %s\n", to_str(max_w).c_str());
    printf("  exact_mom = %.12f (chen = %.12f, log_diff = %+.6e)\n",
           exact_mom, chen_mom, log(exact_mom) - log(chen_mom));

    // Emit exact 12-bit relative dyadic concavity-chord histogram!
    // For each w_i, find k = bit_length(w_i) - 1; step = max(1, 1 << max(0, k - 12));
    // low = (w_i / step) * step; high = min(span_f, low + step);
    // Notice low <= w_i <= high <= span_f ALWAYS!
    struct Bin { i128 high; int64_t count; i128 hw; };
    map<i128, Bin> hist;
    for (int64_t i = 0; i < N; ++i) {
        i128 wi = Wint[i];
        int bl = 0;
        u128 tmp = (u128)wi;
        while (tmp > 0) { tmp >>= 1; bl++; }
        int shift = max(0, bl - 1 - 12);
        i128 step = ((i128)1) << shift;
        i128 low = (wi / step) * step;
        if (low == 0) low = wi;
        i128 high = low + step;
        if (high > span_f) high = span_f;
        if (wi > high) high = wi;
        auto it = hist.find(low);
        if (it == hist.end()) {
            hist.emplace(low, Bin{high, 1, wi - low});
        } else {
            if (high > it->second.high) it->second.high = high;
            it->second.count += 1;
            it->second.hw += (wi - low);
        }
    }

    FILE* fout = fopen(out_path, "w");
    fprintf(fout, "%s\n", to_str(span_f).c_str());
    int64_t total_c = 0;
    for (const auto& [low, b] : hist) {
        fprintf(fout, "%s %s %lld %s\n",
                to_str(low).c_str(), to_str(b.high).c_str(), (long long)b.count, to_str(b.hw).c_str());
        total_c += b.count;
    }
    fclose(fout);
    printf("Wrote %zu exact 12-bit chord bins (%lld vertices) to %s\n",
           hist.size(), (long long)total_c, out_path);
    return 0;
}
