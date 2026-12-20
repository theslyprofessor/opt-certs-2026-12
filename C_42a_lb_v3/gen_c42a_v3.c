#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>

typedef __int128 i128;
typedef int64_t i64;

static const int SH = 40;
static const i64 SC = 1LL << 40;
static const i64 SC_M1 = (1LL << 40) - 1;

static inline i128 floor_div(i128 a, i128 b) {
    if (a >= 0) return a / b;
    return -((-a + b - 1) / b);
}

static inline i128 ceil_div(i128 a, i128 b) {
    if (a >= 0) return (a + b - 1) / b;
    return -((-a) / b);
}

static inline i64 isqrt_floor(i128 n) {
    if (n <= 0) return 0;
    double approx = sqrt((double)n);
    i128 x = (i128)approx;
    while ((x + 1) * (x + 1) <= n) x++;
    while (x * x > n) x--;
    return (i64)x;
}

static inline i64 isqrt_ceil(i128 n) {
    if (n <= 0) return 0;
    i64 f = isqrt_floor(n);
    if ((i128)f * (i128)f < n) return f + 1;
    return f;
}

typedef struct {
    i64 lo;
    i64 hi;
} Iv;

static inline Iv iv_pt(i64 x) { Iv r = {x, x}; return r; }
static inline Iv iv_const(i64 num, i64 den) {
    Iv r;
    r.lo = (i64)floor_div((i128)num << SH, den);
    r.hi = (i64)ceil_div((i128)num << SH, den);
    return r;
}
static inline Iv iv_add(Iv a, Iv b) { Iv r = {a.lo + b.lo, a.hi + b.hi}; return r; }
static inline Iv iv_sub(Iv a, Iv b) { Iv r = {a.lo - b.hi, a.hi - b.lo}; return r; }
static inline Iv iv_neg(Iv a) { Iv r = {-a.hi, -a.lo}; return r; }
static inline Iv iv_clamp_nn(Iv a) {
    Iv r = {a.lo < 0 ? 0 : a.lo, a.hi < 0 ? 0 : a.hi};
    return r;
}

static inline Iv iv_mul(Iv a, Iv b) {
    if (a.lo >= 0 && b.lo >= 0) {
        Iv r = {(i64)(((i128)a.lo * b.lo) >> SH), (i64)(((i128)a.hi * b.hi + SC_M1) >> SH)};
        return r;
    }
    i128 p1 = (i128)a.lo * b.lo;
    i128 p2 = (i128)a.lo * b.hi;
    i128 p3 = (i128)a.hi * b.lo;
    i128 p4 = (i128)a.hi * b.hi;
    i128 mn = p1, mx = p1;
    if (p2 < mn) mn = p2;
    if (p3 < mn) mn = p3;
    if (p4 < mn) mn = p4;
    if (p2 > mx) mx = p2;
    if (p3 > mx) mx = p3;
    if (p4 > mx) mx = p4;
    Iv r = {(i64)(mn >> SH), (i64)((mx + SC_M1) >> SH)};
    return r;
}

static inline Iv iv_sq(Iv a) {
    if (a.lo >= 0) {
        Iv r = {(i64)(((i128)a.lo * a.lo) >> SH), (i64)(((i128)a.hi * a.hi + SC_M1) >> SH)};
        return r;
    }
    if (a.hi <= 0) {
        Iv r = {(i64)(((i128)a.hi * a.hi) >> SH), (i64)(((i128)a.lo * a.lo + SC_M1) >> SH)};
        return r;
    }
    i128 p1 = (i128)a.lo * a.lo;
    i128 p2 = (i128)a.hi * a.hi;
    i128 mx = p1 > p2 ? p1 : p2;
    Iv r = {0, (i64)((mx + SC_M1) >> SH)};
    return r;
}

static inline Iv iv_div_pos(Iv a, Iv b) {
    i128 lo = a.lo >= 0 ? floor_div((i128)a.lo << SH, b.hi) : floor_div((i128)a.lo << SH, b.lo);
    i128 hi = a.hi >= 0 ? ceil_div((i128)a.hi << SH, b.lo) : ceil_div((i128)a.hi << SH, b.hi);
    Iv r = {(i64)lo, (i64)hi};
    return r;
}

static inline Iv iv_sqrt_nn(Iv a) {
    i64 alo = a.lo < 0 ? 0 : a.lo;
    i64 ahi = a.hi < 0 ? 0 : a.hi;
    Iv r = {isqrt_floor((i128)alo << SH), isqrt_ceil((i128)ahi << SH)};
    return r;
}

static inline i64 iv_sqrt_hi(Iv a) {
    if (a.hi <= 0) return 0;
    return isqrt_ceil((i128)a.hi << SH);
}

// Target q = 5043/10000 = 0.5043
static const i64 Q_NUM = 5043;
static const i64 Q_DEN = 10000;
static const i64 C_NUM = 9652;
static const i64 C_DEN = 10000;

static Iv Q_IV, Q2_IV, R_IV, XI_IV, C_IV, ONE_IV, TWO_IV, HALF_IV;
static Iv ONE_PLUS_R_IV, ONE_MINUS_R_IV, TWO_R_IV, TWO_DIV_R_IV, R_PLUS_INV_R_IV;
static Iv INV108_IV, F25_324_IV, INV48_IV, INV16_IV, INV25_IV, C37_100_IV;
static i64 C0_HI;

static const int N_HB = 4;
static const i64 HB_NUM[4] = {24, 36, 44, 56};
static Iv HB_A[4], HB_B4[4];

static const int N_M2B = 3;
static const i64 M2B_NUM[3] = {48, 58, 68};
static Iv M2B_A[3], M2B_B4[3];

static void init_constants(void) {
    Q_IV = iv_const(Q_NUM, Q_DEN);
    Q2_IV = iv_const(Q_NUM * Q_NUM, Q_DEN * Q_DEN);
    R_IV = iv_sqrt_nn(iv_const(1, 2));
    i64 xi_num = 4 * Q_NUM * Q_NUM - Q_DEN * Q_DEN;
    i64 xi_den = 4 * Q_DEN * Q_DEN;
    XI_IV = iv_const(xi_num, xi_den);
    C_IV = iv_const(C_NUM, C_DEN);
    ONE_IV = iv_pt(SC);
    TWO_IV = iv_pt(2 * SC);
    HALF_IV = iv_pt(SC >> 1);
    ONE_PLUS_R_IV = iv_add(ONE_IV, R_IV);
    ONE_MINUS_R_IV = iv_sub(ONE_IV, R_IV);
    TWO_R_IV = iv_mul(TWO_IV, R_IV);
    TWO_DIV_R_IV = iv_div_pos(TWO_IV, R_IV);
    R_PLUS_INV_R_IV = iv_add(R_IV, iv_div_pos(ONE_IV, R_IV));

    INV108_IV = iv_const(1, 108);
    F25_324_IV = iv_const(25, 324);
    INV48_IV = iv_const(1, 48);
    INV16_IV = iv_const(1, 16);
    INV25_IV = iv_const(1, 25);
    C37_100_IV = iv_const(37, 100);

    Iv t1 = iv_div_pos(iv_add(R_IV, iv_const(41, 500)), iv_const(5, 8));
    Iv t2a = iv_div_pos(ONE_IV, ONE_MINUS_R_IV);
    Iv t2b = iv_const(2000, 533);
    i64 Mhi = t2a.hi > t2b.hi ? t2a.hi : t2b.hi;
    C0_HI = t1.hi + Mhi;

    Iv q2_div_c = iv_div_pos(Q2_IV, C_IV);
    Iv quarter = iv_const(1, 4);
    for (int i = 0; i < N_HB; i++) {
        Iv b0 = iv_const(HB_NUM[i], 100);
        Iv poly = iv_sub(iv_mul(TWO_IV, b0), iv_mul(quarter, iv_sq(b0)));
        HB_A[i] = iv_mul(quarter, iv_sub(q2_div_c, iv_mul(poly, C_IV)));
        HB_B4[i] = iv_mul(quarter, b0);
    }
    for (int i = 0; i < N_M2B; i++) {
        Iv b0 = iv_const(M2B_NUM[i], 100);
        Iv poly = iv_sub(iv_mul(TWO_IV, b0), iv_mul(quarter, iv_sq(b0)));
        M2B_A[i] = iv_mul(quarter, iv_sub(q2_div_c, iv_mul(poly, C_IV)));
        M2B_B4[i] = iv_mul(quarter, b0);
    }
}

static i64 compute_iHi(i64 tHiNum) {
    double c0t = ((double)C0_HI / (double)SC) * ((double)tHiNum / 1e6);
    double approx = pow(2.425 * pow(c0t, 8.0), 0.2);
    i64 iHi = (i64)ceil(approx * (double)SC) + 1000;
    if (iHi > (SC >> 1)) iHi = (SC >> 1);
    return iHi;
}

static void compute_slab_bounds(i64 tLoNum, i64 tHiNum, i64 *iHi_out, i64 *vLo_out, i64 *vHi_out) {
    (void)tLoNum;
    i64 iHi = compute_iHi(tHiNum);
    Iv tHiIv = iv_const(tHiNum, 1000000);
    i64 vh = (iv_add(R_IV, tHiIv)).hi;
    for (int it = 0; it < 25; it++) {
        Iv vhIv = iv_pt(vh);
        Iv dv = iv_sqrt_nn(iv_mul(vhIv, iv_add(iv_mul(TWO_IV, iv_mul(XI_IV, vhIv)), iv_mul(TWO_IV, tHiIv))));
        Iv num = iv_add(ONE_IV, iv_add(dv, iv_add(iv_div_pos(tHiIv, R_IV),
                 iv_mul(R_IV, iv_mul(iv_add(R_IV, tHiIv), iv_pt(iHi))))));
        i64 next = iv_div_pos(num, R_PLUS_INV_R_IV).hi;
        if (next < vh) vh = next;
    }
    Iv vhIv = iv_pt(vh);
    Iv dv = iv_sqrt_nn(iv_mul(vhIv, iv_add(iv_mul(TWO_IV, iv_mul(XI_IV, vhIv)), iv_mul(TWO_IV, tHiIv))));
    i64 vLo = iv_div_pos(iv_sub(ONE_IV, dv), R_PLUS_INV_R_IV).lo;
    *iHi_out = iHi;
    *vLo_out = vLo;
    *vHi_out = vh;
}

typedef struct {
    int s_idx;
    i64 tLoNum, tHiNum;
    Iv tIv;
    i64 iHi, vLo, vHi;
    long leaves;
    long rule_counts[4];
    int max_depth;
    int ok;
    char tmp_path[256];
} SlabJob;

typedef struct {
    uint32_t idx[8];
    uint8_t sh[8];
} Box8;

static inline Iv map_dyadic(Iv range, uint32_t idx, uint8_t sh) {
    i128 w = (i128)range.hi - (i128)range.lo;
    i64 lo = range.lo + (i64)((w * idx) >> sh);
    i64 hi = range.lo + (i64)((w * (idx + 1) + (((i128)1 << sh) - 1)) >> sh);
    Iv r = {lo, hi};
    return r;
}

typedef struct {
    int rule;
    int hMode;
    int m2Mode;
    i64 ex, ey, m0x, m0y;
    double margin;
} LeafResult;

static i64 select_m2(int mode, Iv s, Iv v, Iv vM, Iv mNorm, Iv gamM, Iv invK, Iv tIv, Iv h,
                     i64 q0Hi, i64 remNumHi, i64 wSubLo, i64 tTermHi) {
    if (mode == 0) return mNorm.hi;
    if (mode == 1) {
        Iv rg = iv_mul(R_IV, gamM);
        if (rg.lo <= 0) return mNorm.hi;
        Iv cg = iv_div_pos(TWO_IV, rg);
        Iv varFac = iv_add(iv_mul(s, INV108_IV), iv_mul(vM, F25_324_IV));
        i64 rn = remNumHi < 0 ? 0 : remNumHi;
        i64 sq = iv_sqrt_hi(iv_mul(varFac, iv_pt(rn)));
        i64 base = SC - wSubLo + tTermHi;
        Iv num = {base + (i64)(((i128)cg.lo * sq) >> SH), base + (i64)(((i128)cg.hi * sq + SC_M1) >> SH)};
        Iv den = {SC + cg.lo, SC + cg.hi};
        return iv_div_pos(num, den).hi;
    }
    if (mode == 7) {
        Iv rg = iv_mul(R_IV, gamM);
        if (rg.lo <= 0) return mNorm.hi;
        Iv cg = iv_div_pos(TWO_IV, rg);
        Iv varFac = iv_add(iv_mul(s, INV48_IV), iv_mul(vM, INV16_IV));
        i64 rn = remNumHi < 0 ? 0 : remNumHi;
        i64 sq = iv_sqrt_hi(iv_mul(varFac, iv_pt(rn)));
        i64 base = SC - wSubLo + tTermHi;
        Iv num = {base + (i64)(((i128)cg.lo * sq) >> SH), base + (i64)(((i128)cg.hi * sq + SC_M1) >> SH)};
        Iv den = {SC + cg.lo, SC + cg.hi};
        return iv_div_pos(num, den).hi;
    }
    if (mode >= 8 && mode <= 10) {
        int bi = mode - 8;
        Iv rg = iv_mul(R_IV, gamM);
        if (rg.lo <= 0) return mNorm.hi;
        Iv denom = iv_add(ONE_IV, rg);
        Iv cRD = iv_div_pos(iv_neg(M2B_A[bi]), denom);
        if (cRD.lo <= 0) return mNorm.hi;
        Iv cV = iv_add(iv_div_pos(M2B_A[bi], denom), M2B_B4[bi]);
        i64 cV_pos_hi = cV.hi > 0 ? cV.hi : 0;
        Iv t_div_v = iv_div_pos(tIv, v);
        Iv d_fac = iv_add(C37_100_IV, invK);
        i64 term_D_hi = iv_mul(cRD, iv_mul(d_fac, t_div_v)).hi;
        i64 one_minus_h_lo = SC - h.hi;
        i64 num_lin_hi = cV_pos_hi + term_D_hi - one_minus_h_lo;
        Iv cRD_r = iv_mul(cRD, R_IV);
        if (cRD_r.lo <= 0) return mNorm.hi;
        Iv lin_scale = iv_div_pos(v, cRD_r);
        i64 lin_hi;
        if (num_lin_hi >= 0) {
            lin_hi = (i64)(((i128)num_lin_hi * lin_scale.hi + SC_M1) >> SH);
        } else {
            lin_hi = (i64)ceil_div((i128)num_lin_hi * lin_scale.lo, SC);
        }
        i64 rn = remNumHi < 0 ? 0 : remNumHi;
        i64 sq = iv_sqrt_hi(iv_mul(INV25_IV, iv_mul(vM, iv_pt(rn))));
        i64 b2_hi = sq + (i64)ceil_div((i128)lin_hi, 4);
        Iv cg = iv_div_pos(TWO_IV, rg);
        Iv cg_b2 = iv_mul(cg, iv_pt(b2_hi));
        i64 base = SC - wSubLo + tTermHi;
        Iv num = {base + cg_b2.lo, base + cg_b2.hi};
        Iv den = {SC + cg.lo, SC + cg.hi};
        return iv_div_pos(num, den).hi;
    }
    if (mode == 2) {
        Iv varFac = iv_add(iv_mul(s, INV48_IV), iv_mul(vM, INV16_IV));
        i64 q0p = q0Hi < 0 ? 0 : q0Hi;
        i64 sq = iv_sqrt_hi(iv_mul(varFac, iv_pt(q0p)));
        Iv lin = iv_mul(HALF_IV, iv_mul(iv_sub(gamM, R_IV), vM));
        i64 b2r_hi = lin.hi + sq;
        i64 num_hi = SC - wSubLo + tTermHi + 4 * b2r_hi;
        return (i64)ceil_div((i128)num_hi, 5);
    }
    static const i64 c_num[4] = {1, 1, 3, 1};
    static const i64 c_den[4] = {4, 2, 4, 1};
    static const i64 v_num[4] = {7, 1, 7, 1};
    static const i64 v_den[4] = {48, 12, 48, 3};
    int k = mode - 3;
    Iv cIv = iv_const(c_num[k], c_den[k]);
    Iv vIv = iv_const(v_num[k], v_den[k]);
    i64 q0p = q0Hi < 0 ? 0 : q0Hi;
    i64 sq = iv_sqrt_hi(iv_mul(iv_mul(s, vIv), iv_pt(q0p)));
    Iv lin = iv_mul(cIv, iv_mul(iv_sub(gamM, R_IV), vM));
    i64 b2r_hi = lin.hi + sq;
    i64 num_hi = SC - wSubLo + tTermHi + 4 * b2r_hi;
    return (i64)ceil_div((i128)num_hi, 5);
}

static LeafResult check_box(const SlabJob *sl, const Box8 *b) {
    LeafResult res = {-1, -1, 0, 0, 0, 0, 0, -1e9};
    Iv tIv = map_dyadic(sl->tIv, b->idx[7], b->sh[7]);
    Iv vRange = {sl->vLo, sl->vHi};
    Iv invKRange = {0, sl->iHi};
    Iv thRange = {0, SC};
    Iv zRange = {0, SC};
    Iv uReRange = {-SC, SC};
    Iv hRange = {C_IV.lo, SC};
    i64 y_lim = (44 * SC) / 100;
    Iv yImRange = {-y_lim, y_lim};

    Iv v = map_dyadic(vRange, b->idx[0], b->sh[0]);
    Iv invK = map_dyadic(invKRange, b->idx[1], b->sh[1]);
    Iv th = map_dyadic(thRange, b->idx[2], b->sh[2]);
    Iv z = map_dyadic(zRange, b->idx[3], b->sh[3]);
    Iv uRe = map_dyadic(uReRange, b->idx[4], b->sh[4]);
    Iv h = map_dyadic(hRange, b->idx[5], b->sh[5]);
    Iv yIm = map_dyadic(yImRange, b->idx[6], b->sh[6]);

    Iv s = {R_IV.lo + tIv.lo, R_IV.hi + tIv.hi};

    Iv cEta = iv_mul(ONE_MINUS_R_IV, iv_add(s, Q_IV));
    i64 thLb2 = (i64)(((i128)tIv.lo << SH) / (2 * ((i128)cEta.hi + tIv.hi)));
    i64 thMinLo = invK.lo > thLb2 ? invK.lo : thLb2;
    if (th.hi < thMinLo) { res.rule = 0; res.hMode = -1; return res; }
    if (th.lo < thMinLo) th.lo = thMinLo;

    Iv sInvK = iv_mul(s, invK);
    Iv vM = {v.lo - sInvK.hi, v.hi - sInvK.lo};
    if (vM.hi <= 0) { res.rule = 0; res.hMode = -1; return res; }
    if (vM.lo <= 0) return res;

    Iv v_div_r = iv_div_pos(v, R_IV);
    Iv th_t_div_r = iv_div_pos(iv_mul(th, tIv), R_IV);
    Iv mNorm = {SC - v_div_r.hi + th_t_div_r.lo, SC - v_div_r.lo + th_t_div_r.hi};
    if (mNorm.hi <= 0) { res.rule = 0; res.hMode = -1; return res; }
    if (mNorm.lo <= 0) return res;

    Iv gamM = iv_div_pos(mNorm, vM);
    if (gamM.lo <= 0) return res;

    Iv oneMinusTh = {SC - th.hi, SC - th.lo};
    Iv thMinusInvK = iv_clamp_nn((Iv){th.lo - invK.hi, th.hi - invK.lo});
    Iv q0_t1 = iv_mul(TWO_IV, iv_mul(XI_IV, vM));
    Iv q0_t2 = iv_mul(TWO_IV, iv_mul(oneMinusTh, tIv));
    Iv q0_t3 = iv_mul(TWO_IV, iv_mul(Q2_IV, iv_mul(ONE_PLUS_R_IV, iv_mul(thMinusInvK, tIv))));
    Iv Q0 = {q0_t1.lo + q0_t2.lo - q0_t3.hi, q0_t1.hi + q0_t2.hi - q0_t3.lo};

    Iv rpv = iv_mul(R_PLUS_INV_R_IV, v);
    Iv rsinv = iv_mul(R_IV, sInvK);
    Iv diffM = {SC - rpv.hi + th_t_div_r.lo + rsinv.lo, SC - rpv.lo + th_t_div_r.hi + rsinv.hi};
    Iv remSub = iv_div_pos(iv_sq(diffM), vM);
    Iv remNum = {Q0.lo - remSub.hi, Q0.hi - remSub.lo};
    if (remNum.hi < 0) { res.rule = 0; res.hMode = -1; return res; }

    // NEW v3 Tightening 1: 3-term SOS telescoping lower bound on h (track best hMode!)
    int bestHMode = -1;
    {
        Iv rg = iv_mul(R_IV, gamM);
        Iv denom = iv_add(ONE_IV, rg);
        i64 rn = remNum.hi < 0 ? 0 : remNum.hi;
        i64 sq_vm_rn = iv_sqrt_hi(iv_mul(vM, iv_pt(rn)));
        i64 r_sq_div_v_hi = iv_div_pos(iv_mul(R_IV, iv_pt(sq_vm_rn)), v).hi;
        Iv t_div_v = iv_div_pos(tIv, v);
        i64 d_t_div_v_hi = iv_mul(iv_add(C37_100_IV, invK), t_div_v).hi;
        i64 hLbMax = h.lo;
        for (int bi = 0; bi < N_HB; bi++) {
            Iv cV = iv_add(iv_div_pos(HB_A[bi], denom), HB_B4[bi]);
            i64 cV_pos_hi = cV.hi > 0 ? cV.hi : 0;
            Iv cRD = iv_div_pos(iv_neg(HB_A[bi]), denom);
            i64 abs_lo = cRD.lo < 0 ? -cRD.lo : cRD.lo;
            i64 abs_hi = cRD.hi < 0 ? -cRD.hi : cRD.hi;
            i64 cRD_abs_hi = abs_lo > abs_hi ? abs_lo : abs_hi;
            i64 cRD_pos_hi = cRD.hi > 0 ? cRD.hi : 0;
            i64 term_R_hi = (i64)(((i128)cRD_abs_hi * r_sq_div_v_hi + SC_M1) >> SH);
            i64 term_D_hi = (i64)(((i128)cRD_pos_hi * d_t_div_v_hi + SC_M1) >> SH);
            i64 eps_hi = cV_pos_hi + term_R_hi + term_D_hi;
            i64 cand_hLb = SC - eps_hi;
            if (cand_hLb > hLbMax) {
                hLbMax = cand_hLb;
                bestHMode = bi;
            }
        }
        if (h.hi < hLbMax) { res.rule = 0; res.hMode = bestHMode; return res; }
        if (bestHMode >= 0) h.lo = hLbMax;
    }

    Iv half_s2 = iv_mul(HALF_IV, iv_sq(s));
    Iv PVal = {Q2_IV.lo - half_s2.hi, Q2_IV.hi - half_s2.lo};
    if (PVal.hi <= 0) { res.rule = 0; res.hMode = -1; return res; }
    Iv PValNN = {PVal.lo < 0 ? 0 : PVal.lo, PVal.hi};

    Iv twoZP = iv_mul(TWO_IV, iv_mul(z, PValNN));
    Iv sq2zP = iv_sqrt_nn(twoZP);
    Iv uSq2 = iv_mul(uRe, sq2zP);
    Iv reMu = iv_div_pos((Iv){s.lo + uSq2.lo, s.hi + uSq2.hi}, TWO_R_IV);
    Iv uReSq = iv_sq(uRe);
    Iv imMuSq = iv_add(iv_mul(HALF_IV, iv_sq((Iv){s.lo - uSq2.hi, s.hi - uSq2.lo})),
                       iv_mul((Iv){SC - uReSq.hi, SC - uReSq.lo}, twoZP));
    Iv imMu = iv_sqrt_nn(imMuSq);

    Iv yImSq = iv_sq(yIm);
    Iv yRe = iv_sqrt_nn((Iv){SC - yImSq.hi, SC - yImSq.lo});
    Iv rV = iv_div_pos(s, v);
    Iv tauK = iv_div_pos(invK, v);

    Iv r_reMu = iv_mul(R_IV, reMu);
    Iv r_imMu = iv_mul(R_IV, imMu);
    Iv smuRe = {s.lo - r_reMu.hi, s.hi - r_reMu.lo};
    Iv smuIm = {-r_imMu.hi, -r_imMu.lo};
    Iv ysmuRe = iv_sub(iv_mul(yRe, smuRe), iv_mul(yIm, smuIm));
    Iv ysmuIm = iv_add(iv_mul(yRe, smuIm), iv_mul(yIm, smuRe));
    Iv rVyRe = iv_mul(rV, yRe);
    Iv rVyIm = iv_mul(rV, yIm);
    Iv tk_re = iv_mul(tauK, ysmuRe);
    Iv tk_im = iv_mul(tauK, ysmuIm);
    Iv w0Re = {2 * h.lo - rVyRe.hi - tk_re.hi, 2 * h.hi - rVyRe.lo - tk_re.lo};
    Iv w0Im = {-rVyIm.hi - tk_im.hi, -rVyIm.lo - tk_im.lo};
    Iv w0Sq = iv_add(iv_sq(w0Re), iv_sq(w0Im));
    if (w0Sq.lo > Q2_IV.hi) { res.rule = 1; res.hMode = bestHMode; return res; }

    Iv th_t = iv_mul(th, tIv);
    i64 wSubBase = iv_div_pos((Iv){v.lo - th_t.hi, v.hi - th_t.lo}, R_IV).lo;
    if (wSubBase < 0) wSubBase = 0;
    i64 wSubLo = (i64)(((i128)wSubBase * invK.lo) >> SH);
    Iv svDiff = iv_clamp_nn((Iv){s.lo - v.hi, s.hi - v.lo});
    i64 v1SubLo = iv_mul(TWO_DIV_R_IV, iv_mul(svDiff, invK)).lo;
    if (v1SubLo > 0) wSubLo += v1SubLo;

    i64 minHtHi = th.hi < (SC >> 1) ? th.hi : (SC >> 1);
    i64 tTermHi = iv_div_pos(iv_mul(TWO_IV, iv_mul(iv_pt(minHtHi), iv_pt(tIv.hi))), R_IV).hi;

    int bestMode = 0;
    i64 m2Hi = mNorm.hi;
    static const int modes[] = {1, 8, 9, 10, 7, 2, 3, 4, 5, 6};
    for (int mi = 0; mi < 10; mi++) {
        int m = modes[mi];
        i64 cand = select_m2(m, s, v, vM, mNorm, gamM, invK, tIv, h, Q0.hi, remNum.hi, wSubLo, tTermHi);
        if (cand < m2Hi) { m2Hi = cand; bestMode = m; }
    }

    Iv hyRe = iv_mul(h, yRe);
    Iv hyIm = iv_mul(h, yIm);
    Iv rhyRe = {rV.lo - hyRe.hi, rV.hi - hyRe.lo};
    Iv rhyIm = {-hyIm.hi, -hyIm.lo};

    Iv vhIv = iv_mul(v, h);
    Iv vhyRe = iv_mul(vhIv, yRe);
    Iv vhyIm = iv_mul(vhIv, yIm);
    Iv vrhyRe = {s.lo - vhyRe.hi, s.hi - vhyRe.lo};
    Iv vrhyIm = {-vhyIm.hi, -vhyIm.lo};
    i64 vdSqLo = iv_add(iv_sq(vrhyRe), iv_sq(vrhyIm)).lo;
    if (vdSqLo < 0) vdSqLo = 0;
    i64 sig2Hi = iv_mul((Iv){SC - z.hi, SC - z.lo}, PValNN).hi;
    if (sig2Hi < 0) sig2Hi = 0;
    i64 radArgHi = m2Hi - vdSqLo;
    if (radArgHi < 0) radArgHi = 0;

    Iv remVar = iv_div_pos(iv_clamp_nn(remNum), v);
    Iv s_tauK = iv_mul(s, tauK);
    Iv scaleV = {SC - s_tauK.hi < 0 ? 0 : SC - s_tauK.hi, SC - s_tauK.lo};
    i64 bUHi = iv_mul(tauK, iv_mul(s, Q_IV)).hi;
    i64 sr_hi = iv_sqrt_hi((Iv){(i64)(((i128)sig2Hi * radArgHi) >> SH), (i64)(((i128)sig2Hi * radArgHi + SC_M1) >> SH)});
    i64 bHi = iv_div_pos((Iv){(i64)(((i128)scaleV.lo * sr_hi) >> SH), (i64)(((i128)scaleV.hi * sr_hi + SC_M1) >> SH)}, mNorm).hi + bUHi;
    Iv vM_div_mNorm = iv_div_pos(vM, mNorm);
    i64 rv_hi = iv_sqrt_hi(remVar);
    i64 kHi = (i64)(((i128)vM_div_mNorm.hi * rv_hi + SC_M1) >> SH);
    if (kHi < 0) kHi = 0;

    Iv fac1 = iv_mul(vM_div_mNorm, R_IV);
    Iv c1Re = iv_mul(fac1, iv_sub(iv_mul(reMu, rhyRe), iv_mul(imMu, rhyIm)));
    Iv c1Im = iv_mul(fac1, iv_add(iv_mul(reMu, rhyIm), iv_mul(imMu, rhyRe)));
    Iv c2Re = iv_mul(h, w0Re);
    Iv c2Im = iv_mul(h, w0Im);
    Iv hSq = iv_sq(h);
    i64 r2Hi = iv_sqrt_hi(iv_clamp_nn(iv_mul((Iv){SC - hSq.hi, SC - hSq.lo}, (Iv){Q2_IV.lo - w0Sq.hi, Q2_IV.hi - w0Sq.lo})));

    Iv dRe = {c1Re.lo - c2Re.hi, c1Re.hi - c2Re.lo};
    Iv dIm = {c1Im.lo - c2Im.hi, c1Im.hi - c2Im.lo};
    Iv dist = iv_sqrt_nn(iv_add(iv_sq(dRe), iv_sq(dIm)));
    Iv c2Norm = iv_sqrt_nn(iv_add(iv_sq(c2Re), iv_sq(c2Im)));
    i64 mMin = c2Norm.lo - r2Hi;
    if (mMin < 0) mMin = 0;
    Iv mMinSq = iv_sq(iv_pt(mMin));
    i64 sqTerm = iv_sqrt_hi(iv_clamp_nn((Iv){Q2_IV.lo - mMinSq.hi, Q2_IV.hi - mMinSq.lo}));
    i64 kTerm = (i64)(((i128)kHi * sqTerm + SC_M1) >> SH);
    if (dist.lo - r2Hi - bHi - kTerm > 0) {
        res.rule = 2;
        res.hMode = bestHMode;
        res.m2Mode = bestMode;
        return res;
    }

    double c1x = 0.5 * (c1Re.lo + c1Re.hi) / (double)SC;
    double c1y = 0.5 * (c1Im.lo + c1Im.hi) / (double)SC;
    double c2x = 0.5 * (c2Re.lo + c2Re.hi) / (double)SC;
    double c2y = 0.5 * (c2Im.lo + c2Im.hi) / (double)SC;
    double Kf = (double)kHi / (double)SC;
    double r2f = (double)r2Hi / (double)SC;
    double Bf = (double)bHi / (double)SC;
    double qf = (double)Q_NUM / (double)Q_DEN;

    double dx = c1x - c2x, dy = c1y - c2y;
    double dn = hypot(dx, dy);
    double mx = c2x, my = c2y;
    if (dn > 1e-12) {
        double st = dn < r2f ? dn : r2f;
        mx = c2x + st * dx / dn;
        my = c2y + st * dy / dn;
    }
    double mn = hypot(mx, my);
    if (mn > qf * 0.99) { mx *= qf * 0.99 / mn; my *= qf * 0.99 / mn; }
    double step = r2f * 0.3 + 1e-5;
    for (int it = 0; it < 20; it++) {
        double d1 = hypot(mx - c1x, my - c1y);
        double n2 = mx * mx + my * my;
        double s0 = sqrt(fmax(1e-12, qf * qf - n2));
        double val = d1 - Bf - Kf * s0;
        double gx = (d1 > 1e-12 ? (mx - c1x) / d1 : 0.0) + Kf * mx / s0;
        double gy = (d1 > 1e-12 ? (my - c1y) / d1 : 0.0) + Kf * my / s0;
        double gn = hypot(gx, gy);
        if (gn < 1e-12) break;
        double nx = mx - step * gx / gn;
        double ny = my - step * gy / gn;
        double d2 = hypot(nx - c2x, ny - c2y);
        if (d2 > r2f && d2 > 1e-12) { nx = c2x + (nx - c2x) * r2f / d2; ny = c2y + (ny - c2y) * r2f / d2; }
        double nn = hypot(nx, ny);
        if (nn > qf * 0.995) { nx *= qf * 0.995 / nn; ny *= qf * 0.995 / nn; }
        double nd1 = hypot(nx - c1x, ny - c1y);
        double ns0 = sqrt(fmax(1e-12, qf * qf - nx * nx - ny * ny));
        if (nd1 - Bf - Kf * ns0 < val) { mx = nx; my = ny; }
        else step *= 0.5;
    }

    double ex_f = c1x - mx, ey_f = c1y - my;
    double en = hypot(ex_f, ey_f);
    if (en < 1e-6) {
        ex_f = c1x - c2x;
        ey_f = c1y - c2y;
        en = hypot(ex_f, ey_f);
    }
    if (en < 1e-12) { ex_f = 1.0; ey_f = 0.0; en = 1.0; }
    ex_f /= en; ey_f /= en;

    i64 exI = (i64)llround(ex_f * 10000.0);
    i64 eyI = (i64)llround(ey_f * 10000.0);
    if (exI == 0 && eyI == 0) exI = 10000;
    i64 m0xI = (i64)llround(mx * 10000.0);
    i64 m0yI = (i64)llround(my * 10000.0);

    Iv eNorm = iv_sqrt_nn(iv_const(exI * exI + eyI * eyI, 100000000LL));
    Iv eRe = iv_div_pos(iv_const(exI, 10000), eNorm);
    Iv eIm = iv_div_pos(iv_const(eyI, 10000), eNorm);
    Iv m0Re = iv_const(m0xI, 10000);
    Iv m0Im = iv_const(m0yI, 10000);
    Iv m0Sq = iv_add(iv_sq(m0Re), iv_sq(m0Im));
    Iv s0Sq = {Q2_IV.lo - m0Sq.hi, Q2_IV.hi - m0Sq.lo};
    if (s0Sq.lo > 0) {
        Iv s0 = iv_sqrt_nn(s0Sq);
        if (s0.lo > 0) {
            Iv ks = iv_div_pos(iv_pt(kHi), s0);
            Iv kmx = iv_mul(ks, m0Re);
            Iv kmy = iv_mul(ks, m0Im);
            Iv wRe = {eRe.lo - kmx.hi, eRe.hi - kmx.lo};
            Iv wIm = {eIm.lo - kmy.hi, eIm.hi - kmy.lo};
            Iv wNorm = iv_sqrt_nn(iv_add(iv_sq(wRe), iv_sq(wIm)));
            Iv term1 = iv_add(iv_mul(c1Re, eRe), iv_mul(c1Im, eIm));
            Iv term2 = iv_add(iv_mul(c2Re, wRe), iv_mul(c2Im, wIm));
            Iv term3 = iv_mul(ks, Q2_IV);
            Iv term4 = {(i64)(((i128)r2Hi * wNorm.lo) >> SH), (i64)(((i128)r2Hi * wNorm.hi + SC_M1) >> SH)};
            i64 margin_int = term1.lo - term2.hi - term3.hi - term4.hi - bHi;
            res.margin = (double)margin_int / (double)SC;
            if (margin_int > 0) {
                res.rule = 3;
                res.hMode = bestHMode;
                res.m2Mode = bestMode;
                res.ex = exI; res.ey = eyI;
                res.m0x = m0xI; res.m0y = m0yI;
                return res;
            }
        }
    }
    return res;
}

static int solve_box(SlabJob *sl, FILE *fp, const Box8 *b, int depth) {
    LeafResult r = check_box(sl, b);
    if (r.rule >= 0) {
        sl->leaves++;
        sl->rule_counts[r.rule]++;
        if (depth > sl->max_depth) sl->max_depth = depth;
        if (r.rule == 0 || r.rule == 1) {
            fprintf(fp, "L %d %d\n", r.rule, r.hMode);
        } else if (r.rule == 2) {
            fprintf(fp, "L 2 %d %d\n", r.hMode, r.m2Mode);
        } else {
            fprintf(fp, "L 3 %d %d %lld %lld %lld %lld\n",
                    r.hMode, r.m2Mode, (long long)r.ex, (long long)r.ey, (long long)r.m0x, (long long)r.m0y);
        }
        return 1;
    }
    if (depth >= 55) {
        fprintf(stderr, "DEPTH LIMIT HIT at slab %d [%lld, %lld], margin=%.6f\n",
                sl->s_idx, (long long)sl->tLoNum, (long long)sl->tHiNum, r.margin);
        return 0;
    }
    int best_d = -1;
    int best_closed = -1;
    double best_score = -1e18;
    for (int d = 0; d < 8; d++) {
        if (b->sh[d] >= 20) continue;
        Box8 L = *b, R = *b;
        L.sh[d]++; L.idx[d] = b->idx[d] * 2;
        R.sh[d]++; R.idx[d] = b->idx[d] * 2 + 1;
        LeafResult rl = check_box(sl, &L);
        LeafResult rr = check_box(sl, &R);
        int closed = (rl.rule >= 0 ? 1 : 0) + (rr.rule >= 0 ? 1 : 0);
        double score;
        if (closed == 2) {
            best_d = d;
            best_closed = 2;
            break;
        } else if (closed == 1) {
            score = (rl.rule >= 0) ? rr.margin : rl.margin;
        } else {
            score = 0.5 * (rl.margin + rr.margin);
        }
        if (closed > best_closed || (closed == best_closed && score > best_score)) {
            best_closed = closed;
            best_score = score;
            best_d = d;
        }
    }
    if (best_d < 0) best_d = depth % 8;
    fprintf(fp, "S %d\n", best_d);
    Box8 left = *b, right = *b;
    left.sh[best_d]++;
    left.idx[best_d] = b->idx[best_d] * 2;
    right.sh[best_d]++;
    right.idx[best_d] = b->idx[best_d] * 2 + 1;
    if (!solve_box(sl, fp, &left, depth + 1)) return 0;
    if (!solve_box(sl, fp, &right, depth + 1)) return 0;
    return 1;
}

static void *run_slab_thread(void *arg) {
    SlabJob *sl = (SlabJob *)arg;
    FILE *fp = fopen(sl->tmp_path, "w");
    if (!fp) { sl->ok = 0; return NULL; }
    static char io_buf[1 << 16];
    (void)io_buf;
    setvbuf(fp, NULL, _IOFBF, 1 << 18);
    fprintf(fp, "SLAB %lld %lld %lld %lld %lld\n",
            (long long)sl->tLoNum, (long long)sl->tHiNum,
            (long long)sl->iHi, (long long)sl->vLo, (long long)sl->vHi);
    Box8 root;
    memset(&root, 0, sizeof(root));
    sl->ok = solve_box(sl, fp, &root, 0);
    fclose(fp);
    printf("Slab %2d [%4lld, %4lld]: %7ld leaves (max_depth=%d, ok=%d)\n",
           sl->s_idx, (long long)sl->tLoNum, (long long)sl->tHiNum,
           sl->leaves, sl->max_depth, sl->ok);
    fflush(stdout);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <out_cert.txt>\n", argv[0]);
        return 1;
    }
    init_constants();
    i64 edges[] = {
        0, 600, 1200, 1800, 2400, 2900, 3300, 3650, 3950, 4200,
        4400, 4560, 4700, 4820, 4940, 5050, 5160, 5270, 5380, 5500,
        5630, 5770, 5920, 6082
    };
    int num_slabs = (int)(sizeof(edges) / sizeof(edges[0])) - 1;
    SlabJob jobs[32];
    pthread_t tids[32];

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    for (int s = 0; s < num_slabs; s++) {
        memset(&jobs[s], 0, sizeof(SlabJob));
        jobs[s].s_idx = s;
        jobs[s].tLoNum = edges[s];
        jobs[s].tHiNum = edges[s + 1];
        jobs[s].tIv.lo = (i64)floor_div((i128)jobs[s].tLoNum << SH, 1000000);
        jobs[s].tIv.hi = (i64)ceil_div((i128)jobs[s].tHiNum << SH, 1000000);
        compute_slab_bounds(jobs[s].tLoNum, jobs[s].tHiNum, &jobs[s].iHi, &jobs[s].vLo, &jobs[s].vHi);
        snprintf(jobs[s].tmp_path, sizeof(jobs[s].tmp_path), "/tmp/c42a_v3_slab_%02d.txt", s);
        pthread_create(&tids[s], NULL, run_slab_thread, &jobs[s]);
    }
    int all_ok = 1;
    long total_leaves = 0;
    long rc[4] = {0, 0, 0, 0};
    int max_d = 0;
    for (int s = 0; s < num_slabs; s++) {
        pthread_join(tids[s], NULL);
        if (!jobs[s].ok) all_ok = 0;
        total_leaves += jobs[s].leaves;
        for (int i = 0; i < 4; i++) rc[i] += jobs[s].rule_counts[i];
        if (jobs[s].max_depth > max_d) max_d = jobs[s].max_depth;
    }
    if (!all_ok) {
        fprintf(stderr, "FAILED!\n");
        return 1;
    }
    FILE *out = fopen(argv[1], "w");
    if (!out) { perror("fopen out"); return 1; }
    setvbuf(out, NULL, _IOFBF, 1 << 20);
    fprintf(out, "C42A_LB_CERT %lld %lld %d\n", (long long)Q_NUM, (long long)Q_DEN, num_slabs);
    char buf[1 << 16];
    for (int s = 0; s < num_slabs; s++) {
        FILE *in = fopen(jobs[s].tmp_path, "r");
        size_t n;
        while ((n = fread(buf, 1, sizeof(buf), in)) > 0) fwrite(buf, 1, n, out);
        fclose(in);
        remove(jobs[s].tmp_path);
    }
    fclose(out);
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    printf("SUCCESS! q = %lld/%lld CERTIFIED across %d slabs!\n",
           (long long)Q_NUM, (long long)Q_DEN, num_slabs);
    printf("Total leaves: %ld (R0=%ld, R1=%ld, R2=%ld, R3=%ld), max_depth=%d, wall=%.2fs\n",
           total_leaves, rc[0], rc[1], rc[2], rc[3], max_d, elapsed);
    return 0;
}
