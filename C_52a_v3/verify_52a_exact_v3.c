#pragma STDC FP_CONTRACT OFF
/*
 * verify_52a_exact.c
 *
 * Standalone, zero-dependency C11 rigorous continuous-time ODE verifier for
 * Constant 52a (Random 3-SAT Satisfiability Threshold Lower Bound: C_52a >= 3.555)
 * via 1-Split 2-Pool Exact Free-Exterior Collapse.
 *
 * Mathematical guarantees verified in directed-rounding IEEE-754 interval arithmetic:
 *  1. Phase 1 on ALL of Z_{>=0}^2 (Exact Poisson-Exterior Preservation, K1=14, D1=124):
 *     - 106-bit Double-Double (Knuth TwoSum / Dekker TwoProd) Taylor-10 center step
 *     - 11th-order Lagrange remainder on Picard enclosure Ycen
 *     - Taylor-4 variational fundamental matrix + O(D1) W_5 Banach remainder
 *     - 2-Level ZERO-Pr Block-Propagated Fundamental Matrix
 *     - Strict subcriticality rho_1(t) <= rho_cap (999/1000) on ALL continuous time
 *     - Exact total literal conservation check at Split #1
 *  2. Exact Linear-Contraction Split #1:
 *     - Pushes linear functionals for (C_P1, C_P2s, C_P2o, D_rs) through unwrapped
 *       Phase 1 point matrices P1_m[b] before taking absolute values (radii ~ 1e-13)
 *     - Verifies exact Split #1 pool conservation sA + sB == 2*m2 + 3*m3 and wA + wB == 1
 *  3. Phase 2 on ALL of Z_{>=0}^4 (Exact Free-Exterior Collapse, KA=4, KB=8, D2=349):
 *     - Desingularized tau-time dy/dtau = det(y) * F_r(y) (ZERO division by det!)
 *     - Taylor-6 center step + 7th-order Lagrange remainder on Ycen
 *     - Taylor-4 direct variational propagation + O(D2) W_5 componentwise Banach remainder
 *     - 2-Level ZERO-Pr Block-Propagated Fundamental Matrix
 *     - Strict 2x2 Collatz-Wielandt Perron inequality M_hi * v^(r) <= rho_cap * v^(r)
 *       with explicit positive integer eigenvector v^(r) = (v0, v1) on EVERY continuous step
 *     - Strict transverse round-switching monotonicity sAB_hi(end) < sAB_lo(start)
 *  4. Endgame Pure-2-SAT Subcriticality:
 *     - Deletes 1 literal from every remaining 3-clause (p2B := 1) on final enclosure y_end
 *     - Certifies M_end_hi * v^end <= end_cap * v^end (4/5 = 0.80 < 1)
 *  5. Exports exact integer-scaled rational certificates to cert_52a_perron.json for
 *     independent cross-checking in pure Python (fractions.Fraction) and Lean 4 (decide).
 *  6. Built-in 12-test adversarial tamper suite (--self-test): ALL 12 must be rejected.
 *
 * Build:
 *   clang -O2 -Wall -Wextra -Werror -std=c11 verify_52a_exact.c -lm -lpthread -o verify_52a_exact
 * Run:
 *   ./verify_52a_exact cert_52a_schedule.json cert_52a_perron.json [--threads=4]
 *   ./verify_52a_exact --self-test cert_52a_schedule.json [--threads=4]
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <math.h>
#include <fenv.h>
#include <time.h>
#include <pthread.h>

/* =========================================================================
 * 1. Directed-Rounding IEEE-754 Interval Arithmetic (FE_TONEAREST, NO FMA)
 * ========================================================================= */
static const double U_DBL    = 1.1102230246251565e-16; /* 2^-53 */
static const double ETA_SAFE = 1e-290;
static const double ULP_FAC  = 1.000000000000001;      /* > 1 + 4*U_DBL */

static inline double ulp_down(double x) {
    if (!isfinite(x)) return -INFINITY;
    if (x == 0.0) return -5e-324;
    uint64_t u; memcpy(&u, &x, 8);
    if (x > 0.0) u -= 1; else u += 1;
    double r; memcpy(&r, &u, 8); return r;
}
static inline double ulp_up(double x) {
    if (!isfinite(x)) return INFINITY;
    if (x == 0.0) return 5e-324;
    uint64_t u; memcpy(&u, &x, 8);
    if (x > 0.0) u += 1; else u -= 1;
    double r; memcpy(&r, &u, 8); return r;
}

typedef struct { double lo, hi; } Iv;
static inline Iv iv_pt(double x) { return (Iv){x, x}; }
static inline Iv iv_hull(Iv a, Iv b) { return (Iv){a.lo < b.lo ? a.lo : b.lo, a.hi > b.hi ? a.hi : b.hi}; }
static inline Iv iv_add(Iv a, Iv b) { return (Iv){ulp_down(a.lo + b.lo), ulp_up(a.hi + b.hi)}; }
static inline Iv iv_sub(Iv a, Iv b) { return (Iv){ulp_down(a.lo - b.hi), ulp_up(a.hi - b.lo)}; }
static inline Iv iv_neg(Iv a) { return (Iv){-a.hi, -a.lo}; }
static inline Iv iv_mul(Iv a, Iv b) {
    double p1=a.lo*b.lo, p2=a.lo*b.hi, p3=a.hi*b.lo, p4=a.hi*b.hi;
    double mn=p1; if(p2<mn)mn=p2; if(p3<mn)mn=p3; if(p4<mn)mn=p4;
    double mx=p1; if(p2>mx)mx=p2; if(p3>mx)mx=p3; if(p4>mx)mx=p4;
    return (Iv){ulp_down(mn), ulp_up(mx)};
}
static inline Iv iv_div_safe(Iv a, Iv b) {
    if (!isfinite(b.lo) || !isfinite(b.hi) || (b.lo <= 0.0 && b.hi >= 0.0))
        return (Iv){-1e300, 1e300};
    double p1=a.lo/b.lo, p2=a.lo/b.hi, p3=a.hi/b.lo, p4=a.hi/b.hi;
    double mn=p1; if(p2<mn)mn=p2; if(p3<mn)mn=p3; if(p4<mn)mn=p4;
    double mx=p1; if(p2>mx)mx=p2; if(p3>mx)mx=p3; if(p4>mx)mx=p4;
    return (Iv){ulp_down(mn), ulp_up(mx)};
}
static inline Iv iv_scale(double c, Iv a) { return iv_mul(iv_pt(c), a); }
static inline double iv_mid(Iv a) { return 0.5 * (a.lo + a.hi); }
static inline double iv_rad(Iv a) {
    double m = 0.5*(a.lo + a.hi);
    double r1 = ulp_up(a.hi - m), r2 = ulp_up(m - a.lo);
    return r1 > r2 ? r1 : r2;
}
static inline double iv_mag(Iv a) { double x=fabs(a.lo), y=fabs(a.hi); return x>y?x:y; }
static inline int iv_subset(Iv a, Iv b) { return isfinite(a.lo) && isfinite(a.hi) && (a.lo >= b.lo) && (a.hi <= b.hi); }
static inline int iv_finite_ok(Iv a) { return isfinite(a.lo) && isfinite(a.hi) && fabs(a.lo) < 1e100 && fabs(a.hi) < 1e100; }

/* =========================================================================
 * 2. 106-bit Double-Double Center-Radius Intervals (Knuth/Dekker, pure C11)
 * ========================================================================= */
typedef struct { double hi, lo, r; } DDi;
static const double DD_EPS = 4.930380657631324e-32; /* 2^-104 */

static inline DDi dd_pt(double x) { return (DDi){x, 0.0, 0.0}; }
static inline DDi dd_from_hl(double hi, double lo) {
    double s = hi + lo, e = lo - (s - hi);
    return (DDi){s, e, 0.0};
}
static inline void two_sum(double a, double b, double *s, double *e) {
    double t = a + b, v = t - a;
    *s = t; *e = (a - (t - v)) + (b - v);
}
static inline void dekker_split(double a, double *hi, double *lo) {
    double c = 134217729.0 * a;
    double ab = c - a;
    *hi = c - ab; *lo = a - *hi;
}
static inline void two_prod(double a, double b, double *p, double *e) {
    double ah, al, bh, bl;
    *p = a * b;
    dekker_split(a, &ah, &al); dekker_split(b, &bh, &bl);
    *e = ((ah*bh - *p) + ah*bl + al*bh) + al*bl;
}
static inline DDi dd_neg(DDi a) { return (DDi){-a.hi, -a.lo, a.r}; }
static inline DDi dd_add(DDi a, DDi b) {
    double s1, e1, s2, e2, t1, t2, hi, lo;
    two_sum(a.hi, b.hi, &s1, &e1);
    two_sum(a.lo, b.lo, &s2, &e2);
    two_sum(s1, e1 + s2, &t1, &t2);
    two_sum(t1, t2 + e2, &hi, &lo);
    double mag = ulp_up(fabs(a.hi) + fabs(b.hi) + fabs(a.lo) + fabs(b.lo));
    double nr = ulp_up(ulp_up(a.r + b.r) + ulp_up(16.0 * DD_EPS * mag + ETA_SAFE));
    return (DDi){hi, lo, nr};
}
static inline DDi dd_sub(DDi a, DDi b) { return dd_add(a, dd_neg(b)); }
static inline DDi dd_mul(DDi a, DDi b) {
    double p, e, hi, lo;
    two_prod(a.hi, b.hi, &p, &e);
    two_sum(p, e + (a.hi * b.lo + a.lo * b.hi), &hi, &lo);
    double ma = ulp_up(fabs(a.hi) + fabs(a.lo)), mb = ulp_up(fabs(b.hi) + fabs(b.lo));
    double err_fl = ulp_up(32.0 * DD_EPS * ulp_up(ma * mb) + ETA_SAFE);
    double err_iv = ulp_up(ulp_up(ma * b.r) + ulp_up(mb * a.r) + ulp_up(a.r * b.r));
    return (DDi){hi, lo, ulp_up(err_fl + err_iv)};
}
static inline DDi dd_scale(double s, DDi a) { return dd_mul(dd_pt(s), a); }
static inline DDi dd_div(DDi a, DDi b) {
    double mb_lo = ulp_down(fabs(b.hi) - fabs(b.lo) - b.r);
    if (!isfinite(mb_lo) || mb_lo <= 0.0) return (DDi){0.0, 0.0, 1e300};
    double q1 = a.hi / b.hi;
    DDi r1 = dd_sub((DDi){a.hi, a.lo, 0.0}, dd_mul(dd_pt(q1), (DDi){b.hi, b.lo, 0.0}));
    double q2 = (r1.hi + r1.lo) / b.hi;
    double qh, ql; two_sum(q1, q2, &qh, &ql);
    DDi q_pt = (DDi){qh, ql, 0.0};
    DDi res = dd_sub(a, dd_mul(q_pt, b));
    double res_mag = ulp_up(fabs(res.hi) + fabs(res.lo) + res.r);
    return (DDi){qh, ql, ulp_up(res_mag / mb_lo)};
}
static DDi dd_exp(DDi a) {
    double am = fabs(a.hi) + fabs(a.lo) + a.r;
    if (!isfinite(am) || am > 40.0) return (DDi){0.0, 0.0, 1e300};
    DDi y = dd_scale(1.0 / 64.0, a);
    DDi sum = dd_pt(1.0), term = dd_pt(1.0);
    for (int j=1; j<=30; j++) { term = dd_div(dd_mul(term, y), dd_pt((double)j)); sum = dd_add(sum, term); }
    double ay = ulp_up(fabs(y.hi) + fabs(y.lo) + y.r);
    double rem = 2.0; for (int j=1; j<=31; j++) rem = ulp_up(rem * ay / (double)j);
    sum.r = ulp_up(sum.r + rem);
    for (int s=0; s<6; s++) sum = dd_mul(sum, sum);
    return sum;
}
static inline Iv iv_from_dd(DDi a) {
    if (!isfinite(a.hi) || !isfinite(a.r) || a.r > 1e100) return (Iv){-1e300, 1e300};
    Iv s = iv_add(iv_pt(a.hi), iv_pt(a.lo));
    return (Iv){ulp_down(s.lo - a.r), ulp_up(s.hi + a.r)};
}
static Iv iv_exp_scalar(double x) {
    if (!isfinite(x) || fabs(x) > 40.0) return (Iv){-1e300, 1e300};
    return iv_from_dd(dd_exp(dd_pt(x)));
}
static Iv iv_exp(Iv a) {
    if (!iv_finite_ok(a) || fabs(a.lo) > 40.0 || fabs(a.hi) > 40.0) return (Iv){-1e300, 1e300};
    Iv el = iv_exp_scalar(a.lo), eh = iv_exp_scalar(a.hi);
    return (Iv){el.lo, eh.hi};
}

/* =========================================================================
 * 3. Taylor Arithmetic (TORD1 = 10 for Phase 1, TORD2 = 6 for Phase 2)
 * ========================================================================= */
#define TORD1 10
#define TORD2 8

typedef struct { Iv c[TORD1+1]; } Tn1;
static inline Tn1 t1_const(Iv v) { Tn1 r; r.c[0]=v; for(int k=1;k<=TORD1;k++) r.c[k]=(Iv){0,0}; return r; }
static inline Tn1 t1_add(Tn1 a, Tn1 b, int deg) { Tn1 r; for(int k=0;k<=deg;k++) r.c[k]=iv_add(a.c[k],b.c[k]); return r; }
static inline Tn1 t1_sub(Tn1 a, Tn1 b, int deg) { Tn1 r; for(int k=0;k<=deg;k++) r.c[k]=iv_sub(a.c[k],b.c[k]); return r; }
static inline Tn1 t1_neg(Tn1 a, int deg) { Tn1 r; for(int k=0;k<=deg;k++) r.c[k]=iv_neg(a.c[k]); return r; }
static inline Tn1 t1_scale(double s, Tn1 a, int deg) { Tn1 r; for(int k=0;k<=deg;k++) r.c[k]=iv_scale(s,a.c[k]); return r; }
static inline Tn1 t1_scale_iv(Iv s, Tn1 a, int deg) { Tn1 r; for(int k=0;k<=deg;k++) r.c[k]=iv_mul(s,a.c[k]); return r; }
static inline Tn1 t1_mul(Tn1 a, Tn1 b, int deg) { Tn1 r; for(int k=0;k<=deg;k++){ Iv s=iv_pt(0); for(int j=0;j<=k;j++) s=iv_add(s,iv_mul(a.c[j],b.c[k-j])); r.c[k]=s; } return r; }
static inline Tn1 t1_div(Tn1 a, Tn1 b, int deg) { Tn1 r; for(int k=0;k<=deg;k++){ Iv s=a.c[k]; for(int j=0;j<k;j++) s=iv_sub(s,iv_mul(r.c[j],b.c[k-j])); r.c[k]=iv_div_safe(s,b.c[0]); } return r; }
static inline Tn1 t1_exp(Tn1 a, int deg) { Tn1 r; r.c[0]=iv_exp(a.c[0]); for(int k=1;k<=deg;k++){ Iv s=iv_pt(0); for(int j=1;j<=k;j++) s=iv_add(s,iv_mul(iv_scale((double)j,a.c[j]),r.c[k-j])); r.c[k]=iv_div_safe(s,iv_pt((double)k)); } return r; }

typedef struct { DDi c[TORD1+1]; } TnDD;
static inline TnDD tdd_const(DDi v) { TnDD r; r.c[0]=v; for(int k=1;k<=TORD1;k++) r.c[k]=dd_pt(0); return r; }
static inline TnDD tdd_add(TnDD a, TnDD b, int deg) { TnDD r; for(int k=0;k<=deg;k++) r.c[k]=dd_add(a.c[k],b.c[k]); return r; }
static inline TnDD tdd_sub(TnDD a, TnDD b, int deg) { TnDD r; for(int k=0;k<=deg;k++) r.c[k]=dd_sub(a.c[k],b.c[k]); return r; }
static inline TnDD tdd_scale(double s, TnDD a, int deg) { TnDD r; for(int k=0;k<=deg;k++) r.c[k]=dd_scale(s,a.c[k]); return r; }
static inline TnDD tdd_scale_dd(DDi s, TnDD a, int deg) { TnDD r; for(int k=0;k<=deg;k++) r.c[k]=dd_mul(s,a.c[k]); return r; }
static inline TnDD tdd_mul(TnDD a, TnDD b, int deg) { TnDD r; for(int k=0;k<=deg;k++){ DDi s=dd_pt(0); for(int j=0;j<=k;j++) s=dd_add(s,dd_mul(a.c[j],b.c[k-j])); r.c[k]=s; } return r; }
static inline TnDD tdd_div(TnDD a, TnDD b, int deg) { TnDD r; for(int k=0;k<=deg;k++){ DDi s=a.c[k]; for(int j=0;j<k;j++) s=dd_sub(s,dd_mul(r.c[j],b.c[k-j])); r.c[k]=dd_div(s,b.c[0]); } return r; }
static inline TnDD tdd_exp(TnDD a, int deg) { TnDD r; r.c[0]=dd_exp(a.c[0]); for(int k=1;k<=deg;k++){ DDi s=dd_pt(0); for(int j=1;j<=k;j++) s=dd_add(s,dd_mul(dd_scale((double)j,a.c[j]),r.c[k-j])); r.c[k]=dd_div(s,dd_pt((double)k)); } return r; }

typedef struct { Tn1 v, d; } DTn1;
static inline DTn1 dt1_c(Tn1 x, int deg) { DTn1 r; r.v=x; for(int k=0;k<=deg;k++) r.d.c[k]=(Iv){0,0}; return r; }
static inline DTn1 dt1_add(DTn1 a, DTn1 b, int deg) { return (DTn1){t1_add(a.v,b.v,deg), t1_add(a.d,b.d,deg)}; }
static inline DTn1 dt1_sub(DTn1 a, DTn1 b, int deg) { return (DTn1){t1_sub(a.v,b.v,deg), t1_sub(a.d,b.d,deg)}; }
static inline DTn1 dt1_scale(double s, DTn1 a, int deg) { return (DTn1){t1_scale(s,a.v,deg), t1_scale(s,a.d,deg)}; }
static inline DTn1 dt1_mul(DTn1 a, DTn1 b, int deg) { return (DTn1){t1_mul(a.v,b.v,deg), t1_add(t1_mul(a.d,b.v,deg), t1_mul(a.v,b.d,deg), deg)}; }
static inline DTn1 dt1_div(DTn1 a, DTn1 b, int deg) { Tn1 q=t1_div(a.v,b.v,deg); return (DTn1){q, t1_div(t1_sub(a.d, t1_mul(q,b.d,deg), deg), b.v, deg)}; }

typedef struct { Iv c[TORD2+1]; } Tn2;
static inline Tn2 t2_const(Iv v) { Tn2 r; r.c[0]=v; for(int k=1;k<=TORD2;k++) r.c[k]=(Iv){0,0}; return r; }
static inline Tn2 t2_add(Tn2 a, Tn2 b, int deg) { Tn2 r; for(int k=0;k<=deg;k++) r.c[k]=iv_add(a.c[k],b.c[k]); return r; }
static inline Tn2 t2_sub(Tn2 a, Tn2 b, int deg) { Tn2 r; for(int k=0;k<=deg;k++) r.c[k]=iv_sub(a.c[k],b.c[k]); return r; }
static inline Tn2 t2_neg(Tn2 a, int deg) { Tn2 r; for(int k=0;k<=deg;k++) r.c[k]=iv_neg(a.c[k]); return r; }
static inline Tn2 t2_scale(double s, Tn2 a, int deg) { Tn2 r; for(int k=0;k<=deg;k++) r.c[k]=iv_scale(s,a.c[k]); return r; }
static inline Tn2 t2_scale_iv(Iv s, Tn2 a, int deg) { Tn2 r; for(int k=0;k<=deg;k++) r.c[k]=iv_mul(s,a.c[k]); return r; }
static inline Tn2 t2_mul(Tn2 a, Tn2 b, int deg) { Tn2 r; for(int k=0;k<=deg;k++){ Iv s=iv_pt(0); for(int j=0;j<=k;j++) s=iv_add(s,iv_mul(a.c[j],b.c[k-j])); r.c[k]=s; } return r; }
static inline Tn2 t2_div(Tn2 a, Tn2 b, int deg) { Tn2 r; for(int k=0;k<=deg;k++){ Iv s=a.c[k]; for(int j=0;j<k;j++) s=iv_sub(s,iv_mul(r.c[j],b.c[k-j])); r.c[k]=iv_div_safe(s,b.c[0]); } return r; }
static inline Tn2 t2_exp(Tn2 a, int deg) { Tn2 r; r.c[0]=iv_exp(a.c[0]); for(int k=1;k<=deg;k++){ Iv s=iv_pt(0); for(int j=1;j<=k;j++) s=iv_add(s,iv_mul(iv_scale((double)j,a.c[j]),r.c[k-j])); r.c[k]=iv_div_safe(s,iv_pt((double)k)); } return r; }

typedef struct { Tn2 v, d; } DTn2;
static inline DTn2 dt2_c(Tn2 x, int deg) { DTn2 r; r.v=x; for(int k=0;k<=deg;k++) r.d.c[k]=(Iv){0,0}; return r; }
static inline DTn2 dt2_add(DTn2 a, DTn2 b, int deg) { return (DTn2){t2_add(a.v,b.v,deg), t2_add(a.d,b.d,deg)}; }
static inline DTn2 dt2_sub(DTn2 a, DTn2 b, int deg) { return (DTn2){t2_sub(a.v,b.v,deg), t2_sub(a.d,b.d,deg)}; }
static inline DTn2 dt2_scale(double s, DTn2 a, int deg) { return (DTn2){t2_scale(s,a.v,deg), t2_scale(s,a.d,deg)}; }
static inline DTn2 dt2_mul(DTn2 a, DTn2 b, int deg) { return (DTn2){t2_mul(a.v,b.v,deg), t2_add(t2_mul(a.d,b.v,deg), t2_mul(a.v,b.d,deg), deg)}; }
static inline DTn2 dt2_div(DTn2 a, DTn2 b, int deg) { Tn2 q=t2_div(a.v,b.v,deg); return (DTn2){q, t2_div(t2_sub(a.d, t2_mul(q,b.d,deg), deg), b.v, deg)}; }

/* =========================================================================
 * 4. Lattice Dimensions, Combinatorial Maps, and Schedule Structures
 * ========================================================================= */
#define K1    14
#define NSYM1 ((K1+1)*(K1+2)/2) /* 120 */
#define D1    (4 + NSYM1)       /* 124 */
#define KA    4
#define KB    8
#define NSYM2 345
#define D2    (4 + NSYM2)       /* 349 */
#define MAX_R1 400
#define MAX_R2 400
#define MAX_BLK1 1500
#define MAX_BLK2 1000

static double fact[40], binom[40][40];
static Iv inv_fact_iv[40];
static DDi inv_fact_dd[40];

/* Phase 1 symmetry maps */
static int sym1_idx[K1+1][K1+1];
static int s1_i[NSYM1], s1_j[NSYM1], s1_mult[NSYM1], s1_sip[NSYM1], s1_sjp[NSYM1];
static double s1_W[NSYM1];
static Iv s1_invW[NSYM1], s1_rip[NSYM1], s1_rjp[NSYM1];
static DDi s1_invW_dd[NSYM1], s1_rip_dd[NSYM1], s1_rjp_dd[NSYM1];

/* Phase 2 symmetry maps */
static int sym4[KA+1][KA+1][KB+1][KB+1];
static int s2_aA[NSYM2], s2_bA[NSYM2], s2_aB[NSYM2], s2_bB[NSYM2], s2_mult[NSYM2];
static int s2_saA[NSYM2], s2_sbA[NSYM2], s2_saB[NSYM2], s2_sbB[NSYM2];
static double s2_W[NSYM2];
static Iv s2_invW[NSYM2], s2_raA[NSYM2], s2_rbA[NSYM2], s2_raB[NSYM2], s2_rbB[NSYM2];
static Iv s2_invf[NSYM2], s2_binom_prod[NSYM2];

static void init_all_maps(void) {
    fact[0] = 1.0;
    for (int i=1; i<40; i++) fact[i] = fact[i-1] * (double)i;
    for (int i=0; i<40; i++) {
        inv_fact_dd[i] = dd_div(dd_pt(1.0), dd_pt(fact[i]));
        inv_fact_iv[i] = iv_from_dd(inv_fact_dd[i]);
    }
    for (int n=0; n<40; n++) {
        binom[n][0] = binom[n][n] = 1.0;
        for (int k=1; k<n; k++) binom[n][k] = binom[n-1][k-1] + binom[n-1][k];
    }
    int id = 0;
    for (int i=0; i<=K1; i++) for (int j=0; j<=i; j++) {
        sym1_idx[i][j] = sym1_idx[j][i] = id;
        s1_i[id]=i; s1_j[id]=j; s1_mult[id]=(i==j)?1:2;
        int d = i+j; s1_W[id] = (double)(1 + d*(d-1));
        s1_invW_dd[id] = dd_div(dd_pt(1.0), dd_pt(s1_W[id]));
        s1_invW[id] = iv_from_dd(s1_invW_dd[id]);
        id++;
    }
    for (int s=0; s<NSYM1; s++) {
        int i=s1_i[s], j=s1_j[s];
        s1_sip[s] = (i+1<=K1) ? sym1_idx[i+1][j] : -1;
        s1_sjp[s] = (j+1<=K1) ? sym1_idx[i][j+1] : -1;
        s1_rip_dd[s] = (s1_sip[s]>=0) ? dd_div(dd_pt((double)(i+1)*s1_W[s]), dd_pt(s1_W[s1_sip[s]])) : dd_pt(0);
        s1_rjp_dd[s] = (s1_sjp[s]>=0) ? dd_div(dd_pt((double)(j+1)*s1_W[s]), dd_pt(s1_W[s1_sjp[s]])) : dd_pt(0);
        s1_rip[s] = iv_from_dd(s1_rip_dd[s]); s1_rjp[s] = iv_from_dd(s1_rjp_dd[s]);
    }
    memset(sym4, -1, sizeof(sym4));
    id = 0;
    for (int aA=0; aA<=KA; aA++) for (int bA=0; bA<=KA-aA; bA++)
    for (int aB=0; aB<=KB; aB++) for (int bB=0; bB<=KB-aB; bB++) {
        if (sym4[aA][bA][aB][bB] >= 0) continue;
        /* Canonical representative: (aA,aB) >= (bA,bB) lexicographically */
        int caA=aA, cbA=bA, caB=aB, cbB=bB;
        if (bA > aA || (bA == aA && bB > aB)) { caA=bA; cbA=aA; caB=bB; cbB=aB; }
        sym4[caA][cbA][caB][cbB] = id;
        sym4[cbA][caA][cbB][caB] = id;
        s2_aA[id]=caA; s2_bA[id]=cbA; s2_aB[id]=caB; s2_bB[id]=cbB;
        s2_mult[id] = (caA==cbA && caB==cbB) ? 1 : 2;
        int d = caA+cbA+caB+cbB;
        s2_W[id] = (double)(1 + d*(d-1));
        s2_invW[id] = iv_div_safe(iv_pt(1.0), iv_pt(s2_W[id]));
        s2_invf[id] = iv_mul(iv_mul(inv_fact_iv[caA], inv_fact_iv[cbA]),
                             iv_mul(inv_fact_iv[caB], inv_fact_iv[cbB]));
        int r=caA+caB, t=cbA+cbB;
        s2_binom_prod[id] = iv_pt(binom[r][caA] * binom[t][cbA]);
        id++;
    }
    for (int s=0; s<NSYM2; s++) {
        int aA=s2_aA[s], bA=s2_bA[s], aB=s2_aB[s], bB=s2_bB[s];
        s2_saA[s] = (aA+bA+1<=KA) ? sym4[aA+1][bA][aB][bB] : -1;
        s2_sbA[s] = (aA+bA+1<=KA) ? sym4[aA][bA+1][aB][bB] : -1;
        s2_saB[s] = (aB+bB+1<=KB) ? sym4[aA][bA][aB+1][bB] : -1;
        s2_sbB[s] = (aB+bB+1<=KB) ? sym4[aA][bA][aB][bB+1] : -1;
        s2_raA[s] = (s2_saA[s]>=0) ? iv_div_safe(iv_pt((double)(aA+1)*s2_W[s]), iv_pt(s2_W[s2_saA[s]])) : iv_pt(0);
        s2_rbA[s] = (s2_sbA[s]>=0) ? iv_div_safe(iv_pt((double)(bA+1)*s2_W[s]), iv_pt(s2_W[s2_sbA[s]])) : iv_pt(0);
        s2_raB[s] = (s2_saB[s]>=0) ? iv_div_safe(iv_pt((double)(aB+1)*s2_W[s]), iv_pt(s2_W[s2_saB[s]])) : iv_pt(0);
        s2_rbB[s] = (s2_sbB[s]>=0) ? iv_div_safe(iv_pt((double)(bB+1)*s2_W[s]), iv_pt(s2_W[s2_sbB[s]])) : iv_pt(0);
    }
}

typedef struct {
    int r, dt_num, dt_den, nsub, lp_num, lp_den, ncells;
    int ci[NSYM1], cj[NSYM1], wn[NSYM1], wd[NSYM1];
} P1RoundSpec;

typedef struct {
    int r, dtau_num, dtau_den, nsub, lp_num, lp_den, ncells;
    int aA[NSYM2], bA[NSYM2], aB[NSYM2], bB[NSYM2], wn[NSYM2], wd[NSYM2];
    int64_t v0, v1;
} P2RoundSpec;

typedef struct {
    int c_num, c_den, k1, ka, kb;
    int rho_cap_num, rho_cap_den;
    int end_cap_num, end_cap_den;
    int64_t end_v0, end_v1;
    int R1, R2;
    P1RoundSpec p1[MAX_R1];
    P2RoundSpec p2[MAX_R2];
} Schedule;

/* Minimal strict JSON parser for cert_52a_schedule.json */
static const char *skip_ws(const char *p) { while (*p && isspace((unsigned char)*p)) p++; return p; }
static const char *find_key(const char *p, const char *key) {
    char pat[128]; snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *q = strstr(p, pat);
    if (!q) return NULL;
    q = skip_ws(q + strlen(pat));
    if (*q != ':') return NULL;
    return skip_ws(q + 1);
}
static int parse_i64(const char **pp, int64_t *out) {
    const char *p = skip_ws(*pp);
    char *end = NULL;
    long long v = strtoll(p, &end, 10);
    if (end == p) return 0;
    *out = (int64_t)v; *pp = end; return 1;
}
static int parse_int_key(const char *obj, const char *key, int *out) {
    const char *p = find_key(obj, key); if (!p) return 0;
    int64_t v; if (!parse_i64(&p, &v)) return 0;
    *out = (int)v; return 1;
}
static int parse_i64_key(const char *obj, const char *key, int64_t *out) {
    const char *p = find_key(obj, key); if (!p) return 0;
    return parse_i64(&p, out);
}

static int load_schedule(const char *path, Schedule *sc) {
    memset(sc, 0, sizeof(*sc));
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "ERROR: cannot open %s\n", path); return 0; }
    fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    if (sz <= 0 || sz > 20*1024*1024) { fclose(fp); return 0; }
    char *buf = (char*)malloc((size_t)sz + 1);
    if (!buf) { fclose(fp); return 0; }
    if ((long)fread(buf, 1, (size_t)sz, fp) != sz) { free(buf); fclose(fp); return 0; }
    buf[sz] = '\0'; fclose(fp);

    int ok = 1;
    ok &= parse_int_key(buf, "c_num", &sc->c_num);
    ok &= parse_int_key(buf, "c_den", &sc->c_den);
    ok &= parse_int_key(buf, "K1", &sc->k1);
    ok &= parse_int_key(buf, "KA", &sc->ka);
    ok &= parse_int_key(buf, "KB", &sc->kb);
    ok &= parse_int_key(buf, "rho_cap_num", &sc->rho_cap_num);
    ok &= parse_int_key(buf, "rho_cap_den", &sc->rho_cap_den);
    ok &= parse_int_key(buf, "end_cap_num", &sc->end_cap_num);
    ok &= parse_int_key(buf, "end_cap_den", &sc->end_cap_den);
    const char *eg = find_key(buf, "endgame");
    if (!eg) ok = 0;
    else { ok &= parse_i64_key(eg, "v0", &sc->end_v0); ok &= parse_i64_key(eg, "v1", &sc->end_v1); }

    const char *p1a = find_key(buf, "phase1_rounds");
    const char *p2a = find_key(buf, "phase2_rounds");
    if (!ok || !p1a || !p2a || *p1a != '[' || *p2a != '[') { free(buf); return 0; }

    /* Parse Phase 1 rounds */
    const char *p = p1a + 1;
    while (1) {
        p = skip_ws(p);
        if (*p == ']') break;
        if (*p == ',') { p++; continue; }
        if (*p != '{' || sc->R1 >= MAX_R1) { free(buf); return 0; }
        const char *obj_end = strchr(p, '}'); if (!obj_end) { free(buf); return 0; }
        size_t len = (size_t)(obj_end - p + 1);
        char *tmp = (char*)malloc(len + 1); memcpy(tmp, p, len); tmp[len] = '\0';
        P1RoundSpec *rd = &sc->p1[sc->R1];
        int rok = 1;
        rok &= parse_int_key(tmp, "r", &rd->r);
        rok &= parse_int_key(tmp, "dt_num", &rd->dt_num);
        rok &= parse_int_key(tmp, "dt_den", &rd->dt_den);
        rok &= parse_int_key(tmp, "nsub", &rd->nsub);
        rok &= parse_int_key(tmp, "lp_num", &rd->lp_num);
        rok &= parse_int_key(tmp, "lp_den", &rd->lp_den);
        const char *ca = find_key(tmp, "cells");
        if (!rok || !ca || *ca != '[') { free(tmp); free(buf); return 0; }
        const char *q = ca + 1;
        while (1) {
            q = skip_ws(q);
            if (*q == ']') break;
            if (*q == ',') { q++; continue; }
            if (*q != '[' || rd->ncells >= NSYM1) { free(tmp); free(buf); return 0; }
            q++;
            int64_t v[4];
            for (int k=0; k<4; k++) {
                if (!parse_i64(&q, &v[k])) { free(tmp); free(buf); return 0; }
                q = skip_ws(q); if (k < 3 && *q == ',') q++;
            }
            if (*q != ']') { free(tmp); free(buf); return 0; }
            q++;
            int idx = rd->ncells++;
            rd->ci[idx]=(int)v[0]; rd->cj[idx]=(int)v[1]; rd->wn[idx]=(int)v[2]; rd->wd[idx]=(int)v[3];
        }
        free(tmp);
        sc->R1++;
        p = obj_end + 1;
    }

    /* Parse Phase 2 rounds */
    p = p2a + 1;
    while (1) {
        p = skip_ws(p);
        if (*p == ']') break;
        if (*p == ',') { p++; continue; }
        if (*p != '{' || sc->R2 >= MAX_R2) { free(buf); return 0; }
        const char *obj_end = strchr(p, '}'); if (!obj_end) { free(buf); return 0; }
        size_t len = (size_t)(obj_end - p + 1);
        char *tmp = (char*)malloc(len + 1); memcpy(tmp, p, len); tmp[len] = '\0';
        P2RoundSpec *rd = &sc->p2[sc->R2];
        int rok = 1;
        rok &= parse_int_key(tmp, "r", &rd->r);
        rok &= parse_int_key(tmp, "dtau_num", &rd->dtau_num);
        rok &= parse_int_key(tmp, "dtau_den", &rd->dtau_den);
        rok &= parse_int_key(tmp, "nsub", &rd->nsub);
        rok &= parse_int_key(tmp, "lp_num", &rd->lp_num);
        rok &= parse_int_key(tmp, "lp_den", &rd->lp_den);
        rok &= parse_i64_key(tmp, "v0", &rd->v0);
        rok &= parse_i64_key(tmp, "v1", &rd->v1);
        const char *ca = find_key(tmp, "cells");
        if (!rok || !ca || *ca != '[') { free(tmp); free(buf); return 0; }
        const char *q = ca + 1;
        while (1) {
            q = skip_ws(q);
            if (*q == ']') break;
            if (*q == ',') { q++; continue; }
            if (*q != '[' || rd->ncells >= NSYM2) { free(tmp); free(buf); return 0; }
            q++;
            int64_t v[6];
            for (int k=0; k<6; k++) {
                if (!parse_i64(&q, &v[k])) { free(tmp); free(buf); return 0; }
                q = skip_ws(q); if (k < 5 && *q == ',') q++;
            }
            if (*q != ']') { free(tmp); free(buf); return 0; }
            q++;
            int idx = rd->ncells++;
            rd->aA[idx]=(int)v[0]; rd->bA[idx]=(int)v[1]; rd->aB[idx]=(int)v[2]; rd->bB[idx]=(int)v[3];
            rd->wn[idx]=(int)v[4]; rd->wd[idx]=(int)v[5];
        }
        free(tmp);
        sc->R2++;
        p = obj_end + 1;
    }
    free(buf);
    return 1;
}

static int validate_schedule_schema(const Schedule *sc, char *errbuf, size_t errsz) {
    if (sc->k1 != K1 || sc->ka != KA || sc->kb != KB) {
        snprintf(errbuf, errsz, "Invalid lattice cutoffs K1=%d KA=%d KB=%d", sc->k1, sc->ka, sc->kb); return 0;
    }
    if (sc->c_num <= 0 || sc->c_den <= 0) { snprintf(errbuf, errsz, "Non-positive c=%d/%d", sc->c_num, sc->c_den); return 0; }
    if (sc->rho_cap_num <= 0 || sc->rho_cap_den <= 0 || sc->rho_cap_num >= sc->rho_cap_den) {
        snprintf(errbuf, errsz, "Invalid rho_cap=%d/%d", sc->rho_cap_num, sc->rho_cap_den); return 0;
    }
    if (sc->end_cap_num <= 0 || sc->end_cap_den <= 0 || sc->end_cap_num >= sc->end_cap_den) {
        snprintf(errbuf, errsz, "Invalid end_cap=%d/%d", sc->end_cap_num, sc->end_cap_den); return 0;
    }
    if (sc->end_v0 <= 0 || sc->end_v1 <= 0) { snprintf(errbuf, errsz, "Non-positive endgame Perron vector"); return 0; }
    if (sc->R1 <= 0 || sc->R2 <= 0) { snprintf(errbuf, errsz, "Empty phase rounds R1=%d R2=%d", sc->R1, sc->R2); return 0; }
    for (int r=0; r<sc->R1; r++) {
        const P1RoundSpec *rd = &sc->p1[r];
        if (rd->dt_num <= 0 || rd->dt_den <= 0 || rd->nsub <= 0 || rd->lp_num < 0 || rd->lp_den <= 0) {
            snprintf(errbuf, errsz, "Invalid P1 round %d params", r); return 0;
        }
        for (int k=0; k<rd->ncells; k++) {
            if (rd->ci[k]<1 || rd->ci[k]>K1 || rd->cj[k]<1 || rd->cj[k]>rd->ci[k] || rd->wn[k]<=0 || rd->wd[k]<=0) {
                snprintf(errbuf, errsz, "Invalid P1 round %d cell %d", r, k); return 0;
            }
        }
    }
    for (int r=0; r<sc->R2; r++) {
        const P2RoundSpec *rd = &sc->p2[r];
        if (rd->dtau_num <= 0 || rd->dtau_den <= 0 || rd->nsub <= 0 || rd->lp_num < 0 || rd->lp_den <= 0 || rd->v0 <= 0 || rd->v1 <= 0) {
            snprintf(errbuf, errsz, "Invalid P2 round %d params (v0=%lld v1=%lld)", r, (long long)rd->v0, (long long)rd->v1); return 0;
        }
        for (int k=0; k<rd->ncells; k++) {
            int aA=rd->aA[k], bA=rd->bA[k], aB=rd->aB[k], bB=rd->bB[k];
            if (aA<0 || bA<0 || aA+bA>KA || aB<0 || bB<0 || aB+bB>KB || aA+aB==0 || bA+bB==0 || rd->wn[k]<=0 || rd->wd[k]<=0) {
                snprintf(errbuf, errsz, "Invalid P2 round %d cell %d: (%d,%d,%d,%d) w=%d/%d", r, k, aA, bA, aB, bB, rd->wn[k], rd->wd[k]); return 0;
            }
        }
    }
    return 1;
}

/* =========================================================================
 * 5. Persistent POSIX Thread Pool (Bit-for-bit identical for any nthr >= 1)
 * ========================================================================= */
#define MAX_THR 8
typedef void (*PoolFn)(int tid, int nthr, void *arg);
static struct {
    int inited, nthr, gen, stop, done_cnt;
    PoolFn fn; void *arg;
    pthread_mutex_t mu;
    pthread_cond_t cv_go, cv_done;
    pthread_t th[MAX_THR];
} g_pool;

static void *pool_worker(void *p) {
    int tid = (int)(intptr_t)p, my_gen = 0;
    for (;;) {
        pthread_mutex_lock(&g_pool.mu);
        while (g_pool.gen == my_gen && !g_pool.stop) pthread_cond_wait(&g_pool.cv_go, &g_pool.mu);
        if (g_pool.stop) { pthread_mutex_unlock(&g_pool.mu); return NULL; }
        my_gen = g_pool.gen;
        PoolFn fn = g_pool.fn; void *arg = g_pool.arg; int nt = g_pool.nthr;
        pthread_mutex_unlock(&g_pool.mu);
        fn(tid, nt, arg);
        pthread_mutex_lock(&g_pool.mu);
        if (++g_pool.done_cnt == nt - 1) pthread_cond_signal(&g_pool.cv_done);
        pthread_mutex_unlock(&g_pool.mu);
    }
}
static void pool_init(int nthr) {
    if (g_pool.inited) return;
    if (nthr < 1) nthr = 1; if (nthr > MAX_THR) nthr = MAX_THR;
    g_pool.nthr = nthr; g_pool.gen = 0; g_pool.stop = 0; g_pool.inited = 1;
    pthread_mutex_init(&g_pool.mu, NULL);
    pthread_cond_init(&g_pool.cv_go, NULL);
    pthread_cond_init(&g_pool.cv_done, NULL);
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, 8 * 1024 * 1024);
    for (int t=1; t<nthr; t++) pthread_create(&g_pool.th[t], &attr, pool_worker, (void*)(intptr_t)t);
    pthread_attr_destroy(&attr);
}
static void pool_run(PoolFn fn, void *arg) {
    if (g_pool.nthr <= 1) { fn(0, 1, arg); return; }
    pthread_mutex_lock(&g_pool.mu);
    g_pool.fn = fn; g_pool.arg = arg; g_pool.done_cnt = 0; g_pool.gen++;
    pthread_cond_broadcast(&g_pool.cv_go);
    pthread_mutex_unlock(&g_pool.mu);
    fn(0, g_pool.nthr, arg);
    pthread_mutex_lock(&g_pool.mu);
    while (g_pool.done_cnt < g_pool.nthr - 1) pthread_cond_wait(&g_pool.cv_done, &g_pool.mu);
    pthread_mutex_unlock(&g_pool.mu);
}

/* =========================================================================
 * 6. Linear Algebra Primitives (Exact Higham/Rump bounds under FE_TONEAREST)
 * ========================================================================= */
static inline void set_mr(Iv v, double *m, double *r) { *m = iv_mid(v); *r = iv_rad(v); }

static void matmul_pt_ikj(int n, const double * restrict A, const double * restrict B, double * restrict C) {
    memset(C, 0, (size_t)n*n*sizeof(double));
    int i = 0;
    for (; i + 3 < n; i += 4) {
        double * restrict c0=C+(i+0)*n, * restrict c1=C+(i+1)*n, * restrict c2=C+(i+2)*n, * restrict c3=C+(i+3)*n;
        const double * restrict a0=A+(i+0)*n, * restrict a1=A+(i+1)*n, * restrict a2=A+(i+2)*n, * restrict a3=A+(i+3)*n;
        for (int k=0; k<n; k++) {
            double x0=a0[k], x1=a1[k], x2=a2[k], x3=a3[k];
            const double * restrict bk = B + k*n;
            for (int j=0; j<n; j++) { double b=bk[j]; c0[j]+=x0*b; c1[j]+=x1*b; c2[j]+=x2*b; c3[j]+=x3*b; }
        }
    }
    for (; i < n; i++) {
        double * restrict ci = C + i*n; const double * restrict ai = A + i*n;
        for (int k=0; k<n; k++) { double a=ai[k]; const double * restrict bk=B+k*n; for (int j=0; j<n; j++) ci[j]+=a*bk[j]; }
    }
}
static void add_matmul_pt_err(int n, const double *A, const double *B, const Iv *x, Iv *out) {
    double g = (n * U_DBL) / (1.0 - n * U_DBL);
    double g_up = ulp_up(g / ulp_down(1.0 - g)) * 1.05, c_up = ulp_up(1.0 + 3.0 * g_up);
    double ax[D2], bx[D2], x1 = 0.0;
    for (int j=0; j<n; j++) { ax[j]=iv_mag(x[j]); x1=ulp_up(x1+ax[j]); }
    for (int k=0; k<n; k++) { const double *Bk=B+k*n; double s=0; for (int j=0; j<n; j++) s+=fabs(Bk[j])*ax[j]; bx[k]=ulp_up(c_up*s+ETA_SAFE); }
    double et = ulp_up(ETA_SAFE * (1.0 + x1));
    for (int i=0; i<n; i++) {
        const double *Ai = A + i*n; double s = 0.0;
        for (int k=0; k<n; k++) s += fabs(Ai[k]) * bx[k];
        double rad = ulp_up(ulp_up(g_up * ulp_up(c_up * s)) + et);
        out[i] = (Iv){ulp_down(out[i].lo - rad), ulp_up(out[i].hi + rad)};
    }
}
static void matvec_pt_iv(int n, const double *A, const Iv *x, Iv *out) {
    double g = (n * U_DBL) / (1.0 - n * U_DBL);
    double g_up = ulp_up(g / ulp_down(1.0 - g)) * 1.02, c_up = ulp_up(1.0 + 3.0 * g_up);
    double xm[D2], xr[D2]; for (int j=0; j<n; j++) { xm[j]=iv_mid(x[j]); xr[j]=iv_rad(x[j]); }
    for (int i=0; i<n; i++) {
        const double *Ai = A + i*n; double s=0, saa=0, srad=0;
        for (int j=0; j<n; j++) { double a=Ai[j], aa=fabs(a); s+=a*xm[j]; saa+=aa*fabs(xm[j]); srad+=aa*xr[j]; }
        double rad = ulp_up(g_up*saa + c_up*srad + ETA_SAFE);
        out[i] = (Iv){ulp_down(s - rad), ulp_up(s + rad)};
    }
}
static void matvec_rad_iv(int n, const double *Ar, const Iv *x, Iv *out) {
    double g = (n * U_DBL) / (1.0 - n * U_DBL);
    double c_up = ulp_up(1.0 + 3.0 * ulp_up(g / ulp_down(1.0 - g)));
    double ax[D2]; for (int j=0; j<n; j++) ax[j] = iv_mag(x[j]);
    for (int i=0; i<n; i++) {
        const double *Ari = Ar + i*n; double s = 0.0;
        for (int j=0; j<n; j++) s += Ari[j] * ax[j];
        double rad = ulp_up(c_up * s + ETA_SAFE);
        out[i] = (Iv){-rad, rad};
    }
}

/* =========================================================================
 * 7. PHASE 1 ENGINE (Exact Poisson-Exterior Preservation, K1=14, D1=124)
 * ========================================================================= */
static void rhs1_dd(const TnDD y[D1], const DDi L1_dd[NSYM1], int deg, TnDD dy[D1]) {
    TnDD m3=y[0], m2=y[1], mu=y[2], E1=y[3];
    TnDD mu2=tdd_mul(mu,mu,deg), mu2E=tdd_mul(mu2,E1,deg);
    TnDD al=tdd_mul(E1, tdd_exp(tdd_scale(-2.0,mu,deg),deg), deg);
    TnDD pmu[2*K1+1]; pmu[0]=tdd_const(dd_pt(1.0)); for(int p=1;p<=2*K1;p++) pmu[p]=tdd_mul(pmu[p-1],mu,deg);
    TnDD sii=tdd_scale(2.0,mu2E,deg), sij=mu2E, ak=tdd_const(dd_pt(0)), al_l=tdd_const(dd_pt(0)), P_cache[NSYM1];
    for(int s=0;s<NSYM1;s++){
        int i=s1_i[s],j=s1_j[s],mult=s1_mult[s]; TnDD d=tdd_scale_dd(s1_invW_dd[s],y[4+s],deg);
        double cii=(double)(mult*(i*(i-1)+j*(j-1))), cij=(double)(mult*i*j);
        if(cii!=0.0) sii=tdd_add(sii,tdd_scale(cii,d,deg),deg);
        if(cij!=0.0) sij=tdd_add(sij,tdd_scale(cij,d,deg),deg);
        if(L1_dd[s].hi>0.0){
            DDi invf=dd_mul(inv_fact_dd[i],inv_fact_dd[j]);
            TnDD Pij=tdd_scale_dd(invf,tdd_mul(al,pmu[i+j],deg),deg); P_cache[s]=Pij;
            TnDD lv=tdd_scale_dd(dd_scale((double)mult,L1_dd[s]), tdd_add(Pij,d,deg), deg);
            ak=tdd_add(ak,tdd_scale((double)i,lv,deg),deg);
            if(j>0) al_l=tdd_add(al_l,tdd_scale((double)j,lv,deg),deg);
        }
    }
    TnDD sm=tdd_add(tdd_scale(2.0,m2,deg),tdd_scale(3.0,m3,deg),deg);
    TnDD twoA=tdd_div(sii,sm,deg), twoB=tdd_div(tdd_scale(2.0,sij,deg),sm,deg);
    TnDD p2=tdd_div(tdd_scale(2.0,m2,deg),sm,deg), p3=tdd_div(tdd_scale(3.0,m3,deg),sm,deg);
    TnDD rho=tdd_mul(twoB,p2,deg);
    TnDD mult_u=tdd_div(tdd_mul(al_l,p2,deg),tdd_sub(tdd_const(dd_pt(1.0)),rho,deg),deg);
    TnDD dps=tdd_sub(tdd_const(dd_pt(2.0)),p2,deg);
    TnDD Dtot=tdd_mul(tdd_add(ak,tdd_mul(mult_u,twoA,deg),deg),dps,deg);
    TnDD rd=tdd_div(Dtot,sm,deg), gam=tdd_div(mult_u,sm,deg);
    TnDD tot=tdd_add(tdd_add(ak,al_l,deg),tdd_mul(mult_u,tdd_add(twoA,twoB,deg),deg),deg);
    dy[0]=tdd_scale(-1.0,tdd_mul(tot,p3,deg),deg);
    dy[1]=tdd_sub(tdd_mul(tdd_add(al_l,tdd_mul(mult_u,twoB,deg),deg),p3,deg),tdd_mul(tot,p2,deg),deg);
    dy[2]=tdd_scale(-1.0,tdd_mul(tdd_add(rd,gam,deg),mu,deg),deg);
    dy[3]=tdd_scale(-2.0,tdd_mul(tdd_mul(gam,mu,deg),E1,deg),deg);
    for(int s=0;s<NSYM1;s++){
        int i=s1_i[s],j=s1_j[s]; TnDD u=y[4+s], fl=tdd_scale((double)(i+j),u,deg);
        if(s1_sip[s]>=0) fl=tdd_sub(fl,tdd_scale_dd(s1_rip_dd[s],y[4+s1_sip[s]],deg),deg);
        if(s1_sjp[s]>=0) fl=tdd_sub(fl,tdd_scale_dd(s1_rjp_dd[s],y[4+s1_sjp[s]],deg),deg);
        TnDD kill=tdd_add(tdd_scale((double)(i+j),gam,deg),tdd_const(L1_dd[s]),deg);
        TnDD res=tdd_sub(tdd_scale(-1.0,tdd_mul(rd,fl,deg),deg),tdd_mul(kill,u,deg),deg);
        if(L1_dd[s].hi>0.0) res=tdd_sub(res,tdd_scale_dd(dd_scale(s1_W[s],L1_dd[s]),P_cache[s],deg),deg);
        dy[4+s]=res;
    }
}

static void rhs1_tn(const Tn1 y[D1], const Iv L1_iv[NSYM1], int deg, Tn1 dy[D1], Iv *out_rho, Iv *out_sm) {
    Tn1 m3=y[0], m2=y[1], mu=y[2], E1=y[3];
    Tn1 mu2=t1_mul(mu,mu,deg), mu2E=t1_mul(mu2,E1,deg);
    Tn1 al=t1_mul(E1, t1_exp(t1_scale(-2.0,mu,deg),deg), deg);
    Tn1 pmu[2*K1+1]; pmu[0]=t1_const(iv_pt(1.0)); for(int p=1;p<=2*K1;p++) pmu[p]=t1_mul(pmu[p-1],mu,deg);
    Tn1 sii=t1_scale(2.0,mu2E,deg), sij=mu2E, ak=t1_const(iv_pt(0)), al_l=t1_const(iv_pt(0)), P_cache[NSYM1];
    for(int s=0;s<NSYM1;s++){
        int i=s1_i[s],j=s1_j[s],mult=s1_mult[s]; Tn1 d=t1_scale_iv(s1_invW[s],y[4+s],deg);
        double cii=(double)(mult*(i*(i-1)+j*(j-1))), cij=(double)(mult*i*j);
        if(cii!=0.0) sii=t1_add(sii,t1_scale(cii,d,deg),deg);
        if(cij!=0.0) sij=t1_add(sij,t1_scale(cij,d,deg),deg);
        if(L1_iv[s].hi>0.0){
            Iv invf=iv_mul(inv_fact_iv[i],inv_fact_iv[j]);
            Tn1 Pij=t1_scale_iv(invf,t1_mul(al,pmu[i+j],deg),deg); P_cache[s]=Pij;
            Tn1 lv=t1_scale_iv(iv_scale((double)mult,L1_iv[s]), t1_add(Pij,d,deg), deg);
            ak=t1_add(ak,t1_scale((double)i,lv,deg),deg);
            if(j>0) al_l=t1_add(al_l,t1_scale((double)j,lv,deg),deg);
        }
    }
    Tn1 sm=t1_add(t1_scale(2.0,m2,deg),t1_scale(3.0,m3,deg),deg);
    if(out_sm) *out_sm = sm.c[0];
    Tn1 twoA=t1_div(sii,sm,deg), twoB=t1_div(t1_scale(2.0,sij,deg),sm,deg);
    Tn1 p2=t1_div(t1_scale(2.0,m2,deg),sm,deg), p3=t1_div(t1_scale(3.0,m3,deg),sm,deg);
    Tn1 rho=t1_mul(twoB,p2,deg); if(out_rho) *out_rho = rho.c[0];
    Tn1 mult_u=t1_div(t1_mul(al_l,p2,deg),t1_sub(t1_const(iv_pt(1.0)),rho,deg),deg);
    Tn1 dps=t1_sub(t1_const(iv_pt(2.0)),p2,deg);
    Tn1 Dtot=t1_mul(t1_add(ak,t1_mul(mult_u,twoA,deg),deg),dps,deg);
    Tn1 rd=t1_div(Dtot,sm,deg), gam=t1_div(mult_u,sm,deg);
    Tn1 tot=t1_add(t1_add(ak,al_l,deg),t1_mul(mult_u,t1_add(twoA,twoB,deg),deg),deg);
    dy[0]=t1_scale(-1.0,t1_mul(tot,p3,deg),deg);
    dy[1]=t1_sub(t1_mul(t1_add(al_l,t1_mul(mult_u,twoB,deg),deg),p3,deg),t1_mul(tot,p2,deg),deg);
    dy[2]=t1_scale(-1.0,t1_mul(t1_add(rd,gam,deg),mu,deg),deg);
    dy[3]=t1_scale(-2.0,t1_mul(t1_mul(gam,mu,deg),E1,deg),deg);
    for(int s=0;s<NSYM1;s++){
        int i=s1_i[s],j=s1_j[s]; Tn1 u=y[4+s], fl=t1_scale((double)(i+j),u,deg);
        if(s1_sip[s]>=0) fl=t1_sub(fl,t1_scale_iv(s1_rip[s],y[4+s1_sip[s]],deg),deg);
        if(s1_sjp[s]>=0) fl=t1_sub(fl,t1_scale_iv(s1_rjp[s],y[4+s1_sjp[s]],deg),deg);
        Tn1 kill=t1_add(t1_scale((double)(i+j),gam,deg),t1_const(L1_iv[s]),deg);
        Tn1 res=t1_sub(t1_scale(-1.0,t1_mul(rd,fl,deg),deg),t1_mul(kill,u,deg),deg);
        if(L1_iv[s].hi>0.0) res=t1_sub(res,t1_scale_iv(iv_scale(s1_W[s],L1_iv[s]),P_cache[s],deg),deg);
        dy[4+s]=res;
    }
}

typedef struct {
    double Gm[6][D1], Gr[6][D1];
    double dm[NSYM1], dr[NSYM1], cipm[NSYM1], cipr[NSYM1], cjpm[NSYM1], cjpr[NSYM1];
    double cmum[NSYM1], cmur[NSYM1], cE1m[NSYM1], cE1r[NSYM1], urdm[NSYM1], urdr[NSYM1], ugmm[NSYM1], ugmr[NSYM1];
} Jac1Struct;

static void eval_jac1_struct_tn(const Tn1 y[D1], const Iv L1_iv[NSYM1], int deg, Jac1Struct JS[5]) {
    Tn1 m3=y[0], m2=y[1], mu=y[2], E1=y[3];
    Tn1 mu2=t1_mul(mu,mu,deg), exp_m2mu=t1_exp(t1_scale(-2.0,mu,deg),deg);
    Tn1 pmu[2*K1+1]; pmu[0]=t1_const(iv_pt(1.0)); for(int p=1;p<=2*K1;p++) pmu[p]=t1_mul(pmu[p-1],mu,deg);
    Tn1 sii=t1_scale(2.0,t1_mul(mu2,E1,deg),deg), sij=t1_mul(mu2,E1,deg);
    Tn1 ak=t1_const(iv_pt(0)), al_l=t1_const(iv_pt(0));
    Tn1 dsii_dmu=t1_scale(4.0,t1_mul(mu,E1,deg),deg), dsii_dE1=t1_scale(2.0,mu2,deg);
    Tn1 dsij_dmu=t1_scale(2.0,t1_mul(mu,E1,deg),deg), dsij_dE1=mu2;
    Tn1 dak_dmu=t1_const(iv_pt(0)), dak_dE1=t1_const(iv_pt(0)), dall_dmu=t1_const(iv_pt(0)), dall_dE1=t1_const(iv_pt(0));
    Tn1 P_val[NSYM1], dP_dmu[NSYM1], dP_dE1[NSYM1];
    for(int s=0;s<NSYM1;s++){
        int i=s1_i[s],j=s1_j[s],mult=s1_mult[s]; Tn1 d=t1_scale_iv(s1_invW[s],y[4+s],deg);
        sii=t1_add(sii,t1_scale((double)(mult*(i*(i-1)+j*(j-1))),d,deg),deg);
        sij=t1_add(sij,t1_scale((double)(mult*i*j),d,deg),deg);
        if(L1_iv[s].hi>0.0){
            Iv invf=iv_mul(inv_fact_iv[i],inv_fact_iv[j]);
            Tn1 base=t1_scale_iv(invf,exp_m2mu,deg);
            dP_dE1[s]=t1_mul(base,pmu[i+j],deg); P_val[s]=t1_mul(E1,dP_dE1[s],deg);
            Tn1 tp=(i+j>0)?t1_scale((double)(i+j),pmu[i+j-1],deg):t1_const(iv_pt(0));
            dP_dmu[s]=t1_mul(t1_mul(E1,base,deg), t1_sub(tp,t1_scale(2.0,pmu[i+j],deg),deg), deg);
            Tn1 nij=t1_add(P_val[s],d,deg); Iv ml=iv_scale((double)mult,L1_iv[s]);
            ak=t1_add(ak,t1_scale_iv(iv_scale((double)i,ml),nij,deg),deg);
            dak_dmu=t1_add(dak_dmu,t1_scale_iv(iv_scale((double)i,ml),dP_dmu[s],deg),deg);
            dak_dE1=t1_add(dak_dE1,t1_scale_iv(iv_scale((double)i,ml),dP_dE1[s],deg),deg);
            if(j>0){
                al_l=t1_add(al_l,t1_scale_iv(iv_scale((double)j,ml),nij,deg),deg);
                dall_dmu=t1_add(dall_dmu,t1_scale_iv(iv_scale((double)j,ml),dP_dmu[s],deg),deg);
                dall_dE1=t1_add(dall_dE1,t1_scale_iv(iv_scale((double)j,ml),dP_dE1[s],deg),deg);
            }
        }
    }
    Tn1 q[6]={m3,m2,sii,sij,ak,al_l}, dF_dq[4][6], val_rd, val_gam;
    for(int k=0;k<6;k++){
        DTn1 dq[6]; for(int p=0;p<6;p++){ dq[p].v=q[p]; dq[p].d=t1_const(iv_pt(p==k?1.0:0.0)); }
        DTn1 sm=dt1_add(dt1_scale(2.0,dq[1],deg),dt1_scale(3.0,dq[0],deg),deg);
        DTn1 twoA=dt1_div(dq[2],sm,deg), twoB=dt1_div(dt1_scale(2.0,dq[3],deg),sm,deg);
        DTn1 p2=dt1_div(dt1_scale(2.0,dq[1],deg),sm,deg), p3=dt1_div(dt1_scale(3.0,dq[0],deg),sm,deg);
        DTn1 rho=dt1_mul(twoB,p2,deg), mult_u=dt1_div(dt1_mul(dq[5],p2,deg),dt1_sub(dt1_c(t1_const(iv_pt(1.0)),deg),rho,deg),deg);
        DTn1 dps=dt1_sub(dt1_c(t1_const(iv_pt(2.0)),deg),p2,deg), Dtot=dt1_mul(dt1_add(dq[4],dt1_mul(mult_u,twoA,deg),deg),dps,deg);
        DTn1 rd=dt1_div(Dtot,sm,deg), gam=dt1_div(mult_u,sm,deg);
        DTn1 tot=dt1_add(dt1_add(dq[4],dq[5],deg),dt1_mul(mult_u,dt1_add(twoA,twoB,deg),deg),deg);
        DTn1 dm3=dt1_scale(-1.0,dt1_mul(tot,p3,deg),deg);
        DTn1 dm2=dt1_sub(dt1_mul(dt1_add(dq[5],dt1_mul(mult_u,twoB,deg),deg),p3,deg),dt1_mul(tot,p2,deg),deg);
        dF_dq[0][k]=dm3.d; dF_dq[1][k]=dm2.d; dF_dq[2][k]=rd.d; dF_dq[3][k]=gam.d;
        if(k==0){ val_rd=rd.v; val_gam=gam.v; }
    }
    static Tn1 grad[4][D1];
    for(int f=0;f<4;f++){
        grad[f][0]=dF_dq[f][0]; grad[f][1]=dF_dq[f][1];
        grad[f][2]=t1_add(t1_add(t1_mul(dF_dq[f][2],dsii_dmu,deg),t1_mul(dF_dq[f][3],dsij_dmu,deg),deg),
                          t1_add(t1_mul(dF_dq[f][4],dak_dmu,deg),t1_mul(dF_dq[f][5],dall_dmu,deg),deg),deg);
        grad[f][3]=t1_add(t1_add(t1_mul(dF_dq[f][2],dsii_dE1,deg),t1_mul(dF_dq[f][3],dsij_dE1,deg),deg),
                          t1_add(t1_mul(dF_dq[f][4],dak_dE1,deg),t1_mul(dF_dq[f][5],dall_dE1,deg),deg),deg);
        for(int s=0;s<NSYM1;s++){
            int i=s1_i[s],j=s1_j[s],mult=s1_mult[s];
            Tn1 g=t1_add(t1_scale((double)(mult*(i*(i-1)+j*(j-1))),dF_dq[f][2],deg),
                         t1_scale((double)(mult*i*j),dF_dq[f][3],deg),deg);
            if(L1_iv[s].hi>0.0){ Iv ml=iv_scale((double)mult,L1_iv[s]); g=t1_add(g,t1_scale_iv(iv_scale((double)i,ml),dF_dq[f][4],deg),deg); if(j>0) g=t1_add(g,t1_scale_iv(iv_scale((double)j,ml),dF_dq[f][5],deg),deg); }
            grad[f][4+s]=t1_scale_iv(s1_invW[s],g,deg);
        }
    }
    Tn1 muE1=t1_mul(mu,E1,deg);
    for(int c=0;c<D1;c++){
        Tn1 j0=grad[0][c], j1=grad[1][c];
        Tn1 j2=t1_neg(t1_mul(t1_add(grad[2][c],grad[3][c],deg),mu,deg),deg);
        if(c==2) j2=t1_sub(j2,t1_add(val_rd,val_gam,deg),deg);
        Tn1 j3=t1_scale(-2.0,t1_mul(grad[3][c],muE1,deg),deg);
        if(c==2) j3=t1_sub(j3,t1_scale(2.0,t1_mul(val_gam,E1,deg),deg),deg);
        if(c==3) j3=t1_sub(j3,t1_scale(2.0,t1_mul(val_gam,mu,deg),deg),deg);
        for(int m=0;m<=deg;m++){
            set_mr(j0.c[m], &JS[m].Gm[0][c], &JS[m].Gr[0][c]);
            set_mr(j1.c[m], &JS[m].Gm[1][c], &JS[m].Gr[1][c]);
            set_mr(j2.c[m], &JS[m].Gm[2][c], &JS[m].Gr[2][c]);
            set_mr(j3.c[m], &JS[m].Gm[3][c], &JS[m].Gr[3][c]);
            set_mr(grad[2][c].c[m], &JS[m].Gm[4][c], &JS[m].Gr[4][c]);
            set_mr(grad[3][c].c[m], &JS[m].Gm[5][c], &JS[m].Gr[5][c]);
        }
    }
    Tn1 rd_p_gam = t1_add(val_rd, val_gam, deg);
    for(int s=0;s<NSYM1;s++){
        int i=s1_i[s], j=s1_j[s];
        Tn1 u=y[4+s], fl=t1_scale((double)(i+j),u,deg);
        if(s1_sip[s]>=0) fl=t1_sub(fl,t1_scale_iv(s1_rip[s],y[4+s1_sip[s]],deg),deg);
        if(s1_sjp[s]>=0) fl=t1_sub(fl,t1_scale_iv(s1_rjp[s],y[4+s1_sjp[s]],deg),deg);
        Tn1 diag = t1_neg(t1_add(t1_scale((double)(i+j), rd_p_gam, deg), t1_const(L1_iv[s]), deg), deg);
        Tn1 cip = (s1_sip[s]>=0) ? t1_scale_iv(s1_rip[s], val_rd, deg) : t1_const(iv_pt(0));
        Tn1 cjp = (s1_sjp[s]>=0) ? t1_scale_iv(s1_rjp[s], val_rd, deg) : t1_const(iv_pt(0));
        Iv mlw = iv_scale(-s1_W[s], L1_iv[s]);
        Tn1 cmu = (L1_iv[s].hi>0.0) ? t1_scale_iv(mlw, dP_dmu[s], deg) : t1_const(iv_pt(0));
        Tn1 cE1 = (L1_iv[s].hi>0.0) ? t1_scale_iv(mlw, dP_dE1[s], deg) : t1_const(iv_pt(0));
        Tn1 urd = t1_neg(fl, deg), ugm = t1_scale(-(double)(i+j), u, deg);
        for(int m=0;m<=deg;m++){
            set_mr(diag.c[m], &JS[m].dm[s], &JS[m].dr[s]);
            set_mr(cip.c[m], &JS[m].cipm[s], &JS[m].cipr[s]);
            set_mr(cjp.c[m], &JS[m].cjpm[s], &JS[m].cjpr[s]);
            set_mr(cmu.c[m], &JS[m].cmum[s], &JS[m].cmur[s]);
            set_mr(cE1.c[m], &JS[m].cE1m[s], &JS[m].cE1r[s]);
            set_mr(urd.c[m], &JS[m].urdm[s], &JS[m].urdr[s]);
            set_mr(ugm.c[m], &JS[m].ugmm[s], &JS[m].ugmr[s]);
        }
    }
}

static void apply_jac1_mat_rig(const Jac1Struct *JS, const double *Xm, const double *Xr, double *Ym, double *Yr) {
    static double GXm[6][D1], GXr[6][D1];
    double g=(D1*U_DBL)/(1.0-D1*U_DBL), g_up=ulp_up(g/(1.0-g))*1.02, c_up=ulp_up(1.0+3.0*g_up);
    for(int f=0;f<6;f++){
        memset(GXm[f],0,D1*sizeof(double)); double saa[D1],srad[D1]; memset(saa,0,sizeof(saa)); memset(srad,0,sizeof(srad));
        for(int k=0;k<D1;k++){
            double am=JS->Gm[f][k], ar=JS->Gr[f][k], aam=fabs(am);
            const double *Xmk=Xm+k*D1, *Xrk=Xr?Xr+k*D1:NULL;
            for(int j=0;j<D1;j++){ double bm=Xmk[j], br=Xrk?Xrk[j]:0.0, abm=fabs(bm); GXm[f][j]+=am*bm; saa[j]+=aam*abm; srad[j]+=aam*br+ar*(abm+br); }
        }
        for(int j=0;j<D1;j++) GXr[f][j]=ULP_FAC*(g_up*saa[j]+c_up*srad[j]+ETA_SAFE);
    }
    for(int f=0;f<4;f++){ memcpy(Ym+f*D1,GXm[f],D1*sizeof(double)); memcpy(Yr+f*D1,GXr[f],D1*sizeof(double)); }
    const double g7=2.0e-15, c7=1.0+6.0e-15;
    const double *X2m=Xm+2*D1,*X2r=Xr?Xr+2*D1:NULL, *X3m=Xm+3*D1,*X3r=Xr?Xr+3*D1:NULL;
    for(int s=0;s<NSYM1;s++){
        double dm=JS->dm[s],dr=JS->dr[s],adm=fabs(dm), ipm=JS->cipm[s],ipr=JS->cipr[s],aipm=fabs(ipm), jpm=JS->cjpm[s],jpr=JS->cjpr[s],ajpm=fabs(jpm);
        double mm=JS->cmum[s],mr=JS->cmur[s],amm=fabs(mm), em=JS->cE1m[s],er=JS->cE1r[s],aem=fabs(em);
        double rm=JS->urdm[s],rr=JS->urdr[s],arm=fabs(rm), gm=JS->ugmm[s],gr=JS->ugmr[s],agm=fabs(gm);
        int sip=s1_sip[s], sjp=s1_sjp[s];
        const double *Xsm=Xm+(4+s)*D1,*Xsr=Xr?Xr+(4+s)*D1:NULL;
        const double *Xipm=(sip>=0)?Xm+(4+sip)*D1:NULL,*Xipr=(sip>=0&&Xr)?Xr+(4+sip)*D1:NULL;
        const double *Xjpm=(sjp>=0)?Xm+(4+sjp)*D1:NULL,*Xjpr=(sjp>=0&&Xr)?Xr+(4+sjp)*D1:NULL;
        double *Ysm=Ym+(4+s)*D1, *Ysr=Yr+(4+s)*D1;
        for(int j=0;j<D1;j++){
            double v0m=Xsm[j],v0r=Xsr?Xsr[j]:0,av0=fabs(v0m), sum=dm*v0m, saa=adm*av0, srad=adm*v0r+dr*(av0+v0r);
            if(sip>=0){double vm=Xipm[j],vr=Xipr?Xipr[j]:0,av=fabs(vm); sum+=ipm*vm; saa+=aipm*av; srad+=aipm*vr+ipr*(av+vr);}
            if(sjp>=0){double vm=Xjpm[j],vr=Xjpr?Xjpr[j]:0,av=fabs(vm); sum+=jpm*vm; saa+=ajpm*av; srad+=ajpm*vr+jpr*(av+vr);}
            if(mm!=0||mr!=0){double vm=X2m[j],vr=X2r?X2r[j]:0,av=fabs(vm); sum+=mm*vm; saa+=amm*av; srad+=amm*vr+mr*(av+vr);}
            if(em!=0||er!=0){double vm=X3m[j],vr=X3r?X3r[j]:0,av=fabs(vm); sum+=em*vm; saa+=aem*av; srad+=aem*vr+er*(av+vr);}
            {double vm=GXm[4][j],vr=GXr[4][j],av=fabs(vm); sum+=rm*vm; saa+=arm*av; srad+=arm*vr+rr*(av+vr);}
            {double vm=GXm[5][j],vr=GXr[5][j],av=fabs(vm); sum+=gm*vm; saa+=agm*av; srad+=agm*vr+gr*(av+vr);}
            Ysm[j]=sum; Ysr[j]=ULP_FAC*(g7*saa+c7*srad+ETA_SAFE);
        }
    }
}
static void apply_jac1_vec_iv(const Jac1Struct *JS, const Iv x[D1], Iv out[D1]) {
    double xm[D1], xr[D1]; for(int j=0;j<D1;j++){ xm[j]=iv_mid(x[j]); xr[j]=iv_rad(x[j]); }
    double g=(D1*U_DBL)/(1.0-D1*U_DBL), g_up=ulp_up(g/(1.0-g))*1.02, c_up=ulp_up(1.0+3.0*g_up);
    Iv gx[6];
    for(int f=0;f<6;f++){
        double s=0,saa=0,srad=0;
        for(int k=0;k<D1;k++){ double am=JS->Gm[f][k],ar=JS->Gr[f][k],aam=fabs(am),ax=fabs(xm[k]); s+=am*xm[k]; saa+=aam*ax; srad+=aam*xr[k]+ar*(ax+xr[k]); }
        double rad=ulp_up(g_up*saa+c_up*srad+ETA_SAFE); gx[f]=(Iv){ulp_down(s-rad),ulp_up(s+rad)};
    }
    for(int f=0;f<4;f++) out[f]=gx[f];
    const double g7=2.0e-15, c7=1.0+6.0e-15;
    double g4m=iv_mid(gx[4]),g4r=iv_rad(gx[4]), g5m=iv_mid(gx[5]),g5r=iv_rad(gx[5]);
    for(int s=0;s<NSYM1;s++){
        double sum=0,saa=0,srad=0;
        #define A1(am,ar,vm,vr) do{double _aa=fabs(am),_av=fabs(vm); sum+=(am)*(vm); saa+=_aa*_av; srad+=_aa*(vr)+(ar)*(_av+(vr));}while(0)
        A1(JS->dm[s],JS->dr[s],xm[4+s],xr[4+s]);
        if(s1_sip[s]>=0) A1(JS->cipm[s],JS->cipr[s],xm[4+s1_sip[s]],xr[4+s1_sip[s]]);
        if(s1_sjp[s]>=0) A1(JS->cjpm[s],JS->cjpr[s],xm[4+s1_sjp[s]],xr[4+s1_sjp[s]]);
        A1(JS->cmum[s],JS->cmur[s],xm[2],xr[2]); A1(JS->cE1m[s],JS->cE1r[s],xm[3],xr[3]);
        A1(JS->urdm[s],JS->urdr[s],g4m,g4r); A1(JS->ugmm[s],JS->ugmr[s],g5m,g5r);
        #undef A1
        double rad=ulp_up(g7*saa+c7*srad+ETA_SAFE); out[4+s]=(Iv){ulp_down(sum-rad),ulp_up(sum+rad)};
    }
}
static void apply_jac1_abs_vec_up(const Jac1Struct *JS, const double v[D1], double out[D1]) {
    double g=(D1*U_DBL)/(1.0-D1*U_DBL), c_up=ulp_up(1.0+3.0*ulp_up(g/ulp_down(1.0-g)));
    double gv[6];
    for(int f=0;f<6;f++){ double s=0; for(int k=0;k<D1;k++) s+=(fabs(JS->Gm[f][k])+JS->Gr[f][k])*v[k]; gv[f]=ulp_up(c_up*s+ETA_SAFE); }
    for(int f=0;f<4;f++) out[f]=gv[f];
    const double c7=1.0+6.0e-15;
    for(int s=0;s<NSYM1;s++){
        double sum=(fabs(JS->dm[s])+JS->dr[s])*v[4+s];
        if(s1_sip[s]>=0) sum+=(fabs(JS->cipm[s])+JS->cipr[s])*v[4+s1_sip[s]];
        if(s1_sjp[s]>=0) sum+=(fabs(JS->cjpm[s])+JS->cjpr[s])*v[4+s1_sjp[s]];
        sum+=(fabs(JS->cmum[s])+JS->cmur[s])*v[2] + (fabs(JS->cE1m[s])+JS->cE1r[s])*v[3];
        sum+=(fabs(JS->urdm[s])+JS->urdr[s])*gv[4] + (fabs(JS->ugmm[s])+JS->ugmr[s])*gv[5];
        out[4+s]=ulp_up(c7*sum+ETA_SAFE);
    }
}
static void bound_W1_to_W5_p1(const Jac1Struct JSk[5], const double v[D1], double q[6][D1]) {
    memcpy(q[0], v, D1*sizeof(double));
    double tmp[D1];
    for(int m=1;m<=5;m++){
        memset(q[m],0,D1*sizeof(double));
        for(int j=0;j<=m-1;j++){ apply_jac1_abs_vec_up(&JSk[j], q[m-1-j], tmp); for(int i=0;i<D1;i++) q[m][i]=ulp_up(q[m][i]+tmp[i]); }
        double invm=ulp_up(1.0/(double)m); for(int i=0;i<D1;i++) q[m][i]=ulp_up(q[m][i]*invm);
    }
}

/* Split #1 Certified State Packet (Exact Linear Contraction Output) */
typedef struct {
    Iv m3, m2, mu1, E1, pA, pB, cons_diff;
    Iv C_P1[2*K1+2], C_P2s[2*K1+2], C_P2o[2*K1+2];
    Iv D_rs[K1+1][K1+1][2*K1+2];
    int D_rs_deg[K1+1][K1+1];
    double rho1_rd_hi[MAX_R1];
    double max_rho1;
    int p1_steps;
} Split1Cert;

static double P1_m[MAX_BLK1][D1*D1];
static Iv d1_blk[MAX_BLK1][D1];
static int n1_blk = 0;

static void compute_block_err1(Iv err_out[D1]) {
    for(int i=0;i<D1;i++) err_out[i]=iv_pt(0.0);
    Iv tmp[D1];
    for(int j=0;j<n1_blk;j++){ matvec_pt_iv(D1,P1_m[j],d1_blk[j],tmp); for(int i=0;i<D1;i++) err_out[i]=iv_add(err_out[i],tmp[i]); }
}
static Iv contract_functional_p1_dd(const DDi v[D1], const double y_hi[D1], const double y_lo[D1]) {
    DDi cen = dd_pt(0.0);
    for(int i=0;i<D1;i++) if(v[i].hi!=0.0||v[i].lo!=0.0||v[i].r!=0.0)
        cen = dd_add(cen, dd_mul(v[i], dd_from_hl(y_hi[i], y_lo[i])));
    Iv err = iv_pt(0.0);
    for(int b=0;b<n1_blk;b++){
        for(int k=0;k<D1;k++){
            if(d1_blk[b][k].lo==0.0 && d1_blk[b][k].hi==0.0) continue;
            Iv wk = iv_pt(0.0);
            for(int i=0;i<D1;i++) if(v[i].hi!=0.0||v[i].lo!=0.0)
                wk = iv_add(wk, iv_mul(iv_from_dd(v[i]), iv_pt(P1_m[b][i*D1+k])));
            err = iv_add(err, iv_mul(wk, d1_blk[b][k]));
        }
    }
    return iv_add(iv_from_dd(cen), err);
}

static int step_p1_dd(double y_hi[D1], double y_lo[D1], const Iv err_start[D1], double *Mm, Iv *d_cur,
                      const DDi L1_dd[NSYM1], const Iv L1_iv[NSYM1], DDi h_dd, Iv h_iv,
                      double rho_cap, double *out_rho_hi) {
    Iv Merr[D1], e_k[D1], y0[D1], Yk[D1], Ycen[D1];
    matvec_pt_iv(D1, Mm, err_start, Merr);
    for(int i=0;i<D1;i++){ e_k[i]=iv_add(Merr[i], d_cur[i]); y0[i]=iv_add(iv_from_dd(dd_from_hl(y_hi[i], y_lo[i])), e_k[i]); }
    Tn1 yT[D1], dyT[D1]; Iv rho_iv, sm_iv;
    for(int i=0;i<D1;i++) yT[i]=t1_const(y0[i]);
    rhs1_tn(yT, L1_iv, 0, dyT, &rho_iv, &sm_iv);
    if (!iv_finite_ok(rho_iv) || !iv_finite_ok(sm_iv) || sm_iv.lo <= 0.0 || y0[0].lo <= 0.0 || y0[2].lo <= 0.0 || y0[3].lo <= 0.0 || rho_iv.hi > rho_cap)
        return -4;
    Iv hh = {0.0, h_iv.hi};
    for(int i=0;i<D1;i++){ Iv b=iv_add(y0[i], iv_mul(hh, dyT[i].c[0])); double p=ulp_up(0.25*iv_rad(b)+1e-12); Yk[i]=(Iv){ulp_down(b.lo-p),ulp_up(b.hi+p)}; }
    int enc = 0;
    for(int it=0;it<12;it++){
        for(int i=0;i<D1;i++) yT[i]=t1_const(Yk[i]);
        rhs1_tn(yT, L1_iv, 0, dyT, &rho_iv, &sm_iv);
        if (!iv_finite_ok(dyT[0].c[0]) || !iv_finite_ok(rho_iv) || sm_iv.lo <= 0.0) return -1;
        int ok = 1;
        for(int i=0;i<D1;i++){
            Iv nx = iv_add(y0[i], iv_mul(hh, dyT[i].c[0]));
            if (!iv_subset(nx, Yk[i])) { ok=0; double p=ulp_up(0.5*iv_rad(nx)+1e-12); Yk[i]=iv_hull(Yk[i],(Iv){ulp_down(nx.lo-p),ulp_up(nx.hi+p)}); }
        }
        if (ok) { enc = 1; break; }
    }
    if (!enc) return -1;
    if (rho_iv.hi > rho_cap || Yk[0].lo <= 0.0 || Yk[2].lo <= 0.0 || Yk[3].lo <= 0.0) return -2;

    for(int i=0;i<D1;i++) Ycen[i]=Yk[i];
    for(int it=0;it<6;it++){
        for(int i=0;i<D1;i++) yT[i]=t1_const(Ycen[i]);
        rhs1_tn(yT, L1_iv, 0, dyT, NULL, NULL);
        if (!iv_finite_ok(dyT[0].c[0])) return -1;
        int ok = 1;
        for(int i=0;i<D1;i++){
            Iv yc0 = iv_from_dd(dd_from_hl(y_hi[i], y_lo[i]));
            Iv nx = iv_add(yc0, iv_mul(hh, dyT[i].c[0]));
            if(it==0){ double p=ulp_up(0.15*iv_rad(nx)+1e-13); Ycen[i]=(Iv){ulp_down(nx.lo-p),ulp_up(nx.hi+p)}; ok=0; }
            else if(!iv_subset(nx,Ycen[i])){ ok=0; double p=ulp_up(0.4*iv_rad(nx)+1e-13); Ycen[i]=iv_hull(Ycen[i],(Iv){ulp_down(nx.lo-p),ulp_up(nx.hi+p)}); }
        }
        if (ok) break;
    }

    TnDD ptDD[D1], dptDD[D1];
    for(int i=0;i<D1;i++) ptDD[i]=tdd_const(dd_from_hl(y_hi[i], y_lo[i]));
    for(int k=0;k<TORD1;k++){ rhs1_dd(ptDD, L1_dd, k, dptDD); for(int i=0;i<D1;i++) ptDD[i].c[k+1]=dd_div(dptDD[i].c[k], dd_pt((double)(k+1))); }
    Tn1 remT[D1], dremT[D1];
    for(int i=0;i<D1;i++) remT[i]=t1_const(Ycen[i]);
    for(int k=0;k<TORD1;k++){ rhs1_tn(remT, L1_iv, k, dremT, NULL, NULL); for(int i=0;i<D1;i++) remT[i].c[k+1]=iv_div_safe(dremT[i].c[k], iv_pt((double)(k+1))); }
    rhs1_tn(remT, L1_iv, TORD1, dremT, NULL, NULL);
    Iv h11 = iv_pt(1.0); for(int k=0;k<=TORD1;k++) h11=iv_mul(h11, h_iv);
    double y_hi_new[D1], y_lo_new[D1]; Iv err_cen[D1];
    for(int i=0;i<D1;i++){
        DDi v = ptDD[i].c[TORD1];
        for(int k=TORD1-1;k>=0;k--) v = dd_add(dd_mul(v, h_dd), ptDD[i].c[k]);
        if (!isfinite(v.hi) || v.r > 1e10) return -3;
        y_hi_new[i]=v.hi; y_lo_new[i]=v.lo;
        Iv lag = iv_mul(iv_div_safe(dremT[i].c[TORD1], iv_pt((double)(TORD1+1))), h11);
        if (!iv_finite_ok(lag)) return -3;
        err_cen[i] = (Iv){ulp_down(lag.lo - v.r), ulp_up(lag.hi + v.r)};
    }

    Tn1 ykT[D1], dykT[D1];
    for(int i=0;i<D1;i++) ykT[i]=t1_const(Yk[i]);
    for(int k=0;k<4;k++){ rhs1_tn(ykT,L1_iv,k,dykT,NULL,NULL); for(int i=0;i<D1;i++) ykT[i].c[k+1]=iv_div_safe(dykT[i].c[k],iv_pt((double)(k+1))); }
    static Jac1Struct JSk[5]; eval_jac1_struct_tn(ykT,L1_iv,4,JSk);
    Iv hp[6]; hp[0]=iv_pt(1.0); for(int k=1;k<=5;k++) hp[k]=iv_mul(hp[k-1], h_iv);
    double ones[D1], q1[6][D1]; for(int i=0;i<D1;i++) ones[i]=1.0;
    bound_W1_to_W5_p1(JSk, ones, q1);
    double w5=0; for(int i=0;i<D1;i++) if(q1[5][i]>w5) w5=q1[5][i];
    double h5_w5 = ulp_up(hp[5].hi * w5);
    if (!isfinite(h5_w5) || h5_w5 >= 0.4) return -3;
    double ek_mag[D1], qek[6][D1], b_vec[D1], v_bnd[D1], qv[6][D1], r5_vec[D1];
    for(int i=0;i<D1;i++) ek_mag[i]=iv_mag(e_k[i]);
    bound_W1_to_W5_p1(JSk, ek_mag, qek);
    for(int i=0;i<D1;i++){ double s=ek_mag[i]; for(int m=1;m<=4;m++) s=ulp_up(s+ulp_up(hp[m].hi*qek[m][i])); b_vec[i]=s; v_bnd[i]=ulp_up(s/ulp_down(1.0-h5_w5)+1e-30); }
    for(int it=0;it<4;it++){ bound_W1_to_W5_p1(JSk, v_bnd, qv); for(int i=0;i<D1;i++) v_bnd[i]=ulp_up(ulp_up(b_vec[i]+ulp_up(hp[5].hi*qv[5][i]))*1.01+1e-30); }
    int v_ok=0;
    for(int it=0;it<8;it++){ bound_W1_to_W5_p1(JSk, v_bnd, qv); int ok=1;
        for(int i=0;i<D1;i++){ r5_vec[i]=ulp_up(hp[5].hi*qv[5][i]); double l=ulp_up(b_vec[i]+r5_vec[i]); if(l>v_bnd[i]){ ok=0; v_bnd[i]=ulp_up(l*1.1+1e-28); } }
        if(ok){ v_ok=1; break; } }
    if (!v_ok) return -3;

    Tn1 y0T[D1], dy0T[D1];
    for(int i=0;i<D1;i++) y0T[i]=t1_const(y0[i]);
    for(int k=0;k<3;k++){ rhs1_tn(y0T,L1_iv,k,dy0T,NULL,NULL); for(int i=0;i<D1;i++) y0T[i].c[k+1]=iv_div_safe(dy0T[i].c[k],iv_pt((double)(k+1))); }
    static Jac1Struct JS0[5]; eval_jac1_struct_tn(y0T,L1_iv,3,JS0);
    static double Mm_k[5][D1*D1], Mr_k[5][D1*D1], Tm[D1*D1], Tr[D1*D1], Mnew_m[D1*D1], Mnew_r[D1*D1];
    memcpy(Mm_k[0], Mm, D1*D1*sizeof(double));
    for(int m=1;m<=4;m++){
        apply_jac1_mat_rig(&JS0[0], Mm_k[m-1], (m==1)?NULL:Mr_k[m-1], Mm_k[m], Mr_k[m]);
        for(int j=1;j<=m-1;j++){
            apply_jac1_mat_rig(&JS0[j], Mm_k[m-1-j], (m-1-j==0)?NULL:Mr_k[m-1-j], Tm, Tr);
            for(int idx=0;idx<D1*D1;idx++){
                double s = Mm_k[m][idx] + Tm[idx];
                Mm_k[m][idx] = s;
                Mr_k[m][idx] = ULP_FAC * (Mr_k[m][idx] + Tr[idx] + U_DBL*fabs(s) + ETA_SAFE);
            }
        }
        if(m>=2){
            double sm = 1.0/(double)m, sr = 2.0*U_DBL*sm;
            for(int idx=0;idx<D1*D1;idx++){
                double am=Mm_k[m][idx], ar=Mr_k[m][idx], p=am*sm;
                Mm_k[m][idx]=p; Mr_k[m][idx]=ULP_FAC*(sm*ar + sr*(fabs(am)+ar) + U_DBL*fabs(p) + ETA_SAFE);
            }
        }
    }
    double hm[5], hr[5]; for(int m=1;m<=4;m++){ hm[m]=iv_mid(hp[m]); hr[m]=iv_rad(hp[m]); }
    const double g5=2.0e-15, c5=1.0+6.0e-15;
    for(int idx=0;idx<D1*D1;idx++){
        double sum=Mm_k[0][idx], saa=fabs(sum), srad=0.0;
        for(int m=1;m<=4;m++){ double am=Mm_k[m][idx], ar=Mr_k[m][idx], aam=fabs(am); sum+=hm[m]*am; saa+=hm[m]*aam; srad+=hm[m]*ar+hr[m]*(aam+ar); }
        Mnew_m[idx]=sum; Mnew_r[idx]=ULP_FAC*(g5*saa+c5*srad+ETA_SAFE);
    }
    Iv dk[5][D1], dtmp[D1], d_prop[D1]; memcpy(dk[0], d_cur, D1*sizeof(Iv));
    for(int m=1;m<=4;m++){
        apply_jac1_vec_iv(&JS0[0], dk[m-1], dk[m]);
        for(int j=1;j<=m-1;j++){ apply_jac1_vec_iv(&JS0[j], dk[m-1-j], dtmp); for(int i=0;i<D1;i++) dk[m][i]=iv_add(dk[m][i],dtmp[i]); }
        if(m>=2){ Iv invm=iv_div_safe(iv_pt(1.0),iv_pt((double)m)); for(int i=0;i<D1;i++) dk[m][i]=iv_mul(dk[m][i],invm); }
    }
    for(int i=0;i<D1;i++){ Iv acc=dk[0][i]; for(int m=1;m<=4;m++) acc=iv_add(acc, iv_mul(hp[m], dk[m][i])); d_prop[i]=acc; }
    Iv Mr_es[D1]; matvec_rad_iv(D1, Mnew_r, err_start, Mr_es);
    for(int i=0;i<D1;i++){ Iv tot=iv_add(iv_add(d_prop[i], err_cen[i]), Mr_es[i]); d_cur[i]=(Iv){ulp_down(tot.lo-r5_vec[i]), ulp_up(tot.hi+r5_vec[i])}; }
    memcpy(Mm, Mnew_m, D1*D1*sizeof(double)); memcpy(y_hi, y_hi_new, D1*sizeof(double)); memcpy(y_lo, y_lo_new, D1*sizeof(double));
    if (rho_iv.hi > *out_rho_hi) *out_rho_hi = rho_iv.hi;
    return 1;
}

static int certify_phase1_and_split(const Schedule *sc, double init_noise, Split1Cert *out, char *errbuf, size_t errsz) {
    memset(out, 0, sizeof(*out));
    Iv rho_cap_iv = iv_div_safe(iv_pt((double)sc->rho_cap_num), iv_pt((double)sc->rho_cap_den));
    double rho_cap = rho_cap_iv.lo; /* conservative lower bound on rational cap! */

    DDi c_dd = dd_div(dd_pt((double)sc->c_num), dd_pt((double)sc->c_den));
    DDi mu0_dd = dd_mul(dd_div(dd_pt(3.0), dd_pt(2.0)), c_dd);
    static double y_hi[D1], y_lo[D1];
    memset(y_hi, 0, sizeof(y_hi)); memset(y_lo, 0, sizeof(y_lo));
    for(int i=0;i<D1;i++) d1_blk[0][i] = iv_pt(0.0);
    y_hi[0]=c_dd.hi; y_lo[0]=c_dd.lo; d1_blk[0][0]=(Iv){ulp_down(-c_dd.r - init_noise), ulp_up(c_dd.r + init_noise)};
    y_hi[1]=0.0; d1_blk[0][1]=(Iv){-init_noise, init_noise};
    y_hi[2]=mu0_dd.hi; y_lo[2]=mu0_dd.lo; d1_blk[0][2]=(Iv){ulp_down(-mu0_dd.r - init_noise), ulp_up(mu0_dd.r + init_noise)};
    y_hi[3]=1.0; d1_blk[0][3]=(Iv){-init_noise, init_noise};
    memset(P1_m[0], 0, D1*D1*sizeof(double)); for(int i=0;i<D1;i++) P1_m[0][i*D1+i]=1.0;
    n1_blk = 1;

    const int MINI=4, N_MINI=10;
    static double Mm[D1*D1], M_mac[D1*D1], Q_mini[12][D1*D1], Tm[D1*D1];
    static Iv dm_blk[12][D1];
    Iv err_macro[D1], err_start[D1], d_cur[D1];
    compute_block_err1(err_macro); memcpy(err_start, err_macro, sizeof(err_start));
    memset(Mm, 0, sizeof(Mm)); memset(M_mac, 0, sizeof(M_mac));
    for(int i=0;i<D1;i++){ Mm[i*D1+i]=1.0; M_mac[i*D1+i]=1.0; d_cur[i]=iv_pt(0.0); }
    int mini_st=0, n_mini=0, tot_steps=0;

    for (int r=0; r<sc->R1; r++) {
        const P1RoundSpec *rd = &sc->p1[r];
        DDi L1_dd[NSYM1]; Iv L1_iv[NSYM1];
        for(int s=0;s<NSYM1;s++){ L1_dd[s]=dd_pt(0); L1_iv[s]=iv_pt(0); }
        DDi lp_dd = dd_div(dd_pt((double)rd->lp_num), dd_pt((double)rd->lp_den));
        Iv lp_iv = iv_from_dd(lp_dd);
        for(int i=1;i<=K1;i++){ int s=sym1_idx[i][0]; L1_dd[s]=lp_dd; L1_iv[s]=lp_iv; }
        for(int k=0;k<rd->ncells;k++){
            int s = sym1_idx[rd->ci[k]][rd->cj[k]];
            L1_dd[s] = dd_div(dd_pt((double)rd->wn[k]), dd_pt((double)rd->wd[k]));
            L1_iv[s] = iv_from_dd(L1_dd[s]);
        }
        int nsub = rd->nsub;
        double rd_rho_hi = 0.0;
        /* Exact rational subdivision if a single step needs refinement */
        int mult_sub = 1;
        for (int sb=0; sb<nsub; sb++) {
            int done = 0;
            for (int tries=0; tries<8; tries++) {
                DDi h_dd = dd_div(dd_pt((double)rd->dt_num), dd_pt((double)rd->dt_den * (double)nsub * (double)mult_sub));
                Iv h_iv = iv_from_dd(h_dd);
                int ok_sub = 1;
                double yh_sv[D1], yl_sv[D1], Mm_sv[D1*D1]; Iv dc_sv[D1];
                memcpy(yh_sv, y_hi, sizeof(yh_sv)); memcpy(yl_sv, y_lo, sizeof(yl_sv));
                memcpy(Mm_sv, Mm, sizeof(Mm_sv)); memcpy(dc_sv, d_cur, sizeof(dc_sv));
                double tmp_rho = rd_rho_hi;
                for (int m=0; m<mult_sub; m++) {
                    int rc = step_p1_dd(y_hi, y_lo, err_start, Mm, d_cur, L1_dd, L1_iv, h_dd, h_iv, rho_cap, &tmp_rho);
                    if (rc <= 0) {
                        if (rc == -4) { snprintf(errbuf, errsz, "P1 round %d violated rho_cap=%.6f or positivity", r, rho_cap); return 0; }
                        ok_sub = 0; break;
                    }
                    tot_steps++; mini_st++;
                    if (mini_st == MINI) {
                        matmul_pt_ikj(D1, Mm, M_mac, Tm); add_matmul_pt_err(D1, Mm, M_mac, err_macro, d_cur); memcpy(M_mac, Tm, D1*D1*sizeof(double));
                        for(int q=0;q<n_mini;q++){ matmul_pt_ikj(D1, Mm, Q_mini[q], Tm); add_matmul_pt_err(D1, Mm, Q_mini[q], dm_blk[q], d_cur); memcpy(Q_mini[q], Tm, D1*D1*sizeof(double)); }
                        memset(Q_mini[n_mini],0,D1*D1*sizeof(double)); for(int i=0;i<D1;i++){ Q_mini[n_mini][i*D1+i]=1.0; dm_blk[n_mini][i]=d_cur[i]; }
                        n_mini++; mini_st=0;
                        memset(Mm,0,sizeof(Mm)); for(int i=0;i<D1;i++){ Mm[i*D1+i]=1.0; d_cur[i]=iv_pt(0.0); }
                        if (n_mini == N_MINI) {
                            if (n1_blk >= MAX_BLK1) { snprintf(errbuf, errsz, "P1 MAX_BLK1 exceeded"); return 0; }
                            Iv d_mac[D1], tmp[D1]; for(int i=0;i<D1;i++) d_mac[i]=iv_pt(0.0);
                            for(int q=0;q<n_mini;q++){ matvec_pt_iv(D1,Q_mini[q],dm_blk[q],tmp); for(int i=0;i<D1;i++) d_mac[i]=iv_add(d_mac[i],tmp[i]); }
                            for(int j=0;j<n1_blk;j++){ matmul_pt_ikj(D1,M_mac,P1_m[j],Tm); add_matmul_pt_err(D1,M_mac,P1_m[j],d1_blk[j],d_mac); memcpy(P1_m[j],Tm,D1*D1*sizeof(double)); }
                            memset(P1_m[n1_blk],0,D1*D1*sizeof(double)); for(int i=0;i<D1;i++){ P1_m[n1_blk][i*D1+i]=1.0; d1_blk[n1_blk][i]=d_mac[i]; }
                            n1_blk++; compute_block_err1(err_macro); memcpy(err_start,err_macro,sizeof(err_start));
                            memset(M_mac,0,sizeof(M_mac)); for(int i=0;i<D1;i++) M_mac[i*D1+i]=1.0;
                            n_mini=0;
                        } else {
                            Iv tmp[D1]; matvec_pt_iv(D1,M_mac,err_macro,err_start);
                            for(int q=0;q<n_mini;q++){ matvec_pt_iv(D1,Q_mini[q],dm_blk[q],tmp); for(int i=0;i<D1;i++) err_start[i]=iv_add(err_start[i],tmp[i]); }
                        }
                    }
                }
                if (ok_sub) { rd_rho_hi = tmp_rho; done = 1; break; }
                /* Only restore if mult_sub==1 failed before closing a mini-block; halve step cleanly */
                if (mult_sub > 1) { snprintf(errbuf, errsz, "P1 round %d step failure during sub-refinement", r); return 0; }
                memcpy(y_hi, yh_sv, sizeof(yh_sv)); memcpy(y_lo, yl_sv, sizeof(yl_sv));
                memcpy(Mm, Mm_sv, sizeof(Mm_sv)); memcpy(d_cur, dc_sv, sizeof(dc_sv));
                mult_sub *= 2;
            }
            if (!done) { snprintf(errbuf, errsz, "P1 round %d failed enclosure/rho_cap", r); return 0; }
        }
        out->rho1_rd_hi[r] = rd_rho_hi;
        if (rd_rho_hi > out->max_rho1) out->max_rho1 = rd_rho_hi;
    }

    /* Flush final partial mini/macro block into P1_m so contract_functional_p1_dd sees exact full state! */
    if (mini_st > 0) {
        matmul_pt_ikj(D1, Mm, M_mac, Tm); add_matmul_pt_err(D1, Mm, M_mac, err_macro, d_cur); memcpy(M_mac, Tm, D1*D1*sizeof(double));
        for(int q=0;q<n_mini;q++){ matmul_pt_ikj(D1, Mm, Q_mini[q], Tm); add_matmul_pt_err(D1, Mm, Q_mini[q], dm_blk[q], d_cur); memcpy(Q_mini[q], Tm, D1*D1*sizeof(double)); }
        memset(Q_mini[n_mini],0,D1*D1*sizeof(double)); for(int i=0;i<D1;i++){ Q_mini[n_mini][i*D1+i]=1.0; dm_blk[n_mini][i]=d_cur[i]; }
        n_mini++;
    }
    if (n_mini > 0) {
        if (n1_blk >= MAX_BLK1) { snprintf(errbuf, errsz, "P1 MAX_BLK1 exceeded on flush"); return 0; }
        Iv d_mac[D1], tmp[D1]; for(int i=0;i<D1;i++) d_mac[i]=iv_pt(0.0);
        for(int q=0;q<n_mini;q++){ matvec_pt_iv(D1,Q_mini[q],dm_blk[q],tmp); for(int i=0;i<D1;i++) d_mac[i]=iv_add(d_mac[i],tmp[i]); }
        for(int j=0;j<n1_blk;j++){ matmul_pt_ikj(D1,M_mac,P1_m[j],Tm); add_matmul_pt_err(D1,M_mac,P1_m[j],d1_blk[j],d_mac); memcpy(P1_m[j],Tm,D1*D1*sizeof(double)); }
        memset(P1_m[n1_blk],0,D1*D1*sizeof(double)); for(int i=0;i<D1;i++){ P1_m[n1_blk][i*D1+i]=1.0; d1_blk[n1_blk][i]=d_mac[i]; }
        n1_blk++; compute_block_err1(err_macro);
    }

    Iv y_end[D1];
    for(int i=0;i<D1;i++) y_end[i] = iv_add(iv_from_dd(dd_from_hl(y_hi[i], y_lo[i])), err_macro[i]);
    if (y_end[0].lo <= 0.0 || y_end[1].lo <= 0.0 || y_end[2].lo <= 0.0 || y_end[3].lo <= 0.0) {
        snprintf(errbuf, errsz, "P1 end state non-positive"); return 0;
    }
    out->m3 = y_end[0]; out->m2 = y_end[1]; out->mu1 = y_end[2]; out->E1 = y_end[3];
    out->pA = iv_div_safe(iv_pt(1.0), iv_add(iv_pt(1.0), iv_mul(iv_pt(1.5), iv_div_safe(out->m3, out->m2))));
    out->pB = iv_sub(iv_pt(1.0), out->pA);
    out->p1_steps = tot_steps;

    /* Exact Linear-Contraction Split #1 coefficients */
    for(int m=0;m<=2*K1-1;m++){
        DDi v[D1]; for(int i=0;i<D1;i++) v[i]=dd_pt(0);
        for(int s=0;s<NSYM1;s++){ int i=s1_i[s],j=s1_j[s]; if(i+j==m+1) v[4+s]=dd_scale((double)(s1_mult[s]*(i+j)), s1_invW_dd[s]); }
        out->C_P1[m] = contract_functional_p1_dd(v, y_hi, y_lo);
    }
    for(int m=0;m<=2*K1-2;m++){
        DDi vs[D1], vo[D1]; for(int i=0;i<D1;i++){ vs[i]=dd_pt(0); vo[i]=dd_pt(0); }
        for(int s=0;s<NSYM1;s++){ int i=s1_i[s],j=s1_j[s]; if(i+j==m+2){
            vs[4+s]=dd_scale((double)(s1_mult[s]*(i*(i-1)+j*(j-1))), s1_invW_dd[s]);
            vo[4+s]=dd_scale((double)(s1_mult[s]*2*i*j), s1_invW_dd[s]); } }
        out->C_P2s[m] = contract_functional_p1_dd(vs, y_hi, y_lo);
        out->C_P2o[m] = contract_functional_p1_dd(vo, y_hi, y_lo);
    }
    for(int r=0;r<=K1;r++) for(int t=0;t<=K1;t++){
        out->D_rs_deg[r][t] = 2*K1 - r - t;
        for(int m=0;m<=2*K1-r-t;m++){
            DDi vd[D1]; for(int i=0;i<D1;i++) vd[i]=dd_pt(0);
            int nz = 0;
            for(int i=r;i<=K1;i++){
                int j = r + t + m - i;
                if(j < t || j > K1) continue;
                int s = sym1_idx[i][j];
                vd[4+s] = dd_add(vd[4+s], dd_scale(binom[i][r]*binom[j][t], s1_invW_dd[s])); nz = 1;
            }
            out->D_rs[r][t][m] = nz ? contract_functional_p1_dd(vd, y_hi, y_lo) : iv_pt(0.0);
        }
    }

    /* Check exact Phase 1 total-literal conservation at Split #1: 2*m2 + 3*m3 == 2*mu1*E1 + sum_m C_P1[m]! */
    Iv sm_cl = iv_add(iv_scale(2.0, out->m2), iv_scale(3.0, out->m3));
    Iv sm_deg = iv_scale(2.0, iv_mul(out->mu1, out->E1));
    for(int m=0;m<=2*K1-1;m++) sm_deg = iv_add(sm_deg, out->C_P1[m]);
    out->cons_diff = iv_sub(sm_cl, sm_deg);
    if (out->cons_diff.lo > 0.0 || out->cons_diff.hi < 0.0) {
        snprintf(errbuf, errsz, "Split #1 conservation violated: [%.3e, %.3e]", out->cons_diff.lo, out->cons_diff.hi); return 0;
    }
    return 1;
}

/* =========================================================================
 * 8. PHASE 2 ENGINE (Desingularized tau-time Exact Free-Exterior Collapse)
 * ========================================================================= */
static Iv S_mu1, S_E1, S_pmu1[24];
static Iv C_P1[2*K1+2], C_P2s[2*K1+2], C_P2o[2*K1+2], D_rs[K1+1][K1+1][2*K1+2];
static int D_rs_deg[K1+1][K1+1];

static void load_split1_to_p2(const Split1Cert *sp) {
    S_mu1 = sp->mu1; S_E1 = sp->E1;
    S_pmu1[0] = iv_pt(1.0);
    for(int i=1;i<24;i++) S_pmu1[i] = iv_mul(S_pmu1[i-1], S_mu1);
    memcpy(C_P1, sp->C_P1, sizeof(C_P1));
    memcpy(C_P2s, sp->C_P2s, sizeof(C_P2s));
    memcpy(C_P2o, sp->C_P2o, sizeof(C_P2o));
    memcpy(D_rs, sp->D_rs, sizeof(D_rs));
    memcpy(D_rs_deg, sp->D_rs_deg, sizeof(D_rs_deg));
}

static void eval_nf_tn(int s, int deg, const Tn2 pwA[KA+2], const Tn2 pwB[KB+2],
                       const Tn2 pw0[2*K1+2], const Tn2 *e0_E1,
                       Tn2 *nf, Tn2 *dn_wA, Tn2 *dn_wB, Tn2 *dn_w0) {
    int aA=s2_aA[s], bA=s2_bA[s], aB=s2_aB[s], bB=s2_bB[s];
    int dA=aA+bA, dB=aB+bB, r=aA+aB, t=bA+bB;
    Iv cp = iv_mul(S_pmu1[dA+dB], s2_invf[s]);
    Tn2 wAB = t2_mul(pwA[dA], pwB[dB], deg);
    Tn2 p_term = t2_scale_iv(cp, t2_mul(*e0_E1, wAB, deg), deg);
    int dg = D_rs_deg[r][t];
    Tn2 poly = t2_const(iv_pt(0.0));
    for(int m=0; m<=dg; m++) poly = t2_add(poly, t2_scale_iv(D_rs[r][t][m], pw0[m], deg), deg);
    Tn2 d_term = t2_scale_iv(s2_binom_prod[s], t2_mul(wAB, poly, deg), deg);
    *nf = t2_add(p_term, d_term, deg);
    if (!dn_wA) return;
    if (dA > 0) {
        Tn2 wAm1B = t2_mul(pwA[dA-1], pwB[dB], deg);
        Tn2 dpA = t2_scale((double)dA, t2_scale_iv(cp, t2_mul(*e0_E1, wAm1B, deg), deg), deg);
        Tn2 ddA = t2_scale((double)dA, t2_scale_iv(s2_binom_prod[s], t2_mul(wAm1B, poly, deg), deg), deg);
        *dn_wA = t2_add(dpA, ddA, deg);
    } else *dn_wA = t2_const(iv_pt(0));
    if (dB > 0) {
        Tn2 wABm1 = t2_mul(pwA[dA], pwB[dB-1], deg);
        Tn2 dpB = t2_scale((double)dB, t2_scale_iv(cp, t2_mul(*e0_E1, wABm1, deg), deg), deg);
        Tn2 ddB = t2_scale((double)dB, t2_scale_iv(s2_binom_prod[s], t2_mul(wABm1, poly, deg), deg), deg);
        *dn_wB = t2_add(dpB, ddB, deg);
    } else *dn_wB = t2_const(iv_pt(0));
    Tn2 dpoly = t2_const(iv_pt(0));
    for(int m=1; m<=dg; m++) dpoly = t2_add(dpoly, t2_scale_iv(iv_scale((double)m, D_rs[r][t][m]), pw0[m-1], deg), deg);
    *dn_w0 = t2_add(t2_scale_iv(iv_scale(2.0, S_mu1), p_term, deg),
                    t2_scale_iv(s2_binom_prod[s], t2_mul(wAB, dpoly, deg), deg), deg);
}

static void rhs2_tau_tn(const Tn2 y[D2], const Iv L2_iv[NSYM2], const uint8_t pol2[NSYM2], int deg,
                        Tn2 dy[D2], Iv out_M[4], Iv out_sAB[2], Iv *out_p2B) {
    Tn2 m3B=y[0], wA=y[1], wB=y[2], w0=y[3];
    Tn2 z = t2_add(t2_add(wA, wB, deg), w0, deg);
    Tn2 pz[2*K1+2], pw0[2*K1+2], pwA[KA+2], pwB[KB+2];
    pz[0]=pw0[0]=pwA[0]=pwB[0]=t2_const(iv_pt(1.0));
    for(int i=1;i<=2*K1;i++){ pz[i]=t2_mul(pz[i-1],z,deg); pw0[i]=t2_mul(pw0[i-1],w0,deg); }
    for(int i=1;i<=KA+1;i++) pwA[i]=t2_mul(pwA[i-1],wA,deg);
    for(int i=1;i<=KB+1;i++) pwB[i]=t2_mul(pwB[i-1],wB,deg);

    Tn2 one = t2_const(iv_pt(1.0));
    Iv neg2mu = iv_scale(-2.0, S_mu1);
    Tn2 E = t2_scale_iv(S_E1, t2_exp(t2_scale_iv(neg2mu, t2_sub(one, z, deg), deg), deg), deg);
    Tn2 e0_E1 = t2_scale_iv(S_E1, t2_exp(t2_scale_iv(neg2mu, t2_sub(one, w0, deg), deg), deg), deg);
    Tn2 P1=t2_const(iv_pt(0)), P2s=t2_const(iv_pt(0)), P2o=t2_const(iv_pt(0));
    for(int m=0;m<=2*K1-1;m++) P1=t2_add(P1, t2_scale_iv(C_P1[m], pz[m], deg), deg);
    for(int m=0;m<=2*K1-2;m++){
        P2s=t2_add(P2s, t2_scale_iv(C_P2s[m], pz[m], deg), deg);
        P2o=t2_add(P2o, t2_scale_iv(C_P2o[m], pz[m], deg), deg);
    }
    Tn2 t2muE = t2_scale_iv(iv_scale(2.0, S_mu1), E, deg);
    Tn2 t2mu2E = t2_scale_iv(iv_scale(2.0, S_pmu1[2]), E, deg);
    Tn2 f1 = t2_add(t2muE, P1, deg), f2s = t2_add(t2mu2E, P2s, deg), f2o = t2_add(t2mu2E, P2o, deg);
    Tn2 wA2 = pwA[2], wB2 = pwB[2], wAwB = t2_mul(wA, wB, deg);
    Tn2 x[13];
    x[0]=m3B; x[1]=t2_mul(wA,f1,deg); x[2]=t2_mul(wB,f1,deg);
    x[3]=t2_mul(wA2,f2s,deg); x[4]=t2_mul(wA2,f2o,deg);
    x[5]=t2_mul(wAwB,f2s,deg); x[6]=t2_mul(wAwB,f2o,deg);
    x[7]=t2_mul(wB2,f2s,deg); x[8]=t2_mul(wB2,f2o,deg);
    x[9]=x[10]=x[11]=x[12]=t2_const(iv_pt(0));
    Tn2 nfc[NSYM2];
    for(int s=0;s<NSYM2;s++){
        int aA=s2_aA[s],bA=s2_bA[s],aB=s2_aB[s],bB=s2_bB[s],mult=s2_mult[s];
        Tn2 del = t2_scale_iv(s2_invW[s], y[4+s], deg);
        Tn2 dm = (mult==2) ? t2_scale(2.0, del, deg) : del;
        if(aA+bA) x[1]=t2_add(x[1], t2_scale((double)(aA+bA), dm, deg), deg);
        if(aB+bB) x[2]=t2_add(x[2], t2_scale((double)(aB+bB), dm, deg), deg);
        int c3=aA*(aA-1)+bA*(bA-1), c4=2*aA*bA, c5=aA*aB+bA*bB, c6=aA*bB+bA*aB, c7=aB*(aB-1)+bB*(bB-1), c8=2*aB*bB;
        if(c3) x[3]=t2_add(x[3], t2_scale((double)c3, dm, deg), deg);
        if(c4) x[4]=t2_add(x[4], t2_scale((double)c4, dm, deg), deg);
        if(c5) x[5]=t2_add(x[5], t2_scale((double)c5, dm, deg), deg);
        if(c6) x[6]=t2_add(x[6], t2_scale((double)c6, dm, deg), deg);
        if(c7) x[7]=t2_add(x[7], t2_scale((double)c7, dm, deg), deg);
        if(c8) x[8]=t2_add(x[8], t2_scale((double)c8, dm, deg), deg);
        if(L2_iv[s].hi > 0.0){
            eval_nf_tn(s, deg, pwA, pwB, pw0, &e0_E1, &nfc[s], NULL, NULL, NULL);
            Tn2 lv = t2_scale_iv(iv_scale((double)mult, L2_iv[s]), t2_add(nfc[s], del, deg), deg);
            if(pol2[s]){
                if(aA) x[9]=t2_add(x[9], t2_scale((double)aA, lv, deg), deg);
                if(bA) x[10]=t2_add(x[10], t2_scale((double)bA, lv, deg), deg);
                if(aB) x[11]=t2_add(x[11], t2_scale((double)aB, lv, deg), deg);
                if(bB) x[12]=t2_add(x[12], t2_scale((double)bB, lv, deg), deg);
            } else {
                if(bA) x[9]=t2_add(x[9], t2_scale((double)bA, lv, deg), deg);
                if(aA) x[10]=t2_add(x[10], t2_scale((double)aA, lv, deg), deg);
                if(bB) x[11]=t2_add(x[11], t2_scale((double)bB, lv, deg), deg);
                if(aB) x[12]=t2_add(x[12], t2_scale((double)aB, lv, deg), deg);
            }
        }
    }
    Tn2 sA=x[1], sB=x[2];
    if(out_sAB){ out_sAB[0]=sA.c[0]; out_sAB[1]=sB.c[0]; }
    Tn2 p3B=t2_div(t2_scale(3.0, m3B, deg), sB, deg);
    Tn2 p2B=t2_sub(one, p3B, deg), dpsB=t2_add(one, p3B, deg);
    if(out_p2B) *out_p2B = p2B.c[0];
    Tn2 aAA=t2_div(x[3],sA,deg), bAA=t2_div(x[4],sA,deg), aBA=t2_div(x[5],sA,deg), bBA=t2_div(x[6],sA,deg);
    Tn2 aAB=t2_div(x[5],sB,deg), bAB=t2_div(x[6],sB,deg), aBB=t2_div(x[7],sB,deg), bBB=t2_div(x[8],sB,deg);
    Tn2 M00=bAA, M01=t2_mul(bBA,p2B,deg), M10=bAB, M11=t2_mul(bBB,p2B,deg);
    if(out_M){ out_M[0]=M00.c[0]; out_M[1]=M01.c[0]; out_M[2]=M10.c[0]; out_M[3]=M11.c[0]; }
    Tn2 oM00=t2_sub(one,M00,deg), oM11=t2_sub(one,M11,deg);
    Tn2 det=t2_sub(t2_mul(oM00,oM11,deg), t2_mul(M01,M10,deg), deg);
    Tn2 uA=x[10], uB=t2_mul(x[12],p2B,deg);
    Tn2 fA=t2_add(t2_mul(uA,oM11,deg), t2_mul(uB,M10,deg), deg);
    Tn2 fB=t2_add(t2_mul(uA,M01,deg), t2_mul(uB,oM00,deg), deg);
    Tn2 DA=t2_add(t2_mul(det,x[9],deg), t2_add(t2_mul(fA,aAA,deg), t2_mul(fB,aAB,deg), deg), deg);
    Tn2 DB=t2_mul(t2_add(t2_mul(det,x[11],deg), t2_add(t2_mul(fA,aBA,deg), t2_mul(fB,aBB,deg), deg), deg), dpsB, deg);
    Tn2 rA=t2_div(DA,sA,deg), rB=t2_div(DB,sB,deg), gA=t2_div(fA,sA,deg), gB=t2_div(fB,sB,deg);
    if(!dy) return;
    Tn2 tB=t2_add(t2_mul(det,t2_add(x[11],x[12],deg),deg), t2_add(t2_mul(fA,t2_add(aBA,bBA,deg),deg), t2_mul(fB,t2_add(aBB,bBB,deg),deg), deg), deg);
    dy[0]=t2_scale(-1.0, t2_mul(tB, p3B, deg), deg);
    dy[1]=t2_neg(t2_mul(t2_add(rA, gA, deg), wA, deg), deg);
    dy[2]=t2_neg(t2_mul(t2_add(rB, gB, deg), wB, deg), deg);
    dy[3]=t2_add(t2_mul(rA, wA, deg), t2_mul(rB, wB, deg), deg);
    for(int s=0;s<NSYM2;s++){
        int aA=s2_aA[s],bA=s2_bA[s],aB=s2_aB[s],bB=s2_bB[s];
        Tn2 u=y[4+s], flA=t2_scale((double)(aA+bA),u,deg);
        if(s2_saA[s]>=0) flA=t2_sub(flA, t2_scale_iv(s2_raA[s], y[4+s2_saA[s]], deg), deg);
        if(s2_sbA[s]>=0) flA=t2_sub(flA, t2_scale_iv(s2_rbA[s], y[4+s2_sbA[s]], deg), deg);
        Tn2 flB=t2_scale((double)(aB+bB),u,deg);
        if(s2_saB[s]>=0) flB=t2_sub(flB, t2_scale_iv(s2_raB[s], y[4+s2_saB[s]], deg), deg);
        if(s2_sbB[s]>=0) flB=t2_sub(flB, t2_scale_iv(s2_rbB[s], y[4+s2_sbB[s]], deg), deg);
        Tn2 kill=t2_add(t2_scale((double)(aA+bA),gA,deg), t2_scale((double)(aB+bB),gB,deg), deg);
        if(L2_iv[s].hi>0.0) kill=t2_add(kill, t2_scale_iv(L2_iv[s], det, deg), deg);
        Tn2 res=t2_sub(t2_sub(t2_neg(t2_mul(rA,flA,deg),deg), t2_mul(rB,flB,deg), deg), t2_mul(kill, u, deg), deg);
        if(L2_iv[s].hi>0.0) res=t2_sub(res, t2_scale_iv(iv_scale(s2_W[s], L2_iv[s]), t2_mul(det, nfc[s], deg), deg), deg);
        dy[4+s]=res;
    }
}

typedef struct {
    double Gm[9][D2], Gr[9][D2];
    double dm[NSYM2], dr[NSYM2];
    double caAm[NSYM2], caAr[NSYM2], cbAm[NSYM2], cbAr[NSYM2];
    double caBm[NSYM2], caBr[NSYM2], cbBm[NSYM2], cbBr[NSYM2];
    double cwAm[NSYM2], cwAr[NSYM2], cwBm[NSYM2], cwBr[NSYM2], cw0m[NSYM2], cw0r[NSYM2];
    double urAm[NSYM2], urAr[NSYM2], urBm[NSYM2], urBr[NSYM2];
    double ugAm[NSYM2], ugAr[NSYM2], ugBm[NSYM2], ugBr[NSYM2];
    double udt_m[NSYM2], udt_r[NSYM2];
} Jac2Struct;

/* Thread-safe (zero statics!) so JSk and JS0 can evaluate in parallel! */
static void eval_jac2_struct_tn(const Tn2 y[D2], const Iv L2_iv[NSYM2], const uint8_t pol2[NSYM2],
                                int deg, Jac2Struct JS[5]) {
    Tn2 m3B=y[0], wA=y[1], wB=y[2], w0=y[3];
    Tn2 z=t2_add(t2_add(wA,wB,deg),w0,deg);
    Tn2 pz[2*K1+2], pw0[2*K1+2], pwA[KA+2], pwB[KB+2];
    pz[0]=pw0[0]=pwA[0]=pwB[0]=t2_const(iv_pt(1.0));
    for(int i=1;i<=2*K1;i++){ pz[i]=t2_mul(pz[i-1],z,deg); pw0[i]=t2_mul(pw0[i-1],w0,deg); }
    for(int i=1;i<=KA+1;i++) pwA[i]=t2_mul(pwA[i-1],wA,deg);
    for(int i=1;i<=KB+1;i++) pwB[i]=t2_mul(pwB[i-1],wB,deg);
    Tn2 one=t2_const(iv_pt(1.0));
    Iv neg2mu=iv_scale(-2.0,S_mu1), pos2mu=iv_scale(2.0,S_mu1);
    Tn2 E=t2_scale_iv(S_E1, t2_exp(t2_scale_iv(neg2mu, t2_sub(one,z,deg), deg), deg), deg);
    Tn2 e0_E1=t2_scale_iv(S_E1, t2_exp(t2_scale_iv(neg2mu, t2_sub(one,w0,deg), deg), deg), deg);
    Tn2 dE_dz=t2_scale_iv(pos2mu, E, deg);
    Tn2 P1=t2_const(iv_pt(0)), dP1=t2_const(iv_pt(0));
    Tn2 P2s=t2_const(iv_pt(0)), dP2s=t2_const(iv_pt(0)), P2o=t2_const(iv_pt(0)), dP2o=t2_const(iv_pt(0));
    for(int m=0;m<=2*K1-1;m++){
        P1=t2_add(P1, t2_scale_iv(C_P1[m], pz[m], deg), deg);
        if(m>=1) dP1=t2_add(dP1, t2_scale_iv(iv_scale((double)m, C_P1[m]), pz[m-1], deg), deg);
    }
    for(int m=0;m<=2*K1-2;m++){
        P2s=t2_add(P2s, t2_scale_iv(C_P2s[m], pz[m], deg), deg);
        P2o=t2_add(P2o, t2_scale_iv(C_P2o[m], pz[m], deg), deg);
        if(m>=1){
            dP2s=t2_add(dP2s, t2_scale_iv(iv_scale((double)m, C_P2s[m]), pz[m-1], deg), deg);
            dP2o=t2_add(dP2o, t2_scale_iv(iv_scale((double)m, C_P2o[m]), pz[m-1], deg), deg);
        }
    }
    Tn2 t2muE=t2_scale_iv(pos2mu,E,deg), dt2muE=t2_scale_iv(pos2mu,dE_dz,deg);
    Tn2 t2mu2E=t2_scale_iv(iv_scale(2.0,S_pmu1[2]),E,deg), dt2mu2E=t2_scale_iv(iv_scale(2.0,S_pmu1[2]),dE_dz,deg);
    Tn2 F1=t2_add(t2muE,P1,deg), dF1=t2_add(dt2muE,dP1,deg);
    Tn2 F2s=t2_add(t2mu2E,P2s,deg), dF2s=t2_add(dt2mu2E,dP2s,deg);
    Tn2 F2o=t2_add(t2mu2E,P2o,deg), dF2o=t2_add(dt2mu2E,dP2o,deg);
    Tn2 wA2=pwA[2], wB2=pwB[2], wAwB=t2_mul(wA,wB,deg);
    Tn2 x[13], dx_dw[13][3];
    for(int m=0;m<13;m++) for(int k=0;k<3;k++) dx_dw[m][k]=t2_const(iv_pt(0));
    x[0]=m3B;
    x[1]=t2_mul(wA,F1,deg); dx_dw[1][2]=t2_mul(wA,dF1,deg); dx_dw[1][1]=dx_dw[1][2]; dx_dw[1][0]=t2_add(F1,dx_dw[1][2],deg);
    x[2]=t2_mul(wB,F1,deg); dx_dw[2][2]=t2_mul(wB,dF1,deg); dx_dw[2][0]=dx_dw[2][2]; dx_dw[2][1]=t2_add(F1,dx_dw[2][2],deg);
    x[3]=t2_mul(wA2,F2s,deg); dx_dw[3][2]=t2_mul(wA2,dF2s,deg); dx_dw[3][1]=dx_dw[3][2]; dx_dw[3][0]=t2_add(t2_scale(2.0,t2_mul(wA,F2s,deg),deg),dx_dw[3][2],deg);
    x[4]=t2_mul(wA2,F2o,deg); dx_dw[4][2]=t2_mul(wA2,dF2o,deg); dx_dw[4][1]=dx_dw[4][2]; dx_dw[4][0]=t2_add(t2_scale(2.0,t2_mul(wA,F2o,deg),deg),dx_dw[4][2],deg);
    x[5]=t2_mul(wAwB,F2s,deg); dx_dw[5][2]=t2_mul(wAwB,dF2s,deg); dx_dw[5][0]=t2_add(t2_mul(wB,F2s,deg),dx_dw[5][2],deg); dx_dw[5][1]=t2_add(t2_mul(wA,F2s,deg),dx_dw[5][2],deg);
    x[6]=t2_mul(wAwB,F2o,deg); dx_dw[6][2]=t2_mul(wAwB,dF2o,deg); dx_dw[6][0]=t2_add(t2_mul(wB,F2o,deg),dx_dw[6][2],deg); dx_dw[6][1]=t2_add(t2_mul(wA,F2o,deg),dx_dw[6][2],deg);
    x[7]=t2_mul(wB2,F2s,deg); dx_dw[7][2]=t2_mul(wB2,dF2s,deg); dx_dw[7][0]=dx_dw[7][2]; dx_dw[7][1]=t2_add(t2_scale(2.0,t2_mul(wB,F2s,deg),deg),dx_dw[7][2],deg);
    x[8]=t2_mul(wB2,F2o,deg); dx_dw[8][2]=t2_mul(wB2,dF2o,deg); dx_dw[8][0]=dx_dw[8][2]; dx_dw[8][1]=t2_add(t2_scale(2.0,t2_mul(wB,F2o,deg),deg),dx_dw[8][2],deg);
    x[9]=x[10]=x[11]=x[12]=t2_const(iv_pt(0));

    Tn2 nf_c[NSYM2], dnf_wA[NSYM2], dnf_wB[NSYM2], dnf_w0[NSYM2];
    for(int s=0;s<NSYM2;s++){
        int aA=s2_aA[s],bA=s2_bA[s],aB=s2_aB[s],bB=s2_bB[s],mult=s2_mult[s];
        Tn2 del=t2_scale_iv(s2_invW[s], y[4+s], deg);
        Tn2 dm=(mult==2)?t2_scale(2.0,del,deg):del;
        if(aA+bA) x[1]=t2_add(x[1], t2_scale((double)(aA+bA),dm,deg), deg);
        if(aB+bB) x[2]=t2_add(x[2], t2_scale((double)(aB+bB),dm,deg), deg);
        int c3=aA*(aA-1)+bA*(bA-1), c4=2*aA*bA, c5=aA*aB+bA*bB, c6=aA*bB+bA*aB, c7=aB*(aB-1)+bB*(bB-1), c8=2*aB*bB;
        if(c3) x[3]=t2_add(x[3], t2_scale((double)c3,dm,deg), deg);
        if(c4) x[4]=t2_add(x[4], t2_scale((double)c4,dm,deg), deg);
        if(c5) x[5]=t2_add(x[5], t2_scale((double)c5,dm,deg), deg);
        if(c6) x[6]=t2_add(x[6], t2_scale((double)c6,dm,deg), deg);
        if(c7) x[7]=t2_add(x[7], t2_scale((double)c7,dm,deg), deg);
        if(c8) x[8]=t2_add(x[8], t2_scale((double)c8,dm,deg), deg);
        if(L2_iv[s].hi > 0.0){
            eval_nf_tn(s, deg, pwA, pwB, pw0, &e0_E1, &nf_c[s], &dnf_wA[s], &dnf_wB[s], &dnf_w0[s]);
            Iv ml = iv_scale((double)mult, L2_iv[s]);
            Tn2 lv = t2_scale_iv(ml, t2_add(nf_c[s], del, deg), deg);
            double ca=pol2[s]?aA:bA, cb=pol2[s]?bA:aA, cB1=pol2[s]?aB:bB, cB2=pol2[s]?bB:aB;
            if(ca!=0){ Iv mca=iv_scale(ca,ml); x[9]=t2_add(x[9],t2_scale(ca,lv,deg),deg);
                dx_dw[9][0]=t2_add(dx_dw[9][0],t2_scale_iv(mca,dnf_wA[s],deg),deg);
                dx_dw[9][1]=t2_add(dx_dw[9][1],t2_scale_iv(mca,dnf_wB[s],deg),deg);
                dx_dw[9][2]=t2_add(dx_dw[9][2],t2_scale_iv(mca,dnf_w0[s],deg),deg); }
            if(cb!=0){ Iv mcb=iv_scale(cb,ml); x[10]=t2_add(x[10],t2_scale(cb,lv,deg),deg);
                dx_dw[10][0]=t2_add(dx_dw[10][0],t2_scale_iv(mcb,dnf_wA[s],deg),deg);
                dx_dw[10][1]=t2_add(dx_dw[10][1],t2_scale_iv(mcb,dnf_wB[s],deg),deg);
                dx_dw[10][2]=t2_add(dx_dw[10][2],t2_scale_iv(mcb,dnf_w0[s],deg),deg); }
            if(cB1!=0){ Iv mc1=iv_scale(cB1,ml); x[11]=t2_add(x[11],t2_scale(cB1,lv,deg),deg);
                dx_dw[11][0]=t2_add(dx_dw[11][0],t2_scale_iv(mc1,dnf_wA[s],deg),deg);
                dx_dw[11][1]=t2_add(dx_dw[11][1],t2_scale_iv(mc1,dnf_wB[s],deg),deg);
                dx_dw[11][2]=t2_add(dx_dw[11][2],t2_scale_iv(mc1,dnf_w0[s],deg),deg); }
            if(cB2!=0){ Iv mc2=iv_scale(cB2,ml); x[12]=t2_add(x[12],t2_scale(cB2,lv,deg),deg);
                dx_dw[12][0]=t2_add(dx_dw[12][0],t2_scale_iv(mc2,dnf_wA[s],deg),deg);
                dx_dw[12][1]=t2_add(dx_dw[12][1],t2_scale_iv(mc2,dnf_wB[s],deg),deg);
                dx_dw[12][2]=t2_add(dx_dw[12][2],t2_scale_iv(mc2,dnf_w0[s],deg),deg); }
        }
    }
    Tn2 dS_dx[6][13], val_rA, val_rB, val_gA, val_gB, val_det;
    for(int k=0;k<13;k++){
        DTn2 dx[13]; for(int p=0;p<13;p++){ dx[p].v=x[p]; dx[p].d=t2_const(iv_pt(p==k?1.0:0.0)); }
        DTn2 d_one=dt2_c(one,deg), sA=dx[1], sB=dx[2];
        DTn2 p3B=dt2_div(dt2_scale(3.0,dx[0],deg),sB,deg);
        DTn2 p2B=dt2_sub(d_one,p3B,deg), dpsB=dt2_add(d_one,p3B,deg);
        DTn2 aAA=dt2_div(dx[3],sA,deg), bAA=dt2_div(dx[4],sA,deg), aBA=dt2_div(dx[5],sA,deg), bBA=dt2_div(dx[6],sA,deg);
        DTn2 aAB=dt2_div(dx[5],sB,deg), bAB=dt2_div(dx[6],sB,deg), aBB=dt2_div(dx[7],sB,deg), bBB=dt2_div(dx[8],sB,deg);
        DTn2 M00=bAA, M01=dt2_mul(bBA,p2B,deg), M10=bAB, M11=dt2_mul(bBB,p2B,deg);
        DTn2 oM00=dt2_sub(d_one,M00,deg), oM11=dt2_sub(d_one,M11,deg);
        DTn2 det=dt2_sub(dt2_mul(oM00,oM11,deg), dt2_mul(M01,M10,deg), deg);
        DTn2 uA=dx[10], uB=dt2_mul(dx[12],p2B,deg);
        DTn2 fA=dt2_add(dt2_mul(uA,oM11,deg), dt2_mul(uB,M10,deg), deg);
        DTn2 fB=dt2_add(dt2_mul(uA,M01,deg), dt2_mul(uB,oM00,deg), deg);
        DTn2 DA=dt2_add(dt2_mul(det,dx[9],deg), dt2_add(dt2_mul(fA,aAA,deg), dt2_mul(fB,aAB,deg), deg), deg);
        DTn2 DB=dt2_mul(dt2_add(dt2_mul(det,dx[11],deg), dt2_add(dt2_mul(fA,aBA,deg), dt2_mul(fB,aBB,deg), deg), deg), dpsB, deg);
        DTn2 rA=dt2_div(DA,sA,deg), rB=dt2_div(DB,sB,deg), gA=dt2_div(fA,sA,deg), gB=dt2_div(fB,sB,deg);
        DTn2 tB=dt2_add(dt2_mul(det,dt2_add(dx[11],dx[12],deg),deg), dt2_add(dt2_mul(fA,dt2_add(aBA,bBA,deg),deg), dt2_mul(fB,dt2_add(aBB,bBB,deg),deg), deg), deg);
        DTn2 dm3B=dt2_scale(-1.0, dt2_mul(tB,p3B,deg), deg);
        dS_dx[0][k]=dm3B.d; dS_dx[1][k]=rA.d; dS_dx[2][k]=rB.d; dS_dx[3][k]=gA.d; dS_dx[4][k]=gB.d; dS_dx[5][k]=det.d;
        if(k==0){ val_rA=rA.v; val_rB=rB.v; val_gA=gA.v; val_gB=gB.v; val_det=det.v; }
    }
    Tn2 grad[6][D2];
    for(int f=0;f<6;f++){
        grad[f][0]=dS_dx[f][0];
        for(int k=0;k<3;k++){
            Tn2 acc=t2_const(iv_pt(0));
            for(int m=1;m<13;m++) acc=t2_add(acc, t2_mul(dS_dx[f][m], dx_dw[m][k], deg), deg);
            grad[f][1+k]=acc;
        }
        for(int s=0;s<NSYM2;s++){
            int aA=s2_aA[s],bA=s2_bA[s],aB=s2_aB[s],bB=s2_bB[s],mult=s2_mult[s];
            Tn2 acc=t2_const(iv_pt(0));
            if(aA+bA) acc=t2_add(acc, t2_scale((double)(mult*(aA+bA)), dS_dx[f][1], deg), deg);
            if(aB+bB) acc=t2_add(acc, t2_scale((double)(mult*(aB+bB)), dS_dx[f][2], deg), deg);
            int c3=aA*(aA-1)+bA*(bA-1), c4=2*aA*bA, c5=aA*aB+bA*bB, c6=aA*bB+bA*aB, c7=aB*(aB-1)+bB*(bB-1), c8=2*aB*bB;
            if(c3) acc=t2_add(acc, t2_scale((double)(mult*c3), dS_dx[f][3], deg), deg);
            if(c4) acc=t2_add(acc, t2_scale((double)(mult*c4), dS_dx[f][4], deg), deg);
            if(c5) acc=t2_add(acc, t2_scale((double)(mult*c5), dS_dx[f][5], deg), deg);
            if(c6) acc=t2_add(acc, t2_scale((double)(mult*c6), dS_dx[f][6], deg), deg);
            if(c7) acc=t2_add(acc, t2_scale((double)(mult*c7), dS_dx[f][7], deg), deg);
            if(c8) acc=t2_add(acc, t2_scale((double)(mult*c8), dS_dx[f][8], deg), deg);
            if(L2_iv[s].hi > 0.0){
                Iv ml=iv_scale((double)mult, L2_iv[s]);
                double ca=pol2[s]?aA:bA, cb=pol2[s]?bA:aA, cB1=pol2[s]?aB:bB, cB2=pol2[s]?bB:aB;
                if(ca!=0) acc=t2_add(acc, t2_scale_iv(iv_scale(ca,ml), dS_dx[f][9], deg), deg);
                if(cb!=0) acc=t2_add(acc, t2_scale_iv(iv_scale(cb,ml), dS_dx[f][10], deg), deg);
                if(cB1!=0) acc=t2_add(acc, t2_scale_iv(iv_scale(cB1,ml), dS_dx[f][11], deg), deg);
                if(cB2!=0) acc=t2_add(acc, t2_scale_iv(iv_scale(cB2,ml), dS_dx[f][12], deg), deg);
            }
            grad[f][4+s]=t2_scale_iv(s2_invW[s], acc, deg);
        }
    }
    Tn2 rApgA=t2_add(val_rA,val_gA,deg), rBpgB=t2_add(val_rB,val_gB,deg);
    for(int c=0;c<D2;c++){
        Tn2 j0=grad[0][c];
        Tn2 j1=t2_neg(t2_mul(t2_add(grad[1][c],grad[3][c],deg),wA,deg),deg); if(c==1) j1=t2_sub(j1,rApgA,deg);
        Tn2 j2=t2_neg(t2_mul(t2_add(grad[2][c],grad[4][c],deg),wB,deg),deg); if(c==2) j2=t2_sub(j2,rBpgB,deg);
        Tn2 j3=t2_add(t2_mul(grad[1][c],wA,deg), t2_mul(grad[2][c],wB,deg), deg);
        if(c==1) j3=t2_add(j3,val_rA,deg); if(c==2) j3=t2_add(j3,val_rB,deg);
        for(int m=0;m<=deg;m++){
            set_mr(j0.c[m], &JS[m].Gm[0][c], &JS[m].Gr[0][c]);
            set_mr(j1.c[m], &JS[m].Gm[1][c], &JS[m].Gr[1][c]);
            set_mr(j2.c[m], &JS[m].Gm[2][c], &JS[m].Gr[2][c]);
            set_mr(j3.c[m], &JS[m].Gm[3][c], &JS[m].Gr[3][c]);
            set_mr(grad[1][c].c[m], &JS[m].Gm[4][c], &JS[m].Gr[4][c]);
            set_mr(grad[2][c].c[m], &JS[m].Gm[5][c], &JS[m].Gr[5][c]);
            set_mr(grad[3][c].c[m], &JS[m].Gm[6][c], &JS[m].Gr[6][c]);
            set_mr(grad[4][c].c[m], &JS[m].Gm[7][c], &JS[m].Gr[7][c]);
            set_mr(grad[5][c].c[m], &JS[m].Gm[8][c], &JS[m].Gr[8][c]);
        }
    }
    for(int s=0;s<NSYM2;s++){
        int aA=s2_aA[s],bA=s2_bA[s],aB=s2_aB[s],bB=s2_bB[s];
        Tn2 u=y[4+s];
        Tn2 flA=t2_scale((double)(aA+bA),u,deg);
        if(s2_saA[s]>=0) flA=t2_sub(flA, t2_scale_iv(s2_raA[s], y[4+s2_saA[s]], deg), deg);
        if(s2_sbA[s]>=0) flA=t2_sub(flA, t2_scale_iv(s2_rbA[s], y[4+s2_sbA[s]], deg), deg);
        Tn2 flB=t2_scale((double)(aB+bB),u,deg);
        if(s2_saB[s]>=0) flB=t2_sub(flB, t2_scale_iv(s2_raB[s], y[4+s2_saB[s]], deg), deg);
        if(s2_sbB[s]>=0) flB=t2_sub(flB, t2_scale_iv(s2_rbB[s], y[4+s2_sbB[s]], deg), deg);
        Tn2 diag=t2_neg(t2_add(t2_scale((double)(aA+bA),rApgA,deg), t2_scale((double)(aB+bB),rBpgB,deg), deg), deg);
        if(L2_iv[s].hi>0.0) diag=t2_sub(diag, t2_scale_iv(L2_iv[s], val_det, deg), deg);
        Tn2 caA=(s2_saA[s]>=0)?t2_scale_iv(s2_raA[s],val_rA,deg):t2_const(iv_pt(0));
        Tn2 cbA=(s2_sbA[s]>=0)?t2_scale_iv(s2_rbA[s],val_rA,deg):t2_const(iv_pt(0));
        Tn2 caB=(s2_saB[s]>=0)?t2_scale_iv(s2_raB[s],val_rB,deg):t2_const(iv_pt(0));
        Tn2 cbB=(s2_sbB[s]>=0)?t2_scale_iv(s2_rbB[s],val_rB,deg):t2_const(iv_pt(0));
        Iv mlw = iv_scale(-s2_W[s], L2_iv[s]);
        Tn2 cwA=(L2_iv[s].hi>0.0)?t2_scale_iv(mlw, t2_mul(val_det,dnf_wA[s],deg), deg):t2_const(iv_pt(0));
        Tn2 cwB=(L2_iv[s].hi>0.0)?t2_scale_iv(mlw, t2_mul(val_det,dnf_wB[s],deg), deg):t2_const(iv_pt(0));
        Tn2 cw0=(L2_iv[s].hi>0.0)?t2_scale_iv(mlw, t2_mul(val_det,dnf_w0[s],deg), deg):t2_const(iv_pt(0));
        Tn2 urA=t2_neg(flA,deg), urB=t2_neg(flB,deg);
        Tn2 ugA=t2_scale(-(double)(aA+bA),u,deg), ugB=t2_scale(-(double)(aB+bB),u,deg);
        Tn2 udt=(L2_iv[s].hi>0.0)?t2_scale_iv(iv_neg(L2_iv[s]), t2_add(u, t2_scale(s2_W[s], nf_c[s], deg), deg), deg):t2_const(iv_pt(0));
        for(int m=0;m<=deg;m++){
            set_mr(diag.c[m], &JS[m].dm[s], &JS[m].dr[s]);
            set_mr(caA.c[m], &JS[m].caAm[s], &JS[m].caAr[s]);
            set_mr(cbA.c[m], &JS[m].cbAm[s], &JS[m].cbAr[s]);
            set_mr(caB.c[m], &JS[m].caBm[s], &JS[m].caBr[s]);
            set_mr(cbB.c[m], &JS[m].cbBm[s], &JS[m].cbBr[s]);
            set_mr(cwA.c[m], &JS[m].cwAm[s], &JS[m].cwAr[s]);
            set_mr(cwB.c[m], &JS[m].cwBm[s], &JS[m].cwBr[s]);
            set_mr(cw0.c[m], &JS[m].cw0m[s], &JS[m].cw0r[s]);
            set_mr(urA.c[m], &JS[m].urAm[s], &JS[m].urAr[s]);
            set_mr(urB.c[m], &JS[m].urBm[s], &JS[m].urBr[s]);
            set_mr(ugA.c[m], &JS[m].ugAm[s], &JS[m].ugAr[s]);
            set_mr(ugB.c[m], &JS[m].ugBm[s], &JS[m].ugBr[s]);
            set_mr(udt.c[m], &JS[m].udt_m[s], &JS[m].udt_r[s]);
        }
    }
}

/* Parallel register-clean Sparse + Rank-9 Phase 2 Jacobian apply */
typedef struct {
    const Jac2Struct *JS;
    const double *Xm, *Xr;
    double *Ym, *Yr;
    double (*GXm)[D2], (*GXr)[D2];
} JacApplyArg;

static void jac2_gx_worker(int tid, int nthr, void *vp) {
    JacApplyArg *a = (JacApplyArg*)vp;
    const Jac2Struct *JS = a->JS;
    const double *Xm = a->Xm, *Xr = a->Xr;
    double g=(D2*U_DBL)/(1.0-D2*U_DBL), g_up=ulp_up(g/(1.0-g))*1.02, c_up=ulp_up(1.0+3.0*g_up);
    for (int f = tid; f < 9; f += nthr) {
        double * restrict gxm = a->GXm[f], * restrict gxr = a->GXr[f];
        double saa[D2], srad[D2];
        memset(gxm, 0, D2*sizeof(double)); memset(saa, 0, sizeof(saa)); memset(srad, 0, sizeof(srad));
        if (!Xr) {
            for (int k=0; k<D2; k++) {
                double am=JS->Gm[f][k], ar=JS->Gr[f][k], aam=fabs(am);
                if (am==0.0 && ar==0.0) continue;
                const double * restrict Xmk = Xm + k*D2;
                for (int j=0; j<D2; j++) { double bm=Xmk[j], abm=fabs(bm); gxm[j]+=am*bm; saa[j]+=aam*abm; srad[j]+=ar*abm; }
            }
        } else {
            for (int k=0; k<D2; k++) {
                double am=JS->Gm[f][k], ar=JS->Gr[f][k], aam=fabs(am);
                if (am==0.0 && ar==0.0) continue;
                const double * restrict Xmk=Xm+k*D2, * restrict Xrk=Xr+k*D2;
                for (int j=0; j<D2; j++) { double bm=Xmk[j], br=Xrk[j], abm=fabs(bm); gxm[j]+=am*bm; saa[j]+=aam*abm; srad[j]+=aam*br+ar*(abm+br); }
            }
        }
        for (int j=0; j<D2; j++) gxr[j] = ULP_FAC * (g_up*saa[j] + c_up*srad[j] + ETA_SAFE);
    }
}

static void jac2_rows_worker(int tid, int nthr, void *vp) {
    JacApplyArg *a = (JacApplyArg*)vp;
    const Jac2Struct *JS = a->JS;
    const double *Xm = a->Xm, *Xr = a->Xr;
    double *Ym = a->Ym, *Yr = a->Yr;
    const double * restrict G4m=a->GXm[4], * restrict G4r=a->GXr[4];
    const double * restrict G5m=a->GXm[5], * restrict G5r=a->GXr[5];
    const double * restrict G6m=a->GXm[6], * restrict G6r=a->GXr[6];
    const double * restrict G7m=a->GXm[7], * restrict G7r=a->GXr[7];
    const double * restrict G8m=a->GXm[8], * restrict G8r=a->GXr[8];
    const double g12=5.0e-15, c12=1.0+1.5e-14;
    const double * restrict X1m=Xm+1*D2, * restrict X2m=Xm+2*D2, * restrict X3m=Xm+3*D2;
    const double * restrict X1r=Xr?Xr+1*D2:NULL, * restrict X2r=Xr?Xr+2*D2:NULL, * restrict X3r=Xr?Xr+3*D2:NULL;
    int s0 = (NSYM2 * tid) / nthr, s1 = (NSYM2 * (tid + 1)) / nthr;
    double saa[D2], srad[D2];
    for (int s=s0; s<s1; s++) {
        double * restrict Ysm=Ym+(4+s)*D2, * restrict Ysr=Yr+(4+s)*D2;
        double rAm=JS->urAm[s],rAr=JS->urAr[s],arAm=fabs(rAm), rBm=JS->urBm[s],rBr=JS->urBr[s],arBm=fabs(rBm);
        double gAm=JS->ugAm[s],gAr=JS->ugAr[s],agAm=fabs(gAm), gBm=JS->ugBm[s],gBr=JS->ugBr[s],agBm=fabs(gBm);
        double dtm=JS->udt_m[s],dtr=JS->udt_r[s],adtm=fabs(dtm);
        if (dtm==0.0 && dtr==0.0) {
            for (int j=0; j<D2; j++) {
                double m4=G4m[j],r4=G4r[j],a4=fabs(m4), m5=G5m[j],r5=G5r[j],a5=fabs(m5);
                double m6=G6m[j],r6=G6r[j],a6=fabs(m6), m7=G7m[j],r7=G7r[j],a7=fabs(m7);
                Ysm[j] = rAm*m4 + rBm*m5 + gAm*m6 + gBm*m7;
                saa[j] = arAm*a4 + arBm*a5 + agAm*a6 + agBm*a7;
                srad[j] = arAm*r4+rAr*(a4+r4) + arBm*r5+rBr*(a5+r5) + agAm*r6+gAr*(a6+r6) + agBm*r7+gBr*(a7+r7);
            }
        } else {
            for (int j=0; j<D2; j++) {
                double m4=G4m[j],r4=G4r[j],a4=fabs(m4), m5=G5m[j],r5=G5r[j],a5=fabs(m5);
                double m6=G6m[j],r6=G6r[j],a6=fabs(m6), m7=G7m[j],r7=G7r[j],a7=fabs(m7);
                double m8=G8m[j],r8=G8r[j],a8=fabs(m8);
                Ysm[j] = rAm*m4 + rBm*m5 + gAm*m6 + gBm*m7 + dtm*m8;
                saa[j] = arAm*a4 + arBm*a5 + agAm*a6 + agBm*a7 + adtm*a8;
                srad[j] = arAm*r4+rAr*(a4+r4) + arBm*r5+rBr*(a5+r5) + agAm*r6+gAr*(a6+r6) + agBm*r7+gBr*(a7+r7) + adtm*r8+dtr*(a8+r8);
            }
        }
        const double *pm[8], *pr[8]; double cm[8], cr[8]; int nt = 0;
        #define PS(mv,rv,col) do{ if((mv)!=0.0||(rv)!=0.0){ cm[nt]=(mv); cr[nt]=(rv); pm[nt]=Xm+(col)*D2; pr[nt]=Xr?(Xr+(col)*D2):NULL; nt++; } }while(0)
        PS(JS->dm[s], JS->dr[s], 4+s);
        if(s2_saA[s]>=0) PS(JS->caAm[s], JS->caAr[s], 4+s2_saA[s]);
        if(s2_sbA[s]>=0) PS(JS->cbAm[s], JS->cbAr[s], 4+s2_sbA[s]);
        if(s2_saB[s]>=0) PS(JS->caBm[s], JS->caBr[s], 4+s2_saB[s]);
        if(s2_sbB[s]>=0) PS(JS->cbBm[s], JS->cbBr[s], 4+s2_sbB[s]);
        if(JS->cwAm[s]!=0.0||JS->cwAr[s]!=0.0){ cm[nt]=JS->cwAm[s]; cr[nt]=JS->cwAr[s]; pm[nt]=X1m; pr[nt]=X1r; nt++; }
        if(JS->cwBm[s]!=0.0||JS->cwBr[s]!=0.0){ cm[nt]=JS->cwBm[s]; cr[nt]=JS->cwBr[s]; pm[nt]=X2m; pr[nt]=X2r; nt++; }
        if(JS->cw0m[s]!=0.0||JS->cw0r[s]!=0.0){ cm[nt]=JS->cw0m[s]; cr[nt]=JS->cw0r[s]; pm[nt]=X3m; pr[nt]=X3r; nt++; }
        #undef PS
        if (!Xr) {
            for(int t=0;t<nt;t++){ double am=cm[t],ar=cr[t],aam=fabs(am); const double * restrict p=pm[t];
                for(int j=0;j<D2;j++){ double vm=p[j],av=fabs(vm); Ysm[j]+=am*vm; saa[j]+=aam*av; srad[j]+=ar*av; } }
        } else {
            for(int t=0;t<nt;t++){ double am=cm[t],ar=cr[t],aam=fabs(am); const double * restrict p=pm[t], * restrict q=pr[t];
                for(int j=0;j<D2;j++){ double vm=p[j],vr=q[j],av=fabs(vm); Ysm[j]+=am*vm; saa[j]+=aam*av; srad[j]+=aam*vr+ar*(av+vr); } }
        }
        for(int j=0;j<D2;j++) Ysr[j] = ULP_FAC * (g12*saa[j] + c12*srad[j] + ETA_SAFE);
    }
}
static void apply_jac2_mat_rig(const Jac2Struct *JS, const double *Xm, const double *Xr, double *Ym, double *Yr) {
    static double GXm[9][D2], GXr[9][D2];
    JacApplyArg arg = { JS, Xm, Xr, Ym, Yr, GXm, GXr };
    pool_run(jac2_gx_worker, &arg);
    for(int f=0;f<4;f++){ memcpy(Ym+f*D2,GXm[f],D2*sizeof(double)); memcpy(Yr+f*D2,GXr[f],D2*sizeof(double)); }
    pool_run(jac2_rows_worker, &arg);
}

static void apply_jac2_vec_iv(const Jac2Struct *JS, const Iv x[D2], Iv out[D2]) {
    double xm[D2], xr[D2]; for(int j=0;j<D2;j++){ xm[j]=iv_mid(x[j]); xr[j]=iv_rad(x[j]); }
    double g=(D2*U_DBL)/(1.0-D2*U_DBL), g_up=ulp_up(g/ulp_down(1.0-g))*1.02, c_up=ulp_up(1.0+3.0*g_up);
    Iv gx[9];
    for(int f=0;f<9;f++){
        double s=0,saa=0,srad=0;
        for(int k=0;k<D2;k++){ double am=JS->Gm[f][k],ar=JS->Gr[f][k],aam=fabs(am),ax=fabs(xm[k]); s+=am*xm[k]; saa+=aam*ax; srad+=aam*xr[k]+ar*(ax+xr[k]); }
        double rad=ulp_up(g_up*saa+c_up*srad+ETA_SAFE); gx[f]=(Iv){ulp_down(s-rad),ulp_up(s+rad)};
    }
    for(int f=0;f<4;f++) out[f]=gx[f];
    const double g12=5.0e-15, c12=1.0+1.5e-14;
    double gxm[5], gxr[5]; for(int q=0;q<5;q++){ gxm[q]=iv_mid(gx[4+q]); gxr[q]=iv_rad(gx[4+q]); }
    for(int s=0;s<NSYM2;s++){
        double sum=0,saa=0,srad=0;
        #define A2(am,ar,vm,vr) do{ double _aa=fabs(am),_av=fabs(vm); sum+=(am)*(vm); saa+=_aa*_av; srad+=_aa*(vr)+(ar)*(_av+(vr)); }while(0)
        A2(JS->dm[s],JS->dr[s],xm[4+s],xr[4+s]);
        if(s2_saA[s]>=0) A2(JS->caAm[s],JS->caAr[s],xm[4+s2_saA[s]],xr[4+s2_saA[s]]);
        if(s2_sbA[s]>=0) A2(JS->cbAm[s],JS->cbAr[s],xm[4+s2_sbA[s]],xr[4+s2_sbA[s]]);
        if(s2_saB[s]>=0) A2(JS->caBm[s],JS->caBr[s],xm[4+s2_saB[s]],xr[4+s2_saB[s]]);
        if(s2_sbB[s]>=0) A2(JS->cbBm[s],JS->cbBr[s],xm[4+s2_sbB[s]],xr[4+s2_sbB[s]]);
        A2(JS->cwAm[s],JS->cwAr[s],xm[1],xr[1]); A2(JS->cwBm[s],JS->cwBr[s],xm[2],xr[2]); A2(JS->cw0m[s],JS->cw0r[s],xm[3],xr[3]);
        A2(JS->urAm[s],JS->urAr[s],gxm[0],gxr[0]); A2(JS->urBm[s],JS->urBr[s],gxm[1],gxr[1]);
        A2(JS->ugAm[s],JS->ugAr[s],gxm[2],gxr[2]); A2(JS->ugBm[s],JS->ugBr[s],gxm[3],gxr[3]);
        A2(JS->udt_m[s],JS->udt_r[s],gxm[4],gxr[4]);
        #undef A2
        double rad=ulp_up(g12*saa+c12*srad+ETA_SAFE); out[4+s]=(Iv){ulp_down(sum-rad),ulp_up(sum+rad)};
    }
}
static void apply_jac2_abs_vec_up(const Jac2Struct *JS, const double v[D2], double out[D2]) {
    double g=(D2*U_DBL)/(1.0-D2*U_DBL), c_up=ulp_up(1.0+3.0*ulp_up(g/ulp_down(1.0-g)));
    double gv[9];
    for(int f=0;f<9;f++){ double s=0; for(int k=0;k<D2;k++) s+=(fabs(JS->Gm[f][k])+JS->Gr[f][k])*v[k]; gv[f]=ulp_up(c_up*s+ETA_SAFE); }
    for(int f=0;f<4;f++) out[f]=gv[f];
    const double c12=1.0+1.5e-14;
    for(int s=0;s<NSYM2;s++){
        double sum=(fabs(JS->dm[s])+JS->dr[s])*v[4+s];
        if(s2_saA[s]>=0) sum+=(fabs(JS->caAm[s])+JS->caAr[s])*v[4+s2_saA[s]];
        if(s2_sbA[s]>=0) sum+=(fabs(JS->cbAm[s])+JS->cbAr[s])*v[4+s2_sbA[s]];
        if(s2_saB[s]>=0) sum+=(fabs(JS->caBm[s])+JS->caBr[s])*v[4+s2_saB[s]];
        if(s2_sbB[s]>=0) sum+=(fabs(JS->cbBm[s])+JS->cbBr[s])*v[4+s2_sbB[s]];
        sum+=(fabs(JS->cwAm[s])+JS->cwAr[s])*v[1]+(fabs(JS->cwBm[s])+JS->cwBr[s])*v[2]+(fabs(JS->cw0m[s])+JS->cw0r[s])*v[3];
        sum+=(fabs(JS->urAm[s])+JS->urAr[s])*gv[4]+(fabs(JS->urBm[s])+JS->urBr[s])*gv[5];
        sum+=(fabs(JS->ugAm[s])+JS->ugAr[s])*gv[6]+(fabs(JS->ugBm[s])+JS->ugBr[s])*gv[7];
        sum+=(fabs(JS->udt_m[s])+JS->udt_r[s])*gv[8];
        out[4+s]=ulp_up(c12*sum+ETA_SAFE);
    }
}
static void bound_W1_to_W5_p2(const Jac2Struct JSk[5], const double v[D2], double q[6][D2]) {
    memcpy(q[0], v, D2*sizeof(double));
    double tmp[D2];
    for(int m=1;m<=5;m++){
        memset(q[m],0,D2*sizeof(double));
        for(int j=0;j<=m-1;j++){ apply_jac2_abs_vec_up(&JSk[j], q[m-1-j], tmp); for(int i=0;i<D2;i++) q[m][i]=ulp_up(q[m][i]+tmp[i]); }
        double invm=ulp_up(1.0/(double)m); for(int i=0;i<D2;i++) q[m][i]=ulp_up(q[m][i]*invm);
    }
}

typedef struct { double *Am, *Ar; const double *Bm, *Br; double scale; int mode; } MatAxpyArg;
static void mat_axpy_worker(int tid, int nthr, void *vp) {
    MatAxpyArg *a = (MatAxpyArg*)vp;
    int N = D2*D2, i0=(N*tid)/nthr, i1=(N*(tid+1))/nthr;
    if (a->mode == 0) {
        for(int i=i0;i<i1;i++){ double s=a->Am[i]+a->Bm[i]; a->Am[i]=s; a->Ar[i]=ULP_FAC*(a->Ar[i]+a->Br[i]+U_DBL*fabs(s)+ETA_SAFE); }
    } else {
        double sm=a->scale, sr=2.0*U_DBL*fabs(sm);
        for(int i=i0;i<i1;i++){ double am=a->Am[i], ar=a->Ar[i], p=am*sm; a->Am[i]=p; a->Ar[i]=ULP_FAC*(fabs(sm)*ar+sr*(fabs(am)+ar)+U_DBL*fabs(p)+ETA_SAFE); }
    }
}
typedef struct { double (*Mm_k)[D2*D2], (*Mr_k)[D2*D2]; double *Mnew_m, *Mnew_r; Iv hp[6]; } HorArg;
static void mat_poly_worker(int tid, int nthr, void *vp) {
    HorArg *a = (HorArg*)vp;
    int N = D2*D2, i0=(N*tid)/nthr, i1=(N*(tid+1))/nthr;
    double hm[5], hr[5]; for(int m=1;m<=4;m++){ hm[m]=iv_mid(a->hp[m]); hr[m]=iv_rad(a->hp[m]); }
    const double g5=2.0e-15, c5=1.0+6.0e-15;
    for(int i=i0;i<i1;i++){
        double sum=a->Mm_k[0][i], saa=fabs(sum), srad=0.0;
        for(int m=1;m<=4;m++){ double am=a->Mm_k[m][i], ar=a->Mr_k[m][i], aam=fabs(am); sum+=hm[m]*am; saa+=hm[m]*aam; srad+=hm[m]*ar+hr[m]*(aam+ar); }
        a->Mnew_m[i]=sum; a->Mnew_r[i]=ULP_FAC*(g5*saa+c5*srad+ETA_SAFE);
    }
}

/* Parallel 3-way stage worker: runs (cen, w5, js0) concurrently on 3 threads! */
typedef struct {
    const double *y_hat;
    const Iv *y0, *Yk, *Ycen, *e_k, *L2_iv;
    const uint8_t *pol2;
    Iv h_iv;
    /* Outputs */
    double y_hat_new[D2]; Iv err_cen[D2]; double max_ec; int cen_ok;
    double r5_vec[D2]; double h5_w5; int w5_ok;
    Jac2Struct *JS0; int js0_ok;
} Stage3Arg;

static void stage3_worker(int tid, int nthr, void *vp) {
    Stage3Arg *a = (Stage3Arg*)vp;
    /* Partition the 3 independent tasks across available threads (works for nthr=1,2,3,4+!) */
    for (int task = tid; task < 3; task += nthr) {
        if (task == 0) {
            /* Task 0 (exclusive): Taylor-6 point center step + 7th-order Lagrange remainder on Ycen */
            static Tn2 ptT[D2], dptT[D2], remT[D2], dremT[D2];
            for(int i=0;i<D2;i++) ptT[i]=t2_const(iv_pt(a->y_hat[i]));
            for(int k=0;k<TORD2;k++){ rhs2_tau_tn(ptT,a->L2_iv,a->pol2,k,dptT,NULL,NULL,NULL); for(int i=0;i<D2;i++) ptT[i].c[k+1]=iv_div_safe(dptT[i].c[k],iv_pt((double)(k+1))); }
            for(int i=0;i<D2;i++) remT[i]=t2_const(a->Ycen[i]);
            for(int k=0;k<TORD2;k++){ rhs2_tau_tn(remT,a->L2_iv,a->pol2,k,dremT,NULL,NULL,NULL); for(int i=0;i<D2;i++) remT[i].c[k+1]=iv_div_safe(dremT[i].c[k],iv_pt((double)(k+1))); }
            rhs2_tau_tn(remT,a->L2_iv,a->pol2,TORD2,dremT,NULL,NULL,NULL);
            Iv h7=iv_pt(1.0); for(int k=0;k<=TORD2;k++) h7=iv_mul(h7, a->h_iv);
            double mec = 0.0; int ok = 1;
            for(int i=0;i<D2;i++){
                Iv delta = ptT[i].c[TORD2];
                for(int k=TORD2-1;k>=1;k--) delta = iv_add(iv_mul(delta, a->h_iv), ptT[i].c[k]);
                delta = iv_mul(delta, a->h_iv);
                delta = iv_add(delta, iv_mul(iv_div_safe(dremT[i].c[TORD2], iv_pt((double)(TORD2+1))), h7));
                if (!iv_finite_ok(delta)) { ok=0; break; }
                double _a=a->y_hat[i], _b=iv_mid(delta), _r=iv_rad(delta);
                double _s=_a+_b, _v=_s-_a, _e=(_a-(_s-_v))+(_b-_v);
                a->y_hat_new[i] = _s;
                a->err_cen[i] = (Iv){ulp_down(_e - _r), ulp_up(_e + _r)};
                double mg = iv_mag(a->err_cen[i]); if (mg > mec) mec = mg;
            }
            a->max_ec = mec; a->cen_ok = ok;
        } else if (task == 1) {
            /* Task 1 (exclusive): O(D2) W_5 componentwise Banach fixed-point remainder on Yk */
            static Tn2 ykT[D2], dykT[D2];
            static Jac2Struct JSk[5];
            for(int i=0;i<D2;i++) ykT[i]=t2_const(a->Yk[i]);
            for(int k=0;k<4;k++){ rhs2_tau_tn(ykT,a->L2_iv,a->pol2,k,dykT,NULL,NULL,NULL); for(int i=0;i<D2;i++) ykT[i].c[k+1]=iv_div_safe(dykT[i].c[k],iv_pt((double)(k+1))); }
            eval_jac2_struct_tn(ykT, a->L2_iv, a->pol2, 4, JSk);
            Iv hp[6]; hp[0]=iv_pt(1.0); for(int k=1;k<=5;k++) hp[k]=iv_mul(hp[k-1], a->h_iv);
            double ones[D2], q1[6][D2]; for(int i=0;i<D2;i++) ones[i]=1.0;
            bound_W1_to_W5_p2(JSk, ones, q1);
            double w5=0; for(int i=0;i<D2;i++) if(q1[5][i]>w5) w5=q1[5][i];
            double h5w = ulp_up(hp[5].hi * w5);
            a->h5_w5 = h5w;
            if (!isfinite(h5w) || h5w >= 5e-4) { a->w5_ok = 0; continue; }
            double ek_mag[D2], qek[6][D2], b_vec[D2], v_bnd[D2], qv[6][D2];
            for(int i=0;i<D2;i++) ek_mag[i]=iv_mag(a->e_k[i]);
            bound_W1_to_W5_p2(JSk, ek_mag, qek);
            for(int i=0;i<D2;i++){ double s=ek_mag[i]; for(int m=1;m<=4;m++) s=ulp_up(s+ulp_up(hp[m].hi*qek[m][i])); b_vec[i]=s; v_bnd[i]=ulp_up(s/ulp_down(1.0-h5w)+1e-30); }
            for(int it=0;it<3;it++){ bound_W1_to_W5_p2(JSk, v_bnd, qv); for(int i=0;i<D2;i++) v_bnd[i]=ulp_up(ulp_up(b_vec[i]+ulp_up(hp[5].hi*qv[5][i]))*1.01+1e-30); }
            int v_ok = 0;
            for(int it=0;it<8;it++){ bound_W1_to_W5_p2(JSk, v_bnd, qv); int ok=1;
                for(int i=0;i<D2;i++){ a->r5_vec[i]=ulp_up(hp[5].hi*qv[5][i]); double l=ulp_up(b_vec[i]+a->r5_vec[i]); if(l>v_bnd[i]){ ok=0; v_bnd[i]=ulp_up(l*1.1+1e-28); } }
                if(ok){ v_ok=1; break; } }
            a->w5_ok = v_ok;
        } else {
            /* Task 2 (exclusive): JS0[0..3] on y0 for direct Taylor-4 variational propagation */
            static Tn2 y0T[D2], dy0T[D2];
            for(int i=0;i<D2;i++) y0T[i]=t2_const(a->y0[i]);
            for(int k=0;k<3;k++){ rhs2_tau_tn(y0T,a->L2_iv,a->pol2,k,dy0T,NULL,NULL,NULL); for(int i=0;i<D2;i++) y0T[i].c[k+1]=iv_div_safe(dy0T[i].c[k],iv_pt((double)(k+1))); }
            eval_jac2_struct_tn(y0T, a->L2_iv, a->pol2, 3, a->JS0);
            a->js0_ok = 1;
        }
    }
}

/* Exact ZERO-sqrt directed-rounding Perron inequality check: M_hi * v <= rho_out * v */
static double eval_perron_fixed_vec(const Iv M_iv[4], int64_t v0_i, int64_t v1_i) {
    if (!iv_finite_ok(M_iv[0])||!iv_finite_ok(M_iv[1])||!iv_finite_ok(M_iv[2])||!iv_finite_ok(M_iv[3])) return 99.0;
    double m00 = M_iv[0].hi > 0.0 ? M_iv[0].hi : 0.0;
    double m01 = M_iv[1].hi > 0.0 ? M_iv[1].hi : 0.0;
    double m10 = M_iv[2].hi > 0.0 ? M_iv[2].hi : 0.0;
    double m11 = M_iv[3].hi > 0.0 ? M_iv[3].hi : 0.0;
    Iv v0 = iv_pt((double)v0_i), v1 = iv_pt((double)v1_i);
    Iv r0 = iv_div_safe(iv_add(iv_mul(iv_pt(m00), v0), iv_mul(iv_pt(m01), v1)), v0);
    Iv r1 = iv_div_safe(iv_add(iv_mul(iv_pt(m10), v0), iv_mul(iv_pt(m11), v1)), v1);
    return (r0.hi > r1.hi) ? r0.hi : r1.hi;
}

static double P2_m[MAX_BLK2][D2*D2];
static Iv d2_blk[MAX_BLK2][D2];
static int n2_blk = 0;

static double g_blk_tmp[MAX_THR][D2*D2];
static Iv g_blk_err[MAX_THR][D2];

typedef struct { const double *M_mac; int n2; } BlkUpdArg;
static void blk_upd_worker(int tid, int nthr, void *vp) {
    BlkUpdArg *a = (BlkUpdArg*)vp;
    for(int i=0;i<D2;i++) g_blk_err[tid][i]=iv_pt(0.0);
    for(int j=tid; j<a->n2; j+=nthr){
        matmul_pt_ikj(D2, a->M_mac, P2_m[j], g_blk_tmp[tid]);
        add_matmul_pt_err(D2, a->M_mac, P2_m[j], d2_blk[j], g_blk_err[tid]);
        memcpy(P2_m[j], g_blk_tmp[tid], D2*D2*sizeof(double));
    }
}
typedef struct { const double *Mm; double (*Q)[D2*D2]; Iv (*dm)[D2]; int nm; } MiniUpdArg;
static void mini_upd_worker(int tid, int nthr, void *vp) {
    MiniUpdArg *a = (MiniUpdArg*)vp;
    for(int i=0;i<D2;i++) g_blk_err[tid][i]=iv_pt(0.0);
    for(int q=tid; q<a->nm; q+=nthr){
        matmul_pt_ikj(D2, a->Mm, a->Q[q], g_blk_tmp[tid]);
        add_matmul_pt_err(D2, a->Mm, a->Q[q], a->dm[q], g_blk_err[tid]);
        memcpy(a->Q[q], g_blk_tmp[tid], D2*D2*sizeof(double));
    }
}
static void compute_block_err2(Iv err_out[D2]) {
    for(int i=0;i<D2;i++) err_out[i]=iv_pt(0.0);
    Iv tmp[D2];
    for(int j=0;j<n2_blk;j++){ matvec_pt_iv(D2,P2_m[j],d2_blk[j],tmp); for(int i=0;i<D2;i++) err_out[i]=iv_add(err_out[i],tmp[i]); }
}

#define MAX_P2_CERTS 2000
typedef struct {
    int n_certs;
    int cert_r[MAX_P2_CERTS], cert_sub[MAX_P2_CERTS], cert_nc[MAX_P2_CERTS];
    double M_cert_hi[MAX_P2_CERTS][4];
    int64_t cert_v0[MAX_P2_CERTS], cert_v1[MAX_P2_CERTS];
    double rho2_rd_hi[MAX_R2];
    Iv sAB_end_iv[MAX_R2], m3B_end_iv[MAX_R2];
    double M_end_hi[4], rho_end_hi, max_rho2, final_max_rad;
    int p2_steps, p2_blks;
} Phase2Cert;

static int step_p2_tau(double *y_hat, const Iv err_start[D2], double *Mm, Iv *d_cur,
                       const Iv L2_iv[NSYM2], const uint8_t pol2[NSYM2], Iv h_iv,
                       int64_t v0, int64_t v1, double rho_cap,
                       double M_rd_hi[4], double *out_rho_hi, double *out_h5w, double *out_mec) {
    Iv Merr[D2], e_k[D2], y0[D2], Yk[D2], Ycen[D2];
    matvec_pt_iv(D2, Mm, err_start, Merr);
    for(int i=0;i<D2;i++){ e_k[i]=iv_add(Merr[i], d_cur[i]); y0[i]=iv_add(iv_pt(y_hat[i]), e_k[i]); }

    Tn2 yT[D2], dyT[D2]; Iv M_iv[4], sAB[2], p2B;
    for(int i=0;i<D2;i++) yT[i]=t2_const(y0[i]);
    rhs2_tau_tn(yT, L2_iv, pol2, 0, dyT, M_iv, sAB, &p2B);
    if (!iv_finite_ok(dyT[0].c[0]) || sAB[0].lo <= 0.0 || sAB[1].lo <= 0.0 || y0[0].lo < -1e-9 || p2B.lo < -1e-7 || p2B.hi > 1.0 + 1e-7)
        return -4;
    if (eval_perron_fixed_vec(M_iv, v0, v1) > rho_cap) return -4;

    Iv hh = {0.0, h_iv.hi};
    for(int i=0;i<D2;i++){ Iv b=iv_add(y0[i], iv_mul(hh, dyT[i].c[0])); double p=ulp_up(0.25*iv_rad(b)+1e-12); Yk[i]=(Iv){ulp_down(b.lo-p),ulp_up(b.hi+p)}; }
    int enc = 0;
    for(int it=0;it<12;it++){
        for(int i=0;i<D2;i++) yT[i]=t2_const(Yk[i]);
        rhs2_tau_tn(yT, L2_iv, pol2, 0, dyT, M_iv, sAB, &p2B);
        if (!iv_finite_ok(dyT[0].c[0]) || sAB[0].lo <= 0.0 || sAB[1].lo <= 0.0) return -1;
        int ok = 1;
        for(int i=0;i<D2;i++){
            Iv nx = iv_add(y0[i], iv_mul(hh, dyT[i].c[0]));
            if (!iv_subset(nx, Yk[i])) { ok=0; double p=ulp_up(0.5*iv_rad(nx)+1e-12); Yk[i]=iv_hull(Yk[i],(Iv){ulp_down(nx.lo-p),ulp_up(nx.hi+p)}); }
        }
        if (ok) { enc = 1; break; }
    }
    if (!enc) return -1;
    /* Note: p2B(0) = 0 at Split #1, so on O(h) box Yk p2B.lo is O(-h); M_iv over Yk is still 100% sound! */
    if (p2B.lo < -0.05 || p2B.hi > 1.05) return -2;
    double rho_cert = eval_perron_fixed_vec(M_iv, v0, v1);
    if (rho_cert > rho_cap) return -2;

    for(int i=0;i<D2;i++) Ycen[i]=Yk[i];
    for(int it=0;it<6;it++){
        for(int i=0;i<D2;i++) yT[i]=t2_const(Ycen[i]);
        rhs2_tau_tn(yT, L2_iv, pol2, 0, dyT, NULL, NULL, NULL);
        if (!iv_finite_ok(dyT[0].c[0])) return -1;
        int ok = 1;
        for(int i=0;i<D2;i++){
            Iv nx = iv_add(iv_pt(y_hat[i]), iv_mul(hh, dyT[i].c[0]));
            if(it==0){ double p=ulp_up(0.15*iv_rad(nx)+1e-13); Ycen[i]=(Iv){ulp_down(nx.lo-p),ulp_up(nx.hi+p)}; ok=0; }
            else if(!iv_subset(nx,Ycen[i])){ ok=0; double p=ulp_up(0.4*iv_rad(nx)+1e-13); Ycen[i]=iv_hull(Ycen[i],(Iv){ulp_down(nx.lo-p),ulp_up(nx.hi+p)}); }
        }
        if (ok) break;
    }

    /* Run cen (Taylor-6), W_5 (O(D2) Banach), and JS0[0..3] concurrently across threads! */
    static Jac2Struct JS0[5];
    static Stage3Arg s3;
    s3.y_hat=y_hat; s3.y0=y0; s3.Yk=Yk; s3.Ycen=Ycen; s3.e_k=e_k; s3.L2_iv=L2_iv; s3.pol2=pol2; s3.h_iv=h_iv; s3.JS0=JS0;
    s3.cen_ok=0; s3.w5_ok=0; s3.js0_ok=0;
    pool_run(stage3_worker, &s3);
    if (out_h5w) *out_h5w = s3.h5_w5;
    if (out_mec) *out_mec = s3.max_ec;
    if (!s3.cen_ok || !s3.w5_ok || !s3.js0_ok || s3.max_ec > 5e-14) return -3;

    /* Direct Taylor-4 variational propagation of Mm */
    static double Mm_k[5][D2*D2], Mr_k[5][D2*D2], Tm[D2*D2], Tr[D2*D2], Mnew_m[D2*D2], Mnew_r[D2*D2];
    memcpy(Mm_k[0], Mm, D2*D2*sizeof(double));
    for(int m=1;m<=4;m++){
        apply_jac2_mat_rig(&JS0[0], Mm_k[m-1], (m==1)?NULL:Mr_k[m-1], Mm_k[m], Mr_k[m]);
        for(int j=1;j<=m-1;j++){
            apply_jac2_mat_rig(&JS0[j], Mm_k[m-1-j], (m-1-j==0)?NULL:Mr_k[m-1-j], Tm, Tr);
            MatAxpyArg aa = { Mm_k[m], Mr_k[m], Tm, Tr, 0.0, 0 };
            pool_run(mat_axpy_worker, &aa);
        }
        if(m>=2){
            MatAxpyArg aa = { Mm_k[m], Mr_k[m], NULL, NULL, 1.0/(double)m, 1 };
            pool_run(mat_axpy_worker, &aa);
        }
    }
    Iv hp[6]; hp[0]=iv_pt(1.0); for(int k=1;k<=5;k++) hp[k]=iv_mul(hp[k-1], h_iv);
    {
        HorArg ha; ha.Mm_k=Mm_k; ha.Mr_k=Mr_k; ha.Mnew_m=Mnew_m; ha.Mnew_r=Mnew_r;
        for(int k=0;k<=5;k++) ha.hp[k]=hp[k];
        pool_run(mat_poly_worker, &ha);
    }
    Iv dk[5][D2], dtmp[D2], d_prop[D2]; memcpy(dk[0], d_cur, D2*sizeof(Iv));
    for(int m=1;m<=4;m++){
        apply_jac2_vec_iv(&JS0[0], dk[m-1], dk[m]);
        for(int j=1;j<=m-1;j++){ apply_jac2_vec_iv(&JS0[j], dk[m-1-j], dtmp); for(int i=0;i<D2;i++) dk[m][i]=iv_add(dk[m][i],dtmp[i]); }
        if(m>=2){ Iv invm=iv_div_safe(iv_pt(1.0),iv_pt((double)m)); for(int i=0;i<D2;i++) dk[m][i]=iv_mul(dk[m][i],invm); }
    }
    for(int i=0;i<D2;i++){ Iv acc=dk[0][i]; for(int m=1;m<=4;m++) acc=iv_add(acc, iv_mul(hp[m], dk[m][i])); d_prop[i]=acc; }
    Iv Mr_es[D2]; matvec_rad_iv(D2, Mnew_r, err_start, Mr_es);
    for(int i=0;i<D2;i++){
        Iv tot = iv_add(iv_add(d_prop[i], s3.err_cen[i]), Mr_es[i]);
        d_cur[i] = (Iv){ulp_down(tot.lo - s3.r5_vec[i]), ulp_up(tot.hi + s3.r5_vec[i])};
    }
    memcpy(Mm, Mnew_m, D2*D2*sizeof(double));
    memcpy(y_hat, s3.y_hat_new, D2*sizeof(double));
    for(int k=0;k<4;k++){ double v=M_iv[k].hi>0.0?M_iv[k].hi:0.0; if(v>M_rd_hi[k]) M_rd_hi[k]=v; }
    if (rho_cert > *out_rho_hi) *out_rho_hi = rho_cert;
    return 1;
}

static int certify_phase2_and_endgame(const Schedule *sc, const Split1Cert *sp, int verbose,
                                      Phase2Cert *out, char *errbuf, size_t errsz) {
    memset(out, 0, sizeof(*out));
    load_split1_to_p2(sp);

    Iv rho_cap_iv = iv_div_safe(iv_pt((double)sc->rho_cap_num), iv_pt((double)sc->rho_cap_den));
    double rho_cap = rho_cap_iv.lo;
    Iv end_cap_iv = iv_div_safe(iv_pt((double)sc->end_cap_num), iv_pt((double)sc->end_cap_den));
    double end_cap = end_cap_iv.lo;

    static double y_hat[D2]; memset(y_hat, 0, sizeof(y_hat));
    y_hat[0]=iv_mid(sp->m3); y_hat[1]=iv_mid(sp->pA); y_hat[2]=iv_mid(sp->pB); y_hat[3]=0.0;
    for(int i=0;i<D2;i++) d2_blk[0][i] = iv_pt(0.0);
    d2_blk[0][0] = iv_sub(sp->m3, iv_pt(y_hat[0]));
    d2_blk[0][1] = iv_sub(sp->pA, iv_pt(y_hat[1]));
    d2_blk[0][2] = iv_sub(sp->pB, iv_pt(y_hat[2]));
    memset(P2_m[0], 0, D2*D2*sizeof(double)); for(int i=0;i<D2;i++) P2_m[0][i*D2+i]=1.0;
    n2_blk = 1;

    const int MINI_LEN = 4, N_MINI = 16; /* 64-step macro-blocks */
    static double Mm[D2*D2], Tm[D2*D2], M_mac[D2*D2], Q_mini[24][D2*D2];
    static Iv dm_blk[24][D2];
    Iv err_macro[D2], err_start[D2], d_cur[D2];
    compute_block_err2(err_macro); memcpy(err_start, err_macro, sizeof(err_start));
    memset(Mm, 0, sizeof(Mm)); memset(M_mac, 0, sizeof(M_mac));
    for(int i=0;i<D2;i++){ Mm[i*D2+i]=1.0; M_mac[i*D2+i]=1.0; d_cur[i]=iv_pt(0.0); }

    /* Verify Split #1 Phase-2 initial conservation: sA + sB == 2*m2 + 3*m3! */
    {
        Iv y0[D2], sAB0[2], L0[NSYM2]; uint8_t p0[NSYM2];
        for(int i=0;i<D2;i++) y0[i]=iv_add(iv_pt(y_hat[i]), err_macro[i]);
        for(int s=0;s<NSYM2;s++){ L0[s]=iv_pt(0); p0[s]=0; }
        Tn2 yT[D2]; for(int i=0;i<D2;i++) yT[i]=t2_const(y0[i]);
        rhs2_tau_tn(yT, L0, p0, 0, NULL, NULL, sAB0, NULL);
        Iv sm_p1 = iv_add(iv_scale(2.0, sp->m2), iv_scale(3.0, sp->m3));
        Iv sm_p2 = iv_add(sAB0[0], sAB0[1]);
        Iv diff = iv_sub(sm_p1, sm_p2);
        if (diff.lo > 0.0 || diff.hi < 0.0) {
            snprintf(errbuf, errsz, "Split #1 P1->P2 literal conservation violated: [%.3e, %.3e]", diff.lo, diff.hi); return 0;
        }
    }

    int tot_steps=0, mini_steps=0, n_mini=0;
    Iv prev_sAB = iv_pt(1e9);
    double h_target = 0.055;
    double prev_rho_rd = 0.0;

    for (int r=0; r<sc->R2; r++) {
        const P2RoundSpec *rd = &sc->p2[r];
        Iv L2_iv[NSYM2]; uint8_t pol2[NSYM2];
        for(int s=0;s<NSYM2;s++){ L2_iv[s]=iv_pt(0); pol2[s]=0; }
        Iv lp_iv = iv_div_safe(iv_pt((double)rd->lp_num), iv_pt((double)rd->lp_den));
        for(int s=0;s<NSYM2;s++) if(s2_bA[s]==0 && s2_bB[s]==0 && s2_aA[s]+s2_aB[s]>0){ L2_iv[s]=lp_iv; pol2[s]=1; }
        for(int k=0;k<rd->ncells;k++){
            int aA=rd->aA[k], bA=rd->bA[k], aB=rd->aB[k], bB=rd->bB[k];
            int s = sym4[aA][bA][aB][bB];
            L2_iv[s] = iv_div_safe(iv_pt((double)rd->wn[k]), iv_pt((double)rd->wd[k]));
            pol2[s] = (s2_aA[s]==aA && s2_bA[s]==bA && s2_aB[s]==aB && s2_bB[s]==bB) ? 1 : 0;
        }

        /* Partition peak rounds into 8 exact rational sub-chunks & tighten h<=0.011 on peak Yk box! */
        const int n_chunks = (prev_rho_rd > 0.960) ? 8 : 1;
        const double h_cap_rd = (prev_rho_rd > 0.985) ? 0.011 : ((prev_rho_rd > 0.960) ? 0.025 : 0.080);
        const int64_t GRID = (int64_t)rd->nsub * 64LL;
        const double dtau_val = (double)rd->dtau_num / (double)rd->dtau_den;
        const double du_val = dtau_val / (double)GRID;
        double rd_rho_hi = 0.0;

        for (int sub = 0; sub < n_chunks; sub++) {
            int64_t pos = ((int64_t)sub * GRID) / n_chunks;
            int64_t chunk_end = ((int64_t)(sub + 1) * GRID) / n_chunks;
            double M_chk_hi[4] = {0,0,0,0}, chk_rho_hi = 0.0;

            while (pos < chunk_end) {
                if (h_target > h_cap_rd) h_target = h_cap_rd;
                int64_t rem = chunk_end - pos;
                int64_t u = (int64_t)llround(h_target / du_val);
                if (u < 1) u = 1;
                if (u > rem) u = rem;
                if (u > 192) u = 192;

                int accepted = 0;
                double h5w = 0.0, mec = 0.0;
                int last_rc = 0;
                while (u >= 1) {
                    Iv h_iv = iv_div_safe(iv_pt((double)rd->dtau_num * (double)u),
                                          iv_pt((double)rd->dtau_den * (double)GRID));
                    last_rc = step_p2_tau(y_hat, err_start, Mm, d_cur, L2_iv, pol2, h_iv, rd->v0, rd->v1, rho_cap, M_chk_hi, &chk_rho_hi, &h5w, &mec);
                    if (last_rc == -4) { snprintf(errbuf, errsz, "P2 round %d y0 violated Perron rho_cap=%.6f", r, rho_cap); return 0; }
                    if (last_rc == 1) { accepted = 1; break; }
                    int64_t nu = (u * 75) / 100;
                    if (nu >= u) nu = u - 1;
                    u = nu;
                }
                if (!accepted) {
                    snprintf(errbuf, errsz, "P2 round %d sub %d/%d failed subdivision at pos=%lld/%lld (rc=%d, h5w=%.2e, mec=%.2e)",
                             r, sub, n_chunks, (long long)pos, (long long)GRID, last_rc, h5w, mec);
                    return 0;
                }
                double h_acc = (double)u * du_val;
                if (u < rem) {
                    if (h5w < 2.0e-4 && mec < 1.5e-14) h_target = h_acc * 1.12;
                    else h_target = h_acc;
                    if (h_target > h_cap_rd) h_target = h_cap_rd;
                }
                pos += u;
                tot_steps++; mini_steps++;
                if (mini_steps == MINI_LEN) {
                    matmul_pt_ikj(D2, Mm, M_mac, Tm); add_matmul_pt_err(D2, Mm, M_mac, err_macro, d_cur); memcpy(M_mac, Tm, D2*D2*sizeof(double));
                    if (n_mini > 0) {
                        MiniUpdArg marg = { Mm, Q_mini, dm_blk, n_mini }; pool_run(mini_upd_worker, &marg);
                        for(int t=0;t<g_pool.nthr;t++) for(int i=0;i<D2;i++) d_cur[i]=iv_add(d_cur[i], g_blk_err[t][i]);
                    }
                    memset(Q_mini[n_mini],0,D2*D2*sizeof(double)); for(int i=0;i<D2;i++){ Q_mini[n_mini][i*D2+i]=1.0; dm_blk[n_mini][i]=d_cur[i]; }
                    n_mini++; mini_steps=0;
                    memset(Mm,0,sizeof(Mm)); for(int i=0;i<D2;i++){ Mm[i*D2+i]=1.0; d_cur[i]=iv_pt(0.0); }
                    if (n_mini == N_MINI) {
                        if (n2_blk >= MAX_BLK2) { snprintf(errbuf, errsz, "P2 MAX_BLK2 exceeded"); return 0; }
                        Iv d_mac[D2], tmp[D2]; for(int i=0;i<D2;i++) d_mac[i]=iv_pt(0.0);
                        for(int q=0;q<n_mini;q++){ matvec_pt_iv(D2,Q_mini[q],dm_blk[q],tmp); for(int i=0;i<D2;i++) d_mac[i]=iv_add(d_mac[i],tmp[i]); }
                        BlkUpdArg barg = { M_mac, n2_blk }; pool_run(blk_upd_worker, &barg);
                        for(int t=0;t<g_pool.nthr;t++) for(int i=0;i<D2;i++) d_mac[i]=iv_add(d_mac[i], g_blk_err[t][i]);
                        memset(P2_m[n2_blk],0,D2*D2*sizeof(double)); for(int i=0;i<D2;i++){ P2_m[n2_blk][i*D2+i]=1.0; d2_blk[n2_blk][i]=d_mac[i]; }
                        n2_blk++; compute_block_err2(err_macro); memcpy(err_start,err_macro,sizeof(err_start));
                        memset(M_mac,0,sizeof(M_mac)); for(int i=0;i<D2;i++) M_mac[i*D2+i]=1.0;
                        n_mini=0;
                    } else {
                        Iv tmp[D2]; matvec_pt_iv(D2,M_mac,err_macro,err_start);
                        for(int q=0;q<n_mini;q++){ matvec_pt_iv(D2,Q_mini[q],dm_blk[q],tmp); for(int i=0;i<D2;i++) err_start[i]=iv_add(err_start[i],tmp[i]); }
                    }
                }
            }

            /* Verify chunk envelope matrix M_chk_hi satisfies M_chk_hi * v^(r) <= rho_cap * v^(r) (for Lean 4 export!) */
            Iv Menv[4] = { iv_pt(M_chk_hi[0]), iv_pt(M_chk_hi[1]), iv_pt(M_chk_hi[2]), iv_pt(M_chk_hi[3]) };
            double rho_env = eval_perron_fixed_vec(Menv, rd->v0, rd->v1);
            if (rho_env > rho_cap) {
                snprintf(errbuf, errsz, "P2 round %d sub %d/%d envelope Perron rho=%.6f > cap=%.6f", r, sub, n_chunks, rho_env, rho_cap); return 0;
            }
            if (out->n_certs >= MAX_P2_CERTS) { snprintf(errbuf, errsz, "MAX_P2_CERTS exceeded"); return 0; }
            int cid = out->n_certs++;
            out->cert_r[cid] = r; out->cert_sub[cid] = sub; out->cert_nc[cid] = n_chunks;
            out->cert_v0[cid] = rd->v0; out->cert_v1[cid] = rd->v1;
            for(int k=0;k<4;k++) out->M_cert_hi[cid][k] = M_chk_hi[k];
            double best = (rho_env > chk_rho_hi) ? rho_env : chk_rho_hi;
            if (best > rd_rho_hi) rd_rho_hi = best;
        }

        out->rho2_rd_hi[r] = rd_rho_hi;
        prev_rho_rd = rd_rho_hi;
        if (out->rho2_rd_hi[r] > out->max_rho2) out->max_rho2 = out->rho2_rd_hi[r];

        /* Check strict transverse literal monotonicity sAB_end.hi < prev_sAB.lo */
        Iv Merr[D2], y_cur[D2], sAB_cur[2], L0[NSYM2]; uint8_t p0[NSYM2];
        matvec_pt_iv(D2, Mm, err_start, Merr);
        double cur_mr = 0.0;
        for(int i=0;i<D2;i++){ Iv e=iv_add(Merr[i], d_cur[i]); double mg=iv_mag(e); if(mg>cur_mr)cur_mr=mg; y_cur[i]=iv_add(iv_pt(y_hat[i]), e); }
        for(int s=0;s<NSYM2;s++){ L0[s]=iv_pt(0); p0[s]=0; }
        Tn2 yT[D2]; for(int i=0;i<D2;i++) yT[i]=t2_const(y_cur[i]);
        rhs2_tau_tn(yT, L0, p0, 0, NULL, NULL, sAB_cur, NULL);
        Iv sAB_tot = iv_add(sAB_cur[0], sAB_cur[1]);
        if (r > 0 && sAB_tot.hi >= prev_sAB.lo) {
            snprintf(errbuf, errsz, "P2 round %d failed strict transverse sAB monotonicity", r); return 0;
        }
        prev_sAB = sAB_tot;
        out->sAB_end_iv[r] = sAB_tot;
        out->m3B_end_iv[r] = y_cur[0];

        if (verbose && (r % 15 == 0 || rd_rho_hi > 0.985 || r == sc->R2 - 1)) {
            printf("  [P2 R2=%3d/%d st=%5d blk=%3d] sAB=%.5f m3B=%.5f rad=%.2e rho_rd=%.6f (max=%.6f)\n",
                   r, sc->R2, tot_steps, n2_blk, iv_mid(sAB_tot), iv_mid(y_cur[0]), cur_mr, out->rho2_rd_hi[r], out->max_rho2);
            fflush(stdout);
        }
    }

    /* Final certified Phase 2 enclosure y_end + Endgame Pure-2-SAT Subcriticality (p2B := 1) */
    Iv Merr[D2], y_end[D2];
    matvec_pt_iv(D2, Mm, err_start, Merr);
    double fmr = 0.0;
    for(int i=0;i<D2;i++){ Iv e=iv_add(Merr[i], d_cur[i]); double mg=iv_mag(e); if(mg>fmr)fmr=mg; y_end[i]=iv_add(iv_pt(y_hat[i]), e); }
    out->final_max_rad = fmr;
    out->p2_steps = tot_steps;
    out->p2_blks = n2_blk;

    Iv wA_e=y_end[1], wB_e=y_end[2], w0_e=y_end[3];
    Iv z_e = iv_add(iv_add(wA_e, wB_e), w0_e);
    Iv pz_e[2*K1+2]; pz_e[0]=iv_pt(1.0); for(int i=1;i<=2*K1;i++) pz_e[i]=iv_mul(pz_e[i-1], z_e);
    Iv E_e = iv_mul(S_E1, iv_exp(iv_mul(iv_scale(-2.0, S_mu1), iv_sub(iv_pt(1.0), z_e))));
    Iv P1_e=iv_pt(0), P2o_e=iv_pt(0);
    for(int m=0;m<=2*K1-1;m++) P1_e=iv_add(P1_e, iv_mul(C_P1[m], pz_e[m]));
    for(int m=0;m<=2*K1-2;m++) P2o_e=iv_add(P2o_e, iv_mul(C_P2o[m], pz_e[m]));
    Iv sA_e = iv_mul(wA_e, iv_add(iv_mul(iv_scale(2.0, S_mu1), E_e), P1_e));
    Iv sB_e = iv_mul(wB_e, iv_add(iv_mul(iv_scale(2.0, S_mu1), E_e), P1_e));
    Iv f2o = iv_add(iv_mul(iv_scale(2.0, S_pmu1[2]), E_e), P2o_e);
    Iv bAA=iv_mul(iv_mul(wA_e,wA_e),f2o), bBA=iv_mul(iv_mul(wA_e,wB_e),f2o), bBB=iv_mul(iv_mul(wB_e,wB_e),f2o);
    for(int s=0;s<NSYM2;s++){
        Iv dm = iv_scale((double)s2_mult[s], iv_mul(s2_invW[s], y_end[4+s]));
        int aA=s2_aA[s],bA=s2_bA[s],aB=s2_aB[s],bB=s2_bB[s];
        sA_e=iv_add(sA_e, iv_scale((double)(aA+bA), dm));
        sB_e=iv_add(sB_e, iv_scale((double)(aB+bB), dm));
        bAA=iv_add(bAA, iv_scale((double)(2*aA*bA), dm));
        bBA=iv_add(bBA, iv_scale((double)(aA*bB+bA*aB), dm));
        bBB=iv_add(bBB, iv_scale((double)(2*aB*bB), dm));
    }
    if (sA_e.lo <= 0.0 || sB_e.lo <= 0.0) { snprintf(errbuf, errsz, "Endgame sA/sB non-positive"); return 0; }
    Iv Mend[4] = { iv_div_safe(bAA, sA_e), iv_div_safe(bBA, sA_e), iv_div_safe(bBA, sB_e), iv_div_safe(bBB, sB_e) };
    double rho_end = eval_perron_fixed_vec(Mend, sc->end_v0, sc->end_v1);
    for(int k=0;k<4;k++) out->M_end_hi[k] = Mend[k].hi > 0.0 ? Mend[k].hi : 0.0;
    out->rho_end_hi = rho_end;
    if (rho_end > end_cap) {
        snprintf(errbuf, errsz, "Endgame pure-2-SAT rho_end_hi=%.6f > end_cap=%.6f", rho_end, end_cap); return 0;
    }
    return 1;
}

/* Export exact integer-scaled rational certificates (scale = 10^9, ceiling-rounded UP!) */
static int64_t ceil_scale_1e9(double x) {
    if (x <= 0.0) return 0;
    double hi = ulp_up(ulp_up(x) * 1000000000.0);
    return (int64_t)ceil(hi);
}

static int export_perron_json(const char *path, const Schedule *sc, const Split1Cert *sp, const Phase2Cert *p2) {
    FILE *fp = fopen(path, "w");
    if (!fp) { perror("fopen perron json"); return 0; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"schema\": \"sat3_52a_perron_cert_v1\",\n");
    fprintf(fp, "  \"c_num\": %d, \"c_den\": %d,\n", sc->c_num, sc->c_den);
    fprintf(fp, "  \"scale\": 1000000000,\n");
    fprintf(fp, "  \"rho_cap_num\": %d, \"rho_cap_den\": %d,\n", sc->rho_cap_num, sc->rho_cap_den);
    fprintf(fp, "  \"end_cap_num\": %d, \"end_cap_den\": %d,\n", sc->end_cap_num, sc->end_cap_den);
    fprintf(fp, "  \"summary\": {\n");
    fprintf(fp, "    \"R1\": %d, \"p1_steps\": %d, \"max_rho1_hi\": %.9f,\n", sc->R1, sp->p1_steps, sp->max_rho1);
    fprintf(fp, "    \"R2\": %d, \"p2_certs\": %d, \"p2_steps\": %d, \"p2_blks\": %d, \"max_rho2_hi\": %.9f,\n", sc->R2, p2->n_certs, p2->p2_steps, p2->p2_blks, p2->max_rho2);
    fprintf(fp, "    \"end_rho_hi\": %.9f, \"final_max_rad\": %.3e\n", p2->rho_end_hi, p2->final_max_rad);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"split1_cert\": {\n");
    fprintf(fp, "    \"m3_lo\": %.15f, \"m3_hi\": %.15f,\n", sp->m3.lo, sp->m3.hi);
    fprintf(fp, "    \"m2_lo\": %.15f, \"m2_hi\": %.15f,\n", sp->m2.lo, sp->m2.hi);
    fprintf(fp, "    \"mu1_lo\": %.15f, \"mu1_hi\": %.15f,\n", sp->mu1.lo, sp->mu1.hi);
    fprintf(fp, "    \"E1_lo\": %.15f, \"E1_hi\": %.15f,\n", sp->E1.lo, sp->E1.hi);
    fprintf(fp, "    \"pA_lo\": %.15f, \"pA_hi\": %.15f,\n", sp->pA.lo, sp->pA.hi);
    fprintf(fp, "    \"cons_lo\": %.6e, \"cons_hi\": %.6e\n", sp->cons_diff.lo, sp->cons_diff.hi);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"endgame_cert\": {\n");
    fprintf(fp, "    \"m00\": %lld, \"m01\": %lld, \"m10\": %lld, \"m11\": %lld,\n",
            (long long)ceil_scale_1e9(p2->M_end_hi[0]), (long long)ceil_scale_1e9(p2->M_end_hi[1]),
            (long long)ceil_scale_1e9(p2->M_end_hi[2]), (long long)ceil_scale_1e9(p2->M_end_hi[3]));
    fprintf(fp, "    \"v0\": %lld, \"v1\": %lld\n", (long long)sc->end_v0, (long long)sc->end_v1);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"phase1_rho_hi\": [");
    for(int r=0; r<sc->R1; r++) fprintf(fp, "%s%lld", r?",":"", (long long)ceil_scale_1e9(sp->rho1_rd_hi[r]));
    fprintf(fp, "],\n");
    fprintf(fp, "  \"phase2_certs\": [\n");
    for(int c=0; c<p2->n_certs; c++){
        fprintf(fp, "    {\"r\":%d,\"sub\":%d,\"nc\":%d,\"m00\":%lld,\"m01\":%lld,\"m10\":%lld,\"m11\":%lld,\"v0\":%lld,\"v1\":%lld}%s\n",
                p2->cert_r[c], p2->cert_sub[c], p2->cert_nc[c],
                (long long)ceil_scale_1e9(p2->M_cert_hi[c][0]), (long long)ceil_scale_1e9(p2->M_cert_hi[c][1]),
                (long long)ceil_scale_1e9(p2->M_cert_hi[c][2]), (long long)ceil_scale_1e9(p2->M_cert_hi[c][3]),
                (long long)p2->cert_v0[c], (long long)p2->cert_v1[c],
                (c+1<p2->n_certs)?",":"");
    }
    fprintf(fp, "  ],\n");
    fprintf(fp, "  \"phase2_rounds\": [\n");
    for(int r=0; r<sc->R2; r++){
        fprintf(fp, "    {\"r\":%d,\"sAB_lo\":%.12f,\"sAB_hi\":%.12f,\"m3B_lo\":%.12f,\"m3B_hi\":%.12f,\"rho_rd_hi\":%.9f}%s\n",
                r, p2->sAB_end_iv[r].lo, p2->sAB_end_iv[r].hi, p2->m3B_end_iv[r].lo, p2->m3B_end_iv[r].hi,
                p2->rho2_rd_hi[r], (r+1<sc->R2)?",":"");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    return 1;
}

/* =========================================================================
 * 9. 12 Adversarial Tamper / Negative-Control Self-Tests (--self-test)
 * ========================================================================= */
static int run_full_check(const Schedule *sc, double init_noise, const Split1Cert *cached_sp, int corrupt_split,
                          char *errbuf, size_t errsz) {
    if (!validate_schedule_schema(sc, errbuf, errsz)) return 0;
    Split1Cert sp_local;
    const Split1Cert *sp = cached_sp;
    if (!sp) {
        if (!certify_phase1_and_split(sc, init_noise, &sp_local, errbuf, errsz)) return 0;
        sp = &sp_local;
    }
    if (corrupt_split) {
        sp_local = *sp;
        sp_local.m3 = iv_add(sp_local.m3, iv_pt(0.05));
        sp = &sp_local;
    }
    Phase2Cert p2;
    if (!certify_phase2_and_endgame(sc, sp, 0, &p2, errbuf, errsz)) return 0;
    return 1;
}

static int run_tamper_suite(const Schedule *base) {
    printf("========================================================================\n");
    printf("RUNNING 12 ADVERSARIAL TAMPER / NEGATIVE-CONTROL TESTS (ALL MUST REJECT)\n");
    printf("========================================================================\n");
    char err[256];
    /* Pre-certify legitimate Phase 1 once so Phase-2 tamper tests run fast without shortcuts */
    Split1Cert valid_sp;
    if (!certify_phase1_and_split(base, 0.0, &valid_sp, err, sizeof(err))) {
        fprintf(stderr, "FATAL: base Phase 1 failed during self-test: %s\n", err); return 0;
    }
    printf("  [Base Phase 1 certified in self-test: max_rho1=%.6f, Split#1 rad=%.2e]\n", valid_sp.max_rho1, iv_rad(valid_sp.m3));

    int pass = 0, total = 12;
    Schedule mod;

    /* T01: Raise c drastically above threshold (4.30 -> Phase 1 explodes!) */
    mod = *base; mod.c_num = 430; mod.c_den = 100;
    if (!run_full_check(&mod, 0.0, NULL, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T01_RAISE_C_430 REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T01 was NOT rejected!\n"); return 0; }

    /* T02: Weaken Phase-2 Perron vector on round 0 */
    mod = *base; mod.p2[0].v0 = 1; mod.p2[0].v1 = 1000000;
    if (!run_full_check(&mod, 0.0, &valid_sp, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T02_WEAKEN_PERRON_VEC REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T02 was NOT rejected!\n"); return 0; }

    /* T03: Non-positive Perron vector (v0 = 0) */
    mod = *base; mod.p2[0].v0 = 0;
    if (!run_full_check(&mod, 0.0, &valid_sp, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T03_NONPOS_PERRON_VEC REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T03 was NOT rejected!\n"); return 0; }

    /* T04: Tighten rho_cap below actual Phase 1 peak (60/100 < 0.667) */
    mod = *base; mod.rho_cap_num = 60; mod.rho_cap_den = 100;
    if (!run_full_check(&mod, 0.0, NULL, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T04_TIGHTEN_RHO_CAP REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T04 was NOT rejected!\n"); return 0; }

    /* T05: Negative pure-literal rate lp_num = -1 */
    mod = *base; mod.p1[0].lp_num = -1;
    if (!run_full_check(&mod, 0.0, NULL, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T05_NEGATIVE_LP REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T05 was NOT rejected!\n"); return 0; }

    /* T06: Stretch Phase 1 round durations 5x (drives m3 negative / rho1 >= 1) */
    mod = *base; for(int r=0;r<mod.R1;r++) mod.p1[r].dt_num *= 5;
    if (!run_full_check(&mod, 0.0, NULL, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T06_STRETCH_P1_DT REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T06 was NOT rejected!\n"); return 0; }

    /* T07: Flip polarity of all active non-pure cells in early Phase 2 rounds + truncate to 25 rounds */
    mod = *base; mod.R2 = 25;
    for(int r=0;r<mod.R2;r++) for(int k=0;k<mod.p2[r].ncells;k++){
        int ta=mod.p2[r].aA[k], tb=mod.p2[r].bA[k], tB1=mod.p2[r].aB[k], tB2=mod.p2[r].bB[k];
        mod.p2[r].aA[k]=tb; mod.p2[r].bA[k]=ta; mod.p2[r].aB[k]=tB2; mod.p2[r].bB[k]=tB1;
    }
    if (!run_full_check(&mod, 0.0, &valid_sp, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T07_FLIP_CELL_POLARITY REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T07 was NOT rejected!\n"); return 0; }

    /* T08: Truncate Phase 2 early after R2 = 2 rounds (fails endgame 2-SAT check!) */
    mod = *base; mod.R2 = 2;
    if (!run_full_check(&mod, 0.0, &valid_sp, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T08_TRUNCATE_PHASE2_EARLY REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T08 was NOT rejected!\n"); return 0; }

    /* T09: Corrupt Split #1 conservation (shift m3B by +0.05) */
    mod = *base;
    if (!run_full_check(&mod, 0.0, &valid_sp, 1, err, sizeof(err))) { printf("  [PASS %2d/12] T09_CORRUPT_SPLIT1_CONS REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T09 was NOT rejected!\n"); return 0; }

    /* T10: Out-of-range Phase 2 cell index (aA = KA + 1 = 5) */
    mod = *base; mod.p2[0].aA[0] = KA + 1;
    if (!run_full_check(&mod, 0.0, &valid_sp, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T10_OUT_OF_RANGE_CELL REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T10 was NOT rejected!\n"); return 0; }

    /* T11: Impossible endgame cap (10/100) + short Phase 2 */
    mod = *base; mod.R2 = 2; mod.end_cap_num = 10; mod.end_cap_den = 100;
    if (!run_full_check(&mod, 0.0, &valid_sp, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T11_IMPOSSIBLE_ENDGAME_CAP REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T11 was NOT rejected!\n"); return 0; }

    /* T12: Massive initial perturbation (+-0.05 at t=0) */
    mod = *base;
    if (!run_full_check(&mod, 0.05, NULL, 0, err, sizeof(err))) { printf("  [PASS %2d/12] T12_INFLATE_INIT_NOISE REJECTED: %s\n", ++pass, err); }
    else { fprintf(stderr, "  [FAIL] T12 was NOT rejected!\n"); return 0; }

    printf("========================================================================\n");
    printf("ALL %d/%d ADVERSARIAL TAMPER TESTS REJECTED AS REQUIRED!\n", pass, total);
    printf("========================================================================\n");
    return 1;
}

int main(int argc, char **argv) {
    if (fegetround() != FE_TONEAREST) { fprintf(stderr, "FATAL: rounding mode != FE_TONEAREST\n"); return 1; }
    int self_test = 0, nthr = 4;
    const char *sched_path = "cert_52a_schedule.json";
    const char *perron_path = "cert_52a_perron.json";
    int pos = 0;
    for (int i=1; i<argc; i++) {
        if (strcmp(argv[i], "--self-test") == 0) self_test = 1;
        else if (strncmp(argv[i], "--threads=", 10) == 0) nthr = atoi(argv[i] + 10);
        else { if (pos == 0) sched_path = argv[i]; else if (pos == 1) perron_path = argv[i]; pos++; }
    }
    pool_init(nthr);
    init_all_maps();

    static Schedule sc;
    if (!load_schedule(sched_path, &sc)) { fprintf(stderr, "FATAL: failed to load %s\n", sched_path); return 2; }
    char err[256];
    if (!validate_schedule_schema(&sc, err, sizeof(err))) { fprintf(stderr, "FATAL schema: %s\n", err); return 2; }

    if (self_test) {
        return run_tamper_suite(&sc) ? 0 : 2;
    }

    struct timespec t0, t1, t2;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    printf("========================================================================\n");
    printf("VERIFY_52A_EXACT: Certifying C_52a >= %d/%d (%.6f) with %d threads\n",
           sc.c_num, sc.c_den, (double)sc.c_num/(double)sc.c_den, nthr);
    printf("  Phase 1: R1=%d rounds (K1=%d, D1=%d, 106-bit DD Taylor-10)\n", sc.R1, K1, D1);
    printf("  Phase 2: R2=%d rounds (KA=%d, KB=%d, D2=%d, tau-time Taylor-8/Taylor-4)\n", sc.R2, KA, KB, D2);
    printf("  Target caps: rho <= %d/%d (%.6f), endgame <= %d/%d (%.6f)\n",
           sc.rho_cap_num, sc.rho_cap_den, (double)sc.rho_cap_num/sc.rho_cap_den,
           sc.end_cap_num, sc.end_cap_den, (double)sc.end_cap_num/sc.end_cap_den);
    printf("========================================================================\n");
    fflush(stdout);

    static Split1Cert sp;
    if (!certify_phase1_and_split(&sc, 0.0, &sp, err, sizeof(err))) {
        fprintf(stderr, "PHASE 1 CERTIFICATION FAILED: %s\n", err); return 2;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double s1 = (t1.tv_sec - t0.tv_sec) + 1e-9*(t1.tv_nsec - t0.tv_nsec);
    printf("[PHASE 1 + LINEAR-CONTRACTION SPLIT #1 CERTIFIED in %.2fs]\n", s1);
    printf("  p1_steps=%d, max_rho1_hi=%.6f (margin=%.6f)\n", sp.p1_steps, sp.max_rho1, 1.0 - sp.max_rho1);
    printf("  m3=[%.12f, %.12f] (rad=%.2e), m2 rad=%.2e, mu1 rad=%.2e, E1 rad=%.2e\n",
           sp.m3.lo, sp.m3.hi, iv_rad(sp.m3), iv_rad(sp.m2), iv_rad(sp.mu1), iv_rad(sp.E1));
    printf("  Split #1 conservation diff = [%.3e, %.3e] (0 contained!)\n", sp.cons_diff.lo, sp.cons_diff.hi);
    fflush(stdout);

    static Phase2Cert p2;
    if (!certify_phase2_and_endgame(&sc, &sp, 1, &p2, err, sizeof(err))) {
        fprintf(stderr, "PHASE 2 CERTIFICATION FAILED: %s\n", err); return 2;
    }
    clock_gettime(CLOCK_MONOTONIC, &t2);
    double s2 = (t2.tv_sec - t1.tv_sec) + 1e-9*(t2.tv_nsec - t1.tv_nsec);
    double stot = (t2.tv_sec - t0.tv_sec) + 1e-9*(t2.tv_nsec - t0.tv_nsec);

    if (!export_perron_json(perron_path, &sc, &sp, &p2)) return 2;

    printf("========================================================================\n");
    printf("CERTIFIED: C_52a >= %d/%d = %.6f (+%.3f above 3.52 record!!)\n",
           sc.c_num, sc.c_den, (double)sc.c_num/sc.c_den, (double)sc.c_num/sc.c_den - 3.52);
    printf("  Phase 1 max_rho_hi  = %.6f  (<= %d/%d, margin = %.6f)\n", sp.max_rho1, sc.rho_cap_num, sc.rho_cap_den, 1.0 - sp.max_rho1);
    printf("  Phase 2 max_rho_hi  = %.6f  (<= %d/%d, margin = %.6f)\n", p2.max_rho2, sc.rho_cap_num, sc.rho_cap_den, 1.0 - p2.max_rho2);
    printf("  Endgame 2-SAT rho   = %.6f  (<= %d/%d, margin = %.6f)\n", p2.rho_end_hi, sc.end_cap_num, sc.end_cap_den, 1.0 - p2.rho_end_hi);
    printf("  Final max_rad (349) = %.3e\n", p2.final_max_rad);
    printf("  Steps: P1=%d, P2=%d (blks=%d) | Time: P1=%.2fs, P2=%.2fs, TOTAL=%.2fs\n",
           sp.p1_steps, p2.p2_steps, p2.p2_blks, s1, s2, stot);
    printf("  Exported rational Perron certificates to %s\n", perron_path);
    printf("========================================================================\n");
    return 0;
}
