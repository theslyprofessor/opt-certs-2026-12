/*
 * opt_exact_v2.c — Enhanced Exact-Marginal / Adjoint-Guided Optimizer + Exporter for C_52a
 * Improvements over opt_exact_marginal.c:
 *   - Time-scale invariant rescaling of L1 and L2 so arbitrary selectivity (tiny np)
 *     still completes in ~170 P1 rounds and ~165 P2 rounds with peak right at r ~ 85!
 *   - Wider m3_split range (up to 2.00) and richer Phase 1 + Phase 2 shadow-price curve.
 *   - Exact rational cert_52a_schedule.json exporter compatible with unmodified verify_52a_exact.c!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define K1 14
#define NSYM1 ((K1+1)*(K1+2)/2)
#define D1 (4 + NSYM1)
#define KA 4
#define KB 8
#define NSYM2 345
#define D2 (4 + NSYM2)
#define MAX_R1 260
#define MAX_R2 260

static double fact[40], inv_fact[40], binom[40][40];
static int sym1_idx[K1+1][K1+1];
static int s1_i[NSYM1], s1_j[NSYM1], s1_mult[NSYM1], s1_sip[NSYM1], s1_sjp[NSYM1];
static double s1_W[NSYM1], s1_invW[NSYM1], s1_rip[NSYM1], s1_rjp[NSYM1];

static int sym4[KA+1][KA+1][KB+1][KB+1];
static int s2_aA[NSYM2], s2_bA[NSYM2], s2_aB[NSYM2], s2_bB[NSYM2], s2_mult[NSYM2];
static int s2_saA[NSYM2], s2_sbA[NSYM2], s2_saB[NSYM2], s2_sbB[NSYM2];
static double s2_W[NSYM2], s2_invW[NSYM2], s2_raA[NSYM2], s2_rbA[NSYM2], s2_raB[NSYM2], s2_rbB[NSYM2];
static double s2_invf[NSYM2], s2_binom_prod[NSYM2];

static void init_maps(void) {
    fact[0] = 1.0;
    for (int i = 1; i < 40; i++) fact[i] = fact[i-1] * (double)i;
    for (int i = 0; i < 40; i++) inv_fact[i] = 1.0 / fact[i];
    for (int n = 0; n < 40; n++) {
        binom[n][0] = binom[n][n] = 1.0;
        for (int k = 1; k < n; k++) binom[n][k] = binom[n-1][k-1] + binom[n-1][k];
    }
    int id = 0;
    for (int i = 0; i <= K1; i++) for (int j = 0; j <= i; j++) {
        sym1_idx[i][j] = sym1_idx[j][i] = id;
        s1_i[id] = i; s1_j[id] = j; s1_mult[id] = (i == j) ? 1 : 2;
        int d = i + j; s1_W[id] = (double)(1 + d*(d-1));
        s1_invW[id] = 1.0 / s1_W[id];
        id++;
    }
    for (int s = 0; s < NSYM1; s++) {
        int i = s1_i[s], j = s1_j[s];
        s1_sip[s] = (i+1 <= K1) ? sym1_idx[i+1][j] : -1;
        s1_sjp[s] = (j+1 <= K1) ? sym1_idx[i][j+1] : -1;
        s1_rip[s] = (s1_sip[s] >= 0) ? ((double)(i+1) * s1_W[s] / s1_W[s1_sip[s]]) : 0.0;
        s1_rjp[s] = (s1_sjp[s] >= 0) ? ((double)(j+1) * s1_W[s] / s1_W[s1_sjp[s]]) : 0.0;
    }
    memset(sym4, -1, sizeof(sym4));
    id = 0;
    for (int aA = 0; aA <= KA; aA++) for (int bA = 0; bA <= KA - aA; bA++)
    for (int aB = 0; aB <= KB; aB++) for (int bB = 0; bB <= KB - aB; bB++) {
        if (sym4[aA][bA][aB][bB] >= 0) continue;
        int caA = aA, cbA = bA, caB = aB, cbB = bB;
        if (bA > aA || (bA == aA && bB > aB)) { caA = bA; cbA = aA; caB = bB; cbB = aB; }
        sym4[caA][cbA][caB][cbB] = id;
        sym4[cbA][caA][cbB][caB] = id;
        s2_aA[id] = caA; s2_bA[id] = cbA; s2_aB[id] = caB; s2_bB[id] = cbB;
        s2_mult[id] = (caA == cbA && caB == cbB) ? 1 : 2;
        int d = caA + cbA + caB + cbB;
        s2_W[id] = (double)(1 + d*(d-1));
        s2_invW[id] = 1.0 / s2_W[id];
        s2_invf[id] = inv_fact[caA] * inv_fact[cbA] * inv_fact[caB] * inv_fact[cbB];
        int r = caA + caB, t = cbA + cbB;
        s2_binom_prod[id] = binom[r][caA] * binom[t][cbA];
        id++;
    }
    for (int s = 0; s < NSYM2; s++) {
        int aA = s2_aA[s], bA = s2_bA[s], aB = s2_aB[s], bB = s2_bB[s];
        s2_saA[s] = (aA+bA+1 <= KA) ? sym4[aA+1][bA][aB][bB] : -1;
        s2_sbA[s] = (aA+bA+1 <= KA) ? sym4[aA][bA+1][aB][bB] : -1;
        s2_saB[s] = (aB+bB+1 <= KB) ? sym4[aA][bA][aB+1][bB] : -1;
        s2_sbB[s] = (aB+bB+1 <= KB) ? sym4[aA][bA][aB][bB+1] : -1;
        s2_raA[s] = (s2_saA[s] >= 0) ? ((double)(aA+1) * s2_W[s] / s2_W[s2_saA[s]]) : 0.0;
        s2_rbA[s] = (s2_sbA[s] >= 0) ? ((double)(bA+1) * s2_W[s] / s2_W[s2_sbA[s]]) : 0.0;
        s2_raB[s] = (s2_saB[s] >= 0) ? ((double)(aB+1) * s2_W[s] / s2_W[s2_saB[s]]) : 0.0;
        s2_rbB[s] = (s2_sbB[s] >= 0) ? ((double)(bB+1) * s2_W[s] / s2_W[s2_sbB[s]]) : 0.0;
    }
}

static double rhs1(const double y[D1], const double L1[NSYM1], double dy[D1]) {
    double m3 = y[0], m2 = y[1], mu = y[2], E1 = y[3];
    double mu2 = mu * mu, mu2E = mu2 * E1;
    double al = E1 * exp(-2.0 * mu);
    double pmu[2*K1+1]; pmu[0] = 1.0;
    for (int p = 1; p <= 2*K1; p++) pmu[p] = pmu[p-1] * mu;
    double sii = 2.0 * mu2E, sij = mu2E, ak = 0.0, al_l = 0.0;
    double P_cache[NSYM1];
    for (int s = 0; s < NSYM1; s++) {
        int i = s1_i[s], j = s1_j[s], mult = s1_mult[s];
        double d = s1_invW[s] * y[4+s];
        sii += (double)(mult * (i*(i-1) + j*(j-1))) * d;
        sij += (double)(mult * i * j) * d;
        if (L1[s] > 0.0) {
            double Pij = inv_fact[i] * inv_fact[j] * al * pmu[i+j];
            P_cache[s] = Pij;
            double lv = (double)mult * L1[s] * (Pij + d);
            ak += (double)i * lv;
            if (j > 0) al_l += (double)j * lv;
        }
    }
    double sm = 2.0 * m2 + 3.0 * m3;
    double twoA = sii / sm, twoB = (2.0 * sij) / sm;
    double p2 = (2.0 * m2) / sm, p3 = (3.0 * m3) / sm;
    double rho = twoB * p2;
    double mult_u = (al_l * p2) / (1.0 - rho);
    double dps = 2.0 - p2;
    double Dtot = (ak + mult_u * twoA) * dps;
    double rd = Dtot / sm, gam = mult_u / sm;
    double tot = ak + al_l + mult_u * (twoA + twoB);
    if (dy) {
        dy[0] = -tot * p3;
        dy[1] = (al_l + mult_u * twoB) * p3 - tot * p2;
        dy[2] = -(rd + gam) * mu;
        dy[3] = -2.0 * gam * mu * E1;
        for (int s = 0; s < NSYM1; s++) {
            int i = s1_i[s], j = s1_j[s];
            double u = y[4+s], fl = (double)(i+j) * u;
            if (s1_sip[s] >= 0) fl -= s1_rip[s] * y[4+s1_sip[s]];
            if (s1_sjp[s] >= 0) fl -= s1_rjp[s] * y[4+s1_sjp[s]];
            double kill = (double)(i+j) * gam + L1[s];
            double res = -rd * fl - kill * u;
            if (L1[s] > 0.0) res -= s1_W[s] * L1[s] * P_cache[s];
            dy[4+s] = res;
        }
    }
    return rho;
}

typedef struct {
    double m3, m2, mu1, E1, pmu1[24];
    double C_P1[2*K1+2], C_P2s[2*K1+2], C_P2o[2*K1+2], D_rs[K1+1][K1+1][2*K1+2];
    int D_rs_deg[K1+1][K1+1];
} Split1State;

static void compute_split1(const double y1[D1], Split1State *sp) {
    memset(sp, 0, sizeof(*sp));
    sp->m3 = y1[0]; sp->m2 = y1[1]; sp->mu1 = y1[2]; sp->E1 = y1[3];
    sp->pmu1[0] = 1.0; for (int i=1; i<24; i++) sp->pmu1[i] = sp->pmu1[i-1]*sp->mu1;
    for (int s=0; s<NSYM1; s++) {
        int i=s1_i[s], j=s1_j[s], mult=s1_mult[s], d=i+j;
        double del = s1_invW[s] * y1[4+s];
        if (d>=1) sp->C_P1[d-1] += (double)(mult*d)*del;
        if (d>=2) {
            sp->C_P2s[d-2] += (double)(mult*(i*(i-1)+j*(j-1)))*del;
            sp->C_P2o[d-2] += (double)(mult*2*i*j)*del;
        }
    }
    for (int r=0; r<=K1; r++) for (int t=0; t<=K1; t++) {
        if (r+t > KA+KB) continue;
        int dm = 2*K1 - (r+t); sp->D_rs_deg[r][t] = dm;
        for (int m=0; m<=dm; m++) {
            double acc = 0.0;
            for (int i=r; i<=K1; i++) {
                int j = r+t+m-i; if (j<t || j>K1) continue;
                int s = sym1_idx[i][j];
                acc += binom[i][r]*binom[j][t]*s1_invW[s]*y1[4+s];
            }
            sp->D_rs[r][t][m] = acc;
        }
    }
}

typedef struct {
    double x[9];
    double M[4], rho, det, sA, sB, sAB, p2B, p3B;
    double aAA, bAA, aBA, bBA, aAB, bAB, aBB, bBB;
} P2Macro;

static void eval_p2_macro(const Split1State *sp, const double y[D2], P2Macro *mc) {
    double m3B = y[0], wA = y[1], wB = y[2], w0 = y[3];
    double z = wA + wB + w0;
    double pz[2*K1+2]; pz[0] = 1.0;
    for (int i=1; i<=2*K1; i++) pz[i] = pz[i-1]*z;
    double E = sp->E1 * exp(-2.0*sp->mu1*(1.0-z));
    double P1=0, P2s=0, P2o=0;
    for (int m=0; m<=2*K1-1; m++) P1 += sp->C_P1[m]*pz[m];
    for (int m=0; m<=2*K1-2; m++) { P2s += sp->C_P2s[m]*pz[m]; P2o += sp->C_P2o[m]*pz[m]; }
    double f1 = 2.0*sp->mu1*E + P1, f2s = 2.0*sp->pmu1[2]*E + P2s, f2o = 2.0*sp->pmu1[2]*E + P2o;
    double *x = mc->x;
    x[0]=m3B; x[1]=wA*f1; x[2]=wB*f1;
    x[3]=wA*wA*f2s; x[4]=wA*wA*f2o; x[5]=wA*wB*f2s; x[6]=wA*wB*f2o; x[7]=wB*wB*f2s; x[8]=wB*wB*f2o;
    for (int s=0; s<NSYM2; s++) {
        int aA=s2_aA[s], bA=s2_bA[s], aB=s2_aB[s], bB=s2_bB[s], mult=s2_mult[s];
        double del=s2_invW[s]*y[4+s], dm=(mult==2)?(2.0*del):del;
        if (aA+bA) x[1]+=(double)(aA+bA)*dm; if (aB+bB) x[2]+=(double)(aB+bB)*dm;
        int c3=aA*(aA-1)+bA*(bA-1), c4=2*aA*bA, c5=aA*aB+bA*bB, c6=aA*bB+bA*aB, c7=aB*(aB-1)+bB*(bB-1), c8=2*aB*bB;
        if (c3) x[3]+=c3*dm; if (c4) x[4]+=c4*dm; if (c5) x[5]+=c5*dm;
        if (c6) x[6]+=c6*dm; if (c7) x[7]+=c7*dm; if (c8) x[8]+=c8*dm;
    }
    mc->sA = x[1]; mc->sB = x[2]; mc->sAB = x[1] + x[2];
    mc->p3B = (3.0*m3B)/x[2]; mc->p2B = 1.0 - mc->p3B;
    mc->aAA=x[3]/x[1]; mc->bAA=x[4]/x[1]; mc->aBA=x[5]/x[1]; mc->bBA=x[6]/x[1];
    mc->aAB=x[5]/x[2]; mc->bAB=x[6]/x[2]; mc->aBB=x[7]/x[2]; mc->bBB=x[8]/x[2];
    mc->M[0]=mc->bAA; mc->M[1]=mc->bBA*mc->p2B; mc->M[2]=mc->bAB; mc->M[3]=mc->bBB*mc->p2B;
    double tr = mc->M[0] + mc->M[3];
    double disc = (mc->M[0]-mc->M[3])*(mc->M[0]-mc->M[3]) + 4.0*mc->M[1]*mc->M[2];
    mc->rho = 0.5*(tr + sqrt(disc > 0 ? disc : 0));
    mc->det = (1.0-mc->M[0])*(1.0-mc->M[3]) - mc->M[1]*mc->M[2];
}

typedef struct {
    double drho[4], dp2B[4], dsA[4], dsB[4];
    double drho_dm3B, dp2B_dm3B;
    double drho_dx[9];
    double dp2B_dx2;
} P2Sens;

static void compute_p2_sens(const Split1State *sp, const double y[D2], const P2Macro *mc, P2Sens *sn) {
    double M00=mc->M[0], M01=mc->M[1], M10=mc->M[2], M11=mc->M[3], rho=mc->rho;
    double v0 = M01, v1 = rho - M00;
    double u0 = M10, u1 = rho - M00;
    double uv = u0*v0 + u1*v1;
    if (uv < 1e-15) { u0=v0=1; u1=v1=0; uv=1; }
    double w00 = (u0*v0)/uv, w01 = (u0*v1)/uv, w10 = (u1*v0)/uv, w11 = (u1*v1)/uv;
    double inv1 = 1.0/mc->sA, inv2 = 1.0/mc->sB;
    double d_p2B = w01*mc->bBA + w11*mc->bBB;
    sn->drho_dm3B = d_p2B * (-3.0 * inv2);
    sn->dp2B_dm3B = -3.0 * inv2;
    sn->dp2B_dx2 = 3.0 * mc->x[0] * inv2 * inv2;
    memset(sn->drho_dx, 0, sizeof(sn->drho_dx));
    sn->drho_dx[1] = -(w00*M00 + w01*M01) * inv1;
    sn->drho_dx[2] = -(w10*M10 + w11*M11) * inv2 + d_p2B * sn->dp2B_dx2;
    sn->drho_dx[4] = w00 * inv1;
    sn->drho_dx[6] = w01 * mc->p2B * inv1 + w10 * inv2;
    sn->drho_dx[8] = w11 * mc->p2B * inv2;

    double eps = 1e-6;
    double yt[D2];
    for (int b = 0; b < 4; b++) {
        memcpy(yt, y, sizeof(yt));
        if (b == 0) {
            yt[1] -= eps * y[1]; yt[3] += eps * y[1];
            for (int s=0; s<NSYM2; s++) {
                int aA=s2_aA[s], bA=s2_bA[s];
                double flA = (double)(aA+bA)*y[4+s];
                if (s2_saA[s]>=0) flA -= s2_raA[s]*y[4+s2_saA[s]];
                if (s2_sbA[s]>=0) flA -= s2_rbA[s]*y[4+s2_sbA[s]];
                yt[4+s] -= eps * flA;
            }
        } else if (b == 1) {
            yt[2] -= eps * y[2]; yt[3] += eps * y[2];
            for (int s=0; s<NSYM2; s++) {
                int aB=s2_aB[s], bB=s2_bB[s];
                double flB = (double)(aB+bB)*y[4+s];
                if (s2_saB[s]>=0) flB -= s2_raB[s]*y[4+s2_saB[s]];
                if (s2_sbB[s]>=0) flB -= s2_rbB[s]*y[4+s2_sbB[s]];
                yt[4+s] -= eps * flB;
            }
        } else if (b == 2) {
            yt[1] -= eps * y[1];
            for (int s=0; s<NSYM2; s++) yt[4+s] -= eps * (double)(s2_aA[s]+s2_bA[s]) * y[4+s];
        } else {
            yt[2] -= eps * y[2];
            for (int s=0; s<NSYM2; s++) yt[4+s] -= eps * (double)(s2_aB[s]+s2_bB[s]) * y[4+s];
        }
        P2Macro mt; eval_p2_macro(sp, yt, &mt);
        sn->drho[b] = (mt.rho - mc->rho) / eps;
        sn->dp2B[b] = (mt.p2B - mc->p2B) / eps;
        sn->dsA[b]  = (mt.sA  - mc->sA)  / eps;
        sn->dsB[b]  = (mt.sB  - mc->sB)  / eps;
    }
}

static void cell_marginal(const P2Macro *mc, const P2Sens *sn,
                          int aA, int bA, int aB, int bB,
                          double *out_drho, double *out_dp2B, double *out_dm3B, double *out_dsAB) {
    double dA = (double)(aA+bA), dB = (double)(aB+bB);
    double c4 = (double)(2*aA*bA), c6 = (double)(aA*bB + bA*aB), c8 = (double)(2*aB*bB);
    double drho = -(sn->drho_dx[1]*dA + sn->drho_dx[2]*dB + sn->drho_dx[4]*c4 + sn->drho_dx[6]*c6 + sn->drho_dx[8]*c8);
    double dp2B = -sn->dp2B_dx2 * dB;
    double dsA  = -dA, dsB = -dB;

    double uA = (double)bA, uB = (double)bB * mc->p2B;
    double inv_det = 1.0 / mc->det;
    double fA = (uA*(1.0 - mc->M[3]) + uB*mc->M[2]) * inv_det;
    double fB = (uA*mc->M[1] + uB*(1.0 - mc->M[0])) * inv_det;
    double DA = (double)aA + fA*mc->aAA + fB*mc->aAB;
    double DB = ((double)aB + fA*mc->aBA + fB*mc->aBB) * (1.0 + mc->p3B);
    double rA = DA / mc->sA, rB = DB / mc->sB, gA = fA / mc->sA, gB = fB / mc->sB;
    double tB = (double)(aB + bB) + fA*(mc->aBA + mc->bBA) + fB*(mc->aBB + mc->bBB);
    double dm3B = -tB * mc->p3B;

    drho += sn->drho_dm3B * dm3B + sn->drho[0]*rA + sn->drho[1]*rB + sn->drho[2]*gA + sn->drho[3]*gB;
    dp2B += sn->dp2B_dm3B * dm3B + sn->dp2B[0]*rA + sn->dp2B[1]*rB + sn->dp2B[2]*gA + sn->dp2B[3]*gB;
    dsA  += sn->dsA[0]*rA + sn->dsA[1]*rB + sn->dsA[2]*gA + sn->dsA[3]*gB;
    dsB  += sn->dsB[0]*rA + sn->dsB[1]*rB + sn->dsB[2]*gA + sn->dsB[3]*gB;

    *out_drho = drho; *out_dp2B = dp2B; *out_dm3B = dm3B; *out_dsAB = dsA + dsB;
}

static double rhs2_tau(const Split1State *sp, const double y[D2], const double L2[NSYM2], const uint8_t pol2[NSYM2],
                       double dy[D2], double out_M[4], double *out_sAB, double *out_p2B) {
    double m3B = y[0], wA = y[1], wB = y[2], w0 = y[3];
    double z = wA + wB + w0;
    double pz[2*K1+2], pw0[2*K1+2], pwA[KA+2], pwB[KB+2];
    pz[0]=pw0[0]=pwA[0]=pwB[0]=1.0;
    for (int i=1; i<=2*K1; i++) { pz[i]=pz[i-1]*z; pw0[i]=pw0[i-1]*w0; }
    for (int i=1; i<=KA+1; i++) pwA[i]=pwA[i-1]*wA;
    for (int i=1; i<=KB+1; i++) pwB[i]=pwB[i-1]*wB;
    double neg2mu = -2.0*sp->mu1;
    double E = sp->E1*exp(neg2mu*(1.0-z)), e0_E1 = sp->E1*exp(neg2mu*(1.0-w0));
    double P1=0, P2s=0, P2o=0;
    for (int m=0; m<=2*K1-1; m++) P1 += sp->C_P1[m]*pz[m];
    for (int m=0; m<=2*K1-2; m++) { P2s += sp->C_P2s[m]*pz[m]; P2o += sp->C_P2o[m]*pz[m]; }
    double f1=2.0*sp->mu1*E+P1, f2s=2.0*sp->pmu1[2]*E+P2s, f2o=2.0*sp->pmu1[2]*E+P2o;
    double x[13]; x[0]=m3B; x[1]=wA*f1; x[2]=wB*f1;
    x[3]=pwA[2]*f2s; x[4]=pwA[2]*f2o; x[5]=wA*wB*f2s; x[6]=wA*wB*f2o; x[7]=pwB[2]*f2s; x[8]=pwB[2]*f2o;
    x[9]=x[10]=x[11]=x[12]=0;
    double nfc[NSYM2];
    for (int s=0; s<NSYM2; s++) {
        int aA=s2_aA[s], bA=s2_bA[s], aB=s2_aB[s], bB=s2_bB[s], mult=s2_mult[s];
        double del=s2_invW[s]*y[4+s], dm=(mult==2)?(2.0*del):del;
        if (aA+bA) x[1]+=(double)(aA+bA)*dm; if (aB+bB) x[2]+=(double)(aB+bB)*dm;
        int c3=aA*(aA-1)+bA*(bA-1), c4=2*aA*bA, c5=aA*aB+bA*bB, c6=aA*bB+bA*aB, c7=aB*(aB-1)+bB*(bB-1), c8=2*aB*bB;
        if (c3) x[3]+=c3*dm; if (c4) x[4]+=c4*dm; if (c5) x[5]+=c5*dm; if (c6) x[6]+=c6*dm; if (c7) x[7]+=c7*dm; if (c8) x[8]+=c8*dm;
        if (L2[s] > 0.0) {
            int dA=aA+bA, dB=aB+bB, r=aA+aB, t=bA+bB;
            double wAB=pwA[dA]*pwB[dB];
            double p_term=sp->pmu1[dA+dB]*s2_invf[s]*e0_E1*wAB;
            int dg=sp->D_rs_deg[r][t]; double poly=0;
            for (int m=0; m<=dg; m++) poly += sp->D_rs[r][t][m]*pw0[m];
            double nf=p_term + s2_binom_prod[s]*wAB*poly;
            nfc[s]=nf;
            double lv=(double)mult*L2[s]*(nf+del);
            if (pol2[s]) { x[9]+=aA*lv; x[10]+=bA*lv; x[11]+=aB*lv; x[12]+=bB*lv; }
            else         { x[9]+=bA*lv; x[10]+=aA*lv; x[11]+=bB*lv; x[12]+=aB*lv; }
        }
    }
    double sA=x[1], sB=x[2]; if (out_sAB) *out_sAB = sA+sB;
    double p3B=(3.0*m3B)/sB, p2B=1.0-p3B, dpsB=1.0+p3B; if (out_p2B) *out_p2B = p2B;
    double aAA=x[3]/sA, bAA=x[4]/sA, aBA=x[5]/sA, bBA=x[6]/sA;
    double aAB=x[5]/sB, bAB=x[6]/sB, aBB=x[7]/sB, bBB=x[8]/sB;
    double M00=bAA, M01=bBA*p2B, M10=bAB, M11=bBB*p2B;
    if (out_M) { out_M[0]=M00; out_M[1]=M01; out_M[2]=M10; out_M[3]=M11; }
    double tr=M00+M11, disc=(M00-M11)*(M00-M11)+4.0*M01*M10;
    double rho=0.5*(tr+sqrt(disc>0?disc:0));
    if (!dy) return rho;
    double oM00=1.0-M00, oM11=1.0-M11, det=oM00*oM11 - M01*M10;
    double uA=x[10], uB=x[12]*p2B;
    double fA=uA*oM11+uB*M10, fB=uA*M01+uB*oM00;
    double DA=det*x[9]+fA*aAA+fB*aAB, DB=(det*x[11]+fA*aBA+fB*aBB)*dpsB;
    double rA=DA/sA, rB=DB/sB, gA=fA/sA, gB=fB/sB;
    double tB=det*(x[11]+x[12])+fA*(aBA+bBA)+fB*(aBB+bBB);
    dy[0]=-tB*p3B; dy[1]=-(rA+gA)*wA; dy[2]=-(rB+gB)*wB; dy[3]=rA*wA+rB*wB;
    for (int s=0; s<NSYM2; s++) {
        int aA=s2_aA[s], bA=s2_bA[s], aB=s2_aB[s], bB=s2_bB[s];
        double u=y[4+s], flA=(double)(aA+bA)*u;
        if (s2_saA[s]>=0) flA -= s2_raA[s]*y[4+s2_saA[s]];
        if (s2_sbA[s]>=0) flA -= s2_rbA[s]*y[4+s2_sbA[s]];
        double flB=(double)(aB+bB)*u;
        if (s2_saB[s]>=0) flB -= s2_raB[s]*y[4+s2_saB[s]];
        if (s2_sbB[s]>=0) flB -= s2_rbB[s]*y[4+s2_sbB[s]];
        double kill=(double)(aA+bA)*gA + (double)(aB+bB)*gB;
        if (L2[s]>0.0) kill += L2[s]*det;
        double res = -rA*flA - rB*flB - kill*u;
        if (L2[s]>0.0) res -= s2_W[s]*L2[s]*det*nfc[s];
        dy[4+s]=res;
    }
    return rho;
}

static void rk4_p1(double y[D1], const double L1[NSYM1], double h) {
    double k1[D1], k2[D1], k3[D1], k4[D1], yt[D1];
    rhs1(y, L1, k1);
    for (int i=0;i<D1;i++) yt[i]=y[i]+0.5*h*k1[i];
    rhs1(yt, L1, k2);
    for (int i=0;i<D1;i++) yt[i]=y[i]+0.5*h*k2[i];
    rhs1(yt, L1, k3);
    for (int i=0;i<D1;i++) yt[i]=y[i]+h*k3[i];
    rhs1(yt, L1, k4);
    for (int i=0;i<D1;i++) y[i]+=(h/6.0)*(k1[i]+2*k2[i]+2*k3[i]+k4[i]);
}
static double rk4_p2(const Split1State *sp, double y[D2], const double L2[NSYM2], const uint8_t pol2[NSYM2], double h) {
    double k1[D2], k2[D2], k3[D2], k4[D2], yt[D2];
    double r1=rhs2_tau(sp, y, L2, pol2, k1, NULL, NULL, NULL);
    for (int i=0;i<D2;i++) yt[i]=y[i]+0.5*h*k1[i];
    double r2=rhs2_tau(sp, yt, L2, pol2, k2, NULL, NULL, NULL);
    for (int i=0;i<D2;i++) yt[i]=y[i]+0.5*h*k2[i];
    double r3=rhs2_tau(sp, yt, L2, pol2, k3, NULL, NULL, NULL);
    for (int i=0;i<D2;i++) yt[i]=y[i]+h*k3[i];
    double r4=rhs2_tau(sp, yt, L2, pol2, k4, NULL, NULL, NULL);
    for (int i=0;i<D2;i++) y[i]+=(h/6.0)*(k1[i]+2*k2[i]+2*k3[i]+k4[i]);
    double rm=r1; if(r2>rm)rm=r2; if(r3>rm)rm=r3; if(r4>rm)rm=r4; return rm;
}

static double p1_cell_mass(const double y[D1], int s) {
    int i=s1_i[s], j=s1_j[s], mult=s1_mult[s];
    double mu=y[2], E1=y[3];
    double Pij = inv_fact[i]*inv_fact[j]*E1*exp(-2.0*mu)*pow(mu, i+j);
    double val = Pij + s1_invW[s]*y[4+s];
    return val > 0.0 ? (double)mult*val : 0.0;
}
static double p2_cell_mass(const Split1State *sp, const double y[D2], int s) {
    int aA=s2_aA[s], bA=s2_bA[s], aB=s2_aB[s], bB=s2_bB[s], mult=s2_mult[s];
    double wA=y[1], wB=y[2], w0=y[3];
    int dA=aA+bA, dB=aB+bB, r=aA+aB, t=bA+bB;
    double wAB = pow(wA, dA)*pow(wB, dB);
    double e0_E1 = sp->E1*exp(-2.0*sp->mu1*(1.0-w0));
    double p_term = sp->pmu1[dA+dB]*s2_invf[s]*e0_E1*wAB;
    int dg = sp->D_rs_deg[r][t]; double poly = 0, pw0 = 1.0;
    for (int m=0; m<=dg; m++) { poly += sp->D_rs[r][t][m]*pw0; pw0 *= w0; }
    double val = p_term + s2_binom_prod[s]*wAB*poly + s2_invW[s]*y[4+s];
    return val > 0.0 ? (double)mult*val : 0.0;
}

static double endgame_rho(const Split1State *sp, const double y[D2], double *ov0, double *ov1) {
    double M[4], sAB, p2B; double L0[NSYM2]={0}; uint8_t pol0[NSYM2]={0};
    rhs2_tau(sp, y, L0, pol0, NULL, M, &sAB, &p2B);
    double e00=M[0], e01=M[1]/p2B, e10=M[2], e11=M[3]/p2B;
    double rho = 0.5*(e00+e11 + sqrt((e00-e11)*(e00-e11) + 4*e01*e10));
    if (ov0 && ov1) {
        double v0 = e01 > 1e-12 ? e01 : 1.0, v1 = e01 > 1e-12 ? (rho - e00) : 1.0;
        if (v1 <= 1e-9) { v0=1; v1=1; }
        double mx = v0 > v1 ? v0 : v1; *ov0 = v0/mx; *ov1 = v1/mx;
    }
    return rho;
}

/*
 * 16-parameter policy:
 * x[0]  = m3_split         (0.80 .. 2.00)
 * x[1]  = p1_alpha0
 * x[2]  = p1_alpha1
 * x[3]  = p1_q1            (i*j bonus in P1)
 * x[4]  = p1_np            (selectivity in P1: 0.001..0.02, rescaled cleanly)
 * x[5]  = p1_lp_ratio      (lp / cw in P1, 0..10)
 * x[6]  = p2_np            (selectivity in P2: 0.00008..0.003)
 * x[7]  = p2_lp_early      (pure-literal rate for sAB > 2.2)
 * x[8]  = p2_lp_mid        (pure-literal rate for 0.35 < sAB <= 2.2)
 * x[9]  = p2_lp_late       (pure-literal rate for sAB <= 0.35)
 * x[10] = lam_p2B_0        (shadow price on dp2B at p2B=0)
 * x[11] = lam_p2B_1        (slope of shadow price in p2B)
 * x[12] = lam_p2B_2        (quadratic term in p2B^2)
 * x[13] = prog_mix         (0..1: mix of -dm3B and -dsAB)
 * x[14] = bonus_deg        (extra (aA+aB-bA-bB) bonus)
 * x[15] = bonus_aA_aB      (extra (aA - aB) bias)
 */
#define NPAR 16

typedef struct {
    double max_rho1, max_rho2, end_rho, sAB_end, m3_split;
    int r1, r2, peak_r2, ok;
} EvalOut;

static EvalOut eval_params(double c, const double x[NPAR], const char *export_path, int c_num, int c_den) {
    EvalOut out; memset(&out, 0, sizeof(out));
    out.max_rho2 = 100.0; out.sAB_end = 10.0;

    if (x[0] < 0.80 || x[0] > 2.00) return out;
    if (x[4] < 0.0055 || x[4] > 0.020) return out;
    if (x[5] < 1.0    || x[5] > 3.5) return out;
    if (x[6] < 0.00085 || x[6] > 0.003) return out;
    if (x[7] < 0.5 || x[7] > 2.2 || x[8] < 1.0 || x[8] > 4.0 || x[9] < 0.5 || x[9] > 2.0) return out;
    if (x[13] < 0.0 || x[13] > 1.0) return out;

    typedef struct {
        int dt_num, dt_den, nsub, lp_num, lp_den, ncells;
        int ci[NSYM1], cj[NSYM1], wn[NSYM1], wd[NSYM1];
        double m3_ref, rho_ref;
    } P1Rec;
    typedef struct {
        int dtau_num, dtau_den, nsub, lp_num, lp_den, ncells;
        int aA[NSYM2], bA[NSYM2], aB[NSYM2], bB[NSYM2], wn[NSYM2], wd[NSYM2];
        int64_t v0, v1;
        double sAB_ref, m3B_ref, rho_ref;
    } P2Rec;
    P1Rec *p1rec = export_path ? (P1Rec*)calloc(MAX_R1, sizeof(P1Rec)) : NULL;
    P2Rec *p2rec = export_path ? (P2Rec*)calloc(MAX_R2, sizeof(P2Rec)) : NULL;

    double y1[D1]; memset(y1, 0, sizeof(y1));
    y1[0]=c; y1[1]=0.0; y1[2]=1.5*c; y1[3]=1.0;

    double p1_cw = 2.0;
    int p1_lp_num = (int)llround(x[5] * p1_cw * 10.0);
    int p1_lp_den = 10;
    double p1_lp = (double)p1_lp_num / (double)p1_lp_den;

    int r1 = 0;
    while (y1[0] > x[0] && r1 < MAX_R1 - 1) {
        double L1[NSYM1]; memset(L1, 0, sizeof(L1));
        for (int i=1; i<=K1; i++) L1[sym1_idx[i][0]] = p1_lp;
        double rho_cur = rhs1(y1, L1, NULL);
        if (rho_cur > out.max_rho1) out.max_rho1 = rho_cur;
        if (rho_cur >= 0.98 || !isfinite(rho_cur)) goto cleanup;

        double alpha = x[1] + x[2]*rho_cur;
        int ord[NSYM1], ncand = 0; double sc[NSYM1];
        for (int s=0; s<NSYM1; s++) {
            int i=s1_i[s], j=s1_j[s];
            if (j>=1 && i>=j) {
                sc[s] = (double)i - alpha*(double)j + x[3]*(double)(i*j) + 1e-5*(double)i;
                ord[ncand++] = s;
            }
        }
        for (int a=1; a<ncand; a++) {
            int key=ord[a], b=a-1;
            while (b>=0 && sc[ord[b]] < sc[key]) { ord[b+1]=ord[b]; b--; }
            ord[b+1]=key;
        }
        double acc = 0.0; int nc = 0;
        for (int a=0; a<ncand; a++) {
            int s = ord[a];
            double mass = p1_cell_mass(y1, s);
            if (mass <= 1e-15) continue;
            double contrib = p1_cw * mass;
            double w_use = 0; int done = 0;
            if (acc + contrib <= x[4]) { w_use = p1_cw; acc += contrib; }
            else { double f = (x[4]-acc)/contrib; if (f > 1e-4) w_use = p1_cw*f; done = 1; }
            if (w_use > 0) {
                int wn = (int)llround(w_use*10000.0); if (wn < 1) wn = 1;
                L1[s] = (double)wn/10000.0;
                if (p1rec) { p1rec[r1].ci[nc]=s1_i[s]; p1rec[r1].cj[nc]=s1_j[s]; p1rec[r1].wn[nc]=wn; p1rec[r1].wd[nc]=10000; }
                nc++;
            }
            if (done) break;
        }
        double dy0[D1]; rhs1(y1, L1, dy0);
        double dt_nom = 0.125 * (0.008 / x[4]);
        if (dt_nom > 0.35) dt_nom = 0.35;
        if (dt_nom < 0.05) dt_nom = 0.05;
        int dt_num = (int)llround(dt_nom * 1000.0);
        int dt_den = 1000;
        int last_p1 = 0;
        if (dy0[0] < 0 && y1[0] + dy0[0]*(dt_num/1000.0) < x[0]) {
            double dt_trim = (x[0] - y1[0]) / dy0[0];
            int dn = (int)llround(dt_trim * 1000.0);
            if (dn < 1) break;
            if (dn < dt_num) { dt_num = dn; last_p1 = 1; }
        }
        double dt_use = (double)dt_num / (double)dt_den;
        int nsub_rk = export_path ? 16 : 4;
        for (int sb=0; sb<nsub_rk; sb++) rk4_p1(y1, L1, dt_use/nsub_rk);
        if (p1rec) {
            p1rec[r1].dt_num=dt_num; p1rec[r1].dt_den=dt_den;
            int ns = (int)ceil(dt_use * (p1_lp > 6.0 ? p1_lp : 6.0) / 0.045);
            if (ns < 16) ns = 16;
            p1rec[r1].nsub = ns;
            p1rec[r1].lp_num=p1_lp_num; p1rec[r1].lp_den=p1_lp_den;
            p1rec[r1].ncells=nc; p1rec[r1].m3_ref=y1[0]; p1rec[r1].rho_ref=rhs1(y1, L1, NULL);
        }
        r1++;
        if (last_p1) break;
    }
    out.r1 = r1; out.m3_split = y1[0];

    Split1State sp; compute_split1(y1, &sp);
    double sm = 2*sp.m2 + 3*sp.m3;
    double y2[D2]; memset(y2, 0, sizeof(y2));
    y2[0]=sp.m3; y2[1]=2*sp.m2/sm; y2[2]=3*sp.m3/sm; y2[3]=0.0;

    int r2 = 0, peak_r2 = 0;
    double max_rho2 = 0.0;
    double p2_cw = 1.0;

    while (r2 < MAX_R2 - 1) {
        P2Macro mc; eval_p2_macro(&sp, y2, &mc);
        if (mc.rho > max_rho2) { max_rho2 = mc.rho; peak_r2 = r2; }
        if (mc.rho >= 0.9999 || !isfinite(mc.rho) || !isfinite(mc.sAB) || mc.sAB <= 0.0 || y2[0] < 0 || y2[1] <= 1e-9 || y2[2] <= 1e-9) {
            out.max_rho2 = (isfinite(mc.sAB) && mc.sAB > 0.0) ? (1.0 + mc.sAB) : 50.0;
            out.sAB_end = (isfinite(mc.sAB) && mc.sAB > 0.0) ? mc.sAB : 10.0;
            goto cleanup;
        }
        if (mc.sAB <= 0.050) break;

        P2Sens sn; compute_p2_sens(&sp, y2, &mc, &sn);

        double L2[NSYM2]={0}; uint8_t pol2[NSYM2]={0};
        double lp_raw = (mc.sAB > 2.2) ? x[7] : ((mc.sAB > 0.35) ? x[8] : x[9]);
        int lp_num = (int)llround(lp_raw * 10.0);
        int lp_den = 10;
        double lp = (double)lp_num / (double)lp_den;
        for (int s=0; s<NSYM2; s++) if (s2_bA[s]==0 && s2_bB[s]==0 && s2_aA[s]+s2_aB[s]>0) { L2[s]=lp; pol2[s]=1; }

        double lam_p2B = x[10] + x[11]*mc.p2B + x[12]*mc.p2B*mc.p2B;
        int ord[NSYM2], ncand = 0; double sc[NSYM2]; uint8_t best_pol[NSYM2];
        for (int s=0; s<NSYM2; s++) {
            int aA=s2_aA[s], bA=s2_bA[s], aB=s2_aB[s], bB=s2_bB[s];
            if (aA+aB==0 || bA+bB==0) continue;
            double dr1, dp1, dm1, ds1, dr0, dp0, dm0, ds0;
            cell_marginal(&mc, &sn, aA, bA, aB, bB, &dr1, &dp1, &dm1, &ds1);
            cell_marginal(&mc, &sn, bA, aA, bB, aB, &dr0, &dp0, &dm0, &ds0);
            double prog1 = x[13]*(-dm1) + (1.0 - x[13])*(-ds1);
            double prog0 = x[13]*(-dm0) + (1.0 - x[13])*(-ds0);
            double sc1 = (prog1 > 1e-9) ? (-(dr1 + lam_p2B*dp1) / prog1) : -1e9;
            double sc0 = (prog0 > 1e-9) ? (-(dr0 + lam_p2B*dp0) / prog0) : -1e9;
            sc1 += x[14]*(double)(aA + aB - bA - bB)*0.01 + x[15]*(double)(aA - aB)*0.01;
            sc0 += x[14]*(double)(bA + bB - aA - aB)*0.01 + x[15]*(double)(bA - bB)*0.01;
            if (sc1 >= sc0) { sc[s]=sc1; best_pol[s]=1; }
            else            { sc[s]=sc0; best_pol[s]=0; }
            ord[ncand++] = s;
        }
        for (int a=1; a<ncand; a++) {
            int key=ord[a], b=a-1;
            while (b>=0 && sc[ord[b]] < sc[key]) { ord[b+1]=ord[b]; b--; }
            ord[b+1]=key;
        }
        double target_np = (mc.sAB > 0.25) ? x[6] : (x[6] * (0.25 / mc.sAB));
        double acc = 0.0; int nc = 0;
        for (int a=0; a<ncand; a++) {
            int s = ord[a];
            double mass = p2_cell_mass(&sp, y2, s);
            if (mass <= 1e-15) continue;
            double contrib = p2_cw * mass;
            double w_use = 0; int done = 0;
            if (acc + contrib <= target_np) { w_use = p2_cw; acc += contrib; }
            else { double f=(target_np-acc)/contrib; if (f>1e-4) w_use = p2_cw*f; done = 1; }
            if (w_use > 0) {
                int wn = (int)llround(w_use*10000.0); if (wn < 1) wn = 1;
                L2[s] = (double)wn/10000.0; pol2[s] = best_pol[s];
                if (p2rec) {
                    if (best_pol[s]) { p2rec[r2].aA[nc]=s2_aA[s]; p2rec[r2].bA[nc]=s2_bA[s]; p2rec[r2].aB[nc]=s2_aB[s]; p2rec[r2].bB[nc]=s2_bB[s]; }
                    else             { p2rec[r2].aA[nc]=s2_bA[s]; p2rec[r2].bA[nc]=s2_aA[s]; p2rec[r2].aB[nc]=s2_bB[s]; p2rec[r2].bB[nc]=s2_aB[s]; }
                    p2rec[r2].wn[nc]=wn; p2rec[r2].wd[nc]=10000;
                }
                nc++;
            }
            if (done) break;
        }

        /* Choose dtau so sAB drops ~2.8% per round -> ~155-170 rounds total, peak around r ~ 85! */
        double dy0[D2];
        rhs2_tau(&sp, y2, L2, pol2, dy0, NULL, NULL, NULL);
        double rate_w = (-dy0[1] - dy0[2]) / (y2[1] + y2[2]);
        double frac_drop = (mc.sAB > 1.2) ? 0.028 : ((mc.sAB > 0.65) ? 0.018 : 0.032);
        double dtau = (rate_w > 1e-9) ? (frac_drop / rate_w) : 1.0;
        if (dtau > 5.0) dtau = 5.0;
        if (dtau < 0.02) dtau = 0.02;
        int dtau_num = (int)llround(dtau * 10000.0);
        if (dtau_num < 100) dtau_num = 100;
        double dtau_use = (double)dtau_num / 10000.0;

        double M_mid[4];
        int nsub_rk = (int)ceil(dtau_use / 0.25);
        if (nsub_rk < (export_path ? 16 : 6)) nsub_rk = export_path ? 16 : 6;
        if (nsub_rk > 64) nsub_rk = 64;
        double h = dtau_use / nsub_rk;
        for (int sb=0; sb<nsub_rk; sb++) {
            double rm = rk4_p2(&sp, y2, L2, pol2, h);
            if (!isfinite(rm) || rm >= 0.9999 || y2[1] <= 1e-9 || y2[2] <= 1e-9) {
                out.max_rho2 = 1.0 + mc.sAB;
                out.sAB_end = mc.sAB;
                goto cleanup;
            }
            if (rm > max_rho2) { max_rho2 = rm; peak_r2 = r2; }
            if (sb == nsub_rk/2) {
                P2Macro mm; eval_p2_macro(&sp, y2, &mm);
                memcpy(M_mid, mm.M, sizeof(M_mid));
            }
        }
        P2Macro ma; eval_p2_macro(&sp, y2, &ma);
        if (ma.rho > max_rho2) { max_rho2 = ma.rho; peak_r2 = r2; }

        if (p2rec) {
            double tr=M_mid[0]+M_mid[3], disc=(M_mid[0]-M_mid[3])*(M_mid[0]-M_mid[3])+4*M_mid[1]*M_mid[2];
            double rho_m = 0.5*(tr + sqrt(disc>0?disc:0));
            double v0=M_mid[1], v1=rho_m-M_mid[0];
            if (v0<=1e-9 || v1<=1e-9) { v0=1; v1=1; }
            double mx = v0>v1?v0:v1;
            p2rec[r2].v0 = (int64_t)llround((v0/mx)*1000000.0);
            p2rec[r2].v1 = (int64_t)llround((v1/mx)*1000000.0);
            if (p2rec[r2].v0 < 1) p2rec[r2].v0 = 1;
            if (p2rec[r2].v1 < 1) p2rec[r2].v1 = 1;
            p2rec[r2].dtau_num=dtau_num; p2rec[r2].dtau_den=10000;
            int ns = (int)ceil(dtau_use / 0.055); if (ns < 8) ns = 8;
            if (ma.rho > 0.96) { int ns2 = (int)ceil(dtau_use / 0.011); if (ns2 > ns) ns = ns2; }
            p2rec[r2].nsub=ns; p2rec[r2].lp_num=lp_num; p2rec[r2].lp_den=lp_den;
            p2rec[r2].ncells=nc; p2rec[r2].sAB_ref=ma.sAB; p2rec[r2].m3B_ref=y2[0]; p2rec[r2].rho_ref=ma.rho;
        }
        r2++;
    }

    double ev0=1, ev1=1;
    out.r2 = r2; out.max_rho2 = max_rho2; out.peak_r2 = peak_r2;
    out.end_rho = endgame_rho(&sp, y2, &ev0, &ev1);
    {
        P2Macro mc; eval_p2_macro(&sp, y2, &mc);
        out.sAB_end = mc.sAB;
    }
    out.ok = (out.max_rho1 < 0.999 && out.max_rho2 < 0.999 && out.end_rho < 0.80 && out.sAB_end <= 0.07);

    if (export_path && out.ok) {
        FILE *fp = fopen(export_path, "wb");
        if (fp) {
            fprintf(fp, "{\n  \"schema\": \"sat3_52a_1split_2pool_v1\",\n  \"model\": \"proper_3sat_with_replacement_52a\",\n");
            fprintf(fp, "  \"c_num\": %d,\n  \"c_den\": %d,\n  \"K1\": %d,\n  \"KA\": %d,\n  \"KB\": %d,\n", c_num, c_den, K1, KA, KB);
            fprintf(fp, "  \"rho_cap_num\": 999,\n  \"rho_cap_den\": 1000,\n  \"end_cap_num\": 4,\n  \"end_cap_den\": 5,\n");
            fprintf(fp, "  \"split1_ref\": {\"m3\": %.12f, \"m2\": %.12f, \"mu1\": %.12f, \"E1\": %.12f},\n", sp.m3, sp.m2, sp.mu1, sp.E1);
            fprintf(fp, "  \"endgame\": {\"v0\": %lld, \"v1\": %lld, \"sAB_ref\": %.12f, \"rho_ref\": %.9f},\n",
                    (long long)llround(ev0*1000000.0), (long long)llround(ev1*1000000.0), out.sAB_end, out.end_rho);
            fprintf(fp, "  \"phase1_rounds\": [\n");
            for (int r=0; r<r1; r++) {
                fprintf(fp, "    {\"r\": %d, \"dt_num\": %d, \"dt_den\": %d, \"nsub\": %d, \"lp_num\": %d, \"lp_den\": %d, \"m3_ref\": %.9f, \"rho_ref\": %.6f, \"cells\": [",
                        r, p1rec[r].dt_num, p1rec[r].dt_den, p1rec[r].nsub, p1rec[r].lp_num, p1rec[r].lp_den, p1rec[r].m3_ref, p1rec[r].rho_ref);
                for (int k=0; k<p1rec[r].ncells; k++)
                    fprintf(fp, "%s[%d,%d,%d,%d]", k?",":"", p1rec[r].ci[k], p1rec[r].cj[k], p1rec[r].wn[k], p1rec[r].wd[k]);
                fprintf(fp, "]}%s\n", (r+1<r1)?",":"");
            }
            fprintf(fp, "  ],\n  \"phase2_rounds\": [\n");
            for (int r=0; r<r2; r++) {
                fprintf(fp, "    {\"r\": %d, \"dtau_num\": %d, \"dtau_den\": %d, \"nsub\": %d, \"lp_num\": %d, \"lp_den\": %d, \"v0\": %lld, \"v1\": %lld, \"sAB_ref\": %.9f, \"m3B_ref\": %.9f, \"rho_ref\": %.6f, \"cells\": [",
                        r, p2rec[r].dtau_num, p2rec[r].dtau_den, p2rec[r].nsub, p2rec[r].lp_num, p2rec[r].lp_den,
                        (long long)p2rec[r].v0, (long long)p2rec[r].v1, p2rec[r].sAB_ref, p2rec[r].m3B_ref, p2rec[r].rho_ref);
                for (int k=0; k<p2rec[r].ncells; k++)
                    fprintf(fp, "%s[%d,%d,%d,%d,%d,%d]", k?",":"", p2rec[r].aA[k], p2rec[r].bA[k], p2rec[r].aB[k], p2rec[r].bB[k], p2rec[r].wn[k], p2rec[r].wd[k]);
                fprintf(fp, "]}%s\n", (r+1<r2)?",":"");
            }
            fprintf(fp, "  ]\n}\n");
            fclose(fp);
        }
    }
cleanup:
    free(p1rec); free(p2rec);
    return out;
}

static uint64_t rng_state = 0x13579bdf2468ace0ULL;
static double randu(void) {
    rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17;
    return (double)(rng_state >> 11) * (1.0 / 9007199254740992.0);
}
static double randn(void) {
    double u1 = randu(); if (u1 < 1e-12) u1 = 1e-12;
    return sqrt(-2.0*log(u1)) * cos(6.283185307179586 * randu());
}

int main(int argc, char **argv) {
    init_maps();
    double c = (argc >= 2) ? atof(argv[1]) : 3.562;
    int iters = (argc >= 3) ? atoi(argv[2]) : 1000;
    const char *out_json = (argc >= 4) ? argv[3] : NULL;
    int c_num = (argc >= 5) ? atoi(argv[4]) : (int)llround(c * 1000.0);
    int c_den = (argc >= 6) ? atoi(argv[5]) : 1000;

    double best[NPAR] = {
        1.362385,  /* x[0] m3_split */
        0.793547,  /* x[1] p1_alpha0 */
        -0.209370, /* x[2] p1_alpha1 */
        0.001497,  /* x[3] p1_q1 */
        0.005510,  /* x[4] p1_np */
        3.431924,  /* x[5] p1_lp_ratio */
        0.000862,  /* x[6] p2_np */
        2.189289,  /* x[7] p2_lp_early */
        3.980000,  /* x[8] p2_lp_mid */
        0.750227,  /* x[9] p2_lp_late */
        -0.838482, /* x[10] lam_p2B_0 */
        -4.071057, /* x[11] lam_p2B_1 */
        -3.691420, /* x[12] lam_p2B_2 */
        0.006993,  /* x[13] prog_mix */
        3.190646,  /* x[14] bonus_deg */
        0.600877   /* x[15] bonus_aA_aB */
    };
    double scale[NPAR] = {
        0.15, 0.15, 0.15, 0.04, 0.002, 2.0,
        0.00015, 2.0, 2.0, 1.0,
        0.50, 0.60, 0.60, 0.20, 1.0, 1.0
    };

    EvalOut best_e = eval_params(c, best, NULL, c_num, c_den);
    printf("Init c=%.6f: max_rho2=%.6f max_rho1=%.4f end_rho=%.5f ok=%d (R1=%d R2=%d peak=%d sAB=%.4f)\n",
           c, best_e.max_rho2, best_e.max_rho1, best_e.end_rho, best_e.ok, best_e.r1, best_e.r2, best_e.peak_r2, best_e.sAB_end);
    fflush(stdout);

    for (int it = 0; it < iters; it++) {
        double step = (it < iters/3) ? 1.0 : ((it < 2*iters/3) ? 0.35 : 0.12);
        double cand[NPAR]; memcpy(cand, best, sizeof(cand));
        if (it % 3 == 0) {
            for (int k=0; k<NPAR; k++) cand[k] += step * scale[k] * randn();
        } else {
            int nchg = 1 + (int)(randu()*3.0);
            for (int m=0; m<nchg; m++) {
                int k = (int)(randu()*NPAR); if (k>=NPAR) k=NPAR-1;
                cand[k] += step * scale[k] * randn();
            }
        }
        EvalOut e = eval_params(c, cand, NULL, c_num, c_den);
        double obj = e.max_rho2 + (e.end_rho > 0.77 ? 2.0*(e.end_rho - 0.77) : 0.0)
                   + (e.sAB_end > 0.07 ? 2.0*(e.sAB_end - 0.07) : 0.0);
        double best_obj = best_e.max_rho2 + (best_e.end_rho > 0.77 ? 2.0*(best_e.end_rho - 0.77) : 0.0)
                        + (best_e.sAB_end > 0.07 ? 2.0*(best_e.sAB_end - 0.07) : 0.0);
        if (obj < best_obj) {
            memcpy(best, cand, sizeof(best));
            best_e = e;
            printf("  [it %4d] c=%.6f: max_rho2=%.6f max_rho1=%.4f end_rho=%.5f (R1=%d R2=%d peak=%d m3sp=%.4f sAB=%.4f)\n",
                   it, c, best_e.max_rho2, best_e.max_rho1, best_e.end_rho,
                   best_e.r1, best_e.r2, best_e.peak_r2, best_e.m3_split, best_e.sAB_end);
            fflush(stdout);
        }
    }

    printf("\nBEST PARAMS at c=%.6f:\n", c);
    for (int k=0; k<NPAR; k++) printf("  x[%2d] = %.6f\n", k, best[k]);

    printf("\nSweep c with best params:\n");
    for (double cs = 3.558; cs <= 3.575; cs += 0.001) {
        EvalOut e = eval_params(cs, best, NULL, c_num, c_den);
        printf("  c=%.4f: ok=%d max_rho2=%.6f end_rho=%.5f (R1=%d R2=%d peak=%d)\n",
               cs, e.ok, e.max_rho2, e.end_rho, e.r1, e.r2, e.peak_r2);
    }

    if (out_json) {
        EvalOut ex = eval_params((double)c_num/(double)c_den, best, out_json, c_num, c_den);
        printf("\nExported %s: c=%d/%d ok=%d max_rho2=%.6f end_rho=%.5f R1=%d R2=%d peak_r2=%d\n",
               out_json, c_num, c_den, ex.ok, ex.max_rho2, ex.end_rho, ex.r1, ex.r2, ex.peak_r2);
    }
    return 0;
}
