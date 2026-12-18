/*
 * analyze_52a.c — Replays cert_52a_schedule.json with RK4, verifies match against
 * verify_52a_exact.c, inspects firing rates / marginal sensitivities, and tests
 * exact-marginal greedy & adjoint-guided schedule optimization!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <math.h>

#define K1 14
#define NSYM1 ((K1+1)*(K1+2)/2)
#define D1 (4 + NSYM1)
#define KA 4
#define KB 8
#define NSYM2 345
#define D2 (4 + NSYM2)
#define MAX_R1 300
#define MAX_R2 300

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

/* Schedule loader from verify_52a_exact.c */
typedef struct { int r, dt_num, dt_den, nsub, lp_num, lp_den, ncells; int ci[NSYM1], cj[NSYM1], wn[NSYM1], wd[NSYM1]; } P1RoundSpec;
typedef struct { int r, dtau_num, dtau_den, nsub, lp_num, lp_den, ncells; int aA[NSYM2], bA[NSYM2], aB[NSYM2], bB[NSYM2], wn[NSYM2], wd[NSYM2]; int64_t v0, v1; } P2RoundSpec;
typedef struct { int c_num, c_den, R1, R2; P1RoundSpec p1[MAX_R1]; P2RoundSpec p2[MAX_R2]; } Schedule;

static const char *skip_ws(const char *p) { while (*p && isspace((unsigned char)*p)) p++; return p; }
static const char *find_key(const char *p, const char *key) {
    char pat[128]; snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *q = strstr(p, pat); if (!q) return NULL;
    q = skip_ws(q + strlen(pat)); if (*q != ':') return NULL;
    return skip_ws(q + 1);
}
static int parse_i64(const char **pp, int64_t *out) {
    const char *p = skip_ws(*pp); char *end = NULL;
    long long v = strtoll(p, &end, 10); if (end == p) return 0;
    *out = (int64_t)v; *pp = end; return 1;
}
static int parse_int_key(const char *obj, const char *key, int *out) {
    const char *p = find_key(obj, key); if (!p) return 0;
    int64_t v; if (!parse_i64(&p, &v)) return 0; *out = (int)v; return 1;
}
static int load_schedule(const char *path, Schedule *sc) {
    memset(sc, 0, sizeof(*sc));
    FILE *fp = fopen(path, "rb"); if (!fp) return 0;
    fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    char *buf = (char*)malloc((size_t)sz + 1);
    if ((long)fread(buf, 1, (size_t)sz, fp) != sz) { free(buf); fclose(fp); return 0; }
    buf[sz] = '\0'; fclose(fp);
    parse_int_key(buf, "c_num", &sc->c_num);
    parse_int_key(buf, "c_den", &sc->c_den);
    const char *p = find_key(buf, "phase1_rounds") + 1;
    while (1) {
        p = skip_ws(p); if (*p == ']') break; if (*p == ',') { p++; continue; }
        const char *e = strchr(p, '}'); size_t len = (size_t)(e - p + 1);
        char *tmp = (char*)malloc(len + 1); memcpy(tmp, p, len); tmp[len] = '\0';
        P1RoundSpec *rd = &sc->p1[sc->R1];
        parse_int_key(tmp, "r", &rd->r); parse_int_key(tmp, "dt_num", &rd->dt_num);
        parse_int_key(tmp, "dt_den", &rd->dt_den); parse_int_key(tmp, "nsub", &rd->nsub);
        parse_int_key(tmp, "lp_num", &rd->lp_num); parse_int_key(tmp, "lp_den", &rd->lp_den);
        const char *q = find_key(tmp, "cells") + 1;
        while (1) {
            q = skip_ws(q); if (*q == ']') break; if (*q == ',') { q++; continue; }
            q++; int64_t v[4];
            for (int k=0; k<4; k++) { parse_i64(&q, &v[k]); q = skip_ws(q); if (k<3 && *q==',') q++; }
            q++; int idx = rd->ncells++;
            rd->ci[idx]=(int)v[0]; rd->cj[idx]=(int)v[1]; rd->wn[idx]=(int)v[2]; rd->wd[idx]=(int)v[3];
        }
        free(tmp); sc->R1++; p = e + 1;
    }
    p = find_key(buf, "phase2_rounds") + 1;
    while (1) {
        p = skip_ws(p); if (*p == ']') break; if (*p == ',') { p++; continue; }
        const char *e = strchr(p, '}'); size_t len = (size_t)(e - p + 1);
        char *tmp = (char*)malloc(len + 1); memcpy(tmp, p, len); tmp[len] = '\0';
        P2RoundSpec *rd = &sc->p2[sc->R2];
        parse_int_key(tmp, "r", &rd->r); parse_int_key(tmp, "dtau_num", &rd->dtau_num);
        parse_int_key(tmp, "dtau_den", &rd->dtau_den); parse_int_key(tmp, "nsub", &rd->nsub);
        parse_int_key(tmp, "lp_num", &rd->lp_num); parse_int_key(tmp, "lp_den", &rd->lp_den);
        const char *q = find_key(tmp, "cells") + 1;
        while (1) {
            q = skip_ws(q); if (*q == ']') break; if (*q == ',') { q++; continue; }
            q++; int64_t v[6];
            for (int k=0; k<6; k++) { parse_i64(&q, &v[k]); q = skip_ws(q); if (k<5 && *q==',') q++; }
            q++; int idx = rd->ncells++;
            rd->aA[idx]=(int)v[0]; rd->bA[idx]=(int)v[1]; rd->aB[idx]=(int)v[2]; rd->bB[idx]=(int)v[3];
            rd->wn[idx]=(int)v[4]; rd->wd[idx]=(int)v[5];
        }
        free(tmp); sc->R2++; p = e + 1;
    }
    free(buf); return 1;
}

static double rhs1(const double y[D1], const double L1[NSYM1], double dy[D1], double *out_nonpure_rate, double *out_pure_rate) {
    double m3 = y[0], m2 = y[1], mu = y[2], E1 = y[3];
    double mu2 = mu * mu, mu2E = mu2 * E1;
    double al = E1 * exp(-2.0 * mu);
    double pmu[2*K1+1]; pmu[0] = 1.0;
    for (int p = 1; p <= 2*K1; p++) pmu[p] = pmu[p-1] * mu;
    double sii = 2.0 * mu2E, sij = mu2E, ak = 0.0, al_l = 0.0;
    double np_r = 0.0, pu_r = 0.0;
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
            if (j > 0) { al_l += (double)j * lv; np_r += lv; }
            else pu_r += lv;
        }
    }
    if (out_nonpure_rate) *out_nonpure_rate = np_r;
    if (out_pure_rate) *out_pure_rate = pu_r;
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

static double rhs2_tau(const Split1State *sp, const double y[D2], const double L2[NSYM2], const uint8_t pol2[NSYM2],
                       double dy[D2], double out_M[4], double *out_sAB, double *out_p2B, double *out_np, double *out_pu) {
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
    double nfc[NSYM2], np_r=0, pu_r=0;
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
            if (bA==0 && bB==0) pu_r += lv; else np_r += lv;
            if (pol2[s]) { x[9]+=aA*lv; x[10]+=bA*lv; x[11]+=aB*lv; x[12]+=bB*lv; }
            else         { x[9]+=bA*lv; x[10]+=aA*lv; x[11]+=bB*lv; x[12]+=aB*lv; }
        }
    }
    if (out_np) *out_np = np_r; if (out_pu) *out_pu = pu_r;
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
    rhs1(y, L1, k1, NULL, NULL);
    for (int i=0;i<D1;i++) yt[i]=y[i]+0.5*h*k1[i];
    rhs1(yt, L1, k2, NULL, NULL);
    for (int i=0;i<D1;i++) yt[i]=y[i]+0.5*h*k2[i];
    rhs1(yt, L1, k3, NULL, NULL);
    for (int i=0;i<D1;i++) yt[i]=y[i]+h*k3[i];
    rhs1(yt, L1, k4, NULL, NULL);
    for (int i=0;i<D1;i++) y[i]+=(h/6.0)*(k1[i]+2*k2[i]+2*k3[i]+k4[i]);
}
static double rk4_p2(const Split1State *sp, double y[D2], const double L2[NSYM2], const uint8_t pol2[NSYM2], double h) {
    double k1[D2], k2[D2], k3[D2], k4[D2], yt[D2];
    double r1=rhs2_tau(sp, y, L2, pol2, k1, NULL, NULL, NULL, NULL, NULL);
    for (int i=0;i<D2;i++) yt[i]=y[i]+0.5*h*k1[i];
    double r2=rhs2_tau(sp, yt, L2, pol2, k2, NULL, NULL, NULL, NULL, NULL);
    for (int i=0;i<D2;i++) yt[i]=y[i]+0.5*h*k2[i];
    double r3=rhs2_tau(sp, yt, L2, pol2, k3, NULL, NULL, NULL, NULL, NULL);
    for (int i=0;i<D2;i++) yt[i]=y[i]+h*k3[i];
    double r4=rhs2_tau(sp, yt, L2, pol2, k4, NULL, NULL, NULL, NULL, NULL);
    for (int i=0;i<D2;i++) y[i]+=(h/6.0)*(k1[i]+2*k2[i]+2*k3[i]+k4[i]);
    double rm=r1; if(r2>rm)rm=r2; if(r3>rm)rm=r3; if(r4>rm)rm=r4; return rm;
}

int main(int argc, char **argv) {
    init_maps();
    const char *path = (argc >= 2) ? argv[1] : "/Users/ntiruviluamala/math-wave/records/C_52a/cert_52a_schedule.json";
    Schedule *sc = (Schedule*)calloc(1, sizeof(Schedule));
    if (!load_schedule(path, sc)) { fprintf(stderr, "Load failed\n"); return 1; }
    double c = (double)sc->c_num / (double)sc->c_den;
    double y1[D1]; memset(y1, 0, sizeof(y1));
    y1[0]=c; y1[1]=0.0; y1[2]=1.5*c; y1[3]=1.0;
    double max_rho1 = 0;
    for (int r=0; r<sc->R1; r++) {
        P1RoundSpec *rd = &sc->p1[r];
        double L1[NSYM1]; memset(L1, 0, sizeof(L1));
        double lp = (double)rd->lp_num / rd->lp_den;
        for (int i=1; i<=K1; i++) L1[sym1_idx[i][0]] = lp;
        for (int k=0; k<rd->ncells; k++) L1[sym1_idx[rd->ci[k]][rd->cj[k]]] = (double)rd->wn[k]/rd->wd[k];
        double np=0, pu=0;
        double rho = rhs1(y1, L1, NULL, &np, &pu);
        if (rho > max_rho1) max_rho1 = rho;
        if (r == 0 || r == 50 || r == 100 || r == 150 || r == sc->R1-1) {
            printf("P1 r=%3d: m3=%.5f m2=%.5f rho=%.5f np_rate=%.6f pu_rate=%.6f ncells=%d\n", r, y1[0], y1[1], rho, np, pu, rd->ncells);
        }
        double h = ((double)rd->dt_num / rd->dt_den) / 8.0;
        for (int sb=0; sb<8; sb++) rk4_p1(y1, L1, h);
    }
    Split1State sp; compute_split1(y1, &sp);
    printf("SPLIT1: m3=%.12f m2=%.12f mu1=%.12f E1=%.12f max_rho1=%.6f\n", sp.m3, sp.m2, sp.mu1, sp.E1, max_rho1);
    double sm = 2*sp.m2 + 3*sp.m3;
    double y2[D2]; memset(y2, 0, sizeof(y2));
    y2[0]=sp.m3; y2[1]=2*sp.m2/sm; y2[2]=3*sp.m3/sm; y2[3]=0.0;
    double max_rho2 = 0; int peak_r = 0;
    for (int r=0; r<sc->R2; r++) {
        P2RoundSpec *rd = &sc->p2[r];
        double L2[NSYM2]; uint8_t pol2[NSYM2];
        memset(L2, 0, sizeof(L2)); memset(pol2, 0, sizeof(pol2));
        double lp = (double)rd->lp_num / rd->lp_den;
        for (int s=0; s<NSYM2; s++) if (s2_bA[s]==0 && s2_bB[s]==0 && s2_aA[s]+s2_aB[s]>0) { L2[s]=lp; pol2[s]=1; }
        for (int k=0; k<rd->ncells; k++) {
            int s = sym4[rd->aA[k]][rd->bA[k]][rd->aB[k]][rd->bB[k]];
            L2[s] = (double)rd->wn[k]/rd->wd[k];
            pol2[s] = (s2_aA[s]==rd->aA[k] && s2_bA[s]==rd->bA[k] && s2_aB[s]==rd->aB[k] && s2_bB[s]==rd->bB[k]) ? 1 : 0;
        }
        double M[4], sAB, p2B, np, pu;
        double rho = rhs2_tau(&sp, y2, L2, pol2, NULL, M, &sAB, &p2B, &np, &pu);
        if (rho > max_rho2) { max_rho2 = rho; peak_r = r; }
        if (r == 0 || r == 20 || r == 40 || r == 60 || r == 80 || r == 85 || r == 90 || r == 120 || r == sc->R2-1) {
            printf("P2 r=%3d: sAB=%.4f m3B=%.4f p2B=%.4f rho=%.6f np=%.6f pu=%.6f np/sAB=%.6f lp=%.1f nc=%d\n",
                   r, sAB, y2[0], p2B, rho, np, pu, np/sAB, lp, rd->ncells);
        }
        double h = ((double)rd->dtau_num / rd->dtau_den) / 8.0;
        for (int sb=0; sb<8; sb++) {
            double rm = rk4_p2(&sp, y2, L2, pol2, h);
            if (rm > max_rho2) { max_rho2 = rm; peak_r = r; }
        }
    }
    double M[4], sAB, p2B; double L0[NSYM2]={0}; uint8_t pol0[NSYM2]={0};
    rhs2_tau(&sp, y2, L0, pol0, NULL, M, &sAB, &p2B, NULL, NULL);
    double e00=M[0], e01=M[1]/p2B, e10=M[2], e11=M[3]/p2B;
    double erho = 0.5*(e00+e11 + sqrt((e00-e11)*(e00-e11)+4*e01*e10));
    printf("DONE: max_rho2=%.6f (at r=%d), end_rho=%.6f, sAB_end=%.6f\n", max_rho2, peak_r, erho, sAB);
    free(sc);
    return 0;
}
