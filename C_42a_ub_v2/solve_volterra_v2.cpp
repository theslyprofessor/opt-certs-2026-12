#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <functional>

using cd = std::complex<double>;

void fft(std::vector<cd>& a, bool invert) {
    int n = (int)a.size();
    for (int i = 1, j = 0; i < n; ++i) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (int len = 2; len <= n; len <<= 1) {
        double ang = 2.0 * M_PI / len * (invert ? -1.0 : 1.0);
        cd wlen(std::cos(ang), std::sin(ang));
        for (int i = 0; i < n; i += len) {
            cd w(1.0, 0.0);
            for (int j = 0; j < len / 2; ++j) {
                cd u = a[i + j], v = a[i + j + len / 2] * w;
                a[i + j] = u + v;
                a[i + j + len / 2] = u - v;
                w *= wlen;
            }
        }
    }
    if (invert) for (cd& x : a) x /= n;
}

void gauss_legendre(int D, std::vector<double>& x, std::vector<double>& w) {
    x.resize(D); w.resize(D);
    for (int i = 0; i < (D + 1) / 2; ++i) {
        double z = std::cos(M_PI * (i + 0.75) / (D + 0.5));
        double pp = 0.0;
        for (int it = 0; it < 50; ++it) {
            double p1 = 1.0, p2 = 0.0;
            for (int j = 1; j <= D; ++j) {
                double p3 = p2; p2 = p1;
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j;
            }
            pp = D * (z * p1 - p2) / (z * z - 1.0);
            double dz = p1 / pp; z -= dz;
            if (std::abs(dz) < 1e-15) break;
        }
        x[i] = 0.5 * (1.0 - z); x[D - 1 - i] = 0.5 * (1.0 + z);
        w[i] = w[D - 1 - i] = 1.0 / ((1.0 - z * z) * pp * pp);
    }
}

double leg_P(int m, double xi) {
    double z = 2.0 * xi - 1.0;
    if (m == 0) return 1.0;
    if (m == 1) return z;
    double p0 = 1.0, p1 = z;
    for (int j = 2; j <= m; ++j) {
        double p2 = ((2.0 * j - 1.0) * z * p1 - (j - 1.0) * p0) / j;
        p0 = p1; p1 = p2;
    }
    return p1;
}

cd eval_poly(const std::vector<cd>& c, double xi) {
    cd v = 0.0;
    for (int i = (int)c.size() - 1; i >= 0; --i) v = v * xi + c[i];
    return v;
}

cd eval_leg(const std::vector<cd>& a, double xi) {
    double z = 2.0 * xi - 1.0;
    if (a.empty()) return 0.0;
    cd v = a[0];
    if (a.size() == 1) return v;
    double p0 = 1.0, p1 = z;
    v += a[1] * p1;
    for (size_t m = 2; m < a.size(); ++m) {
        double p2 = ((2.0 * m - 1.0) * z * p1 - (m - 1.0) * p0) / double(m);
        v += a[m] * p2;
        p0 = p1; p1 = p2;
    }
    return v;
}

int main() {
    const char* DIR = "/Users/ntiruviluamala/math-wave/records/C_42a_ub_v2";
    char path[512];
    snprintf(path, sizeof(path), "%s/d_and_rho0.txt", DIR);
    FILE* fp = fopen(path, "r");
    int N, N_HI_D;
    double gr, gi;
    fscanf(fp, "%d %d %lf %lf", &N, &N_HI_D, &gr, &gi);
    int N2 = N / 2;
    double h = 1.0 / N;
    cd gamma(gr, gi);

    std::vector<std::vector<cd>> d_poly(N2);
    for (int k = 0; k < N2; ++k) {
        int L = 0; fscanf(fp, "%d", &L);
        d_poly[k].resize(L);
        for (int j = 0; j < L; ++j) {
            double re, im; fscanf(fp, "%lf %lf", &re, &im);
            d_poly[k][j] = cd(re, im);
        }
    }
    int L0 = 0; fscanf(fp, "%d", &L0);
    std::vector<cd> rho0_hp(L0);
    for (int j = 0; j < L0; ++j) {
        double re, im; fscanf(fp, "%lf %lf", &re, &im);
        rho0_hp[j] = cd(re, im);
    }
    fclose(fp);

    const int D = 26;
    std::vector<double> nodes, weights;
    gauss_legendre(D, nodes, weights);
    std::vector<double> bary_w(D, 1.0);
    for (int i = 0; i < D; ++i) for (int j = 0; j < D; ++j) if (i != j) bary_w[i] /= (nodes[i] - nodes[j]);
    auto eval_lagrange = [&](int a, double x) {
        for (int i = 0; i < D; ++i) if (std::abs(x - nodes[i]) < 1e-15) return (i == a) ? 1.0 : 0.0;
        double num = bary_w[a] / (x - nodes[a]), den = 0.0;
        for (int i = 0; i < D; ++i) den += bary_w[i] / (x - nodes[i]);
        return num / den;
    };
    std::vector<double> qx, qw; gauss_legendre(2 * D, qx, qw);
    std::vector<double> Lmat(D * D * D, 0.0), Umat(D * D * D, 0.0);
    for (int q = 0; q < D; ++q) {
        double xi = nodes[q];
        for (int m = 0; m < 2 * D; ++m) {
            double u = xi * qx[m], wt = xi * qw[m];
            for (int a = 0; a < D; ++a) {
                double la = eval_lagrange(a, u);
                for (int b = 0; b < D; ++b) Lmat[(q * D + a) * D + b] += wt * la * eval_lagrange(b, xi - u);
            }
            double u2 = xi + (1.0 - xi) * qx[m], wt2 = (1.0 - xi) * qw[m];
            for (int a = 0; a < D; ++a) {
                double la = eval_lagrange(a, u2);
                for (int b = 0; b < D; ++b) Umat[(q * D + a) * D + b] += wt2 * la * eval_lagrange(b, 1.0 + xi - u2);
            }
        }
    }

    std::vector<std::vector<cd>> d(D, std::vector<cd>(N));
    for (int k = 0; k < N2; ++k)
        for (int a = 0; a < D; ++a) d[a][k] = (k < N_HI_D) ? eval_leg(d_poly[k], nodes[a]) : eval_poly(d_poly[k], nodes[a]);
    for (int k = N2; k < N; ++k)
        for (int a = 0; a < D; ++a) d[a][k] = gamma;

    std::vector<std::vector<cd>> rho(D, std::vector<cd>(N, 0.0));
    std::vector<std::vector<cd>> rhs_conv(D, std::vector<cd>(N + 1, 0.0));
    std::vector<std::vector<std::vector<cd>>> K_fwd(D, std::vector<std::vector<cd>>(D, std::vector<cd>(N, 0.0)));
    for (int q = 0; q < D; ++q) for (int b = 0; b < D; ++b)
        for (int j = 1; j < N; ++j) {
            cd v = 0.0;
            for (int a = 0; a < D; ++a) v += Lmat[(q * D + a) * D + b] * d[a][j] + Umat[(q * D + a) * D + b] * d[a][j - 1];
            K_fwd[q][b][j] = v;
        }

    // Exact m = 0 contribution using 32-pt Gauss-Legendre (exact up to deg 63; deg(d_0) + deg(rho_0) = 51 <= 63!)
    {
        std::vector<double> qx32, qw32;
        gauss_legendre(32, qx32, qw32);
        auto eval_d_cell = [&](int idx, double eta) -> cd {
            if (idx >= N2) return gamma;
            return (idx < N_HI_D) ? eval_leg(d_poly[idx], eta) : eval_poly(d_poly[idx], eta);
        };
        for (int k = 1; k < N; ++k) {
            for (int q = 0; q < D; ++q) {
                double xi = nodes[q];
                cd acc = 0.0;
                for (int m = 0; m < 32; ++m) {
                    double eta_L = xi * qx32[m];
                    acc += (xi * qw32[m]) * eval_d_cell(k, eta_L) * eval_leg(rho0_hp, xi - eta_L);
                    double eta_U = xi + (1.0 - xi) * qx32[m];
                    acc += ((1.0 - xi) * qw32[m]) * eval_d_cell(k - 1, eta_U) * eval_leg(rho0_hp, 1.0 + xi - eta_U);
                }
                rhs_conv[q][k] += acc;
            }
        }
    }

    auto solve_cell = [&](int k) {
        std::vector<cd> A(D * D, 0.0), rhs(D, 0.0);
        for (int q = 0; q < D; ++q) {
            double t = (k + nodes[q]) * h;
            rhs[q] = d[q][k] + h * rhs_conv[q][k];
            for (int b = 0; b < D; ++b) {
                cd lhs = (q == b) ? cd(t) : cd(0.0);
                for (int a = 0; a < D; ++a) lhs -= h * Lmat[(q * D + a) * D + b] * d[a][0];
                A[q * D + b] = lhs;
            }
        }
        for (int i = 0; i < D; ++i) {
            cd piv = A[i * D + i];
            for (int j = i; j < D; ++j) A[i * D + j] /= piv;
            rhs[i] /= piv;
            for (int r = 0; r < D; ++r) if (r != i) {
                cd f = A[r * D + i];
                for (int j = i; j < D; ++j) A[r * D + j] -= f * A[i * D + j];
                rhs[r] -= f * rhs[i];
            }
        }
        for (int b = 0; b < D; ++b) rho[b][k] = rhs[b];
    };

    const int BASE = 32;
    std::function<void(int, int)> cdq = [&](int L, int R) {
        if (R - L <= BASE) {
            for (int k = L; k < R; ++k) {
                for (int m = L; m < k; ++m) {
                    int j = k - m;
                    for (int q = 0; q < D; ++q) {
                        cd acc = 0.0; for (int b = 0; b < D; ++b) acc += K_fwd[q][b][j] * rho[b][m];
                        rhs_conv[q][k] += acc;
                    }
                }
                solve_cell(k);
            }
            return;
        }
        int mid = (L + R) / 2;
        cdq(L, mid);
        int len_r = mid - L, len_d = R - L, sz = 1; while (sz < len_r + len_d) sz <<= 1;
        std::vector<std::vector<cd>> fr(D, std::vector<cd>(sz, 0.0));
        for (int b = 0; b < D; ++b) { for (int i = 0; i < len_r; ++i) fr[b][i] = rho[b][L + i]; fft(fr[b], false); }
        std::vector<cd> fk(sz), acc(sz);
        for (int q = 0; q < D; ++q) {
            std::fill(acc.begin(), acc.end(), 0.0);
            for (int b = 0; b < D; ++b) {
                std::fill(fk.begin(), fk.end(), 0.0);
                for (int j = 1; j < len_d; ++j) fk[j] = K_fwd[q][b][j];
                fft(fk, false);
                for (int i = 0; i < sz; ++i) acc[i] += fk[i] * fr[b][i];
            }
            fft(acc, true);
            for (int k = mid; k < R; ++k) rhs_conv[q][k] += acc[k - L];
        }
        cdq(mid, R);
    };
    cdq(1, N);
    for (int b = 0; b < D; ++b) rho[b][0] = eval_leg(rho0_hp, nodes[b]);

    // Compute p_tilde(t) at nodes for u_weights AND exact F check!
    const int B0 = 192, B1 = 128;
    std::vector<double> qx2, qw2; gauss_legendre(24, qx2, qw2);
    cd h1mg = std::exp((1.0 - gamma) * std::log(h));

    // Exact p(1)
    cd p1 = 1.0;
    for (int j = 0; j < N; ++j) {
        double shift = double(N - j);
        if (shift < 2.5) {
            for (int m = 0; m < 24; ++m) {
                double s = qx2[m], u = s * s * s, xi = 1.0 - u;
                cd rv = 0.0; for (int b = 0; b < D; ++b) rv += eval_lagrange(b, xi) * rho[b][j];
                p1 += h1mg * (3.0 * s * s * qw2[m]) * std::exp(-gamma * std::log(shift - xi)) * rv;
            }
        } else {
            for (int b = 0; b < D; ++b) p1 += h1mg * weights[b] * std::exp(-gamma * std::log(shift - nodes[b])) * rho[b][j];
        }
    }

    // FFT convolution for p(t) at 3 points (0.25, 0.5, 0.75) on cells 1..4095, plus fine eval on 0..7!
    int sz = 1; while (sz < 2 * N2 + 2) sz <<= 1;
    std::vector<std::vector<cd>> fR(D, std::vector<cd>(sz, 0.0));
    for (int b = 0; b < D; ++b) { for (int j = 0; j < N2; ++j) fR[b][j] = rho[b][j]; fft(fR[b], false); }
    auto eval_p_at_xi = [&](double xi_q) -> std::vector<cd> {
        std::vector<cd> acc(sz, 0.0), fW(sz);
        for (int b = 0; b < D; ++b) {
            std::fill(fW.begin(), fW.end(), 0.0);
            for (int m = 1; m < N2; ++m) {
                if (m <= 3) {
                    cd wv = 0.0;
                    for (int i = 0; i < 24; ++i) wv += qw2[i] * std::exp(-gamma * std::log(m + xi_q - qx2[i])) * eval_lagrange(b, qx2[i]);
                    fW[m] = wv;
                } else {
                    fW[m] = weights[b] * std::exp(-gamma * std::log(m + xi_q - nodes[b]));
                }
            }
            fft(fW, false);
            for (int i = 0; i < sz; ++i) acc[i] += fW[i] * fR[b][i];
        }
        fft(acc, true);
        std::vector<cd> out(N2, 0.0);
        for (int k = 1; k < N2; ++k) {
            cd pv = std::exp(-gamma * std::log((k + xi_q) * h)) + h1mg * acc[k];
            for (int i = 0; i < 24; ++i) {
                double s = qx2[i], u = s * s * s, v = xi_q * (1.0 - u);
                cd rv = 0.0; for (int b = 0; b < D; ++b) rv += eval_lagrange(b, v) * rho[b][k];
                pv += h1mg * (3.0 * s * s * qw2[i] * xi_q) * std::exp(-gamma * std::log(xi_q * u)) * rv;
            }
            out[k] = pv;
        }
        return out;
    };
    auto p_lo = eval_p_at_xi(0.25);
    auto p_mid = eval_p_at_xi(0.5);
    auto p_hi = eval_p_at_xi(0.75);

    auto eval_q0 = [&](double xi) -> cd {
        cd val = 1.0;
        for (int m = 0; m < 24; ++m) {
            double s = qx2[m], u = s * s * s;
            val += (h * xi * 3.0 * s * s * qw2[m]) * std::exp(-gamma * std::log(u)) * eval_leg(rho0_hp, xi * (1.0 - u));
        }
        return val;
    };
    auto eval_p_direct = [&](int k, double xi) -> cd {
        cd val = std::exp(-gamma * std::log((k + xi) * h));
        for (int j = 0; j < k; ++j) {
            for (int m = 0; m < 24; ++m) {
                double eta = qx2[m];
                cd rv = (j == 0) ? eval_leg(rho0_hp, eta) : cd(0.0);
                if (j > 0) for (int b = 0; b < D; ++b) rv += eval_lagrange(b, eta) * rho[b][j];
                val += h1mg * qw2[m] * std::exp(-gamma * std::log(double(k - j) + xi - eta)) * rv;
            }
        }
        for (int m = 0; m < 24; ++m) {
            double s = qx2[m], u = s * s * s, v = xi * (1.0 - u);
            cd rv = 0.0; for (int b = 0; b < D; ++b) rv += eval_lagrange(b, v) * rho[b][k];
            val += h1mg * (3.0 * s * s * qw2[m] * xi) * std::exp(-gamma * std::log(xi * u)) * rv;
        }
        return val;
    };

    struct SubW { int k, sub, nsub; cd u; double al, be; };
    std::vector<SubW> sw_list;
    for (int sub = 0; sub < 16; ++sub) {
        double a = sub / 16.0, b = (sub + 1) / 16.0, mid = 0.5 * (a + b), hw = 0.5 * (b - a);
        cd qm = eval_q0(mid), ql = eval_q0(mid - 0.5 * hw), qh = eval_q0(mid + 0.5 * hw);
        cd u = std::conj(qm) / std::abs(qm);
        double tl = std::arg(ql * std::conj(qm)), th = std::arg(qh * std::conj(qm));
        sw_list.push_back({0, sub, 16, u, -(th - tl) / 0.5, -(th + tl) / 0.125});
    }
    for (int k = 1; k < 8; ++k) {
        for (int sub = 0; sub < 4; ++sub) {
            double a = sub / 4.0, b = (sub + 1) / 4.0, mid = 0.5 * (a + b), hw = 0.5 * (b - a);
            cd pm = eval_p_direct(k, mid), pl = eval_p_direct(k, mid - 0.5 * hw), ph = eval_p_direct(k, mid + 0.5 * hw);
            cd u = std::conj(pm) / std::abs(pm);
            double tl = std::arg(pl * std::conj(pm)), th = std::arg(ph * std::conj(pm));
            sw_list.push_back({k, sub, 4, u, -(th - tl) / 0.5, -(th + tl) / 0.125});
        }
    }
    for (int k = 8; k < N2; ++k) {
        cd pm = p_mid[k]; cd u = std::conj(pm) / std::abs(pm);
        double tl = std::arg(p_lo[k] * std::conj(pm)), th = std::arg(p_hi[k] * std::conj(pm));
        sw_list.push_back({k, 0, 1, u, -(th - tl) / 0.5, -(th + tl) / 0.125});
    }

    // Write Legendre coefficients for k = 1..N-1 + u_weights!
    auto cell_deg = [&](int k) -> int {
        if (k == 0) return 31;
        if (k < 24 || (k >= N2 && k < N2 + 24)) return 23;
        if (k < B0 || (k >= N2 && k < N2 + B1)) return 8;
        return 3;
    };
    snprintf(path, sizeof(path), "%s/volterra_out.txt", DIR);
    FILE* out = fopen(path, "w");
    fprintf(out, "%d %d %d\n", N, B0, B1);
    for (int k = 1; k < N; ++k) {
        int P = cell_deg(k);
        fprintf(out, "%d %d", k, P);
        for (int m = 0; m <= P; ++m) {
            cd s = 0.0;
            for (int q = 0; q < D; ++q) s += weights[q] * rho[q][k] * leg_P(m, nodes[q]);
            s *= (2.0 * m + 1.0);
            fprintf(out, " %.17g %.17g", s.real(), s.imag());
        }
        fprintf(out, "\n");
    }
    fprintf(out, "%zu\n", sw_list.size());
    for (const auto& sw : sw_list) {
        fprintf(out, "%d %d %d %.17g %.17g %.17g %.17g\n",
                sw.k, sw.sub, sw.nsub, sw.u.real(), sw.u.imag(), sw.al, sw.be);
    }
    fclose(out);
    printf("Wrote volterra_out.txt! |p(1)| = %.15f\n", std::abs(p1));
    return 0;
}
