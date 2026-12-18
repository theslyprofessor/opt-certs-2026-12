#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <functional>
#include <deque>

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
            double dz = p1 / pp;
            z -= dz;
            if (std::abs(dz) < 1e-15) break;
        }
        x[i] = 0.5 * (1.0 - z);
        x[D - 1 - i] = 0.5 * (1.0 + z);
        w[i] = w[D - 1 - i] = 1.0 / ((1.0 - z * z) * pp * pp);
    }
}

void gauss_lobatto(int D, std::vector<double>& x) {
    x.resize(D);
    x[0] = 0.0; x[D - 1] = 1.0;
    for (int i = 1; i < (D + 1) / 2; ++i) {
        double z = std::cos(M_PI * i / (D - 1));
        for (int it = 0; it < 50; ++it) {
            double p1 = 1.0, p2 = 0.0;
            for (int j = 1; j <= D - 1; ++j) {
                double p3 = p2; p2 = p1;
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j;
            }
            double dp = (D - 1) * (z * p1 - p2) / (z * z - 1.0);
            double ddp = (2.0 * z * dp - (D - 1) * D * p1) / (1.0 - z * z);
            double dz = dp / ddp;
            z -= dz;
            if (std::abs(dz) < 1e-15) break;
        }
        x[i] = 0.5 * (1.0 - z);
        x[D - 1 - i] = 0.5 * (1.0 + z);
    }
}

// Base C42rev26 profile for warm-starting
struct BaseProf { std::vector<double> u, psi; };
BaseProf make_base() {
    std::vector<double> u;
    for (int j = 0; j <= 96; ++j) u.push_back(double(j * j) / 18432.0);
    u.push_back(1.0 / 73728.0); u.push_back(1.0 / 36864.0); u.push_back(1.0 / 9216.0);
    std::sort(u.begin(), u.end());
    std::vector<double> psi = {
        -1.434614283427204, -1.407454862011849, -1.401352198820023, -1.391231246210309, -1.380678996370576,
        -1.368126355523867, -1.352014161189465, -1.338969348808535, -1.327470192132438, -1.317109786235356,
        -1.307559968714552, -1.298617326300162, -1.29015762731036, -1.282076313204315, -1.274306685528561,
        -1.266792595108032, -1.259491408312969, -1.252369030729047, -1.245397343019709, -1.238553187581029,
        -1.231817651573406, -1.225173950601798, -1.218608011468814, -1.21210738930212, -1.205661579661497,
        -1.199261209123817, -1.192897589573872, -1.186563246608368, -1.180251299303937, -1.173955952747278,
        -1.167670893046755, -1.161391511328448, -1.15511240698493, -1.148829836262528, -1.142538662293107,
        -1.136235845147137, -1.129916780228023, -1.123578763639957, -1.117217435245884, -1.110830517778979,
        -1.104413914417469, -1.097965434771997, -1.091481257547851, -1.08495933526739, -1.078395974514409,
        -1.071789132273842, -1.065135341631178, -1.058432515634422, -1.051677276138463, -1.044867476957498,
        -1.037999833015735, -1.031072082101111, -1.024081044825519, -1.017024350139473, -1.00989878525591,
        -1.002701801404649, -0.9954302333270265, -0.9880814234367312, -0.9806521614751441, -0.9731395205815848,
        -0.9655400810032372, -0.9578507193761312, -0.9500681461079448, -0.9421892756782184, -0.9342105708289282,
        -0.9261282319970349, -0.9179381303372097, -0.9096363975247758, -0.9012193678164445, -0.8926833257487385,
        -0.8840240205388962, -0.8752368013471387, -0.8663169687094018, -0.857259931711253, -0.8480608416287235,
        -0.8387142222677344, -0.8292142255905548, -0.8195552461828879, -0.8097319272260889, -0.7997384621338111,
        -0.7895681707820781, -0.7792138521296845, -0.7686682757701947, -0.7579240747841568, -0.746973296778531,
        -0.7358076782116285, -0.7244188746250556, -0.7127978126417348, -0.7009343373946225, -0.6888179182748919,
        -0.6764381476980644, -0.6637841702099635, -0.650843049201953, -0.637600233314549, -0.6240421104240865,
        -0.6101551181645924, -0.5959237217371164, -0.5813298253781949, -0.5663554546204544, -0.5509804177599352
    };
    return {u, psi};
}
double eval_base(const BaseProf& b, double t) {
    if (t <= 0.0) return b.psi[0];
    if (t >= 0.5) return b.psi.back();
    double st = std::sqrt(t);
    auto it = std::upper_bound(b.u.begin(), b.u.end(), t);
    size_t i = std::distance(b.u.begin(), it) - 1;
    double s0 = std::sqrt(b.u[i]), s1 = std::sqrt(b.u[i + 1]);
    return b.psi[i] + (b.psi[i + 1] - b.psi[i]) * ((st - s0) / (s1 - s0));
}

struct PolySplinePhi {
    int M_cells, K;
    std::vector<double> lob, bary_w, val;

    PolySplinePhi(int M_cells_, int K_) : M_cells(M_cells_), K(K_) {
        gauss_lobatto(K + 1, lob);
        bary_w.assign(K + 1, 1.0);
        for (int i = 0; i <= K; ++i)
            for (int j = 0; j <= K; ++j) if (i != j) bary_w[i] /= (lob[i] - lob[j]);
        val.resize(M_cells * K + 1);
    }

    double eval_basis(int a, double xi) const {
        for (int i = 0; i <= K; ++i) if (std::abs(xi - lob[i]) < 1e-15) return (i == a) ? 1.0 : 0.0;
        double num = bary_w[a] / (xi - lob[a]), den = 0.0;
        for (int i = 0; i <= K; ++i) den += bary_w[i] / (xi - lob[i]);
        return num / den;
    }

    double eval(double t) const {
        if (t <= 0.0) return val[0];
        if (t >= 0.5) return val.back();
        double s = t * (2.0 * M_cells);
        int cell = std::min(M_cells - 1, (int)s);
        double xi = s - cell;
        double res = 0.0;
        for (int a = 0; a <= K; ++a) res += val[cell * K + a] * eval_basis(a, xi);
        return res;
    }
};

struct FastLagrangeSolver {
    int N, N2, D;
    double h, T;
    std::vector<double> nodes, weights, bary_w, Lmat, Umat, q0_xi, q0_w;

    double eval_lagrange(int a, double x) const {
        for (int i = 0; i < D; ++i) if (std::abs(x - nodes[i]) < 1e-15) return (i == a) ? 1.0 : 0.0;
        double num = bary_w[a] / (x - nodes[a]), den = 0.0;
        for (int i = 0; i < D; ++i) den += bary_w[i] / (x - nodes[i]);
        return num / den;
    }

    FastLagrangeSolver(int N_, int D_, double T_) : N(N_), N2(N_ / 2), D(D_), h(1.0 / N_), T(T_) {
        gauss_legendre(D, nodes, weights);
        bary_w.assign(D, 1.0);
        for (int i = 0; i < D; ++i)
            for (int j = 0; j < D; ++j) if (i != j) bary_w[i] /= (nodes[i] - nodes[j]);
        std::vector<double> qx, qw;
        gauss_legendre(2 * D, qx, qw);
        Lmat.assign(D * D * D, 0.0);
        Umat.assign(D * D * D, 0.0);
        for (int q = 0; q < D; ++q) {
            double xi = nodes[q];
            for (int m = 0; m < 2 * D; ++m) {
                double eta = xi * qx[m], wt = xi * qw[m];
                std::vector<double> ea(D), eb(D);
                for (int i = 0; i < D; ++i) { ea[i] = eval_lagrange(i, eta); eb[i] = eval_lagrange(i, xi - eta); }
                for (int a = 0; a < D; ++a) for (int b = 0; b < D; ++b)
                    Lmat[(q * D + a) * D + b] += wt * ea[a] * eb[b];
            }
            for (int m = 0; m < 2 * D; ++m) {
                double eta = xi + (1.0 - xi) * qx[m], wt = (1.0 - xi) * qw[m];
                std::vector<double> ea(D), eb(D);
                for (int i = 0; i < D; ++i) { ea[i] = eval_lagrange(i, eta); eb[i] = eval_lagrange(i, 1.0 + xi - eta); }
                for (int a = 0; a < D; ++a) for (int b = 0; b < D; ++b)
                    Umat[(q * D + a) * D + b] += wt * ea[a] * eb[b];
            }
        }
        std::vector<double> sx, sw;
        gauss_legendre(24, sx, sw);
        q0_xi.resize(24); q0_w.resize(24);
        for (int m = 0; m < 24; ++m) {
            double s = sx[m];
            q0_xi[m] = s * s * s;
            q0_w[m] = 3.0 * s * s * sw[m];
        }
    }

    double forward_and_grad(const PolySplinePhi& prof, std::vector<double>& grad_val, bool need_grad) {
        double psi0 = prof.val[0];
        cd gamma = std::polar(T, psi0);
        cd h1mg = std::exp((1.0 - gamma) * std::log(h));
        double a_re = gamma.real();
        double base_int = 0.0, p05 = std::pow(0.5, 1.0 - a_re);
        for (int m = 0; m < 100; ++m) { base_int += p05 / (m + 1.0 - a_re); p05 *= 0.5; }

        std::vector<std::vector<cd>> d(D, std::vector<cd>(N));
        std::vector<double> phi_nodes(N2 * D);
        for (int k = 0; k < N2; ++k)
            for (int a = 0; a < D; ++a) {
                phi_nodes[k * D + a] = prof.eval((k + nodes[a]) * h);
                d[a][k] = gamma - std::polar(T, phi_nodes[k * D + a]);
            }
        for (int k = N2; k < N; ++k)
            for (int a = 0; a < D; ++a) d[a][k] = gamma;

        std::vector<std::vector<cd>> rho(D, std::vector<cd>(N, 0.0));
        std::vector<std::vector<cd>> rhs_conv(D, std::vector<cd>(N + 1, 0.0));
        std::vector<std::vector<cd>> invA(N, std::vector<cd>(D * D));

        std::vector<std::vector<std::vector<cd>>> K_fwd(D, std::vector<std::vector<cd>>(D, std::vector<cd>(N, 0.0)));
        for (int q = 0; q < D; ++q) for (int b = 0; b < D; ++b)
            for (int j = 1; j < N; ++j) {
                cd v = 0.0;
                for (int a = 0; a < D; ++a)
                    v += Lmat[(q * D + a) * D + b] * d[a][j] + Umat[(q * D + a) * D + b] * d[a][j - 1];
                K_fwd[q][b][j] = v;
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
            std::vector<cd> inv(D * D, 0.0);
            for (int i = 0; i < D; ++i) inv[i * D + i] = 1.0;
            for (int i = 0; i < D; ++i) {
                cd piv = A[i * D + i];
                for (int j = 0; j < D; ++j) { A[i * D + j] /= piv; inv[i * D + j] /= piv; }
                for (int r = 0; r < D; ++r) if (r != i) {
                    cd f = A[r * D + i];
                    for (int j = 0; j < D; ++j) { A[r * D + j] -= f * A[i * D + j]; inv[r * D + j] -= f * inv[i * D + j]; }
                }
            }
            invA[k] = inv;
            for (int b = 0; b < D; ++b) {
                cd v = 0.0; for (int q = 0; q < D; ++q) v += inv[b * D + q] * rhs[q];
                rho[b][k] = v;
            }
        };

        const int BASE = 32;
        std::function<void(int, int)> cdq = [&](int L, int R) {
            if (R - L <= BASE) {
                for (int k = L; k < R; ++k) {
                    for (int m = L; m < k; ++m) {
                        int j = k - m;
                        for (int q = 0; q < D; ++q) {
                            cd acc = 0.0;
                            for (int b = 0; b < D; ++b) acc += K_fwd[q][b][j] * rho[b][m];
                            rhs_conv[q][k] += acc;
                        }
                    }
                    solve_cell(k);
                }
                return;
            }
            int mid = (L + R) / 2;
            cdq(L, mid);
            int len_r = mid - L, len_d = R - L, sz = 1;
            while (sz < len_r + len_d) sz <<= 1;
            std::vector<std::vector<cd>> fr(D, std::vector<cd>(sz, 0.0));
            for (int b = 0; b < D; ++b) {
                for (int i = 0; i < len_r; ++i) fr[b][i] = rho[b][L + i];
                fft(fr[b], false);
            }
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
        cdq(0, N);

        std::vector<double> qx, qw;
        gauss_legendre(24, qx, qw);
        auto eval_W = [&](double shift, int b) -> cd {
            if (shift < 2.5) {
                cd val = 0.0;
                for (int m = 0; m < 24; ++m) {
                    double s = qx[m], u = s * s * s, xi = 1.0 - u;
                    val += (3.0 * s * s * qw[m]) * std::exp(-gamma * std::log(shift - xi)) * eval_lagrange(b, xi);
                }
                return val;
            }
            cd val = 0.0;
            for (int m = 0; m < 24; ++m)
                val += qw[m] * std::exp(-gamma * std::log(shift - qx[m])) * eval_lagrange(b, qx[m]);
            return val;
        };

        std::vector<std::vector<cd>> W1(D, std::vector<cd>(N + 1));
        for (int b = 0; b < D; ++b)
            for (int m = 1; m <= N; ++m) W1[b][m] = eval_W(double(m), b);

        cd p1 = 1.0;
        for (int b = 0; b < D; ++b) {
            cd s = 0.0;
            for (int j = 0; j < N; ++j) s += W1[b][N - j] * rho[b][j];
            p1 += h1mg * s;
        }

        int sz = 1; while (sz < 2 * N2 + 2) sz <<= 1;
        std::vector<std::vector<cd>> fR(D, std::vector<cd>(sz, 0.0));
        for (int b = 0; b < D; ++b) {
            for (int j = 0; j < N2; ++j) fR[b][j] = rho[b][j];
            fft(fR[b], false);
        }

        std::vector<std::vector<std::vector<cd>>> Wm(D, std::vector<std::vector<cd>>(D, std::vector<cd>(N2, 0.0)));
        std::vector<std::vector<cd>> Wself(D, std::vector<cd>(D, 0.0));
        std::vector<std::vector<cd>> Wself0(24, std::vector<cd>(D, 0.0));
        for (int q = 0; q < D; ++q) {
            double tau = nodes[q];
            for (int b = 0; b < D; ++b) {
                for (int m = 1; m < N2; ++m) Wm[q][b][m] = eval_W(double(m) + tau, b);
                cd val = 0.0;
                for (int m = 0; m < 24; ++m) {
                    double s = qx[m], u = tau * s * s * s, xi = tau - u;
                    val += (tau * 3.0 * s * s * qw[m]) * std::exp(-gamma * std::log(u)) * eval_lagrange(b, xi);
                }
                Wself[q][b] = val;
            }
        }
        for (int mq = 0; mq < 24; ++mq) {
            double tau = q0_xi[mq];
            for (int b = 0; b < D; ++b) {
                cd val = 0.0;
                for (int m = 0; m < 24; ++m) {
                    double s = qx[m], u = tau * s * s * s, xi = tau - u;
                    val += (tau * 3.0 * s * s * qw[m]) * std::exp(-gamma * std::log(u)) * eval_lagrange(b, xi);
                }
                Wself0[mq][b] = val;
            }
        }

        std::vector<cd> p_c0(24);
        double diff_int = 0.0;
        for (int mq = 0; mq < 24; ++mq) {
            double t = q0_xi[mq] * h;
            cd acc = 0.0;
            for (int b = 0; b < D; ++b) acc += Wself0[mq][b] * rho[b][0];
            cd pt = std::exp(-gamma * std::log(t)) + h1mg * acc;
            p_c0[mq] = pt;
            diff_int += q0_w[mq] * h * (std::abs(pt) - std::pow(t, -a_re)) / (1.0 - t);
        }

        std::vector<std::vector<cd>> p_gl(D, std::vector<cd>(N2));
        for (int q = 0; q < D; ++q) {
            std::vector<cd> acc(sz, 0.0), fw(sz, 0.0);
            for (int b = 0; b < D; ++b) {
                std::fill(fw.begin(), fw.end(), 0.0);
                for (int m = 1; m < N2; ++m) fw[m] = Wm[q][b][m];
                fft(fw, false);
                for (int i = 0; i < sz; ++i) acc[i] += fw[i] * fR[b][i];
            }
            fft(acc, true);
            for (int k = 1; k < N2; ++k) {
                double t = (k + nodes[q]) * h;
                cd self_s = 0.0;
                for (int b = 0; b < D; ++b) self_s += Wself[q][b] * rho[b][k];
                cd pt = std::exp(-gamma * std::log(t)) + h1mg * (acc[k] + self_s);
                p_gl[q][k] = pt;
                diff_int += weights[q] * h * (std::abs(pt) - std::pow(t, -a_re)) / (1.0 - t);
            }
        }
        double denom = base_int + diff_int;
        double F = std::abs(p1) / denom;
        if (!need_grad) return F;

        cd w1 = std::conj(p1) / (std::abs(p1) * denom);
        std::vector<std::vector<cd>> wk(D, std::vector<cd>(N2, 0.0));
        for (int q = 0; q < D; ++q)
            for (int k = 1; k < N2; ++k) {
                double t = (k + nodes[q]) * h;
                wk[q][k] = (-F / denom) * (weights[q] * h / (1.0 - t)) * (std::conj(p_gl[q][k]) / std::abs(p_gl[q][k]));
            }

        std::vector<std::vector<cd>> g_rho(D, std::vector<cd>(N, 0.0));
        for (int b = 0; b < D; ++b)
            for (int j = 0; j < N; ++j) g_rho[b][j] = h1mg * W1[b][N - j] * w1;
        for (int mq = 0; mq < 24; ++mq) {
            double t = q0_xi[mq] * h;
            cd w0 = (-F / denom) * (q0_w[mq] * h / (1.0 - t)) * (std::conj(p_c0[mq]) / std::abs(p_c0[mq]));
            for (int b = 0; b < D; ++b) g_rho[b][0] += h1mg * Wself0[mq][b] * w0;
        }
        std::vector<std::vector<cd>> fK_rev(D, std::vector<cd>(sz, 0.0));
        for (int q = 0; q < D; ++q) {
            for (int r = 0; r < N2; ++r) fK_rev[q][r] = wk[q][N2 - 1 - r];
            fft(fK_rev[q], false);
        }
        for (int b = 0; b < D; ++b) {
            std::vector<cd> acc(sz, 0.0), fw(sz, 0.0);
            for (int q = 0; q < D; ++q) {
                std::fill(fw.begin(), fw.end(), 0.0);
                for (int m = 1; m < N2; ++m) fw[m] = Wm[q][b][m];
                fft(fw, false);
                for (int i = 0; i < sz; ++i) acc[i] += fw[i] * fK_rev[q][i];
            }
            fft(acc, true);
            for (int j = 0; j < N2; ++j) {
                cd s = acc[N2 - 1 - j];
                if (j >= 1) for (int q = 0; q < D; ++q) s += Wself[q][b] * wk[q][j];
                g_rho[b][j] += h1mg * s;
            }
        }

        std::vector<std::vector<cd>> s_rev(D, std::vector<cd>(N, 0.0));
        std::vector<std::vector<cd>> conv_adj(D, std::vector<cd>(N, 0.0));
        auto solve_r = [&](int r) {
            int m = N - 1 - r;
            std::vector<cd> rhs(D);
            for (int b = 0; b < D; ++b) rhs[b] = g_rho[b][m] + h * conv_adj[b][r];
            for (int q = 0; q < D; ++q) {
                cd v = 0.0;
                for (int b = 0; b < D; ++b) v += invA[m][b * D + q] * rhs[b];
                s_rev[q][r] = v;
            }
        };
        std::function<void(int, int)> cdq_adj = [&](int L, int R) {
            if (R - L <= BASE) {
                for (int r = L; r < R; ++r) {
                    for (int p = L; p < r; ++p) {
                        int j = r - p;
                        for (int b = 0; b < D; ++b) {
                            cd acc = 0.0;
                            for (int q = 0; q < D; ++q) acc += K_fwd[q][b][j] * s_rev[q][p];
                            conv_adj[b][r] += acc;
                        }
                    }
                    solve_r(r);
                }
                return;
            }
            int mid = (L + R) / 2;
            cdq_adj(L, mid);
            int len_s = mid - L, len_d = R - L, sz2 = 1;
            while (sz2 < len_s + len_d) sz2 <<= 1;
            std::vector<std::vector<cd>> fs(D, std::vector<cd>(sz2, 0.0));
            for (int q = 0; q < D; ++q) {
                for (int i = 0; i < len_s; ++i) fs[q][i] = s_rev[q][L + i];
                fft(fs[q], false);
            }
            std::vector<cd> fk(sz2), acc(sz2);
            for (int b = 0; b < D; ++b) {
                std::fill(acc.begin(), acc.end(), 0.0);
                for (int q = 0; q < D; ++q) {
                    std::fill(fk.begin(), fk.end(), 0.0);
                    for (int j = 1; j < len_d; ++j) fk[j] = K_fwd[q][b][j];
                    fft(fk, false);
                    for (int i = 0; i < sz2; ++i) acc[i] += fk[i] * fs[q][i];
                }
                fft(acc, true);
                for (int r = mid; r < R; ++r) conv_adj[b][r] += acc[r - L];
            }
            cdq_adj(mid, R);
        };
        cdq_adj(0, N);

        int sz3 = 1; while (sz3 < 2 * N + 2) sz3 <<= 1;
        std::vector<std::vector<cd>> fr_all(D, std::vector<cd>(sz3, 0.0)), fs_all(D, std::vector<cd>(sz3, 0.0));
        for (int i = 0; i < D; ++i) {
            for (int k = 0; k < N; ++k) { fr_all[i][k] = rho[i][k]; fs_all[i][k] = s_rev[i][k]; }
            fft(fr_all[i], false); fft(fs_all[i], false);
        }
        grad_val.assign(prof.val.size(), 0.0);
        std::vector<cd> accL(sz3), accU(sz3);
        for (int a = 0; a < D; ++a) {
            std::fill(accL.begin(), accL.end(), 0.0);
            std::fill(accU.begin(), accU.end(), 0.0);
            for (int q = 0; q < D; ++q) for (int b = 0; b < D; ++b) {
                double lval = Lmat[(q * D + a) * D + b];
                double uval = Umat[(q * D + a) * D + b];
                for (int i = 0; i < sz3; ++i) {
                    cd p = fr_all[b][i] * fs_all[q][i];
                    accL[i] += lval * p;
                    accU[i] += uval * p;
                }
            }
            fft(accL, true); fft(accU, true);
            for (int j = 0; j < N2; ++j) {
                cd gd = s_rev[a][N - 1 - j] + h * accL[N - 1 - j];
                if (N - 2 - j >= 0) gd += h * accU[N - 2 - j];
                double g_phi = (gd * cd(0.0, -1.0) * std::polar(T, phi_nodes[j * D + a])).real();
                double t = (j + nodes[a]) * h;
                double s = t * (2.0 * prof.M_cells);
                int cell = std::min(prof.M_cells - 1, (int)s);
                double xi = s - cell;
                for (int c = 0; c <= prof.K; ++c) grad_val[cell * prof.K + c] += g_phi * prof.eval_basis(c, xi);
            }
        }
        return F;
    }
};

double dot(const std::vector<double>& a, const std::vector<double>& b) {
    double s = 0.0; for (size_t i = 0; i < a.size(); ++i) s += a[i] * b[i]; return s;
}

int main() {
    auto base = make_base();
    double T = 0.6863607421;
    std::vector<std::pair<int,int>> configs = {{8192, 6}};
    for (auto [N, K] : configs) {
        int M_cells = N / 2;
        int D = K + 2;
        PolySplinePhi prof(M_cells, K);
        for (int c = 0; c < M_cells; ++c)
            for (int i = 0; i <= K; ++i) {
                double t = (c + prof.lob[i]) / double(N);
                prof.val[c * K + i] = eval_base(base, t);
            }
        FastLagrangeSolver sol(N, D, T);
        auto full_fg = [&](const PolySplinePhi& p, std::vector<double>& g) -> double {
            double F = sol.forward_and_grad(p, g, true);
            double eps = 1e-6;
            auto p1 = p, p2 = p; p1.val[0] += eps; p2.val[0] -= eps;
            std::vector<double> d;
            g[0] = (sol.forward_and_grad(p1, d, false) - sol.forward_and_grad(p2, d, false)) / (2 * eps);
            return F;
        };

        std::vector<double> grad;
        double F = full_fg(prof, grad);
        printf("\n=== N=%d (K=%d, D=%d) init F = %.15f (vs NW2026: %+.3e) ===\n", N, K, D, F, F - T);
        fflush(stdout);

        // Two-loop L-BFGS (m = 10)
        const int M_HIST = 10;
        std::deque<std::vector<double>> S_hist, Y_hist;
        std::deque<double> rho_hist;
        int dim = (int)prof.val.size();

        for (int it = 0; it < 20; ++it) {
            std::vector<double> q = grad;
            int k_h = (int)S_hist.size();
            std::vector<double> alpha(k_h);
            for (int i = k_h - 1; i >= 0; --i) {
                alpha[i] = rho_hist[i] * dot(S_hist[i], q);
                for (int j = 0; j < dim; ++j) q[j] -= alpha[i] * Y_hist[i][j];
            }
            double gamma_h = 500.0;
            if (k_h > 0) {
                double yy = dot(Y_hist.back(), Y_hist.back());
                if (yy > 1e-35) gamma_h = dot(S_hist.back(), Y_hist.back()) / yy;
            }
            std::vector<double> r(dim);
            for (int j = 0; j < dim; ++j) r[j] = gamma_h * q[j];
            for (int i = 0; i < k_h; ++i) {
                double beta = rho_hist[i] * dot(Y_hist[i], r);
                for (int j = 0; j < dim; ++j) r[j] += S_hist[i][j] * (alpha[i] - beta);
            }
            // Search direction p = -r
            double dg = -dot(r, grad);
            if (dg >= 0) {
                S_hist.clear(); Y_hist.clear(); rho_hist.clear();
                for (int j = 0; j < dim; ++j) r[j] = 100.0 * grad[j];
            }
            double step = 1.0;
            bool ok = false;
            PolySplinePhi pn = prof;
            for (int ls = 0; ls < 12; ++ls) {
                for (int j = 0; j < dim; ++j) pn.val[j] = prof.val[j] - step * r[j];
                std::vector<double> dum;
                double Fn = sol.forward_and_grad(pn, dum, false);
                if (Fn < F) {
                    std::vector<double> gn;
                    Fn = full_fg(pn, gn);
                    std::vector<double> sv(dim), yv(dim);
                    for (int j = 0; j < dim; ++j) { sv[j] = pn.val[j] - prof.val[j]; yv[j] = gn[j] - grad[j]; }
                    double sy = dot(sv, yv);
                    if (sy > 1e-35) {
                        if ((int)S_hist.size() == M_HIST) { S_hist.pop_front(); Y_hist.pop_front(); rho_hist.pop_front(); }
                        S_hist.push_back(std::move(sv)); Y_hist.push_back(std::move(yv)); rho_hist.push_back(1.0 / sy);
                    }
                    prof = std::move(pn); grad = std::move(gn); F = Fn; ok = true; break;
                }
                step *= 0.35;
            }
            if (!ok) break;
            if (it % 5 == 0 || it == 29) {
                printf("  it=%2d: F = %.15f (vs NW2026: %+.3e) psi0=%.6f |g|=%.2e\n",
                       it, F, F - T, prof.val[0], std::sqrt(dot(grad, grad)));
                fflush(stdout);
            }
        }
        FastLagrangeSolver chk(N, D + 2, T);
        std::vector<double> dum;
        double F_chk = chk.forward_and_grad(prof, dum, false);
        printf("  FINAL N=%d (K=%d): F(D=%d)=%.15f  F(D=%d)=%.15f (vs NW2026: %+.3e)\n",
               N, K, D, F, D + 2, F_chk, F_chk - T);
        fflush(stdout);

        if (F_chk < T) {
            char fname[256];
            snprintf(fname, sizeof(fname), "/Users/ntiruviluamala/math-wave/records/C_42a_ub_v2/spline_N%d_K%d.txt", N, K);
            FILE* fp = fopen(fname, "w");
            fprintf(fp, "%d %d\n", M_cells, K);
            for (double v : prof.val) fprintf(fp, "%.17g\n", v);
            fclose(fp);
            printf("  SAVED WINNING PROFILE to %s!\n", fname);
        }
    }
    return 0;
}
