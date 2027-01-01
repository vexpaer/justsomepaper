#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <omp.h>

static constexpr int P = 19;
static constexpr int K = 5;
static constexpr int CAP = 13;

int pw[P][8];
int inv_mod[P];

struct Poly7 {
    uint8_t c7, c5, c4, c3, c2, c1, c0;
    uint8_t z;
};

static inline int modp(int x) {
    x %= P;
    return x < 0 ? x + P : x;
}

static inline void fit_quad(int x0, int y0, int x1, int y1, int x2, int y2, int &q0, int &q1, int &q2) {
    int d01 = modp(x0 - x1), d02 = modp(x0 - x2), d12 = modp(x1 - x2);
    int L0 = modp(y0 * inv_mod[modp(d01 * d02)]);
    int L1 = modp(y1 * inv_mod[modp(modp(-d01) * d12)]);
    int L2 = modp(y2 * inv_mod[modp(modp(-d02) * modp(-d12))]);
    q2 = modp(L0 + L1 + L2);
    q1 = modp(-L0 * (x1 + x2) - L1 * (x0 + x2) - L2 * (x0 + x1));
    q0 = modp(L0 * x1 * x2 + L1 * x0 * x2 + L2 * x0 * x1);
}

static inline void fit_cubic(int x0, int y0, int x1, int y1, int x2, int y2, int x3, int y3,
                             int &a0, int &a1, int &a2, int &a3) {
    int xs[4] = {x0, x1, x2, x3};
    int ys[4] = {y0, y1, y2, y3};
    int c[4] = {0, 0, 0, 0};
    for (int i = 0; i < 4; ++i) {
        int denom = 1;
        for (int j = 0; j < 4; ++j) if (j != i) denom = (denom * modp(xs[i] - xs[j])) % P;
        int coef = (ys[i] * inv_mod[denom]) % P;
        int p[4] = {1, 0, 0, 0};
        int deg = 0;
        for (int j = 0; j < 4; ++j) if (j != i) {
            int np[4] = {0, 0, 0, 0};
            for (int d = 0; d <= deg; ++d) {
                np[d + 1] = (np[d + 1] + p[d]) % P;
                np[d] = (np[d] + modp(-xs[j]) * p[d]) % P;
            }
            for (int d = 0; d <= deg + 1; ++d) p[d] = np[d];
            deg++;
        }
        for (int d = 0; d < 4; ++d) c[d] = (c[d] + coef * p[d]) % P;
    }
    a0 = c[0]; a1 = c[1]; a2 = c[2]; a3 = c[3];
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    inv_mod[1] = 1;
    for (int i = 2; i < P; ++i) inv_mod[i] = (P - (P / i) * inv_mod[P % i] % P) % P;
    for (int x = 0; x < P; ++x) {
        pw[x][0] = 1;
        for (int e = 1; e <= 7; ++e) pw[x][e] = (pw[x][e - 1] * x) % P;
    }

    // 1. Collect all centered septics (k=5, j=7, c6=0, c7 in 1..18) with cap <= 13 (zero lifts!)
    std::vector<Poly7> by_z_c7[15][P];
    std::vector<Poly7> by_z_c7_c5[15][P][P];
    // For fast c4 lookup: store bitmask of available c4 for [z][c7][c5], and vector for exact match
    uint32_t c4_mask[15][P][P] = {};

    #pragma omp parallel
    {
        std::vector<Poly7> loc;
        #pragma omp for schedule(dynamic) collapse(2)
        for (int c7 = 1; c7 < P; ++c7)
        for (int c5 = 0; c5 < P; ++c5) {
            int b5[P];
            for (int t = 0; t < P; ++t) b5[t] = (c7 * pw[t][7] + c5 * pw[t][5]) % P;
            for (int c4 = 0; c4 < P; ++c4) {
                int b4[P];
                for (int t = 0; t < P; ++t) b4[t] = (b5[t] + c4 * pw[t][4]) % P;
                for (int c3 = 0; c3 < P; ++c3) {
                    int b3[P];
                    for (int t = 0; t < P; ++t) b3[t] = (b4[t] + c3 * pw[t][3]) % P;
                    for (int c2 = 0; c2 < P; ++c2) {
                        int b2[P];
                        for (int t = 0; t < P; ++t) b2[t] = (b3[t] + c2 * pw[t][2]) % P;
                        for (int c1 = 0; c1 < P; ++c1) {
                            int freq[P] = {};
                            int S1 = 0, S2 = 0;
                            for (int t = 0; t < P; ++t) {
                                int x = (b2[t] + c1 * t) % P;
                                freq[x]++;
                                S1 += x; S2 += x * x;
                            }
                            for (int c0 = 0; c0 < P; ++c0) {
                                // Zero lifts needed for cap <= 13 < 19, so S1 must equal N = 95!
                                if (S1 == K * P) {
                                    // Check max value <= CAP = 13:
                                    // Value v at shift c0 corresponds to original x = (v - c0 + P) % P
                                    bool cap_ok = true;
                                    for (int v = CAP + 1; v < P; ++v) {
                                        if (freq[(v - c0 + P) % P] > 0) { cap_ok = false; break; }
                                    }
                                    if (cap_ok) {
                                        int z = (S2 - P * K * K) / 38;
                                        if (z >= 1 && z <= 14) {
                                            loc.push_back({(uint8_t)c7, (uint8_t)c5, (uint8_t)c4,
                                                           (uint8_t)c3, (uint8_t)c2, (uint8_t)c1,
                                                           (uint8_t)c0, (uint8_t)z});
                                        }
                                    }
                                }
                                int wrap = freq[(P - 1 - c0 + P) % P];
                                int new_S1 = S1 + P - P * wrap;
                                int new_S2 = S2 + 2 * S1 + P - P * P * wrap;
                                S1 = new_S1; S2 = new_S2;
                            }
                        }
                    }
                }
            }
        }
        #pragma omp critical
        {
            for (const auto &p : loc) {
                by_z_c7[p.z][p.c7].push_back(p);
                by_z_c7_c5[p.z][p.c7][p.c5].push_back(p);
                c4_mask[p.z][p.c7][p.c5] |= (1u << p.c4);
            }
        }
    }

    double t_gen = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Centered septics (k=5, j=7, c6=0, cap<=13) collected in " << t_gen << "s:\n";
    for (int z = 1; z <= 14; ++z) {
        size_t tot = 0;
        for (int c7 = 1; c7 < P; ++c7) tot += by_z_c7[z][c7].size();
        if (tot > 0) std::cout << "  z=" << z << ": " << tot << " (" << (tot / 18.0) << "/c7)\n";
    }

    // 2. Enumerate AGL(1,19) orbit representatives of 9-subsets of F_19
    std::vector<std::array<int, 9>> orbits;
    std::set<uint32_t> seen;
    int comb[9];
    auto dfs_comb = [&](auto &&self, int idx, int start) -> void {
        if (idx == 9) {
            uint32_t canon = ~0u;
            for (int a = 1; a < P; ++a) {
                for (int b = 0; b < P; ++b) {
                    uint32_t mask = 0;
                    for (int i = 0; i < 9; ++i) mask |= (1u << ((a * comb[i] + b) % P));
                    if (mask < canon) canon = mask;
                }
            }
            if (seen.insert(canon).second) {
                std::array<int, 9> arr;
                int k = 0;
                for (int x = 0; x < P; ++x) if (canon & (1u << x)) arr[k++] = x;
                orbits.push_back(arr);
            }
            return;
        }
        for (int v = start; v <= P - (9 - idx); ++v) {
            comb[idx] = v;
            self(self, idx + 1, v + 1);
        }
    };
    dfs_comb(dfs_comb, 0, 0);
    std::cout << "AGL(1,19) orbits of 9-subsets: " << orbits.size() << "\n";

    // 3. All 16 partitions of 35 of length 9 with 2 <= z_i <= 14 and sq >= 239:
    struct Part {
        std::array<int, 9> zs;
        int sq;
    };
    std::vector<Part> parts = {
        {{2,2,2,2,2,2,2,7,14}, 273},
        {{2,2,2,2,2,2,3,6,14}, 265},
        {{2,2,2,2,2,2,4,5,14}, 261},
        {{2,2,2,2,2,2,2,8,13}, 261},
        {{2,2,2,2,2,3,3,5,14}, 259},
        {{2,2,2,2,2,3,4,4,14}, 257},
        {{2,2,2,2,3,3,3,4,14}, 255},
        {{2,2,2,3,3,3,3,3,14}, 253},
        {{2,2,2,2,2,2,2,9,12}, 253},
        {{2,2,2,2,2,2,3,7,13}, 251},
        {{2,2,2,2,2,2,2,10,11}, 249},
        {{2,2,2,2,2,2,4,6,13}, 245},
        {{2,2,2,2,2,3,3,6,13}, 243},
        {{2,2,2,2,2,2,5,5,13}, 243},
        {{2,2,2,2,2,2,3,8,12}, 241},
        {{2,2,2,2,2,3,4,5,13}, 239},
    };

    // Note: scaling t -> a*t scales c7 -> a^7 * c7. Since gcd(7, 18) = 1, a^7 covers ALL 18 nonzero residues!
    // THEREFORE we can fix lam = 1 WITHOUT LOSS OF GENERALITY!!
    // (Wait: let's double-check! Scaling t -> a*t multiplies c_r by a^r, preserving cap<=13, z, and c6=0,
    //  and for any lam in F_19*, since gcd(7,18)=1, there is a unique a in F_19* with a^7 = lam^{-1} mod 19!)
    long long total_surv = 0;
    for (const auto &pt : parts) {
        std::vector<std::array<int, 9>> perms;
        std::array<int, 9> cur = pt.zs;
        std::sort(cur.begin(), cur.end());
        do { perms.push_back(cur); } while (std::next_permutation(cur.begin(), cur.end()));

        long long part_surv = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:part_surv)
        for (size_t oi = 0; oi < orbits.size(); ++oi) {
            const auto &S = orbits[oi];
            int w[9], inv_w[9];
            for (int i = 0; i < 9; ++i) {
                int prod = 1;
                for (int j = 0; j < 9; ++j) if (j != i) prod = (prod * modp(S[i] - S[j])) % P;
                w[i] = inv_mod[prod];
                inv_w[i] = prod;
            }
            int Spw[9][6];
            for (int i = 0; i < 9; ++i) {
                Spw[i][0] = 1;
                for (int m = 1; m <= 5; ++m) Spw[i][m] = (Spw[i][m - 1] * S[i]) % P;
            }

            // lam = 1 WLOG because gcd(7, 18) = 1!
            for (const auto &zp : perms) {
                int idx[9] = {0,1,2,3,4,5,6,7,8};
                std::sort(idx, idx + 9, [&](int a, int b) {
                    return by_z_c7[zp[a]][w[a]].size() < by_z_c7[zp[b]][w[b]].size();
                });
                int i0 = idx[0], i1 = idx[1], i2 = idx[2];
                const auto &L0 = by_z_c7[zp[i0]][w[i0]];
                const auto &L1 = by_z_c7[zp[i1]][w[i1]];
                const auto &L2 = by_z_c7[zp[i2]][w[i2]];
                if (L0.empty() || L1.empty() || L2.empty()) continue;

                uint32_t m0 = 0, m1 = 0, m2 = 0;
                for (const auto &p : L0) m0 |= (1u << p.c5);
                for (const auto &p : L1) m1 |= (1u << p.c5);
                for (const auto &p : L2) m2 |= (1u << p.c5);

                for (int a0 = 0; a0 < P; ++a0) if (m0 & (1u << a0)) {
                    int y0 = (a0 * inv_w[i0]) % P;
                    for (int a1 = 0; a1 < P; ++a1) if (m1 & (1u << a1)) {
                        int y1 = (a1 * inv_w[i1]) % P;
                        for (int a2 = 0; a2 < P; ++a2) if (m2 & (1u << a2)) {
                            int y2 = (a2 * inv_w[i2]) % P;
                            int q0, q1, q2;
                            fit_quad(S[i0], y0, S[i1], y1, S[i2], y2, q0, q1, q2);

                            int req_c5[9];
                            req_c5[i0] = a0; req_c5[i1] = a1; req_c5[i2] = a2;
                            bool ok = true;
                            for (int t = 3; t < 9; ++t) {
                                int ii = idx[t];
                                int val = (q0 + q1 * S[ii] + q2 * Spw[ii][2]) % P;
                                int c5_req = (val * w[ii]) % P;
                                if (c4_mask[zp[ii]][w[ii]][c5_req] == 0) {
                                    ok = false;
                                    break;
                                }
                                req_c5[ii] = c5_req;
                            }
                            if (!ok) continue;

                            // Now fit cubic for c4 / c7 from the 4 indices with fewest c4 bits!
                            int ord[9] = {0,1,2,3,4,5,6,7,8};
                            std::sort(ord, ord + 9, [&](int a, int b) {
                                return __builtin_popcount(c4_mask[zp[a]][w[a]][req_c5[a]]) <
                                       __builtin_popcount(c4_mask[zp[b]][w[b]][req_c5[b]]);
                            });
                            int j0 = ord[0], j1 = ord[1], j2 = ord[2], j3 = ord[3];
                            uint32_t b0 = c4_mask[zp[j0]][w[j0]][req_c5[j0]];
                            uint32_t b1 = c4_mask[zp[j1]][w[j1]][req_c5[j1]];
                            uint32_t b2 = c4_mask[zp[j2]][w[j2]][req_c5[j2]];
                            uint32_t b3 = c4_mask[zp[j3]][w[j3]][req_c5[j3]];

                            for (int f0 = 0; f0 < P; ++f0) if (b0 & (1u << f0)) {
                                int u0 = (f0 * inv_w[j0]) % P;
                                for (int f1 = 0; f1 < P; ++f1) if (b1 & (1u << f1)) {
                                    int u1 = (f1 * inv_w[j1]) % P;
                                    for (int f2 = 0; f2 < P; ++f2) if (b2 & (1u << f2)) {
                                        int u2 = (f2 * inv_w[j2]) % P;
                                        for (int f3 = 0; f3 < P; ++f3) if (b3 & (1u << f3)) {
                                            int u3 = (f3 * inv_w[j3]) % P;
                                            int k0, k1, k2, k3;
                                            fit_cubic(S[j0], u0, S[j1], u1, S[j2], u2, S[j3], u3, k0, k1, k2, k3);
                                            int req_c4[9];
                                            req_c4[j0] = f0; req_c4[j1] = f1; req_c4[j2] = f2; req_c4[j3] = f3;
                                            bool ok4 = true;
                                            for (int t = 4; t < 9; ++t) {
                                                int ii = ord[t];
                                                int val = (k0 + k1 * S[ii] + k2 * Spw[ii][2] + k3 * Spw[ii][3]) % P;
                                                int c4_req = (val * w[ii]) % P;
                                                if (!(c4_mask[zp[ii]][w[ii]][req_c5[ii]] & (1u << c4_req))) {
                                                    ok4 = false;
                                                    break;
                                                }
                                                req_c4[ii] = c4_req;
                                            }
                                            if (!ok4) continue;

                                            // Check full c3, c2, c1, c0 equations!
                                            std::vector<const Poly7*> cand[9];
                                            for (int i = 0; i < 9; ++i) {
                                                for (const auto &p : by_z_c7_c5[zp[i]][w[i]][req_c5[i]]) {
                                                    if (p.c4 == req_c4[i]) cand[i].push_back(&p);
                                                }
                                            }
                                            const Poly7 *chosen[9];
                                            auto dfs_full = [&](auto &&self, int pos) -> void {
                                                if (pos == 9) {
                                                    for (int m = 0; m <= 3; ++m) {
                                                        int s = 0;
                                                        for (int i = 0; i < 9; ++i) s += chosen[i]->c3 * Spw[i][m];
                                                        if (s % P != 0) return;
                                                    }
                                                    for (int m = 0; m <= 2; ++m) {
                                                        int s = 0;
                                                        for (int i = 0; i < 9; ++i) s += chosen[i]->c2 * Spw[i][m];
                                                        if (s % P != 0) return;
                                                    }
                                                    for (int m = 0; m <= 1; ++m) {
                                                        int s = 0;
                                                        for (int i = 0; i < 9; ++i) s += chosen[i]->c1 * Spw[i][m];
                                                        if (s % P != 0) return;
                                                    }
                                                    int s0 = 0;
                                                    for (int i = 0; i < 9; ++i) s0 += chosen[i]->c0;
                                                    if (s0 % P != 0) return;
                                                    part_surv++;
                                                    return;
                                                }
                                                int ii = ord[pos];
                                                for (const auto *p : cand[ii]) {
                                                    chosen[ii] = p;
                                                    self(self, pos + 1);
                                                }
                                            };
                                            dfs_full(dfs_full, 0);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        std::cout << "Partition sq=" << pt.sq << " (";
        for (int i = 0; i < 9; ++i) std::cout << pt.zs[i] << (i < 8 ? "," : "");
        std::cout << "): surv=" << part_surv << std::flush << "\n";
        total_surv += part_surv;
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "SUMMARY_K5_D11_L9_CAP13_SQ_GE_239_SURV " << total_surv << " (elapsed " << dt << "s)\n";
    return 0;
}
