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

int pw[P][7];
int inv_mod[P];

struct Poly6 {
    uint8_t c6, c4, c3, c2, c1, c0;
    uint8_t z;
};

static inline int modp(int x) {
    x %= P;
    return x < 0 ? x + P : x;
}

// Compute Lagrange interpolation coefficient for polynomial of degree <= d
// Evaluate degree <= 2 polynomial passing through (x0,y0), (x1,y1), (x2,y2) at x
static inline void fit_quad(int x0, int y0, int x1, int y1, int x2, int y2, int &q0, int &q1, int &q2) {
    int d01 = modp(x0 - x1), d02 = modp(x0 - x2), d12 = modp(x1 - x2);
    int L0 = modp(y0 * inv_mod[modp(d01 * d02)]);
    int L1 = modp(y1 * inv_mod[modp(modp(-d01) * d12)]);
    int L2 = modp(y2 * inv_mod[modp(modp(-d02) * modp(-d12))]);
    q2 = modp(L0 + L1 + L2);
    q1 = modp(-L0 * (x1 + x2) - L1 * (x0 + x2) - L2 * (x0 + x1));
    q0 = modp(L0 * x1 * x2 + L1 * x0 * x2 + L2 * x0 * x1);
}

// Check if values y[0..7] at distinct x[0..7] lie on a polynomial of degree <= deg
// Using precomputed Vandermonde / divided differences? Even faster: precompute dual basis weights!
// For 8 points x[0..7], sum_{i=0}^7 w_i * x_i^m * y_i == 0 for m = 0 .. (6 - deg),
// where w_i = 1 / prod_{j != i} (x_i - x_j)!
// Wait: y_i = c_{i, r} / c_{i, 6} = c_{i, r} / (lam * w_i), so w_i * y_i = c_{i, r} / lam!
// Thus the condition deg(c_{i, r} / c_{i, 6}) <= (6 - r) is SIMPLY:
//   sum_{i=0}^7 c_{i, r} * x_i^m == 0 (mod 19) for m = 0, 1, ..., r - 1 !!
// WAIT A SECOND! CHECK THAT!
// If c_{i, r} = w_i * Q(x_i) with deg(Q) <= 6 - r, then for any m <= r - 1:
// deg(x^m * Q(x)) <= (r - 1) + (6 - r) = 5 < 7 = L - 1,
// so sum_{i=0}^7 w_i * x_i^m * Q(x_i) == 0 (mod 19) by Euler-Lagrange!
// And conversely, the space of vectors (c_{i, r}) satisfying those r linear equations has dim 8 - r,
// which equals the dim (6 - r + 1) = 7 - r? WAIT: 8 - r vs 7 - r!
// For r = 4: deg(Q) <= 2 -> dim = 3 -> 5 equations: m = 0, 1, 2, 3, 4 (m <= r, NOT r - 1!!).
// Check: deg(x^m * Q(x)) <= m + (6 - r) <= 6 = L - 2 for ALL m <= r!!
// YES! Because L = 8, Euler-Lagrange holds for ALL polynomials of degree <= L - 2 = 6!
// So for ANY r in {0..6}: deg(c_{i,r} / c_{i,6}) <= 6 - r  <==>
//   sum_{i=0}^7 c_{i, r} * x_i^m == 0 (mod 19) for ALL m = 0, 1, ..., r !!

int main() {
    auto t0 = std::chrono::steady_clock::now();
    inv_mod[1] = 1;
    for (int i = 2; i < P; ++i) inv_mod[i] = (P - (P / i) * inv_mod[P % i] % P) % P;
    for (int x = 0; x < P; ++x) {
        pw[x][0] = 1;
        for (int e = 1; e <= 6; ++e) pw[x][e] = (pw[x][e - 1] * x) % P;
    }

    // 1. Collect all centered sextics (k=5, j=6, c5=0, c6 in 1..18) indexed by [z][c6][c4]
    // Also verify whether c6=0 (deg <= 5) has ANY valid k=5 profiles!
    long long deg_le5_cnt = 0;
    std::vector<Poly6> by_z_c6_c4[20][P][P];
    std::vector<Poly6> by_z_c6[20][P];

    #pragma omp parallel
    {
        long long l_le5 = 0;
        std::vector<Poly6> local_polys;
        #pragma omp for schedule(dynamic) collapse(2)
        for (int c6 = 0; c6 < P; ++c6)
        for (int c4 = 0; c4 < P; ++c4) {
            int b4[P];
            for (int t = 0; t < P; ++t) b4[t] = (c6 * pw[t][6] + c4 * pw[t][4]) % P;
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
                            int zcnt = freq[(P - c0) % P];
                            if (S1 % P == 0) {
                                int L = K - S1 / P;
                                if (L >= 0 && L <= zcnt) {
                                    int z = (S2 - P * K * K + P * P * L) / 38;
                                    if (z >= 1) {
                                        if (c6 == 0) {
                                            l_le5++;
                                        } else if (z <= 14) {
                                            local_polys.push_back({(uint8_t)c6, (uint8_t)c4, (uint8_t)c3,
                                                                   (uint8_t)c2, (uint8_t)c1, (uint8_t)c0, (uint8_t)z});
                                        }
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
        #pragma omp critical
        {
            deg_le5_cnt += l_le5;
            for (const auto &p : local_polys) {
                by_z_c6_c4[p.z][p.c6][p.c4].push_back(p);
                by_z_c6[p.z][p.c6].push_back(p);
            }
        }
    }

    std::cout << "Centered deg<=5 count (c6=0, c5=0): " << deg_le5_cnt << "\n";
    for (int z = 1; z <= 14; ++z) {
        size_t tot = 0;
        for (int c6 = 1; c6 < P; ++c6) tot += by_z_c6[z][c6].size();
        if (tot > 0) std::cout << "  z=" << z << ": " << tot << "\n";
    }

    // 2. Enumerate AGL(1,19) orbit representatives of 8-subsets of F_19
    std::vector<std::array<int, 8>> orbits;
    std::set<uint32_t> seen;
    int comb[8];
    auto dfs_comb = [&](auto &&self, int idx, int start) -> void {
        if (idx == 8) {
            uint32_t canon = ~0u;
            for (int a = 1; a < P; ++a) {
                for (int b = 0; b < P; ++b) {
                    uint32_t mask = 0;
                    for (int i = 0; i < 8; ++i) mask |= (1u << ((a * comb[i] + b) % P));
                    if (mask < canon) canon = mask;
                }
            }
            if (seen.insert(canon).second) {
                std::array<int, 8> arr;
                int k = 0;
                for (int x = 0; x < P; ++x) if (canon & (1u << x)) arr[k++] = x;
                orbits.push_back(arr);
            }
            return;
        }
        for (int v = start; v <= P - (8 - idx); ++v) {
            comb[idx] = v;
            self(self, idx + 1, v + 1);
        }
    };
    dfs_comb(dfs_comb, 0, 0);
    std::cout << "AGL(1,19) orbits of 8-subsets: " << orbits.size() << "\n";

    // 3. All 6 partitions of 35 of length 8 with z_i >= 3 and sq >= 206:
    // (3,3,3,3,3,3,3,14) sq=259
    // (3,3,3,3,3,3,4,13) sq=239
    // (3,3,3,3,3,3,5,12) sq=223
    // (3,3,3,3,3,4,4,12) sq=221
    // (3,3,3,3,3,3,6,11) sq=211
    // (3,3,3,3,3,4,5,11) sq=207
    struct Part {
        std::array<int, 8> zs;
        int sq;
    };
    std::vector<Part> parts = {
        {{3,3,3,3,3,3,3,14}, 259},
        {{3,3,3,3,3,3,4,13}, 239},
        {{3,3,3,3,3,3,5,12}, 223},
        {{3,3,3,3,3,4,4,12}, 221},
        {{3,3,3,3,3,3,6,11}, 211},
        {{3,3,3,3,3,4,5,11}, 207},
    };

    long long total_surv = 0;
    for (const auto &pt : parts) {
        // Generate all distinct permutations of pt.zs (at most 8*7*6 = 336)
        std::vector<std::array<int, 8>> perms;
        std::array<int, 8> cur = pt.zs;
        std::sort(cur.begin(), cur.end());
        do { perms.push_back(cur); } while (std::next_permutation(cur.begin(), cur.end()));

        long long part_surv = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:part_surv)
        for (size_t oi = 0; oi < orbits.size(); ++oi) {
            const auto &S = orbits[oi];
            // Compute w_i = 1 / prod_{j != i} (S[i] - S[j])
            int w[8];
            for (int i = 0; i < 8; ++i) {
                int prod = 1;
                for (int j = 0; j < 8; ++j) if (j != i) prod = (prod * modp(S[i] - S[j])) % P;
                w[i] = inv_mod[prod];
            }
            // Precompute powers S[i]^m for m = 0..6
            int Spw[8][7];
            for (int i = 0; i < 8; ++i) {
                Spw[i][0] = 1;
                for (int m = 1; m <= 6; ++m) Spw[i][m] = (Spw[i][m - 1] * S[i]) % P;
            }

            // Loop over all lam in 1..18 (note: scaling t->a*t multiplies c6 by a^6,
            // which has 3 values, so we could even reduce lam to 6 cosets, but 18 is already tiny!)
            for (int lam = 1; lam < P; ++lam) {
                int c6v[8];
                int inv_c6v[8];
                for (int i = 0; i < 8; ++i) {
                    c6v[i] = (lam * w[i]) % P;
                    inv_c6v[i] = inv_mod[c6v[i]];
                }
                for (const auto &zp : perms) {
                    // Find 3 indices with smallest candidate list (always z=3!)
                    int idx[8] = {0,1,2,3,4,5,6,7};
                    std::sort(idx, idx + 8, [&](int a, int b) {
                        return by_z_c6[zp[a]][c6v[a]].size() < by_z_c6[zp[b]][c6v[b]].size();
                    });
                    int i0 = idx[0], i1 = idx[1], i2 = idx[2];
                    const auto &L0 = by_z_c6[zp[i0]][c6v[i0]];
                    const auto &L1 = by_z_c6[zp[i1]][c6v[i1]];
                    const auto &L2 = by_z_c6[zp[i2]][c6v[i2]];
                    if (L0.empty() || L1.empty() || L2.empty()) continue;

                    // Deduplicate c4 values for i0, i1, i2 first!
                    uint32_t m0 = 0, m1 = 0, m2 = 0;
                    for (const auto &p : L0) m0 |= (1u << p.c4);
                    for (const auto &p : L1) m1 |= (1u << p.c4);
                    for (const auto &p : L2) m2 |= (1u << p.c4);

                    for (int a0 = 0; a0 < P; ++a0) if (m0 & (1u << a0)) {
                        int y0 = (a0 * inv_c6v[i0]) % P;
                        for (int a1 = 0; a1 < P; ++a1) if (m1 & (1u << a1)) {
                            int y1 = (a1 * inv_c6v[i1]) % P;
                            for (int a2 = 0; a2 < P; ++a2) if (m2 & (1u << a2)) {
                                int y2 = (a2 * inv_c6v[i2]) % P;
                                int q0, q1, q2;
                                fit_quad(S[i0], y0, S[i1], y1, S[i2], y2, q0, q1, q2);

                                // Check all 5 remaining indices for required c4!
                                int req_c4[8];
                                req_c4[i0] = a0; req_c4[i1] = a1; req_c4[i2] = a2;
                                bool ok = true;
                                for (int t = 3; t < 8; ++t) {
                                    int ii = idx[t];
                                    int val = (q0 + q1 * S[ii] + q2 * Spw[ii][2]) % P;
                                    int c4_req = (val * c6v[ii]) % P;
                                    if (by_z_c6_c4[zp[ii]][c6v[ii]][c4_req].empty()) {
                                        ok = false;
                                        break;
                                    }
                                    req_c4[ii] = c4_req;
                                }
                                if (!ok) continue;

                                // Now check c3, c2, c1, c0 equations recursively over idx[0..7]!
                                const Poly6 *chosen[8];
                                auto dfs_poly = [&](auto &&self, int pos) -> void {
                                    if (pos == 8) {
                                        // Check r=3 (m=0..3), r=2 (m=0..2), r=1 (m=0..1), r=0 (m=0)
                                        for (int m = 0; m <= 3; ++m) {
                                            int s = 0;
                                            for (int i = 0; i < 8; ++i) s += chosen[i]->c3 * Spw[i][m];
                                            if (s % P != 0) return;
                                        }
                                        for (int m = 0; m <= 2; ++m) {
                                            int s = 0;
                                            for (int i = 0; i < 8; ++i) s += chosen[i]->c2 * Spw[i][m];
                                            if (s % P != 0) return;
                                        }
                                        for (int m = 0; m <= 1; ++m) {
                                            int s = 0;
                                            for (int i = 0; i < 8; ++i) s += chosen[i]->c1 * Spw[i][m];
                                            if (s % P != 0) return;
                                        }
                                        int s0 = 0;
                                        for (int i = 0; i < 8; ++i) s0 += chosen[i]->c0;
                                        if (s0 % P != 0) return;
                                        part_surv++;
                                        return;
                                    }
                                    int ii = idx[pos];
                                    for (const auto &p : by_z_c6_c4[zp[ii]][c6v[ii]][req_c4[ii]]) {
                                        chosen[ii] = &p;
                                        self(self, pos + 1);
                                    }
                                };
                                dfs_poly(dfs_poly, 0);
                            }
                        }
                    }
                }
            }
        }
        std::cout << "Partition sq=" << pt.sq << " (";
        for (int i = 0; i < 8; ++i) std::cout << pt.zs[i] << (i < 7 ? "," : "");
        std::cout << "): surv=" << part_surv << "\n";
        total_surv += part_surv;
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "SUMMARY_K5_D12_L8_SQ_GE_207_SURV " << total_surv << " (elapsed " << dt << "s)\n";
    return 0;
}
