#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <omp.h>

static constexpr int P = 19, K = 5, N = 95;

// ============================================================================
// verify_k5_d10_len10.cpp
// Complete, zero-preset-constants C++17 verifier for k = 5 (N = 95), d = 10
// (j = 8) on length-10 pencils K_v in P^1(F_19):
//   1. Single-pass exact enumeration of all centered degree-8 slice polynomials
//      f(t) = c8*t^8 + c6*t^6 + ... + c0 (mod 19) with cap <= 11 and cap <= 13,
//      verifying live that:
//        - z_min = 1, z_max = 11 for cap <= 11; z_max = 14 for cap <= 13
//        - z = 1 occurs EXCLUSIVELY at J = 3 with c5=0, K4=10*J^2, c3=0,
//          K2=10*J^3, c1=0
//        - z = 11 (cap <= 11) occurs EXCLUSIVELY at ri=0 (c8 QR), J = 18 with
//          the same 5 vanishing relations, and its unique slice profile is
//          [11^4, 9^4, 5^3, 0^8] (for live Gale-Ryser check in Python)
//   2. Exhaustive PGL(2,19)-reduced verification over all 10-subsets Z_v of
//      P^1(F_19) (fixing 0, 1, inf in Z_v; C(17,7) = 19,448 masks), all 19^3
//      quadratics Q(u), and both cosets l in {0, 1}, proving:
//        - k = k1 + k11 <= 2: elementary arithmetic bound <= 231 (verified live)
//        - k = 3: exact C3(u) (deg 3) + F4(u) (deg 4) => 0 survivors > 231
//        - k = 4: exact c5=0 + F4(u) (deg 4, all mu in 0..18) => 0 survivors > 231
//        - k = 5: exact mask_k5 DP => best <= 231 (221)
//        - k = 6: exact mask_k6 + F6(u) (deg 6 parity checks) => 0 survivors > 231
//        - k >= 7 (cap <= 11): exact mask_k7_cap11 DP => best <= 231 (-1)
//        - t = 1 exceptional cap <= 13 point (with 9 cap <= 11 points):
//            k1 <= 4: arithmetic bound (with Gale-Ryser no {11, >=11}) <= 297
//            k1 = 5: exact mask_k5 + mask_k5_cap13 DP
//            k1 = 6: exact mask_k6 + mask_k6_cap13 DP
//            k1 >= 7: exact mask_k7_cap11 + mask_k7_cap13 DP
// ============================================================================

int main() {
    int pow_t[9][P];
    for (int t = 0; t < P; ++t) {
        pow_t[0][t] = 1;
        for (int e = 1; e <= 8; ++e) pow_t[e][t] = (pow_t[e - 1][t] * t) % P;
    }
    int inv[P], is_qr[P], qr_idx[P];
    inv[0] = 0; inv[1] = 1;
    for (int i = 2; i < P; ++i) inv[i] = (P - (P / i) * inv[P % i] % P) % P;
    for (int i = 0; i < P; ++i) { is_qr[i] = 0; qr_idx[i] = -1; }
    qr_idx[0] = 0;
    int nus[10]; nus[0] = 0;
    for (int a = 1; a <= 9; ++a) {
        int q = (a * a) % P;
        is_qr[q] = 1;
        qr_idx[q] = a;
        nus[a] = q;
    }

    // ------------------------------------------------------------------------
    // Step 0: Live arithmetic verification of k <= 2 and k = 3 partitions > 231
    // (at most one z = 11 by Gale-Ryser: r*(11) has z = 10.7368 < 11).
    // ------------------------------------------------------------------------
    int max_sq_k_le_2 = -1;
    int k3_n11_1_gt231 = 0, k3_n11_0_gt231 = 0;
    {
        auto enum_parts = [&](auto& self, int rem_len, int rem_sum, int max_val,
                              int cur_sq, int k1, int k11) -> void {
            if (rem_len == 0) {
                if (rem_sum != 0) return;
                int k = k1 + k11;
                if (k <= 2) {
                    if (cur_sq > max_sq_k_le_2) max_sq_k_le_2 = cur_sq;
                } else if (k == 3 && cur_sq > 231) {
                    if (k11 == 1) k3_n11_1_gt231++;
                    else k3_n11_0_gt231++;
                }
                return;
            }
            if (rem_sum < rem_len || rem_sum > rem_len * max_val) return;
            for (int v = std::min(max_val, rem_sum); v >= 1; --v) {
                if (v == 11 && k11 >= 1) continue;
                self(self, rem_len - 1, rem_sum - v, v, cur_sq + v * v,
                     k1 + (v == 1 ? 1 : 0), k11 + (v == 11 ? 1 : 0));
            }
        };
        enum_parts(enum_parts, 10, 35, 11, 0, 0, 0);
    }
    assert(max_sq_k_le_2 <= 231);
    assert(k3_n11_1_gt231 == 2 && k3_n11_0_gt231 == 2);

    // ------------------------------------------------------------------------
    // Step 1: Single-pass exact polynomial scan (zero preset constants).
    // ------------------------------------------------------------------------
    int reps[2] = {1, 2};
    uint32_t k5_tbl[2][P][12] = {};
    uint32_t k4_tbl[2][P][10][12] = {};
    uint32_t mask_c5[2][P] = {};
    uint32_t k4_c5[2][P][12] = {};
    uint32_t mask_k5[2][P] = {};
    uint32_t mask_k6[2][P] = {};
    uint32_t k2_k6[2][P][12] = {};
    uint32_t mask_k7_cap11[2][P] = {};

    uint32_t mask_k5_cap13[2][P] = {};
    uint32_t mask_k6_cap13[2][P] = {};
    uint32_t mask_k7_cap13[2][P] = {};

    int z_min_cap11 = 999, z_max_cap11 = -1, z_max_cap13 = -1;
    int z1_nonspec = 0, z11_nonspec = 0, z11_nonprof = 0;

    #pragma omp parallel for schedule(dynamic) collapse(2) \
        reduction(min:z_min_cap11) reduction(max:z_max_cap11,z_max_cap13) \
        reduction(+:z1_nonspec,z11_nonspec,z11_nonprof)
    for (int ri = 0; ri < 2; ++ri) {
        for (int c6 = 0; c6 < P; ++c6) {
            int c8 = reps[ri];
            int c8_3 = (c8 * c8 * c8) % P;
            int c8_5 = (c8_3 * c8 * c8) % P;
            int c8_7 = (c8_5 * c8 * c8) % P;
            int c8_8 = (c8_5 * c8_3) % P;
            int inv_c8_5 = inv[c8_5];
            int inv_c8_7 = inv[c8_7];
            int inv_c8_8 = inv[c8_8];
            int J = (c6 * inv[c8_3]) % P;
            int k4_spec = (10 * J % P * J) % P;
            int k2_spec = (k4_spec * J) % P;

            int b6[P];
            for (int t = 0; t < P; ++t) b6[t] = (c8 * pow_t[8][t] + c6 * pow_t[6][t]) % P;

            for (int c5 = 0; c5 <= 9; ++c5) {
                int K5 = (c5 * c5 % P * inv_c8_8) % P;
                int ki = qr_idx[K5];
                int b5[P];
                for (int t = 0; t < P; ++t) b5[t] = (b6[t] + c5 * pow_t[5][t]) % P;

                for (int c4 = 0; c4 < P; ++c4) {
                    int K4 = (c4 * inv_c8_5) % P;
                    bool is_k5_locus = (c5 == 0 && K4 == k4_spec);
                    int b4[P];
                    for (int t = 0; t < P; ++t) b4[t] = (b5[t] + c4 * pow_t[4][t]) % P;

                    int c3_max = (c5 == 0) ? 9 : (P - 1);
                    for (int c3 = 0; c3 <= c3_max; ++c3) {
                        bool is_k6_locus = (is_k5_locus && c3 == 0);
                        int b3[P];
                        for (int t = 0; t < P; ++t) b3[t] = (b4[t] + c3 * pow_t[3][t]) % P;

                        for (int c2 = 0; c2 < P; ++c2) {
                            int K2 = (c2 * inv_c8_7) % P;
                            bool is_k7_locus = (is_k6_locus && K2 == k2_spec);
                            int b2[P];
                            for (int t = 0; t < P; ++t) b2[t] = (b3[t] + c2 * pow_t[2][t]) % P;

                            int c1_max = (c5 == 0 && c3 == 0) ? 9 : (P - 1);
                            for (int c1 = 0; c1 <= c1_max; ++c1) {
                                int freq[P] = {};
                                for (int t = 0; t < P; ++t) freq[(b2[t] + c1 * t) % P]++;
                                for (int c0 = 0; c0 < P; ++c0) {
                                    int sum_r = 0, sum_sq = 0, mxn = 0;
                                    int zeros = freq[(P - c0) % P];
                                    for (int r = 1; r < P; ++r) {
                                        int f = freq[(r - c0 + P) % P];
                                        if (f) { sum_r += f * r; sum_sq += f * r * r; if (r > mxn) mxn = r; }
                                    }
                                    if (sum_r > N || (N - sum_r) % P != 0) continue;
                                    int lifts = (N - sum_r) / P;
                                    if (lifts > zeros || lifts > 0) continue;
                                    if (mxn > 13) continue;
                                    int z = (sum_sq - K * N) / 38;
                                    if (z > z_max_cap13) z_max_cap13 = z;
                                    if (is_k5_locus && z >= 1 && z <= 15)
                                        mask_k5_cap13[ri][J] |= (1u << z);
                                    if (is_k6_locus && z >= 1 && z <= 15)
                                        mask_k6_cap13[ri][J] |= (1u << z);
                                    if (is_k7_locus && z >= 1 && z <= 15)
                                        mask_k7_cap13[ri][J] |= (1u << z);
                                    if (mxn > 11) continue;
                                    if (z < z_min_cap11) z_min_cap11 = z;
                                    if (z > z_max_cap11) z_max_cap11 = z;
                                    if (z == 1) {
                                        if (!(J == 3 && is_k7_locus && c1 == 0)) z1_nonspec++;
                                    }
                                    if (z == 11) {
                                        if (!(ri == 0 && J == 18 && is_k7_locus && c1 == 0)) z11_nonspec++;
                                        // Verify exact slice profile [11^5, 8^4, 4^2, 0^8] (conjugate r* = [11^4, 9^4, 5^3, 0^8]):
                                        int c11 = freq[(11 - c0 + P) % P];
                                        int c8f = freq[(8  - c0 + P) % P];
                                        int c4f = freq[(4  - c0 + P) % P];
                                        if (!(c11 == 5 && c8f == 4 && c4f == 2 && zeros == 8)) z11_nonprof++;
                                    }
                                    if (z >= 2 && z <= 10) {
                                        k5_tbl[ri][J][z] |= (1u << K5);
                                        k4_tbl[ri][J][ki][z] |= (1u << K4);
                                    }
                                    if (c5 == 0 && z >= 1 && z <= 11) {
                                        mask_c5[ri][J] |= (1u << z);
                                        k4_c5[ri][J][z] |= (1u << K4);
                                    }
                                    if (is_k5_locus && z >= 1 && z <= 11) {
                                        mask_k5[ri][J] |= (1u << z);
                                    }
                                    if (is_k6_locus && z >= 1 && z <= 11) {
                                        mask_k6[ri][J] |= (1u << z);
                                        k2_k6[ri][J][z] |= (1u << K2);
                                    }
                                    if (is_k7_locus && z >= 1 && z <= 11) {
                                        mask_k7_cap11[ri][J] |= (1u << z);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    assert(z_min_cap11 == 1 && z_max_cap11 == 11 && z_max_cap13 == 14);
    assert(z1_nonspec == 0 && z11_nonspec == 0 && z11_nonprof == 0);

    // Arithmetic bound for t = 1 cap<=13 point (z_exc in 11..14) + 9 cap<=11 points
    // with k1 <= 4 and no other z = 11 (by Gale-Ryser on z = 11):
    int max_t1_k1_le_4 = -1;
    {
        auto enum_t1 = [&](auto& self, int rem_len, int rem_sum, int max_val,
                           int cur_sq, int k1) -> void {
            if (rem_len == 0) {
                if (rem_sum == 0 && k1 <= 4 && cur_sq > max_t1_k1_le_4)
                    max_t1_k1_le_4 = cur_sq;
                return;
            }
            if (rem_sum < rem_len || rem_sum > rem_len * max_val) return;
            for (int v = std::min(max_val, rem_sum); v >= 1; --v) {
                self(self, rem_len - 1, rem_sum - v, v, cur_sq + v * v, k1 + (v == 1 ? 1 : 0));
            }
        };
        for (int z_exc = 11; z_exc <= z_max_cap13; ++z_exc)
            enum_t1(enum_t1, 9, 35 - z_exc, 10, z_exc * z_exc, 0);
    }

    // ------------------------------------------------------------------------
    // Step 2: P^1(F_19) setup (PGL(2,19) fixes 0, 1, inf in Z_v).
    // ------------------------------------------------------------------------
    int px[20], py[20];
    for (int t = 0; t < P; ++t) { px[t] = 1; py[t] = t; }
    px[19] = 0; py[19] = 1;
    int det[20][20];
    for (int i = 0; i < 20; ++i)
        for (int j = 0; j < 20; ++j) {
            int d = (px[i] * py[j] - py[i] * px[j]) % P;
            if (d < 0) d += P;
            det[i][j] = d;
        }

    std::vector<uint32_t> masks;
    for (uint32_t m = 0; m < (1u << 17); ++m)
        if (__builtin_popcount(m) == 7)
            masks.push_back((1u << 0) | (1u << 1) | (1u << 19) | (m << 2));

    struct Quad { uint8_t val[20]; };
    std::vector<Quad> quads;
    quads.reserve(P * P * P);
    for (int a = 0; a < P; ++a)
      for (int b = 0; b < P; ++b)
        for (int c = 0; c < P; ++c) {
            Quad q;
            for (int i = 0; i < 20; ++i)
                q.val[i] = (uint8_t)((a * px[i] * px[i] + b * px[i] * py[i] + c * py[i] * py[i]) % P);
            quads.push_back(q);
        }

    auto solve_dp_mask = [](const int ri[10], const int J[10],
                            const uint32_t tbl[2][P], int k_lo, int k_hi,
                            int max_z) -> int {
        int dp[11][36], ndp[11][36];
        for (int k = 0; k <= k_hi; ++k) for (int s = 0; s <= 35; ++s) dp[k][s] = -1;
        dp[0][0] = 0;
        for (int i = 0; i < 10; ++i) {
            uint32_t m = tbl[ri[i]][J[i]];
            if (!m) return -1;
            for (int k = 0; k <= k_hi; ++k) for (int s = 0; s <= 35; ++s) ndp[k][s] = -1;
            for (int k = 0; k <= std::min(i, k_hi); ++k) {
                for (int s = 0; s <= 35; ++s) {
                    if (dp[k][s] < 0) continue;
                    for (int z = 1; z <= max_z && s + z <= 35; ++z) {
                        if (!(m & (1u << z))) continue;
                        int nk = k + ((z == 1 || z == 11) ? 1 : 0);
                        if (nk > k_hi) continue;
                        int v = dp[k][s] + z * z;
                        if (v > ndp[nk][s + z]) ndp[nk][s + z] = v;
                    }
                }
            }
            for (int k = 0; k <= k_hi; ++k) for (int s = 0; s <= 35; ++s) dp[k][s] = ndp[k][s];
        }
        int best = -1;
        for (int k = k_lo; k <= k_hi; ++k)
            if (dp[k][35] > best) best = dp[k][35];
        return best;
    };

    // DP for t = 1 exceptional cap <= 13 point (z_exc in 11..14) + 9 cap <= 11 points
    // (all other points in 1..10 since z = 11 cannot coexist with z >= 11 by Gale-Ryser),
    // with exact k1 in [k1_lo, k1_hi]:
    auto solve_dp_t1 = [](const int ri[10], const int J[10],
                          const uint32_t tbl11[2][P], const uint32_t tbl13[2][P],
                          int k1_lo, int k1_hi) -> int {
        int dp[11][2][36], ndp[11][2][36];
        for (int k = 0; k <= k1_hi; ++k)
            for (int e = 0; e < 2; ++e)
                for (int s = 0; s <= 35; ++s) dp[k][e][s] = -1;
        dp[0][0][0] = 0;
        for (int i = 0; i < 10; ++i) {
            uint32_t m11 = tbl11[ri[i]][J[i]];
            uint32_t m13 = tbl13[ri[i]][J[i]];
            if (!m11 && !m13) return -1;
            for (int k = 0; k <= k1_hi; ++k)
                for (int e = 0; e < 2; ++e)
                    for (int s = 0; s <= 35; ++s) ndp[k][e][s] = -1;
            for (int k = 0; k <= std::min(i, k1_hi); ++k) {
                for (int e = 0; e < 2; ++e) {
                    for (int s = 0; s <= 35; ++s) {
                        if (dp[k][e][s] < 0) continue;
                        // Normal cap <= 11 point (z <= 10, since e==1 forbids another >=11):
                        for (int z = 1; z <= 10 && s + z <= 35; ++z) {
                            if (!(m11 & (1u << z))) continue;
                            int nk = k + (z == 1 ? 1 : 0);
                            if (nk > k1_hi) continue;
                            int v = dp[k][e][s] + z * z;
                            if (v > ndp[nk][e][s + z]) ndp[nk][e][s + z] = v;
                        }
                        // Exceptional point (z in 11..14, at most one):
                        if (e == 0) {
                            for (int z = 11; z <= 14 && s + z <= 35; ++z) {
                                if (!(m13 & (1u << z))) continue;
                                int v = dp[k][0][s] + z * z;
                                if (v > ndp[k][1][s + z]) ndp[k][1][s + z] = v;
                            }
                        }
                    }
                }
            }
            for (int k = 0; k <= k1_hi; ++k)
                for (int e = 0; e < 2; ++e)
                    for (int s = 0; s <= 35; ++s) dp[k][e][s] = ndp[k][e][s];
        }
        int best = -1;
        for (int k = k1_lo; k <= k1_hi; ++k)
            if (dp[k][1][35] > best) best = dp[k][1][35];
        return best;
    };

    // ------------------------------------------------------------------------
    // Step 3: Exhaustive pencil scan across all k in {3, 4, 5, 6, >=7}
    //         and t = 1 cap <= 13 across k1 in {5, 6, >=7}.
    // ------------------------------------------------------------------------
    int best_k3 = -1, best_k4 = -1, best_k5 = -1, best_k7_cap11 = -1;
    int surv_k3 = 0, surv_k6 = 0;
    int best_t1_k5 = -1, best_t1_k6 = -1, best_t1_k7 = -1;

    #pragma omp parallel for schedule(static) \
        reduction(max:best_k3,best_k4,best_k5,best_k7_cap11,best_t1_k5,best_t1_k6,best_t1_k7) \
        reduction(+:surv_k3,surv_k6)
    for (size_t mi = 0; mi < masks.size(); ++mi) {
        uint32_t mask = masks[mi];
        int zpts[10], bpts[10], zi = 0, bi = 0;
        for (int i = 0; i < 20; ++i) {
            if (mask & (1u << i)) zpts[zi++] = i;
            else bpts[bi++] = i;
        }
        int P6[10], invP2[10], invP4[10], invP6[10], ri0[10], ri1[10], invW[10];
        for (int i = 0; i < 10; ++i) {
            int u = bpts[i], prod = 1;
            for (int j = 0; j < 10; ++j) prod = (prod * det[u][zpts[j]]) % P;
            int p2 = (prod * prod) % P;
            int ip2 = inv[p2];
            invP2[i] = ip2;
            invP4[i] = (ip2 * ip2) % P;
            invP6[i] = (invP4[i] * ip2) % P;
            P6[i] = (p2 * p2 % P * p2) % P;
            ri0[i] = is_qr[prod] ? 0 : 1;
            ri1[i] = 1 - ri0[i];
            int w = 1;
            for (int j = 0; j < 10; ++j) if (j != i) w = (w * det[u][bpts[j]]) % P;
            invW[i] = inv[w];
        }
        int chk[3][10];
        for (int i = 0; i < 10; ++i) {
            int u = bpts[i];
            int base = (P6[i] * invW[i]) % P;
            chk[0][i] = (base * px[u] % P * px[u]) % P;
            chk[1][i] = (base * px[u] % P * py[u]) % P;
            chk[2][i] = (base * py[u] % P * py[u]) % P;
        }

        for (const auto& Q : quads) {
            int J[10], cnt3 = 0;
            for (int i = 0; i < 10; ++i) {
                int j = (Q.val[bpts[i]] * invP2[i]) % P;
                J[i] = j;
                if (j == 3) cnt3++;
            }

            for (int l = 0; l < 2; ++l) {
                const int* ri = (l == 0) ? ri0 : ri1;
                int spec_idx[10], nspec = 0;
                for (int i = 0; i < 10; ++i)
                    if (J[i] == 3 || (ri[i] == 0 && J[i] == 18)) spec_idx[nspec++] = i;

                // ---- t = 1 cap<=13 exceptional point for k1 in {5, 6, >=7} ----
                if (cnt3 >= 5) {
                    int t5 = solve_dp_t1(ri, J, mask_k5, mask_k5_cap13, 5, 5);
                    if (t5 > best_t1_k5) best_t1_k5 = t5;
                }
                if (cnt3 >= 6) {
                    int t6 = solve_dp_t1(ri, J, mask_k6, mask_k6_cap13, 6, 6);
                    if (t6 > best_t1_k6) best_t1_k6 = t6;
                }
                if (cnt3 >= 7) {
                    int t7 = solve_dp_t1(ri, J, mask_k7_cap11, mask_k7_cap13, 7, 10);
                    if (t7 > best_t1_k7) best_t1_k7 = t7;
                }

                if (nspec < 3) continue;

                // ---- k >= 7 (cap <= 11) ----
                if (nspec >= 7) {
                    int r7 = solve_dp_mask(ri, J, mask_k7_cap11, 7, 10, 11);
                    if (r7 > best_k7_cap11) best_k7_cap11 = r7;
                }

                // ---- k = 6 (cap <= 11, exact F6 parity checks) ----
                if (nspec >= 6) {
                    int r6 = solve_dp_mask(ri, J, mask_k6, 6, 6, 11);
                    if (r6 > 231) {
                        auto dfs = [&](auto& self, int idx, int k, int s, int sq,
                                       int s0, int s1, int s2) -> void {
                            if (idx == 10) {
                                if (k == 6 && s == 35 && sq > 231 && s0 == 0 && s1 == 0 && s2 == 0)
                                    surv_k6++;
                                return;
                            }
                            uint32_t m = mask_k6[ri[idx]][J[idx]];
                            for (int z = 1; z <= 11 && s + z <= 35; ++z) {
                                if (!(m & (1u << z))) continue;
                                int nk = k + ((z == 1 || z == 11) ? 1 : 0);
                                if (nk > 6 || nk + (9 - idx) < 6) continue;
                                uint32_t k2m = k2_k6[ri[idx]][J[idx]][z];
                                while (k2m) {
                                    int k2 = __builtin_ctz(k2m); k2m &= k2m - 1;
                                    self(self, idx + 1, nk, s + z, sq + z * z,
                                         (s0 + k2 * chk[0][idx]) % P,
                                         (s1 + k2 * chk[1][idx]) % P,
                                         (s2 + k2 * chk[2][idx]) % P);
                                }
                            }
                        };
                        dfs(dfs, 0, 0, 0, 0, 0, 0, 0);
                    }
                }

                // ---- k = 5 (cap <= 11, exact mask_k5) ----
                if (nspec >= 5) {
                    int r5 = solve_dp_mask(ri, J, mask_k5, 5, 5, 11);
                    if (r5 > best_k5) best_k5 = r5;
                }

                // ---- k = 4 (cap <= 11, exact c5=0 + F4 for all mu in 0..18) ----
                if (nspec >= 4) {
                    int cnt_hi = 0, cnt_z2 = 0;
                    for (int i = 0; i < 10; ++i) {
                        uint32_t m = mask_c5[ri[i]][J[i]];
                        if (m & ((1u << 10) | (1u << 11))) cnt_hi++;
                        if (m & (1u << 2)) cnt_z2++;
                    }
                    if (cnt_hi >= 1 && cnt_z2 >= 1) {
                        for (int a = 0; a < nspec; ++a)
                         for (int b = a + 1; b < nspec; ++b)
                          for (int c = b + 1; c < nspec; ++c)
                           for (int d = c + 1; d < nspec; ++d) {
                               int S[4] = {spec_idx[a], spec_idx[b], spec_idx[c], spec_idx[d]};
                               int s_sum = 0, s_sq = 0, n11 = 0;
                               uint16_t smask = 0;
                               for (int t = 0; t < 4; ++t) {
                                   smask |= (uint16_t)(1u << S[t]);
                                   if (J[S[t]] == 3) { s_sum += 1; s_sq += 1; }
                                   else { s_sum += 11; s_sq += 121; n11++; }
                               }
                               if (n11 >= 2) continue;
                               int rem_sum = 35 - s_sum;
                               int need_sq = 232 - s_sq;
                               int rem_idx[6], nr = 0, delta[6], base_k4[6];
                               for (int i = 0; i < 10; ++i) {
                                   if (smask & (1u << i)) continue;
                                   rem_idx[nr] = i;
                                   int pr = 1;
                                   for (int t = 0; t < 4; ++t) pr = (pr * det[bpts[i]][bpts[S[t]]]) % P;
                                   delta[nr] = (pr * invP4[i]) % P;
                                   base_k4[nr] = (10 * J[i] % P * J[i]) % P;
                                   nr++;
                               }
                               for (int mu = 0; mu < P; ++mu) {
                                   int dp[32], ndp[32];
                                   for (int s = 0; s <= rem_sum; ++s) dp[s] = -1;
                                   dp[0] = 0;
                                   bool ok = true;
                                   for (int r = 0; r < 6; ++r) {
                                       int idx = rem_idx[r];
                                       int k4 = (base_k4[r] + mu * delta[r]) % P;
                                       uint32_t bit = (1u << k4);
                                       uint32_t zm = 0;
                                       for (int z = 2; z <= 10; ++z)
                                           if (k4_c5[ri[idx]][J[idx]][z] & bit) zm |= (1u << z);
                                       if (!zm) { ok = false; break; }
                                       for (int s = 0; s <= rem_sum; ++s) ndp[s] = -1;
                                       for (int s = 0; s <= rem_sum; ++s) {
                                           if (dp[s] < 0) continue;
                                           for (int z = 2; z <= 10 && s + z <= rem_sum; ++z) {
                                               if (!(zm & (1u << z))) continue;
                                               int v = dp[s] + z * z;
                                               if (v > ndp[s + z]) ndp[s + z] = v;
                                           }
                                       }
                                       for (int s = 0; s <= rem_sum; ++s) dp[s] = ndp[s];
                                   }
                                   if (ok && dp[rem_sum] >= need_sq) {
                                       int tot = s_sq + dp[rem_sum];
                                       if (tot > best_k4) best_k4 = tot;
                                   }
                               }
                           }
                    }
                }

                // ---- k = 3 (cap <= 11, exact C3 + F4 across ALL 4 partitions > 231) ----
                for (int a = 0; a < nspec; ++a)
                 for (int b = a + 1; b < nspec; ++b)
                  for (int c = b + 1; c < nspec; ++c) {
                      int S[3] = {spec_idx[a], spec_idx[b], spec_idx[c]};
                      int n11 = 0;
                      uint16_t smask = 0;
                      for (int t = 0; t < 3; ++t) {
                          smask |= (uint16_t)(1u << S[t]);
                          if (J[S[t]] != 3) n11++;
                      }
                      if (n11 >= 2) continue;
                      int rem_idx[7], nr = 0, base_k5[7], G3[7], invG3[7], base_k4[7];
                      for (int i = 0; i < 10; ++i) {
                          if (smask & (1u << i)) continue;
                          rem_idx[nr] = i;
                          int pr = 1;
                          for (int t = 0; t < 3; ++t) pr = (pr * det[bpts[i]][bpts[S[t]]]) % P;
                          base_k5[nr] = (pr * pr % P * invP6[i]) % P;
                          G3[nr] = (pr * invP4[i]) % P;
                          invG3[nr] = inv[G3[nr]];
                          base_k4[nr] = (10 * J[i] % P * J[i]) % P;
                          nr++;
                      }
                      for (int ni = 0; ni < 10; ++ni) {
                          int nu = nus[ni];
                          int c2 = 0, c910 = 0;
                          uint32_t zms[7];
                          int kis[7];
                          bool ok = true;
                          for (int r = 0; r < 7; ++r) {
                              int idx = rem_idx[r];
                              int k5 = (nu * base_k5[r]) % P;
                              kis[r] = qr_idx[k5];
                              uint32_t bit = (1u << k5);
                              uint32_t zm = 0;
                              for (int z = 2; z <= 10; ++z)
                                  if (k5_tbl[ri[idx]][J[idx]][z] & bit) zm |= (1u << z);
                              if (!zm) { ok = false; break; }
                              zms[r] = zm;
                              if (zm & (1u << 2)) c2++;
                              if (zm & ((1u << 9) | (1u << 10))) c910++;
                          }
                          if (!ok || c2 < 3 || c910 < (n11 == 0 ? 2 : 1)) continue;

                          auto check_F4 = [&](const int z7[7]) -> bool {
                              uint32_t m4[7];
                              int p0 = -1, p1 = -1;
                              for (int r = 0; r < 7; ++r) {
                                  m4[r] = k4_tbl[ri[rem_idx[r]]][J[rem_idx[r]]][kis[r]][z7[r]];
                                  if (!m4[r]) return false;
                              }
                              int best_c0 = 99, best_c1 = 99;
                              for (int r = 0; r < 7; ++r) {
                                  int cnt = __builtin_popcount(m4[r]);
                                  if (cnt < best_c0) { best_c1 = best_c0; p1 = p0; best_c0 = cnt; p0 = r; }
                                  else if (cnt < best_c1) { best_c1 = cnt; p1 = r; }
                              }
                              int u0 = bpts[rem_idx[p0]], u1 = bpts[rem_idx[p1]];
                              int inv_d01 = inv[det[u0][u1]];
                              uint32_t mm0 = m4[p0], mm1 = m4[p1];
                              while (mm0) {
                                  int k0 = __builtin_ctz(mm0); mm0 &= mm0 - 1;
                                  int rhs0 = ((k0 - base_k4[p0] + P) * invG3[p0]) % P;
                                  uint32_t t1 = mm1;
                                  while (t1) {
                                      int k1 = __builtin_ctz(t1); t1 &= t1 - 1;
                                      int rhs1 = ((k1 - base_k4[p1] + P) * invG3[p1]) % P;
                                      int alpha = ((rhs0 * py[u1] - rhs1 * py[u0]) % P + P) % P * inv_d01 % P;
                                      int beta  = ((px[u0] * rhs1 - px[u1] * rhs0) % P + P) % P * inv_d01 % P;
                                      bool all_ok = true;
                                      for (int r = 0; r < 7; ++r) {
                                          if (r == p0 || r == p1) continue;
                                          int u = bpts[rem_idx[r]];
                                          int lin = (alpha * px[u] + beta * py[u]) % P;
                                          int k4 = (base_k4[r] + lin * G3[r]) % P;
                                          if (!(m4[r] & (1u << k4))) { all_ok = false; break; }
                                      }
                                      if (all_ok) return true;
                                  }
                              }
                              return false;
                          };

                          if (n11 == 1) {
                              if (c2 >= 6) {
                                  for (int p10 = 0; p10 < 7; ++p10) {
                                      if (!(zms[p10] & (1u << 10))) continue;
                                      bool all2 = true;
                                      int z7[7];
                                      for (int r = 0; r < 7; ++r) {
                                          if (r == p10) z7[r] = 10;
                                          else { if (!(zms[r] & (1u << 2))) { all2 = false; break; } z7[r] = 2; }
                                      }
                                      if (all2 && check_F4(z7)) { surv_k3++; if (247 > best_k3) best_k3 = 247; }
                                  }
                              }
                              if (c2 >= 5) {
                                  for (int p9 = 0; p9 < 7; ++p9) {
                                      if (!(zms[p9] & (1u << 9))) continue;
                                      for (int p3 = 0; p3 < 7; ++p3) {
                                          if (p3 == p9 || !(zms[p3] & (1u << 3))) continue;
                                          bool all2 = true;
                                          int z7[7];
                                          for (int r = 0; r < 7; ++r) {
                                              if (r == p9) z7[r] = 9;
                                              else if (r == p3) z7[r] = 3;
                                              else { if (!(zms[r] & (1u << 2))) { all2 = false; break; } z7[r] = 2; }
                                          }
                                          if (all2 && check_F4(z7)) { surv_k3++; if (233 > best_k3) best_k3 = 233; }
                                      }
                                  }
                              }
                          } else {
                              if (c2 >= 4) {
                                  for (int p10a = 0; p10a < 7; ++p10a) {
                                      if (!(zms[p10a] & (1u << 10))) continue;
                                      for (int p10b = p10a + 1; p10b < 7; ++p10b) {
                                          if (!(zms[p10b] & (1u << 10))) continue;
                                          for (int p4 = 0; p4 < 7; ++p4) {
                                              if (p4 == p10a || p4 == p10b || !(zms[p4] & (1u << 4))) continue;
                                              bool all2 = true;
                                              int z7[7];
                                              for (int r = 0; r < 7; ++r) {
                                                  if (r == p10a || r == p10b) z7[r] = 10;
                                                  else if (r == p4) z7[r] = 4;
                                                  else { if (!(zms[r] & (1u << 2))) { all2 = false; break; } z7[r] = 2; }
                                              }
                                              if (all2 && check_F4(z7)) { surv_k3++; if (235 > best_k3) best_k3 = 235; }
                                          }
                                      }
                                  }
                              }
                              for (int p10a = 0; p10a < 7; ++p10a) {
                                  if (!(zms[p10a] & (1u << 10))) continue;
                                  for (int p10b = p10a + 1; p10b < 7; ++p10b) {
                                      if (!(zms[p10b] & (1u << 10))) continue;
                                      for (int p3a = 0; p3a < 7; ++p3a) {
                                          if (p3a == p10a || p3a == p10b || !(zms[p3a] & (1u << 3))) continue;
                                          for (int p3b = p3a + 1; p3b < 7; ++p3b) {
                                              if (p3b == p10a || p3b == p10b || !(zms[p3b] & (1u << 3))) continue;
                                              bool all2 = true;
                                              int z7[7];
                                              for (int r = 0; r < 7; ++r) {
                                                  if (r == p10a || r == p10b) z7[r] = 10;
                                                  else if (r == p3a || r == p3b) z7[r] = 3;
                                                  else { if (!(zms[r] & (1u << 2))) { all2 = false; break; } z7[r] = 2; }
                                              }
                                              if (all2 && check_F4(z7)) { surv_k3++; if (233 > best_k3) best_k3 = 233; }
                                          }
                                      }
                                  }
                              }
                          }
                      }
                  }
            }
        }
    }

    int vo_d10_l10_cap11 = std::max({max_sq_k_le_2, best_k3, best_k4, best_k5, best_k7_cap11});
    if (surv_k6 > 0) vo_d10_l10_cap11 = 999999;
    int vo_d10_l10_t1_cap13 = std::max({vo_d10_l10_cap11, max_t1_k1_le_4, best_t1_k5, best_t1_k6, best_t1_k7});

    std::cout << "Z_MIN_CAP11 " << z_min_cap11 << "\n";
    std::cout << "Z_MAX_CAP11 " << z_max_cap11 << "\n";
    std::cout << "Z_MAX_CAP13 " << z_max_cap13 << "\n";
    std::cout << "Z1_NONSPEC_COUNT " << z1_nonspec << "\n";
    std::cout << "Z11_NONSPEC_COUNT " << z11_nonspec << "\n";
    std::cout << "Z11_NONPROF_COUNT " << z11_nonprof << "\n";
    std::cout << "VO_D10_L10_K_LE_2 " << max_sq_k_le_2 << "\n";
    std::cout << "VO_D10_L10_K3_SURV_GT231 " << surv_k3 << "\n";
    std::cout << "VO_D10_L10_K4_BEST_GT231 " << best_k4 << "\n";
    std::cout << "VO_D10_L10_K5_BEST " << best_k5 << "\n";
    std::cout << "VO_D10_L10_K6_SURV_GT231 " << surv_k6 << "\n";
    std::cout << "VO_D10_L10_K7_BEST " << best_k7_cap11 << "\n";
    std::cout << "VO_D10_L10_CAP11 " << vo_d10_l10_cap11 << "\n";
    std::cout << "VO_D10_L10_T1_K1_LE_4 " << max_t1_k1_le_4 << "\n";
    std::cout << "VO_D10_L10_T1_K5 " << best_t1_k5 << "\n";
    std::cout << "VO_D10_L10_T1_K6 " << best_t1_k6 << "\n";
    std::cout << "VO_D10_L10_T1_K7 " << best_t1_k7 << "\n";
    std::cout << "VO_D10_L10_T1_CAP13 " << vo_d10_l10_t1_cap13 << "\n";
    return 0;
}
