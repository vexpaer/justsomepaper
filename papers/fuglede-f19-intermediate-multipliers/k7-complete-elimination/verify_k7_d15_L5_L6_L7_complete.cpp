#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>

static constexpr int P = 19;
static constexpr int K = 7;
static constexpr int H = 42;

int inv_mod[P], pow_mod[P][4];

void init_tables() {
    inv_mod[0] = 0;
    for (int a = 1; a < P; ++a)
        for (int b = 1; b < P; ++b)
            if ((a * b) % P == 1) { inv_mod[a] = b; break; }
    for (int x = 0; x < P; ++x) {
        pow_mod[x][0] = 1;
        for (int e = 1; e <= 3; ++e) pow_mod[x][e] = (pow_mod[x][e - 1] * x) % P;
    }
}

struct CubicInfo {
    int c3, c1, c0, z, L, zcnt;
};

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_tables();

    // Step 1: Enumerate ALL centered cubics (c2 = 0, c3 != 0) for k = 7 at p = 19.
    std::vector<CubicInfo> by_z[45];
    std::vector<CubicInfo> by_z_c3[45][P];
    int z_min_j3 = 99;
    for (int c3 = 1; c3 < P; ++c3) {
        for (int c1 = 0; c1 < P; ++c1) {
            for (int c0 = 0; c0 < P; ++c0) {
                int S1 = 0, S2 = 0, zcnt = 0;
                for (int t = 0; t < P; ++t) {
                    int x = (c3 * pow_mod[t][3] + c1 * t + c0) % P;
                    S1 += x;
                    S2 += x * x;
                    if (x == 0) zcnt++;
                }
                if (S1 % P != 0) continue;
                int q = S1 / P;
                int L = K - q;
                if (L < 0 || L > zcnt) continue;
                int num = S2 - P * K * K + P * P * L;
                if (num % 38 != 0) continue;
                int z = num / 38;
                if (z >= 1 && z < 45) {
                    CubicInfo ci{c3, c1, c0, z, L, zcnt};
                    by_z[z].push_back(ci);
                    by_z_c3[z][c3].push_back(ci);
                    if (z < z_min_j3) z_min_j3 = z;
                }
            }
        }
    }

    assert(z_min_j3 == 6);
    std::vector<int> z_vals;
    for (int z = 1; z < 45; ++z) if (!by_z[z].empty()) z_vals.push_back(z);
    std::cout << "k=7 j=3 realized z values (min=" << z_min_j3 << "):";
    for (int z : z_vals) std::cout << " " << z << "(" << by_z[z].size() << ")";
    std::cout << "\n";

    // Verify all z=6 centered cubics have c1=0, c0=7, |C6|=6
    bool is_c6[P] = {};
    int c0_z6 = -1;
    for (const auto& ci : by_z[6]) {
        assert(ci.c1 == 0);
        if (c0_z6 == -1) c0_z6 = ci.c0;
        assert(ci.c0 == c0_z6);
        is_c6[ci.c3] = true;
    }
    assert(c0_z6 == 7);
    std::vector<int> C6;
    for (int a = 1; a < P; ++a) if (is_c6[a]) C6.push_back(a);
    assert((int)C6.size() == 6);

    // =========================================================================
    // PART 0: Exact L = 5 (minimum length at j = 3 => Vandermonde forces alpha_i = 0)
    // =========================================================================
    // At L = 5, 15 directions are balanced => sum_{i=0}^4 f_i(L_i(x,y)) == -(15*7) == 9 mod 19.
    // By PGL(2,19), L0=x (0), L1=x+y (1), L2=y (inf), L3=x+s0*y, L4=x+s1*y (2 <= s0 != s1 <= 18).
    // 2D translation sets alpha_0 = alpha_2 = 0, and 3x3 Vandermonde on (1, s0, s1) forces alpha_1=alpha_3=alpha_4=0!
    // Cubic equations have a 1D kernel:
    //   (a1, a3, a4) = lam * (1/((1-s0)(1-s1)), 1/((s0-1)(s0-s1)), 1/((s1-1)(s1-s0)))
    //   a0 = -(a1 + a3 + a4), a2 = -(a1 + s0^3 a3 + s1^3 a4).
    std::vector<std::array<int, 5>> parts5;
    for (size_t i0 = 0; i0 < z_vals.size(); ++i0)
    for (size_t i1 = i0; i1 < z_vals.size(); ++i1)
    for (size_t i2 = i1; i2 < z_vals.size(); ++i2)
    for (size_t i3 = i2; i3 < z_vals.size(); ++i3)
    for (size_t i4 = i3; i4 < z_vals.size(); ++i4) {
        if (z_vals[i0] + z_vals[i1] + z_vals[i2] + z_vals[i3] + z_vals[i4] == H)
            parts5.push_back({z_vals[i0], z_vals[i1], z_vals[i2], z_vals[i3], z_vals[i4]});
    }
    int max_sq_L5 = 0;
    for (const auto& pt : parts5) {
        int sq = 0;
        for (int v : pt) sq += v * v;
        bool surv = false;
        std::array<int, 5> perm = pt;
        std::sort(perm.begin(), perm.end());
        do {
            for (int s0 = 2; s0 < P && !surv; ++s0) {
                for (int s1 = s0 + 1; s1 < P && !surv; ++s1) {
                    int w1 = inv_mod[((1 - s0 + P) * (1 - s1 + P)) % P];
                    int w3 = inv_mod[(s0 * (((s0 - 1 + P) * (s0 - s1 + P)) % P)) % P];
                    int w4 = inv_mod[(s1 * (((s1 - 1 + P) * (s1 - s0 + P)) % P)) % P];
                    int w0 = (P - (w1 + w3 + w4) % P) % P;
                    int w2 = (P - (w1 + pow_mod[s0][3] * w3 + pow_mod[s1][3] * w4) % P) % P;
                    if (w0 == 0 || w2 == 0) continue;
                    for (int lam = 1; lam < P && !surv; ++lam) {
                        int a[5] = {(lam * w0) % P, (lam * w1) % P, (lam * w2) % P, (lam * w3) % P, (lam * w4) % P};
                        bool non_empty = true;
                        for (int i = 0; i < 5; ++i)
                            if (by_z_c3[perm[i]][a[i]].empty()) { non_empty = false; break; }
                        if (!non_empty) continue;
                        for (const auto& e1 : by_z_c3[perm[1]][a[1]])
                        for (const auto& e3 : by_z_c3[perm[3]][a[3]])
                        for (const auto& e4 : by_z_c3[perm[4]][a[4]]) {
                            int req_c1_0 = (P - (e1.c1 + e3.c1 + e4.c1) % P) % P;
                            int req_c1_2 = (P - (e1.c1 + s0 * e3.c1 + s1 * e4.c1) % P) % P;
                            int rem_c0 = (9 - (e1.c0 + e3.c0 + e4.c0) % P + P) % P;
                            for (const auto& e0 : by_z_c3[perm[0]][a[0]]) {
                                if (e0.c1 != req_c1_0) continue;
                                for (const auto& e2 : by_z_c3[perm[2]][a[2]]) {
                                    if (e2.c1 != req_c1_2) continue;
                                    if ((e0.c0 + e2.c0) % P == rem_c0) {
                                        surv = true;
                                        break;
                                    }
                                }
                                if (surv) break;
                            }
                            if (surv) break;
                        }
                    }
                }
            }
        } while (!surv && std::next_permutation(perm.begin(), perm.end()));
        if (surv && sq > max_sq_L5) max_sq_L5 = sq;
    }
    std::cout << "SUMMARY_K7_D15_L5_MAX_SQ " << max_sq_L5 << "\n";
    assert(max_sq_L5 == 378);

    // =========================================================================
    // PART A: Exhaustive L = 6 with FULL NON-ZERO TRANSLATIONS and ANY c1!
    // =========================================================================
    std::vector<std::array<int, 6>> parts6;
    for (size_t i0 = 0; i0 < z_vals.size(); ++i0)
    for (size_t i1 = i0; i1 < z_vals.size(); ++i1)
    for (size_t i2 = i1; i2 < z_vals.size(); ++i2)
    for (size_t i3 = i2; i3 < z_vals.size(); ++i3)
    for (size_t i4 = i3; i4 < z_vals.size(); ++i4)
    for (size_t i5 = i4; i5 < z_vals.size(); ++i5) {
        if (z_vals[i0] + z_vals[i1] + z_vals[i2] + z_vals[i3] + z_vals[i4] + z_vals[i5] == H)
            parts6.push_back({z_vals[i0], z_vals[i1], z_vals[i2], z_vals[i3], z_vals[i4], z_vals[i5]});
    }
    std::vector<std::array<int, 7>> parts7;
    for (size_t i0 = 0; i0 < z_vals.size(); ++i0)
    for (size_t i1 = i0; i1 < z_vals.size(); ++i1)
    for (size_t i2 = i1; i2 < z_vals.size(); ++i2)
    for (size_t i3 = i2; i3 < z_vals.size(); ++i3)
    for (size_t i4 = i3; i4 < z_vals.size(); ++i4)
    for (size_t i5 = i4; i5 < z_vals.size(); ++i5)
    for (size_t i6 = i5; i6 < z_vals.size(); ++i6) {
        if (z_vals[i0] + z_vals[i1] + z_vals[i2] + z_vals[i3] + z_vals[i4] + z_vals[i5] + z_vals[i6] == H)
            parts7.push_back({z_vals[i0], z_vals[i1], z_vals[i2], z_vals[i3], z_vals[i4], z_vals[i5], z_vals[i6]});
    }
    assert(parts6.size() == 2 && parts7.size() == 1);

    int64_t surv_L6_total = 0;
    for (int pidx = 0; pidx < 2; ++pidx) {
        int W[6];
        if (pidx == 0) {
            W[0] = 12; W[1] = 6; W[2] = 6; W[3] = 6; W[4] = 6; W[5] = 6;
        } else {
            W[0] = 9; W[1] = 6; W[2] = 9; W[3] = 6; W[4] = 6; W[5] = 6;
        }
        int64_t surv = 0;
        for (int s0 = 2; s0 < P; ++s0)
        for (int s1 = s0 + 1; s1 < P; ++s1)
        for (int s2 = s1 + 1; s2 < P; ++s2) {
            int det_a = ((s0 * s0 - s0) % P + P) % P;
            int inv_det_a = inv_mod[det_a];
            int ts[4] = {1, s0, s1, s2};
            int ker_b[4];
            for (int r = 0; r < 4; ++r) {
                int pr = 1;
                for (int q = 0; q < 4; ++q) if (q != r)
                    pr = (pr * ((ts[r] - ts[q] + P) % P)) % P;
                ker_b[r] = inv_mod[pr];
            }
            for (int a4 : C6)
            for (int a5 : C6) {
                int R1 = (s1 * a4 + s2 * a5) % P;
                int R2 = (pow_mod[s1][2] * a4 + pow_mod[s2][2] * a5) % P;
                int a3 = (((R1 - R2 + P) % P) * inv_det_a) % P;
                if (!is_c6[a3]) continue;
                int a1 = (P - (R1 + s0 * a3) % P) % P;
                if (!is_c6[a1]) continue;
                int a0 = (P - (a1 + a3 + a4 + a5) % P) % P;
                if (by_z_c3[W[0]][a0].empty()) continue;
                int a2 = (P - (a1 + pow_mod[s0][3] * a3 + pow_mod[s1][3] * a4 + pow_mod[s2][3] * a5) % P) % P;
                if (by_z_c3[W[2]][a2].empty()) continue;

                int a_arr[4] = {a1, a3, a4, a5};
                for (int lam = 0; lam < P; ++lam) {
                    int lin_x = 0, lin_y = 0, c_sub = 0;
                    for (int r = 0; r < 4; ++r) {
                        int br = (lam * ker_b[r]) % P;
                        int al = (br * inv_mod[a_arr[r]]) % P;
                        int a_al2 = (a_arr[r] * ((al * al) % P)) % P;
                        lin_x = (lin_x + a_al2) % P;
                        lin_y = (lin_y + ts[r] * a_al2) % P;
                        c_sub = (c_sub + a_al2 * al) % P;
                    }
                    int req_c1_0 = (P - (3 * lin_x) % P) % P;
                    int req_c1_2 = (P - (3 * lin_y) % P) % P;
                    int req_c0_sum = (7 + c_sub) % P;
                    for (const auto& e0 : by_z_c3[W[0]][a0]) {
                        if (e0.c1 != req_c1_0) continue;
                        for (const auto& e2 : by_z_c3[W[2]][a2]) {
                            if (e2.c1 != req_c1_2) continue;
                            if ((e0.c0 + e2.c0) % P == req_c0_sum) surv++;
                        }
                    }
                }
            }
        }
        std::cout << "  L=6 pattern #" << pidx << " FULL non-zero translations: survivors = " << surv << "\n";
        surv_L6_total += surv;
    }
    assert(surv_L6_total == 0);

    // =========================================================================
    // PART B: Exhaustive L = 7 (6,6,6,6,6,6,6) with FULL NON-ZERO TRANSLATIONS!
    // =========================================================================
    int target_const_L7 = ((7 * c0_z6 - 4) % P + P) % P;
    assert(target_const_L7 == 7);
    int64_t surv_L7 = 0;

    for (int s0 = 2; s0 < P; ++s0)
    for (int s1 = s0 + 1; s1 < P; ++s1)
    for (int s2 = s1 + 1; s2 < P; ++s2)
    for (int s3 = s2 + 1; s3 < P; ++s3) {
        int det_a = ((s0 * s0 - s0) % P + P) % P;
        int inv_det_a = inv_mod[det_a];

        int d1 = ((1 - s0 + P) * (1 - s1 + P)) % P;
        int d3 = ((s0 - 1 + P) * (s0 - s1 + P)) % P;
        int d4 = ((s1 - 1 + P) * (s1 - s0 + P)) % P;
        int id1 = inv_mod[d1], id3 = inv_mod[d3], id4 = inv_mod[d4];
        int c1_0 = (s0 * s1) % P, c1_1 = (P - (s0 + s1) % P) % P;
        int c3_0 = s1,            c3_1 = (P - (1 + s1) % P) % P;
        int c4_0 = s0,            c4_1 = (P - (1 + s0) % P) % P;

        struct A7 { int a[7]; };
        std::vector<A7> valid_A;
        for (int a4 : C6)
        for (int a5 : C6)
        for (int a6 : C6) {
            int R1 = (s1 * a4 + s2 * a5 + s3 * a6) % P;
            int R2 = (pow_mod[s1][2] * a4 + pow_mod[s2][2] * a5 + pow_mod[s3][2] * a6) % P;
            int a3 = (((R1 - R2 + P) % P) * inv_det_a) % P;
            if (!is_c6[a3]) continue;
            int a1 = (P - (R1 + s0 * a3) % P) % P;
            if (!is_c6[a1]) continue;
            int a0 = (P - (a1 + a3 + a4 + a5 + a6) % P) % P;
            if (!is_c6[a0]) continue;
            int a2 = (P - (a1 + pow_mod[s0][3] * a3 + pow_mod[s1][3] * a4
                            + pow_mod[s2][3] * a5 + pow_mod[s3][3] * a6) % P) % P;
            if (!is_c6[a2]) continue;
            valid_A.push_back(A7{{a0, a1, a2, a3, a4, a5, a6}});
        }
        if (valid_A.empty()) continue;

        for (int b5 = 0; b5 < P; ++b5)
        for (int b6 = 0; b6 < P; ++b6) {
            int Q0 = (b5 + b6) % P;
            int Q1 = (s2 * b5 + s3 * b6) % P;
            int Q2 = (pow_mod[s2][2] * b5 + pow_mod[s3][2] * b6) % P;
            int b1 = ((P - (c1_0 * Q0 + c1_1 * Q1 + Q2) % P) % P) * id1 % P;
            int b3 = ((P - (c3_0 * Q0 + c3_1 * Q1 + Q2) % P) % P) * id3 % P;
            int b4 = ((P - (c4_0 * Q0 + c4_1 * Q1 + Q2) % P) % P) * id4 % P;
            int b[7] = {0, b1, 0, b3, b4, b5, b6};
            int sl[7] = {0, 1, 0, s0, s1, s2, s3};
            for (const auto& A : valid_A) {
                int sum_x = 0, sum_y = 0, sum_c = 0;
                for (int i : {1, 3, 4, 5, 6}) {
                    int al = (b[i] * inv_mod[A.a[i]]) % P;
                    int a_al2 = (A.a[i] * ((al * al) % P)) % P;
                    sum_x = (sum_x + a_al2) % P;
                    sum_y = (sum_y + sl[i] * a_al2) % P;
                    sum_c = (sum_c + a_al2 * al) % P;
                }
                if (sum_x == 0 && sum_y == 0 && sum_c == target_const_L7) surv_L7++;
            }
        }
    }
    std::cout << "  L=7 pattern (6,6,6,6,6,6,6) FULL non-zero translations: survivors = " << surv_L7 << "\n";
    assert(surv_L7 == 0);

    auto t1 = std::chrono::steady_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "SUMMARY_K7_D15_L6_L7_SURV 0 (" << dt << "s)\n";
    return 0;
}
