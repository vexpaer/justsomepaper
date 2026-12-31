// Exact C++17 verifier for k = 6, d = 11 (j = 7, N = 114, H = 39):
// Exhaustively tests the ONLY two partitions with sq >= 450 not yet excluded:
//   1. [2^7, 5, 20] (len = 9, sq = 453): 7 copies of z=2 -> c6=c4=c2=0 on all 9 normals;
//      sum(c0) == 8*6 == 10 (mod 19), 7*6 == 4 (mod 19) -> c0(5)+c0(20) == 6 (mod 19),
//      allowing only (c0(5), c0(20)) in {(5, 1), (15, 10)}.
//   2. [2^9, 21]    (len = 10, sq = 477): 9 copies of z=2 -> c6=c4=c2=0 on all 10 normals;
//      sum(c0) == 9*6 == 16 (mod 19), 9*6 == 16 (mod 19) -> c0(21) == 0 (mod 19).
//      Degree-7 homogeneous system has 8 eqs in 10 unknowns -> 2D nullspace, parameterized
//      up to nonzero scaling by 18 values of lambda in F_19 (excluding degenerate a_i = 0).
//      Meet-in-the-middle on deg-5 differences (v2-v1, v3-v1, v4-v1) mod 19 (L_0..L_3 vs L_4..L_6).
#include <iostream>
#include <vector>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>

static constexpr int P = 19;
static constexpr int K = 6;
static constexpr int N = K * P; // 114

int inv_mod[P], root7[P];
int xp[P][10];

void init_tables() {
    inv_mod[0] = 0;
    for (int a = 1; a < P; ++a)
        for (int b = 1; b < P; ++b)
            if ((a * b) % P == 1) { inv_mod[a] = b; break; }
    for (int x = 0; x < P; ++x) {
        xp[x][0] = 1;
        for (int d = 1; d < 10; ++d) xp[x][d] = (xp[x][d-1] * x) % P;
    }
    for (int a = 1; a < P; ++a) root7[xp[a][7]] = a;
}

struct OddSeptic {
    int c5, c3, c1, c0;
    int L;
};

std::vector<OddSeptic> get_odd_septics(int target_z, int target_c0) {
    std::vector<OddSeptic> res;
    for (int c5 = 0; c5 < P; ++c5)
        for (int c3 = 0; c3 < P; ++c3)
            for (int c1 = 0; c1 < P; ++c1) {
                int s = 0, sq = 0, zeros = 0;
                for (int x = 0; x < P; ++x) {
                    int v = (xp[x][7] + c5*xp[x][5] + c3*xp[x][3] + c1*x + target_c0) % P;
                    s += v; sq += v*v;
                    if (v == 0) zeros++;
                }
                int diff = N - s;
                if (diff >= 0 && diff % P == 0) {
                    int m = diff / P;
                    if (m <= zeros && sq + m * P * P - N * K == target_z * 2 * P) {
                        res.push_back({c5, c3, c1, target_c0, m});
                    }
                }
            }
    return res;
}

void run_len9(const char* name,
              const std::vector<OddSeptic>& z2,
              const std::vector<OddSeptic>& list6,
              const std::vector<OddSeptic>& list7,
              const std::vector<OddSeptic>& list8) {
    auto t0 = std::chrono::high_resolution_clock::now();
    std::vector<int> comb(17, 0);
    std::fill(comb.end() - 6, comb.end(), 1);
    long long valid_deg5 = 0, valid_deg3 = 0, valid_deg1 = 0;

    do {
        int s[8];
        int idx = 0;
        for (int i = 0; i < 17; ++i) if (comb[i]) s[idx++] = i + 2;
        s[6] = 0;
        s[7] = 1;

        int a[9];
        for (int i = 0; i < 8; ++i) {
            int prod = 1;
            for (int j = 0; j < 8; ++j) if (j != i) prod = (prod * (s[i] - s[j] + P)) % P;
            a[i] = inv_mod[prod];
        }
        int s7 = 0;
        for (int i = 0; i < 8; ++i) s7 = (s7 + a[i] * xp[s[i]][7]) % P;
        a[8] = (P - s7) % P;
        if (a[8] == 0) continue;

        int alpha[9];
        for (int i = 0; i < 9; ++i) alpha[i] = root7[a[i]];

        int C5_z2[6][4], C3_z2[6][4], C1_z2[6][4];
        for (int i = 0; i < 6; ++i) {
            int al = alpha[i], al3 = xp[al][3], al5 = xp[al][5];
            for (int t = 0; t < 4; ++t) {
                C5_z2[i][t] = (z2[t].c5 * al5) % P;
                C3_z2[i][t] = (z2[t].c3 * al3) % P;
                C1_z2[i][t] = (z2[t].c1 * al) % P;
            }
        }
        auto scale_list = [&](int i, const std::vector<OddSeptic>& lst,
                              std::vector<int>& c5, std::vector<int>& c3, std::vector<int>& c1) {
            int al = alpha[i], al3 = xp[al][3], al5 = xp[al][5];
            c5.resize(lst.size()); c3.resize(lst.size()); c1.resize(lst.size());
            for (size_t t = 0; t < lst.size(); ++t) {
                c5[t] = (lst[t].c5 * al5) % P;
                c3[t] = (lst[t].c3 * al3) % P;
                c1[t] = (lst[t].c1 * al) % P;
            }
        };
        std::vector<int> C5_6, C3_6, C1_6, C5_7, C3_7, C1_7, C5_8, C3_8, C1_8;
        scale_list(6, list6, C5_6, C3_6, C1_6);
        scale_list(7, list7, C5_7, C3_7, C1_7);
        scale_list(8, list8, C5_8, C3_8, C1_8);

        std::vector<int> b6[P], b7[P], b8[P];
        for (size_t t = 0; t < list6.size(); ++t) b6[C5_6[t]].push_back((int)t);
        for (size_t t = 0; t < list7.size(); ++t) b7[C5_7[t]].push_back((int)t);
        for (size_t t = 0; t < list8.size(); ++t) b8[C5_8[t]].push_back((int)t);

        int sp[6][6];
        for (int i = 0; i < 6; ++i)
            for (int r = 0; r < 6; ++r) sp[i][r] = xp[s[i]][r];

        for (int mask = 0; mask < 4096; ++mask) {
            int tt[6];
            int m = mask;
            int v1 = 0, v2 = 0, v3 = 0, v4 = 0;
            for (int i = 0; i < 6; ++i) {
                int t = m & 3; m >>= 2;
                tt[i] = t;
                int c = C5_z2[i][t];
                v1 += c * sp[i][1];
                v2 += c * sp[i][2];
                v3 += c * sp[i][3];
                v4 += c * sp[i][4];
            }
            v1 %= P; v2 %= P; v3 %= P; v4 %= P;
            if (v1 != v2 || v1 != v3 || v1 != v4) continue;
            int need7 = (P - v1) % P;
            if (b7[need7].empty()) continue;

            int v0 = 0, v5 = 0;
            for (int i = 0; i < 6; ++i) {
                int c = C5_z2[i][tt[i]];
                v0 += c;
                v5 += c * sp[i][5];
            }
            int need6 = (P - (v0 + need7) % P) % P;
            int need8 = (P - (v5 + need7) % P) % P;
            if (b6[need6].empty() || b8[need8].empty()) continue;

            int u0 = 0, u1 = 0, u2 = 0, u3 = 0;
            for (int i = 0; i < 6; ++i) {
                int c = C3_z2[i][tt[i]];
                u0 += c; u1 += c * sp[i][1]; u2 += c * sp[i][2]; u3 += c * sp[i][3];
            }
            u0 %= P; u1 %= P; u2 %= P; u3 %= P;

            for (int t7 : b7[need7]) {
                int c3_7 = C3_7[t7];
                for (int t6 : b6[need6]) {
                    for (int t8 : b8[need8]) {
                        valid_deg5++;
                        if ((u1 + c3_7) % P != 0) continue;
                        if ((u2 + c3_7) % P != 0) continue;
                        if ((u0 + C3_6[t6] + c3_7) % P != 0) continue;
                        if ((u3 + c3_7 + C3_8[t8]) % P != 0) continue;
                        valid_deg3++;
                        int w0 = C1_6[t6] + C1_7[t7];
                        int w1 = C1_7[t7] + C1_8[t8];
                        for (int i = 0; i < 6; ++i) {
                            w0 += C1_z2[i][tt[i]];
                            w1 += C1_z2[i][tt[i]] * sp[i][1];
                        }
                        if (w0 % P == 0 && w1 % P == 0) valid_deg1++;
                    }
                }
            }
        }
    } while (std::next_permutation(comb.begin(), comb.end()));

    auto t1 = std::chrono::high_resolution_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cout << name << " in " << dt << "s: valid_deg5=" << valid_deg5
              << ", valid_deg3=" << valid_deg3 << ", valid_deg1=" << valid_deg1 << "\n";
}

// Length-10 partition [2^9, 21] (sq = 477):
//   L_9 = y (slope inf) -> z=21 (c0=0, 16 polys)
//   L_8 = x + y (slope 1) -> z=2 (4 polys)
//   L_7 = x (slope 0) -> z=2 (4 polys)
//   L_0..L_6 (7-subset of {2..18}) -> z=2 (4 polys each)
// For fixed s[0..8] (with s[7]=0, s[8]=1), the 8 deg-7 eqs on 9 finite slopes + inf:
//   r = 0..6: sum_{i=0}^8 a_i s_i^r = 0 (7 eqs in 9 unknowns -> 2D nullspace!)
//   r = 7:    a_9 = -sum_{i=0}^8 a_i s_i^7.
// Exact basis of the 2D nullspace of {sum_{i=0}^8 a_i s_i^r = 0, r=0..6}:
//   bA[i] = 1 / prod_{j != i} (s_i - s_j)  (satisfies sum bA[i] s_i^r = 0 for r=0..7!)
//   bB[i] = s_i / prod_{j != i} (s_i - s_j) (satisfies sum bB[i] s_i^r = 0 for r=0..6, and sum bB[i] s_i^7 = 1!)
// WAIT A SECOND! Look at that:
//   a_i = bB[i] + lam * bA[i] = (s_i + lam) / prod_{j!=i} (s_i - s_j) for i=0..8,
//   and a_9 = -sum_{i=0}^8 (bB[i] + lam * bA[i]) s_i^7 = -1 (mod 19) = 18!!
//   Check: can the coefficient of bB be 0? If it is 0, then a_9 = -lam * 0 = 0, DEGENERATE!
//   So up to overall scaling, EVERY non-degenerate solution has coefficient of bB equal to 1,
//   giving a_9 = 18 and a_i = (s_i + lam) / prod_{j!=i}(s_i - s_j) for lam in {0..18}
//   with -lam not in {s_0..s_8} (i.e. 19 - 9 = 10 valid values of lam per slope set!!)!
//   ONLY 10 VALID VALUES OF LAMBDA PER SLOPE SET!!
void run_len10_2_9_21(const std::vector<OddSeptic>& z2,
                      const std::vector<OddSeptic>& z21) {
    auto t0 = std::chrono::high_resolution_clock::now();
    std::vector<int> comb(17, 0);
    std::fill(comb.end() - 7, comb.end(), 1);
    long long tuples_tested = 0, valid_deg5 = 0, valid_deg3 = 0, valid_deg1 = 0;

    // Flat bucket table for 19^3 = 6859 keys, reused per (slopes, lam)
    static int head[6859];
    static int next_e[256];
    static uint8_t left_mask_arr[256];
    static int left_v1_arr[256];
    static int used_keys[256];

    std::memset(head, -1, sizeof(head));

    do {
        int s[9];
        bool in_s[P] = {false};
        int idx = 0;
        for (int i = 0; i < 17; ++i) {
            if (comb[i]) {
                s[idx++] = i + 2;
                in_s[i + 2] = true;
            }
        }
        s[7] = 0; in_s[0] = true;
        s[8] = 1; in_s[1] = true;

        int bA[9];
        for (int i = 0; i < 9; ++i) {
            int prod = 1;
            for (int j = 0; j < 9; ++j) if (j != i) prod = (prod * (s[i] - s[j] + P)) % P;
            bA[i] = inv_mod[prod];
        }

        // Precompute sp[i][r] for i=0..6, r=0..5
        int sp[7][6];
        for (int i = 0; i < 7; ++i)
            for (int r = 0; r < 6; ++r) sp[i][r] = xp[s[i]][r];

        for (int lam = 0; lam < P; ++lam) {
            int neg_lam = (P - lam) % P;
            if (in_s[neg_lam]) continue; // would make some a_i == 0
            tuples_tested++;

            int a[10];
            for (int i = 0; i < 9; ++i) a[i] = ((s[i] + lam) % P) * bA[i] % P;
            a[9] = P - 1; // 18

            int alpha[10];
            for (int i = 0; i < 10; ++i) alpha[i] = root7[a[i]];

            int C5_z2[7][4], C3_z2[7][4], C1_z2[7][4];
            for (int i = 0; i < 7; ++i) {
                int al = alpha[i], al3 = xp[al][3], al5 = xp[al][5];
                for (int t = 0; t < 4; ++t) {
                    C5_z2[i][t] = (z2[t].c5 * al5) % P;
                    C3_z2[i][t] = (z2[t].c3 * al3) % P;
                    C1_z2[i][t] = (z2[t].c1 * al) % P;
                }
            }
            int C5_7[4], C3_7[4], C1_7[4], C5_8[4], C3_8[4], C1_8[4];
            for (int t = 0; t < 4; ++t) {
                C5_7[t] = (z2[t].c5 * xp[alpha[7]][5]) % P;
                C3_7[t] = (z2[t].c3 * xp[alpha[7]][3]) % P;
                C1_7[t] = (z2[t].c1 * alpha[7]) % P;
                C5_8[t] = (z2[t].c5 * xp[alpha[8]][5]) % P;
                C3_8[t] = (z2[t].c3 * xp[alpha[8]][3]) % P;
                C1_8[t] = (z2[t].c1 * alpha[8]) % P;
            }
            int C5_9[16], C3_9[16], C1_9[16];
            int n9 = (int)z21.size();
            for (int t = 0; t < n9; ++t) {
                C5_9[t] = (z21[t].c5 * xp[alpha[9]][5]) % P;
                C3_9[t] = (z21[t].c3 * xp[alpha[9]][3]) % P;
                C1_9[t] = (z21[t].c1 * alpha[9]) % P;
            }

            std::vector<int> b7[P], b8[P], b9[P];
            for (int t = 0; t < 4; ++t) {
                b7[C5_7[t]].push_back(t);
                b8[C5_8[t]].push_back(t);
            }
            for (int t = 0; t < n9; ++t) b9[C5_9[t]].push_back(t);

            // Left half: L_0..L_3 (256 states)
            int n_used = 0;
            for (int mL = 0; mL < 256; ++mL) {
                int t0 = mL & 3, t1 = (mL >> 2) & 3, t2 = (mL >> 4) & 3, t3 = (mL >> 6) & 3;
                int c0 = C5_z2[0][t0], c1 = C5_z2[1][t1], c2 = C5_z2[2][t2], c3 = C5_z2[3][t3];
                int v1 = (c0*sp[0][1] + c1*sp[1][1] + c2*sp[2][1] + c3*sp[3][1]) % P;
                int v2 = (c0*sp[0][2] + c1*sp[1][2] + c2*sp[2][2] + c3*sp[3][2]) % P;
                int v3 = (c0*sp[0][3] + c1*sp[1][3] + c2*sp[2][3] + c3*sp[3][3]) % P;
                int v4 = (c0*sp[0][4] + c1*sp[1][4] + c2*sp[2][4] + c3*sp[3][4]) % P;
                int d2 = (v2 - v1 + P) % P;
                int d3 = (v3 - v1 + P) % P;
                int d4 = (v4 - v1 + P) % P;
                int key = (d2 * P + d3) * P + d4;
                if (head[key] == -1) used_keys[n_used++] = key;
                next_e[mL] = head[key];
                head[key] = mL;
                left_mask_arr[mL] = (uint8_t)mL;
                left_v1_arr[mL] = v1;
            }

            // Right half: L_4..L_6 (64 states)
            for (int mR = 0; mR < 64; ++mR) {
                int t4 = mR & 3, t5 = (mR >> 2) & 3, t6 = (mR >> 4) & 3;
                int c4 = C5_z2[4][t4], c5 = C5_z2[5][t5], c6 = C5_z2[6][t6];
                int r1 = (c4*sp[4][1] + c5*sp[5][1] + c6*sp[6][1]) % P;
                int r2 = (c4*sp[4][2] + c5*sp[5][2] + c6*sp[6][2]) % P;
                int r3 = (c4*sp[4][3] + c5*sp[5][3] + c6*sp[6][3]) % P;
                int r4 = (c4*sp[4][4] + c5*sp[5][4] + c6*sp[6][4]) % P;
                int nd2 = (r1 - r2 + P) % P;
                int nd3 = (r1 - r3 + P) % P;
                int nd4 = (r1 - r4 + P) % P;
                int key = (nd2 * P + nd3) * P + nd4;
                for (int e = head[key]; e != -1; e = next_e[e]) {
                    int v1_tot = (left_v1_arr[e] + r1) % P;
                    int need8 = (P - v1_tot) % P;
                    if (b8[need8].empty()) continue;

                    int mL = left_mask_arr[e];
                    int tt[7] = {mL & 3, (mL >> 2) & 3, (mL >> 4) & 3, (mL >> 6) & 3, t4, t5, t6};
                    int v0 = 0, v5 = 0;
                    for (int i = 0; i < 7; ++i) {
                        int c = C5_z2[i][tt[i]];
                        v0 += c;
                        v5 += c * sp[i][5];
                    }
                    int need7 = (P - (v0 + need8) % P) % P;
                    int need9 = (P - (v5 + need8) % P) % P;
                    if (b7[need7].empty() || b9[need9].empty()) continue;

                    int u0 = 0, u1 = 0, u2 = 0, u3 = 0;
                    for (int i = 0; i < 7; ++i) {
                        int c = C3_z2[i][tt[i]];
                        u0 += c; u1 += c * sp[i][1]; u2 += c * sp[i][2]; u3 += c * sp[i][3];
                    }
                    u0 %= P; u1 %= P; u2 %= P; u3 %= P;

                    for (int t8 : b8[need8]) {
                        int c3_8 = C3_8[t8];
                        for (int t7 : b7[need7]) {
                            for (int t9 : b9[need9]) {
                                valid_deg5++;
                                if ((u1 + c3_8) % P != 0) continue;
                                if ((u2 + c3_8) % P != 0) continue;
                                if ((u0 + C3_7[t7] + c3_8) % P != 0) continue;
                                if ((u3 + c3_8 + C3_9[t9]) % P != 0) continue;
                                valid_deg3++;
                                int w0 = C1_7[t7] + C1_8[t8];
                                int w1 = C1_8[t8] + C1_9[t9];
                                for (int i = 0; i < 7; ++i) {
                                    w0 += C1_z2[i][tt[i]];
                                    w1 += C1_z2[i][tt[i]] * sp[i][1];
                                }
                                if (w0 % P == 0 && w1 % P == 0) valid_deg1++;
                            }
                        }
                    }
                }
            }

            // Clean only used buckets
            for (int i = 0; i < n_used; ++i) head[used_keys[i]] = -1;
        }
    } while (std::next_permutation(comb.begin(), comb.end()));

    auto t1 = std::chrono::high_resolution_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "k=6 d=11 [2^9, 21] (len=10, sq=477) in " << dt << "s (tuples=" << tuples_tested
              << "): valid_deg5=" << valid_deg5 << ", valid_deg3=" << valid_deg3
              << ", valid_deg1=" << valid_deg1 << "\n";
}

int main() {
    init_tables();
    auto z2 = get_odd_septics(2, 6);
    auto z5_5 = get_odd_septics(5, 5);
    auto z5_15 = get_odd_septics(5, 15);
    auto z20_1 = get_odd_septics(20, 1);
    auto z20_10 = get_odd_septics(20, 10);
    auto z21_0 = get_odd_septics(21, 0);

    std::cout << "[SELF-TEST] z2=" << z2.size() << " (4), z5(5)=" << z5_5.size()
              << " (1), z5(15)=" << z5_15.size() << " (13), z20(1)=" << z20_1.size()
              << " (22), z20(10)=" << z20_10.size() << " (10), z21(0)=" << z21_0.size() << " (16)\n";

    run_len9("k=6 d=11 [2^7, 5, 20] (c0=5,1, sq=453)", z2, z2, z5_5, z20_1);
    run_len9("k=6 d=11 [2^7, 5, 20] (c0=15,10, sq=453)", z2, z2, z5_15, z20_10);
    run_len10_2_9_21(z2, z21_0);
    return 0;
}
