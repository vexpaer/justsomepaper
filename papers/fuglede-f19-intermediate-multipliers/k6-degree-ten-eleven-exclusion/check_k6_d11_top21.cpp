// Exact C++17 verifier for k = 6, d = 11 (j = 7, N = 114, H = 39):
// Tests length-9 partitions [2^7, 4, 21] (sq=485) and [2^6, 3, 3, 21] (sq=483).
// Both have >= 6 copies of z=2 (all 4 of which have c6=c4=c2=0, c0=6, L=0).
// By Vandermonde on L_i^4 (dim 5) and L_i^2 (dim 3), ALL 9 normals are forced to have c6=c4=c2=0!
// Moreover, z=3 (1 poly) and z=4 (37 polys) with c6=c4=c2=0 ALL have c0=6,
// so the sum of c0 over the first 8 normals is 8*6 = 48 == 10 (mod 19),
// forcing c0 = 0 (mod 19) on the z=21 normal (16 polys per c7)!
#include <iostream>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <chrono>
#include <cstdint>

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
    int c5, c3, c1;
    int L;
    int vals[P];
};

std::vector<OddSeptic> get_odd_septics(int target_z, int target_c0) {
    std::vector<OddSeptic> res;
    for (int c5 = 0; c5 < P; ++c5)
        for (int c3 = 0; c3 < P; ++c3)
            for (int c1 = 0; c1 < P; ++c1) {
                int s = 0, sq = 0, zeros = 0;
                OddSeptic os{c5, c3, c1, 0, {}};
                for (int x = 0; x < P; ++x) {
                    int v = (xp[x][7] + c5*xp[x][5] + c3*xp[x][3] + c1*x + target_c0) % P;
                    os.vals[x] = v;
                    s += v; sq += v*v;
                    if (v == 0) zeros++;
                }
                int diff = N - s;
                if (diff >= 0 && diff % P == 0) {
                    int m = diff / P;
                    if (m <= zeros) {
                        int sq_tot = sq + m * P * P;
                        if (sq_tot - N*K == target_z * 2 * P) {
                            os.L = m;
                            res.push_back(os);
                        }
                    }
                }
            }
    return res;
}

inline uint32_t pack6(const int v[6]) {
    return (uint32_t)v[0] | ((uint32_t)v[1] << 5) | ((uint32_t)v[2] << 10)
         | ((uint32_t)v[3] << 15) | ((uint32_t)v[4] << 20) | ((uint32_t)v[5] << 25);
}

// Test a length-9 partition where:
//   L_8 = y (slope inf) has list_8 (z=21, c0=0)
//   L_7 = x + y (slope 1) has list_7 (e.g. z=4 or z=3)
//   L_6 = x (slope 0) has list_6 (e.g. z=2 or z=3)
//   L_0..L_5 (6-subset of {2..18}) ALL have z=2 (4 choices each)!
// Note: Since PGL_2 is 3-transitive on P^1(F_19), we can fix ANY 3 distinct normals at {inf, 1, 0}!
//   For [2^7, 4, 21]: fix z=21 at inf, z=4 at 1, one z=2 at 0, and remaining six z=2 in {2..18}!
//   For [2^6, 3, 3, 21]: fix z=21 at inf, one z=3 at 1, second z=3 at 0, and all six z=2 in {2..18}!
// Wait: in BOTH cases, L_0..L_5 are ALL z=2 (4 choices each), so:
//   Left = L_0..L_4 (4^5 = 1024) -> hash table
//   Right = L_5 (4) x L_6 (|list_6|) x L_7 (|list_7|) x L_8 (16):
//     For [2^6, 3, 3, 21]: 4 * 1 * 1 * 16 = 64! (10x FASTER than [2^8, 23]!)
//     For [2^7, 4, 21]: 4 * 4 * 37 * 16 = 9472! Better: split Left = L_0..L_5 (4^6 = 4096) and Right = L_6 (4) x L_7 (37) x L_8 (16) = 2368!
void run_partition(const char* name,
                   const std::vector<OddSeptic>& z2,
                   const std::vector<OddSeptic>& list6,
                   const std::vector<OddSeptic>& list7,
                   const std::vector<OddSeptic>& list8) {
    auto t0 = std::chrono::high_resolution_clock::now();
    std::vector<int> comb(17, 0);
    std::fill(comb.end() - 6, comb.end(), 1);
    long long valid_deg5 = 0, valid_deg3 = 0, valid_deg1 = 0, valid_grid = 0;

    // Order of indices:
    //   0..5: the 6 slopes in {2..18} (all z=2)
    //   6: slope 0 (list6)
    //   7: slope 1 (list7)
    //   8: slope inf (list8)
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

        // Scaled coeffs for 0..5 (z2, size 4), 6 (list6), 7 (list7), 8 (list8)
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

        // Meet-in-the-middle on 6 deg-5 equations:
        // Left: i = 0..5 (4^6 = 4096) -> wait: s[6]=0 ONLY contributes to r=0! s[8]=inf ONLY contributes to r=5!
        // OMG!! Look at r = 1, 2, 3, 4:
        //   NEITHER L_6 (= x, s=0) NOR L_8 (= y, inf) CONTRIBUTES TO r = 1, 2, 3, 4!!
        //   ONLY L_0..L_5 AND L_7 (= x+y, s=1) contribute to r = 1, 2, 3, 4!
        //   Even better: for r = 1..4, L_7 contributes C5_7[t7] to EVERY r=1,2,3,4 equally!
        //   So the 3 DIFFERENCES (v[2]-v[1], v[3]-v[1], v[4]-v[1]) DEPEND ONLY ON L_0..L_5!!
        //   WAIT A SECOND!! THAT'S HUGE!!
        //   For ANY valid (t0..t5), we MUST have:
        //     v_05[1] == v_05[2] == v_05[3] == v_05[4] (mod 19)!!
        //   Because v_05[r] + C5_7[t7] == 0 (mod 19) for ALL r = 1, 2, 3, 4!!
        //   Out of 4^6 = 4096 choices of (t0..t5), ONLY ~4096 / 19^3 ~ 0.6 SURVIVE THAT 3-EQ FILTER!!
        //   AND THEN C5_7[t7] = -v_05[1], C5_6[t6] = -v_05[0] - C5_7[t7], C5_8[t8] = -v_05[5] - C5_7[t7]!!
        //   THAT'S A 100x SPEEDUP WITH ZERO HASH TABLES!!
        //   Let's build small lookup buckets by C5 value for list6, list7, list8:
        std::vector<int> b6[P], b7[P], b8[P];
        for (size_t t = 0; t < list6.size(); ++t) b6[C5_6[t]].push_back((int)t);
        for (size_t t = 0; t < list7.size(); ++t) b7[C5_7[t]].push_back((int)t);
        for (size_t t = 0; t < list8.size(); ++t) b8[C5_8[t]].push_back((int)t);

        // Precompute s[i]^r for i=0..5, r=0..5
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
            v1 %= P; v2 %= P;
            if (v1 != v2) continue;
            v3 %= P;
            if (v1 != v3) continue;
            v4 %= P;
            if (v1 != v4) continue;

            // Passed 3-eq filter! Compute v0 and v5:
            int v0 = 0, v5 = 0;
            for (int i = 0; i < 6; ++i) {
                int c = C5_z2[i][tt[i]];
                v0 += c;
                v5 += c * sp[i][5];
            }
            v0 %= P; v5 %= P;
            int need7 = (P - v1) % P;
            int need6 = (P - (v0 + need7) % P) % P;
            int need8 = (P - (v5 + need7) % P) % P;
            if (b7[need7].empty() || b6[need6].empty() || b8[need8].empty()) continue;

            for (int t7 : b7[need7])
                for (int t6 : b6[need6])
                    for (int t8 : b8[need8]) {
                        valid_deg5++;
                        // Check deg 3: r = 0, 1, 2, 3
                        // r=1: sum_{i=0}^5 C3_z2[i] s_i + C3_7 == 0
                        // r=2: sum_{i=0}^5 C3_z2[i] s_i^2 + C3_7 == 0
                        int d3_1 = C3_7[t7], d3_2 = C3_7[t7];
                        for (int i = 0; i < 6; ++i) {
                            int c = C3_z2[i][tt[i]];
                            d3_1 += c * sp[i][1];
                            d3_2 += c * sp[i][2];
                        }
                        if (d3_1 % P != 0 || d3_2 % P != 0) continue;
                        int d3_0 = C3_6[t6] + C3_7[t7], d3_3 = C3_7[t7] + C3_8[t8];
                        for (int i = 0; i < 6; ++i) {
                            int c = C3_z2[i][tt[i]];
                            d3_0 += c;
                            d3_3 += c * sp[i][3];
                        }
                        if (d3_0 % P != 0 || d3_3 % P != 0) continue;
                        valid_deg3++;

                        // Check deg 1:
                        int d1_0 = C1_6[t6] + C1_7[t7], d1_1 = C1_7[t7] + C1_8[t8];
                        for (int i = 0; i < 6; ++i) {
                            int c = C1_z2[i][tt[i]];
                            d1_0 += c;
                            d1_1 += c * sp[i][1];
                        }
                        if (d1_0 % P != 0 || d1_1 % P != 0) continue;
                        valid_deg1++;
                    }
        }
    } while (std::next_permutation(comb.begin(), comb.end()));

    auto t1 = std::chrono::high_resolution_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cout << name << " in " << dt << "s: valid_deg5=" << valid_deg5
              << ", valid_deg3=" << valid_deg3 << ", valid_deg1=" << valid_deg1 << "\n";
}

int main() {
    init_tables();
    auto z2 = get_odd_septics(2, 6);
    auto z3 = get_odd_septics(3, 6);
    auto z4 = get_odd_septics(4, 6);
    auto z21 = get_odd_septics(21, 0);
    std::cout << "[SELF-TEST] z2=" << z2.size() << " (4), z3=" << z3.size()
              << " (1), z4=" << z4.size() << " (37), z21(c0=0)=" << z21.size() << " (16)\n";

    run_partition("k=6 d=11 [2^7, 4, 21] (sq=485)", z2, z2, z4, z21);
    run_partition("k=6 d=11 [2^6, 3, 3, 21] (sq=483)", z2, z3, z3, z21);
    return 0;
}
