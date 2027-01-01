#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

static constexpr int P = 19;
static constexpr int K = 7;

int inv_mod[P], pow_mod[P][5];

void init_tables() {
    inv_mod[0] = 0;
    for (int a = 1; a < P; ++a)
        for (int b = 1; b < P; ++b)
            if ((a * b) % P == 1) { inv_mod[a] = b; break; }
    for (int x = 0; x < P; ++x) {
        pow_mod[x][0] = 1;
        for (int e = 1; e <= 4; ++e) pow_mod[x][e] = (pow_mod[x][e - 1] * x) % P;
    }
}

struct Quartic {
    int c4, c2, c1, c0, L, zcnt;
    int vals[P];
};

bool solve_quartic_kernel(int s3, int s4, int s5, int a[6]) {
    int s[4] = {1, s3, s4, s5};
    int w[4];
    for (int i = 0; i < 4; ++i) {
        int prod = s[i];
        for (int j = 0; j < 4; ++j) if (i != j)
            prod = (prod * ((s[i] - s[j] + P) % P)) % P;
        w[i] = inv_mod[prod];
    }
    a[2] = w[0]; a[3] = w[1]; a[4] = w[2]; a[5] = w[3];
    a[0] = (P - (a[2] + a[3] + a[4] + a[5]) % P) % P;
    int y4 = (a[2] + pow_mod[s3][4] * a[3] + pow_mod[s4][4] * a[4] + pow_mod[s5][4] * a[5]) % P;
    a[1] = (P - y4) % P;
    for (int i = 0; i < 6; ++i) if (a[i] == 0) return false;
    return true;
}

void build_quartics(std::vector<Quartic> by_z_c4[25][P]) {
    for (int z = 0; z < 25; ++z)
        for (int c4 = 0; c4 < P; ++c4) by_z_c4[z][c4].clear();
    for (int c4 = 1; c4 < P; ++c4) {
        for (int c2 = 0; c2 < P; ++c2) {
            for (int c1 = 0; c1 < P; ++c1) {
                int base[P];
                for (int t = 0; t < P; ++t)
                    base[t] = (c4 * pow_mod[t][4] + c2 * pow_mod[t][2] + c1 * t) % P;
                for (int c0 = 0; c0 < P; ++c0) {
                    int v[P], S1 = 0, S2 = 0, zcnt = 0;
                    for (int t = 0; t < P; ++t) {
                        int x = (base[t] + c0) % P;
                        v[t] = x;
                        S1 += x; S2 += x * x;
                        if (x == 0) zcnt++;
                    }
                    if (S1 % P != 0) continue;
                    int q = S1 / P;
                    int L = K - q;
                    if (L < 0 || L > zcnt) continue;
                    int num = S2 - P * K * K + P * P * L;
                    if (num % 38 != 0) continue;
                    int z = num / 38;
                    if (z >= 1 && z < 25) {
                        Quartic qt{c4, c2, c1, c0, L, zcnt, {}};
                        for (int t = 0; t < P; ++t) qt.vals[t] = v[t];
                        by_z_c4[z][c4].push_back(qt);
                    }
                }
            }
        }
    }
}

int test_pattern(const std::string& name, const int W[6],
                 const std::vector<Quartic> by_z_c4[25][P],
                 bool s34_sym, bool s45_sym) {
    // At L = 6, 14 directions are balanced => sum of 6 unbalanced line counts at (x,y)
    // equals 5*K + 19*1_{X_v}(x,y) in {35, 54}.
    // Simultaneous centering (c3 = 0 on all 6 lines) is exact by 2D translation + 4x4 Vandermonde on (1, s3, s4, s5).
    int lo = 5 * K, hi = 5 * K + P;
    int survivors = 0;
    for (int s3 = 2; s3 < P; ++s3) {
        for (int s4 = (s34_sym ? s3 + 1 : 2); s4 < P; ++s4) {
            if (s4 == s3) continue;
            for (int s5 = (s45_sym ? s4 + 1 : 2); s5 < P; ++s5) {
                if (s5 == s3 || s5 == s4) continue;
                int base_a[6];
                if (!solve_quartic_kernel(s3, s4, s5, base_a)) continue;
                int inv_s5 = inv_mod[s5];
                for (int lam = 1; lam < P; ++lam) {
                    int a[6];
                    bool ok = true;
                    for (int i = 0; i < 6; ++i) {
                        a[i] = (lam * base_a[i]) % P;
                        if (by_z_c4[W[i]][a[i]].empty()) { ok = false; break; }
                    }
                    if (!ok) continue;
                    const auto& v0 = by_z_c4[W[0]][a[0]];
                    const auto& v1 = by_z_c4[W[1]][a[1]];
                    const auto& v2 = by_z_c4[W[2]][a[2]];
                    const auto& v3 = by_z_c4[W[3]][a[3]];
                    const auto& v4 = by_z_c4[W[4]][a[4]];
                    const auto& v5 = by_z_c4[W[5]][a[5]];
                    for (const auto& e2 : v2)
                    for (const auto& e3 : v3)
                    for (const auto& e4 : v4) {
                        int rhs_xy = (P - (e2.c2 + s3 * e3.c2 + s4 * e4.c2) % P) % P;
                        int req_c2_5 = (rhs_xy * inv_s5) % P;
                        for (const auto& e5 : v5) {
                            if (e5.c2 != req_c2_5) continue;
                            int req_c2_0 = (P - (e2.c2 + e3.c2 + e4.c2 + e5.c2) % P) % P;
                            int req_c2_1 = (P - (e2.c2 + s3 * s3 * e3.c2 + s4 * s4 * e4.c2 + s5 * s5 * e5.c2) % P) % P;
                            int req_c1_0 = (P - (e2.c1 + e3.c1 + e4.c1 + e5.c1) % P) % P;
                            int req_c1_1 = (P - (e2.c1 + s3 * e3.c1 + s4 * e4.c1 + s5 * e5.c1) % P) % P;
                            for (const auto& e0 : v0) {
                                if (e0.c2 != req_c2_0 || e0.c1 != req_c1_0) continue;
                                for (const auto& e1 : v1) {
                                    if (e1.c2 != req_c2_1 || e1.c1 != req_c1_1) continue;
                                    const Quartic* E[6] = {&e0, &e1, &e2, &e3, &e4, &e5};
                                    bool valid_xy = true;
                                    for (int x = 0; x < P && valid_xy; ++x) {
                                        for (int y = 0; y < P; ++y) {
                                            int ts[6] = {x, y, (x + y) % P, (x + s3 * y) % P, (x + s4 * y) % P, (x + s5 * y) % P};
                                            int sv = 0, max_add = 0, min_add = 0;
                                            for (int i = 0; i < 6; ++i) {
                                                int val = E[i]->vals[ts[i]];
                                                sv += val;
                                                if (val == 0) {
                                                    if (E[i]->L > 0) max_add += P;
                                                    if (E[i]->L == E[i]->zcnt) min_add += P;
                                                }
                                            }
                                            if (sv + min_add > hi || sv + max_add < lo) {
                                                valid_xy = false;
                                                break;
                                            }
                                        }
                                    }
                                    if (valid_xy) survivors++;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    std::cout << "  k=7 d=14 L=6 " << name << ": survivors = " << survivors << "\n";
    return survivors;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_tables();
    static std::vector<Quartic> q7[25][P];
    build_quartics(q7);

    // Every length-6 partition of H=42 with parts >= m_min(14) = 5 and sq >= 360:
    //   (5,5,5,5,5,17) sq=414
    //   (5,5,5,5,6,16) sq=392
    //   (5,5,5,5,7,15) sq=374
    //   (5,5,5,6,6,15) sq=372
    //   (5,5,5,5,8,14) sq=360
    // Next highest possible is (5,5,5,6,7,14) with sq=356 and (5,5,5,5,9,13) with sq=350 (<= 358).
    int W1[6] = {5, 5, 5, 5, 5, 17};
    int W2[6] = {5, 16, 5, 5, 5, 6};
    int W3[6] = {5, 15, 5, 5, 5, 7};
    int W4[6] = {5, 15, 5, 5, 6, 6};
    int W5[6] = {5, 14, 5, 5, 5, 8};

    int total_surv = 0;
    total_surv += test_pattern("[5,5,5,5,5,17] (sq=414)", W1, q7, true, false);
    total_surv += test_pattern("[5,5,5,5,6,16] (sq=392)", W2, q7, true, false);
    total_surv += test_pattern("[5,5,5,5,7,15] (sq=374)", W3, q7, true, false);
    total_surv += test_pattern("[5,5,5,6,6,15] (sq=372)", W4, q7, false, true);
    total_surv += test_pattern("[5,5,5,5,8,14] (sq=360)", W5, q7, true, false);
    assert(total_surv == 0);

    auto t1 = std::chrono::steady_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "SUMMARY_K7_D14_L6_MAX_SQ 358 (" << dt << "s)\n";
    return 0;
}
