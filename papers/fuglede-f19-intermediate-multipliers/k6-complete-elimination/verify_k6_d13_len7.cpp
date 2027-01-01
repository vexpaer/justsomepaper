#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <chrono>
#include <cassert>
#include <omp.h>

static constexpr int P = 19;
static constexpr int K = 6;
int inv_mod[P], pow_mod[P][6];

void init_tables() {
    inv_mod[0] = 0;
    for (int a = 1; a < P; ++a)
        for (int b = 1; b < P; ++b)
            if ((a * b) % P == 1) { inv_mod[a] = b; break; }
    for (int x = 0; x < P; ++x) {
        pow_mod[x][0] = 1;
        for (int e = 1; e <= 5; ++e) pow_mod[x][e] = (pow_mod[x][e - 1] * x) % P;
    }
}

struct Quintic {
    int c5, c3, c2, c1, c0, L, zcnt;
    int vals[P];
};

// Solve unique (up to scalar) kernel sum_{i=0}^6 a_i L_i^5 = 0
// where L_0 = x, L_1 = y, L_2 = x + y, L_3 = x + s3*y, L_4 = x + s4*y, L_5 = x + s5*y, L_6 = x + s6*y.
bool solve_quintic_kernel(int s3, int s4, int s5, int s6, int a[7]) {
    int s[5] = {1, s3, s4, s5, s6};
    int w[5];
    for (int i = 0; i < 5; ++i) {
        int prod = s[i];
        for (int j = 0; j < 5; ++j) if (i != j)
            prod = (prod * ((s[i] - s[j] + P) % P)) % P;
        w[i] = inv_mod[prod];
    }
    for (int i = 0; i < 5; ++i) a[i + 2] = w[i];
    int sum_x5 = 0, sum_y5 = 0;
    for (int i = 0; i < 5; ++i) {
        sum_x5 = (sum_x5 + w[i]) % P;
        sum_y5 = (sum_y5 + w[i] * pow_mod[s[i]][5]) % P;
    }
    a[0] = (P - sum_x5) % P;
    a[1] = (P - sum_y5) % P;
    for (int i = 0; i < 7; ++i) if (a[i] == 0) return false;
    return true;
}

void self_test_kernel() {
    int a[7];
    assert(solve_quintic_kernel(2, 3, 4, 5, a));
    int s[5] = {1, 2, 3, 4, 5};
    // Verify sum a_i (x + s_i y)^5 == 0 identically for all (x, y) in F_19^2
    for (int x = 0; x < P; ++x)
    for (int y = 0; y < P; ++y) {
        int tot = (a[0] * pow_mod[x][5] + a[1] * pow_mod[y][5]) % P;
        for (int i = 0; i < 5; ++i) {
            int t = (x + s[i] * y) % P;
            tot = (tot + a[i + 2] * pow_mod[t][5]) % P;
        }
        assert(tot == 0);
    }
    std::cout << "[SELF-TEST PASS] Quintic kernel identity verified on all 361 points.\n";
}

// Storage for centered quintics (c4 = 0) at k = 6, z < 25
std::vector<Quintic> all_q[25][P];
// Index by c3
std::vector<int> idx_c3[25][P][P];
// Index by (c3, c2) -> c3*19 + c2
std::vector<int> idx_c32[25][P][P * P];
// Index by (c3, c2, c1) -> (c3*19 + c2)*19 + c1
std::vector<int> idx_c321[25][P][P * P * P];

void build_quintics_k6() {
    int total = 0;
    for (int c5 = 1; c5 < P; ++c5) {
        for (int c3 = 0; c3 < P; ++c3) {
            for (int c2 = 0; c2 < P; ++c2) {
                for (int c1 = 0; c1 < P; ++c1) {
                    int base[P];
                    for (int t = 0; t < P; ++t)
                        base[t] = (c5 * pow_mod[t][5] + c3 * pow_mod[t][3] + c2 * pow_mod[t][2] + c1 * t) % P;
                    for (int c0 = 0; c0 < P; ++c0) {
                        int v[P], S1 = 0, S2 = 0, zcnt = 0;
                        for (int t = 0; t < P; ++t) {
                            int x = (base[t] + c0) % P;
                            v[t] = x;
                            S1 += x; S2 += x * x;
                            if (x == 0) zcnt++;
                        }
                        if (S1 % P != 0) continue;
                        int L = K - S1 / P;
                        if (L < 0 || L > zcnt) continue;
                        int z = (S2 - P * K * K + P * P * L) / 38;
                        if (z < 25) {
                            Quintic qt{c5, c3, c2, c1, c0, L, zcnt, {}};
                            for (int t = 0; t < P; ++t) qt.vals[t] = v[t];
                            int id = (int)all_q[z][c5].size();
                            all_q[z][c5].push_back(qt);
                            idx_c3[z][c5][c3].push_back(id);
                            idx_c32[z][c5][c3 * P + c2].push_back(id);
                            idx_c321[z][c5][(c3 * P + c2) * P + c1].push_back(id);
                            total++;
                        }
                    }
                }
            }
        }
    }
    std::cout << "Built " << total << " centered quintics (k=6, z<25).\n";
    for (int z = 4; z <= 15; ++z) {
        int tot = 0;
        for (int c5 = 1; c5 < P; ++c5) tot += (int)all_q[z][c5].size();
        std::cout << "  z=" << z << ": " << tot << " (" << (tot / 18.0) << "/c5)\n";
    }
}

// Test an ordered 7-tuple of weights W[0..6].
// W[0], W[1], W[2] are assigned to L0=x, L1=y, L2=x+y (WLOG by sharp 3-transitivity of PGL(2,19)).
// W[3..6] are assigned to x + s_r y for all ordered 4-tuples of distinct s3,s4,s5,s6 in 2..18,
// breaking symmetry whenever adjacent W[i]==W[j] in {3,4,5,6}.
int test_exact_len7(const std::array<int, 7>& W) {
    // Exact spectral sum for k=6, len=7: (len-1)*k = 36, +19 = 55.
    const int lo = 36, hi = 55;
    const int target_c0 = lo % P; // 17

    // Pre-generate all valid (s3, s4, s5, s6) tuples
    struct Slopes { int s3, s4, s5, s6; };
    std::vector<Slopes> slopes;
    for (int s3 = 2; s3 < P; ++s3)
    for (int s4 = 2; s4 < P; ++s4) {
        if (s4 == s3) continue;
        if (W[3] == W[4] && s4 < s3) continue;
        for (int s5 = 2; s5 < P; ++s5) {
            if (s5 == s3 || s5 == s4) continue;
            if (W[4] == W[5] && s5 < s4) continue;
            if (W[3] == W[5] && s5 < s3) continue;
            for (int s6 = 2; s6 < P; ++s6) {
                if (s6 == s3 || s6 == s4 || s6 == s5) continue;
                if (W[5] == W[6] && s6 < s5) continue;
                if (W[4] == W[6] && s6 < s4) continue;
                if (W[3] == W[6] && s6 < s3) continue;
                slopes.push_back({s3, s4, s5, s6});
            }
        }
    }

    int survivors = 0;
    #pragma omp parallel for schedule(dynamic, 16) reduction(+:survivors)
    for (size_t si = 0; si < slopes.size(); ++si) {
        if (survivors > 0) continue; // Early exit if already found a survivor
        int s3 = slopes[si].s3, s4 = slopes[si].s4, s5 = slopes[si].s5, s6 = slopes[si].s6;
        int base_a[7];
        if (!solve_quintic_kernel(s3, s4, s5, s6, base_a)) continue;

        int s3_2 = (s3 * s3) % P, s4_2 = (s4 * s4) % P, s5_2 = (s5 * s5) % P, s6_2 = (s6 * s6) % P;
        int s3_3 = (s3_2 * s3) % P, s4_3 = (s4_2 * s4) % P, s5_3 = (s5_2 * s5) % P, s6_3 = (s6_2 * s6) % P;
        int inv_s6 = inv_mod[s6];
        int inv_s5_diff = inv_mod[(s5 * ((s6 - s5 + P) % P)) % P];
        int inv_s6_diff = inv_mod[(s6 * ((s6 - s5 + P) % P)) % P];

        for (int lam = 1; lam < P; ++lam) {
            if (survivors > 0) break;
            int a[7];
            bool ok = true;
            for (int i = 0; i < 7; ++i) {
                a[i] = (lam * base_a[i]) % P;
                if (all_q[W[i]][a[i]].empty()) { ok = false; break; }
            }
            if (!ok) continue;

            const auto& v0 = all_q[W[0]][a[0]];
            const auto& v1 = all_q[W[1]][a[1]];
            const auto& v2 = all_q[W[2]][a[2]];
            const auto& v3 = all_q[W[3]][a[3]];
            const auto& v4 = all_q[W[4]][a[4]];
            const auto& v5 = all_q[W[5]][a[5]];
            const auto& v6 = all_q[W[6]][a[6]];

            for (const auto& e2 : v2)
            for (const auto& e3 : v3)
            for (const auto& e4 : v4) {
                // Degree-3 middle equations:
                // s5*c3_5 + s6*c3_6 = A1 = -(c3_2 + s3*c3_3 + s4*c3_4)
                // s5^2*c3_5 + s6^2*c3_6 = A2 = -(c3_2 + s3^2*c3_3 + s4^2*c3_4)
                int A1 = (P - (e2.c3 + s3 * e3.c3 + s4 * e4.c3) % P) % P;
                int A2 = (P - (e2.c3 + s3_2 * e3.c3 + s4_2 * e4.c3) % P) % P;
                int req_c3_5 = (((s6 * A1 - A2) % P + P) % P * inv_s5_diff) % P;
                const auto& cand5 = idx_c3[W[5]][a[5]][req_c3_5];
                if (cand5.empty()) continue;
                int req_c3_6 = (((A2 - s5 * A1) % P + P) % P * inv_s6_diff) % P;
                if (idx_c3[W[6]][a[6]][req_c3_6].empty()) continue;

                int req_c3_0 = (P - (e2.c3 + e3.c3 + e4.c3 + req_c3_5 + req_c3_6) % P) % P;
                int req_c3_1 = (P - (e2.c3 + s3_3 * e3.c3 + s4_3 * e4.c3 + s5_3 * req_c3_5 + s6_3 * req_c3_6) % P) % P;
                if (idx_c3[W[0]][a[0]][req_c3_0].empty() || idx_c3[W[1]][a[1]][req_c3_1].empty()) continue;

                for (int id5 : cand5) {
                    const auto& e5 = v5[id5];
                    // Degree-2 xy equation: c2_2 + s3*c2_3 + s4*c2_4 + s5*c2_5 + s6*c2_6 = 0
                    int rhs_c2 = (P - (e2.c2 + s3 * e3.c2 + s4 * e4.c2 + s5 * e5.c2) % P) % P;
                    int req_c2_6 = (rhs_c2 * inv_s6) % P;
                    const auto& cand6 = idx_c32[W[6]][a[6]][req_c3_6 * P + req_c2_6];
                    if (cand6.empty()) continue;

                    int req_c2_0 = (P - (e2.c2 + e3.c2 + e4.c2 + e5.c2 + req_c2_6) % P) % P;
                    int req_c2_1 = (P - (e2.c2 + s3_2 * e3.c2 + s4_2 * e4.c2 + s5_2 * e5.c2 + s6_2 * req_c2_6) % P) % P;
                    if (idx_c32[W[0]][a[0]][req_c3_0 * P + req_c2_0].empty() ||
                        idx_c32[W[1]][a[1]][req_c3_1 * P + req_c2_1].empty()) continue;

                    for (int id6 : cand6) {
                        const auto& e6 = v6[id6];
                        int req_c1_0 = (P - (e2.c1 + e3.c1 + e4.c1 + e5.c1 + e6.c1) % P) % P;
                        int req_c1_1 = (P - (e2.c1 + s3 * e3.c1 + s4 * e4.c1 + s5 * e5.c1 + s6 * e6.c1) % P) % P;
                        const auto& cand0 = idx_c321[W[0]][a[0]][(req_c3_0 * P + req_c2_0) * P + req_c1_0];
                        if (cand0.empty()) continue;
                        const auto& cand1 = idx_c321[W[1]][a[1]][(req_c3_1 * P + req_c2_1) * P + req_c1_1];
                        if (cand1.empty()) continue;

                        int sum_c0_26 = (e2.c0 + e3.c0 + e4.c0 + e5.c0 + e6.c0) % P;
                        for (int id0 : cand0) {
                            const auto& e0 = v0[id0];
                            for (int id1 : cand1) {
                                const auto& e1 = v1[id1];
                                if ((sum_c0_26 + e0.c0 + e1.c0) % P != target_c0) continue;

                                const Quintic* E[7] = {&e0, &e1, &e2, &e3, &e4, &e5, &e6};
                                bool valid_xy = true;
                                for (int x = 0; x < P && valid_xy; ++x) {
                                    for (int y = 0; y < P; ++y) {
                                        int ts[7] = {x, y, (x + y) % P, (x + s3 * y) % P, (x + s4 * y) % P, (x + s5 * y) % P, (x + s6 * y) % P};
                                        int sv = 0, max_add = 0, min_add = 0;
                                        for (int i = 0; i < 7; ++i) {
                                            int val = E[i]->vals[ts[i]];
                                            sv += val;
                                            if (val == 0) {
                                                if (E[i]->L > 0) max_add += P;
                                                if (E[i]->L == E[i]->zcnt) min_add += P;
                                            }
                                        }
                                        if (sv + min_add > hi || sv + max_add < lo) {
                                            valid_xy = false; break;
                                        }
                                    }
                                }
                                if (valid_xy) {
                                    survivors++;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return survivors;
}

int main() {
    init_tables();
    self_test_kernel();
    build_quintics_k6();

    // Generate ALL length-7 partitions of 39 with weights >= 4 and sq > 240
    struct Part { int sq; std::array<int, 7> w; };
    std::vector<Part> parts;
    for (int a = 4; a <= 15; ++a)
    for (int b = a; b <= 15; ++b)
    for (int c = b; c <= 15; ++c)
    for (int d = c; d <= 15; ++d)
    for (int e = d; e <= 15; ++e)
    for (int f = e; f <= 15; ++f) {
        int g = 39 - (a + b + c + d + e + f);
        if (g >= f && g <= 15) {
            int sq = a*a + b*b + c*c + d*d + e*e + f*f + g*g;
            if (sq > 240) parts.push_back({sq, {a, b, c, d, e, f, g}});
        }
    }
    std::sort(parts.begin(), parts.end(), [](const Part& x, const Part& y){ return x.sq > y.sq; });
    std::cout << "Testing all " << parts.size() << " length-7 partitions of 39 (k=6, d=13, sq>240):\n";

    int total_surv_parts = 0;
    for (const auto& pt : parts) {
        // Put the 2 largest weights at W[0], W[1]; smallest at W[2..6] (sorted so identical weights are grouped in W[3..6]!)
        std::array<int, 7> W = {pt.w[6], pt.w[5], pt.w[0], pt.w[1], pt.w[2], pt.w[3], pt.w[4]};
        auto t0 = std::chrono::steady_clock::now();
        int surv = test_exact_len7(W);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (surv > 0) total_surv_parts++;
        std::cout << "  [" << pt.w[0] << "," << pt.w[1] << "," << pt.w[2] << "," << pt.w[3] << "," << pt.w[4] << "," << pt.w[5] << "," << pt.w[6]
                  << "] sq=" << pt.sq << " -> " << (surv ? "SURVIVES" : "0 (KILLED)") << " (" << dt << "s)\n";
        std::cout.flush();
    }
    std::cout << "DONE. Surviving partitions with sq>240: " << total_surv_parts << " / " << parts.size() << "\n";
    return 0;
}
