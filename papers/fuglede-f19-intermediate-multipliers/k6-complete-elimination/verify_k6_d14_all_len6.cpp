#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <chrono>

static constexpr int P = 19;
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
    int y4 = (a[2] + pow_mod[s3][4]*a[3] + pow_mod[s4][4]*a[4] + pow_mod[s5][4]*a[5]) % P;
    a[1] = (P - y4) % P;
    for (int i = 0; i < 6; ++i) if (a[i] == 0) return false;
    return true;
}

std::vector<Quartic> q6[25][P];

void build_quartics_k6() {
    int k = 6;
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
                    int L = k - q;
                    if (L < 0 || L > zcnt) continue;
                    int z = (S2 - P * k * k + P * P * L) / 38;
                    if (z < 25) {
                        Quartic qt{c4, c2, c1, c0, L, zcnt, {}};
                        for (int t = 0; t < P; ++t) qt.vals[t] = v[t];
                        q6[z][c4].push_back(qt);
                    }
                }
            }
        }
    }
}

// Test an arbitrary 6-tuple W[0..5] (WITHOUT assuming symmetry, so we never miss a permutation!)
// Since PGL(2,19) is sharply 3-transitive on PG(1,19), we can fix ANY 3 distinct positions of the 6 lines
// to be L0=x, L1=y, L2=x+y, and vary (s3, s4, s5) over all ordered triples of distinct elements in 2..18!
// Wait: fixing the weights of L0, L1, L2 to be W[0], W[1], W[2] is 100% WLOG because any 6-element multiset
// can be mapped so that the elements with weights W[0], W[1], W[2] land at 0, inf, 1!
// And letting (s3, s4, s5) run over ALL ordered triples of distinct elements in 2..18 covers ALL assignments of W[3], W[4], W[5]!
int test_exact_len6(const std::array<int, 6>& W) {
    int lo = 30, hi = 49;
    int survivors = 0;
    for (int s3 = 2; s3 < P; ++s3) {
        for (int s4 = 2; s4 < P; ++s4) {
            if (s4 == s3) continue;
            for (int s5 = 2; s5 < P; ++s5) {
                if (s5 == s3 || s5 == s4) continue;
                // Break symmetry if W[3]==W[4] or W[4]==W[5]
                if (W[3] == W[4] && s4 < s3) continue;
                if (W[4] == W[5] && s5 < s4) continue;
                if (W[3] == W[5] && s5 < s3) continue;
                int base_a[6];
                if (!solve_quartic_kernel(s3, s4, s5, base_a)) continue;
                int inv_s5 = inv_mod[s5];
                for (int lam = 1; lam < P; ++lam) {
                    int a[6];
                    bool ok = true;
                    for (int i = 0; i < 6; ++i) {
                        a[i] = (lam * base_a[i]) % P;
                        if (q6[W[i]][a[i]].empty()) { ok = false; break; }
                    }
                    if (!ok) continue;
                    const auto& v0 = q6[W[0]][a[0]];
                    const auto& v1 = q6[W[1]][a[1]];
                    const auto& v2 = q6[W[2]][a[2]];
                    const auto& v3 = q6[W[3]][a[3]];
                    const auto& v4 = q6[W[4]][a[4]];
                    const auto& v5 = q6[W[5]][a[5]];
                    for (const auto& e2 : v2)
                    for (const auto& e3 : v3)
                    for (const auto& e4 : v4) {
                        int rhs_xy = (P - (e2.c2 + s3 * e3.c2 + s4 * e4.c2) % P) % P;
                        int req_c2_5 = (rhs_xy * inv_s5) % P;
                        for (const auto& e5 : v5) {
                            if (e5.c2 != req_c2_5) continue;
                            int req_c2_0 = (P - (e2.c2 + e3.c2 + e4.c2 + e5.c2) % P) % P;
                            int req_c2_1 = (P - (e2.c2 + s3*s3*e3.c2 + s4*s4*e4.c2 + s5*s5*e5.c2) % P) % P;
                            int req_c1_0 = (P - (e2.c1 + e3.c1 + e4.c1 + e5.c1) % P) % P;
                            int req_c1_1 = (P - (e2.c1 + s3*e3.c1 + s4*e4.c1 + s5*e5.c1) % P) % P;
                            for (const auto& e0 : v0) {
                                if (e0.c2 != req_c2_0 || e0.c1 != req_c1_0) continue;
                                for (const auto& e1 : v1) {
                                    if (e1.c2 != req_c2_1 || e1.c1 != req_c1_1) continue;
                                    const Quartic* E[6] = {&e0, &e1, &e2, &e3, &e4, &e5};
                                    bool valid_xy = true;
                                    for (int x = 0; x < P && valid_xy; ++x) {
                                        for (int y = 0; y < P; ++y) {
                                            int ts[6] = {x, y, (x+y)%P, (x+s3*y)%P, (x+s4*y)%P, (x+s5*y)%P};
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
                                                valid_xy = false; break;
                                            }
                                        }
                                    }
                                    if (valid_xy) {
                                        survivors++;
                                        if (survivors == 1) return 1; // Early exit once 1 survivor found (just to see which lists survive!)
                                    }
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
    build_quartics_k6();
    // Generate ALL partitions of 39 into 6 parts >= 5, sorted by sum of squares descending!
    struct Part { int sq; std::array<int, 6> w; };
    std::vector<Part> parts;
    for (int a = 5; a <= 14; ++a)
    for (int b = a; b <= 14; ++b)
    for (int c = b; c <= 14; ++c)
    for (int d = c; d <= 14; ++d)
    for (int e = d; e <= 14; ++e) {
        int f = 39 - (a + b + c + d + e);
        if (f >= e && f <= 14) {
            int sq = a*a + b*b + c*c + d*d + e*e + f*f;
            parts.push_back({sq, {a, b, c, d, e, f}});
        }
    }
    std::sort(parts.begin(), parts.end(), [](const Part& x, const Part& y){ return x.sq > y.sq; });
    std::cout << "Total len-6 partitions of 39 (z>=5): " << parts.size() << "\n";
    // Put largest weights at W[0], W[1] (outer loop is v2,v3,v4,v5, so put SMALLEST z at W[2..5] for speed!)
    // Actually q6[z] is smallest for z=5 (18 total, ~1 per c4), larger for z=6,7,8!
    // So put the 3 smallest weights at W[2], W[3], W[4], and the largest at W[0], W[1]!
    for (const auto& pt : parts) {
        // Reorder so W[0]=w[5], W[1]=w[4], W[2]=w[0], W[3]=w[1], W[4]=w[2], W[5]=w[3]
        std::array<int, 6> W = {pt.w[5], pt.w[4], pt.w[0], pt.w[1], pt.w[2], pt.w[3]};
        auto t0 = std::chrono::steady_clock::now();
        int surv = test_exact_len6(W);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "  [" << pt.w[0] << "," << pt.w[1] << "," << pt.w[2] << "," << pt.w[3] << "," << pt.w[4] << "," << pt.w[5]
                  << "] sq=" << pt.sq << " -> " << (surv ? "SURVIVES" : "0 (KILLED)") << " (" << dt << "s)\n";
        std::cout.flush();
    }
    return 0;
}
