#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <algorithm>
#include <chrono>
#include <cassert>
#include <omp.h>

static constexpr int P = 19;
static constexpr int K = 7;

int inv_mod[P];

void init_inv() {
    inv_mod[0] = 0;
    for (int a = 1; a < P; ++a)
        for (int b = 1; b < P; ++b)
            if ((a * b) % P == 1) { inv_mod[a] = b; break; }
}

uint32_t canon_mask(uint32_t mask) {
    uint32_t best = mask;
    for (int a = 1; a < P; ++a) {
        for (int b = 0; b < P; ++b) {
            uint32_t m2 = 0;
            for (int x = 0; x < P; ++x)
                if ((mask >> x) & 1) m2 |= (1u << ((a * x + b) % P));
            if (m2 < best) best = m2;
        }
    }
    return best;
}

std::vector<std::vector<int>> get_orbits_and_verify_all() {
    std::set<uint32_t> orbs;
    int total_subsets = 0;
    std::vector<int> comb(P, 0);
    std::fill(comb.end() - K, comb.end(), 1);
    do {
        uint32_t mask = 0;
        for (int i = 0; i < P; ++i) if (comb[i]) mask |= (1u << i);
        orbs.insert(canon_mask(mask));
        total_subsets++;
    } while (std::next_permutation(comb.begin(), comb.end()));
    assert(total_subsets == 50388);
    std::vector<std::vector<int>> res;
    for (uint32_t m : orbs) {
        std::vector<int> v;
        for (int x = 0; x < P; ++x) if ((m >> x) & 1) v.push_back(x);
        assert((int)v.size() == K);
        res.push_back(std::move(v));
    }
    return res;
}

struct RowInfo {
    uint8_t c0;
    uint8_t vals[K];
};

struct OrbitData {
    int elems[K];
    int inv_gp[K];
    int gp[K];
    uint8_t has_c3_c2[P][P];
    std::vector<RowInfo> by_c3_c2_c1[P][P][P];
};

int count_balanced_slopes(const int I[K], const int J[K], const uint8_t M[K][K]) {
    int bal = 0;
    for (int lam = 1; lam < P; ++lam) {
        int cnt[P] = {};
        for (int r = 0; r < K; ++r) {
            int ir = I[r];
            for (int c = 0; c < K; ++c) {
                cnt[(ir + lam * J[c]) % P] += M[r][c];
            }
        }
        bool ok = true;
        for (int t = 0; t < P; ++t) {
            if (cnt[t] != K) { ok = false; break; }
        }
        if (ok) bal++;
    }
    return bal;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_inv();
    auto orbs = get_orbits_and_verify_all();
    int nO = (int)orbs.size();
    std::cout << "Verified all 50388 7-subsets of F_19 partition into " << nO << " affine orbits.\n";

    std::vector<OrbitData> od(nO);
    #pragma omp parallel for schedule(dynamic)
    for (int oi = 0; oi < nO; ++oi) {
        for (int i = 0; i < K; ++i) od[oi].elems[i] = orbs[oi][i];
        for (int i = 0; i < K; ++i) {
            int prod = 1;
            for (int j = 0; j < K; ++j)
                if (i != j) prod = (prod * ((od[oi].elems[i] - od[oi].elems[j] + P) % P)) % P;
            od[oi].gp[i] = prod;
            od[oi].inv_gp[i] = inv_mod[prod];
        }
        for (int a = 0; a < P; ++a)
            for (int b = 0; b < P; ++b)
                od[oi].has_c3_c2[a][b] = 0;

        int x2[K], x3[K];
        for (int j = 0; j < K; ++j) {
            int x = od[oi].elems[j];
            x2[j] = (x * x) % P;
            x3[j] = (x2[j] * x) % P;
        }
        for (int c3 = 0; c3 < P; ++c3) {
            for (int c2 = 0; c2 < P; ++c2) {
                for (int c1 = 0; c1 < P; ++c1) {
                    for (int c0 = 0; c0 < P; ++c0) {
                        RowInfo ri;
                        ri.c0 = (uint8_t)c0;
                        int s = 0;
                        bool ok = true;
                        for (int j = 0; j < K; ++j) {
                            int x = od[oi].elems[j];
                            int v = ((c0 + c1 * x + c2 * x2[j] + c3 * x3[j]) % P) * od[oi].inv_gp[j] % P;
                            if (v > K) { ok = false; break; }
                            ri.vals[j] = (uint8_t)v;
                            s += v;
                            if (s > P) { ok = false; break; }
                        }
                        if (ok && s == P) {
                            od[oi].has_c3_c2[c3][c2] = 1;
                            od[oi].by_c3_c2_c1[c3][c2][c1].push_back(ri);
                        }
                    }
                }
            }
        }
    }
    auto t_prep = std::chrono::steady_clock::now();
    std::cout << "Prep done in " << std::chrono::duration<double>(t_prep - t0).count() << "s\n";

    int64_t total_valid_matrices = 0;
    int64_t bal_hist[20] = {};
    int max_bal = -1;

    #pragma omp parallel
    {
        int64_t loc_valid = 0;
        int64_t loc_hist[20] = {};
        int loc_max_bal = -1;

        #pragma omp for schedule(dynamic, 1)
        for (int oi = 0; oi < nO; ++oi) {
            const auto& I = od[oi];
            // Lagrange weights for deg <= 3 polynomial interpolated from rows 0, 1, 2, 3
            int L[K][4];
            for (int r = 4; r < K; ++r) {
                int ir = I.elems[r];
                for (int s = 0; s < 4; ++s) {
                    int num = 1, den = 1;
                    for (int t = 0; t < 4; ++t) {
                        if (t == s) continue;
                        num = (num * ((ir - I.elems[t] + P) % P)) % P;
                        den = (den * ((I.elems[s] - I.elems[t] + P) % P)) % P;
                    }
                    L[r][s] = (num * inv_mod[den]) % P;
                }
            }
            int ix2[K];
            for (int r = 0; r < K; ++r) ix2[r] = (I.elems[r] * I.elems[r]) % P;

            for (int oj = 0; oj < nO; ++oj) {
                const auto& J = od[oj];
                for (int d0 = 0; d0 < P; ++d0) {
                    int c3_row[K];
                    for (int r = 0; r < K; ++r) c3_row[r] = (d0 * I.inv_gp[r]) % P;
                    for (int c0 = 0; c0 < P; ++c0) {
                        for (int c1 = 0; c1 < P; ++c1) {
                            int c2_row[K];
                            bool ok2 = true;
                            for (int r = 0; r < K; ++r) {
                                c2_row[r] = ((c0 + c1 * I.elems[r]) % P) * I.inv_gp[r] % P;
                                if (!J.has_c3_c2[c3_row[r]][c2_row[r]]) { ok2 = false; break; }
                            }
                            if (!ok2) continue;

                            for (int b0 = 0; b0 < P; ++b0) {
                                for (int b1 = 0; b1 < P; ++b1) {
                                    for (int b2 = 0; b2 < P; ++b2) {
                                        int c1_row[K];
                                        bool ok1 = true;
                                        for (int r = 0; r < K; ++r) {
                                            c1_row[r] = ((b0 + b1 * I.elems[r] + b2 * ix2[r]) % P) * I.inv_gp[r] % P;
                                            if (J.by_c3_c2_c1[c3_row[r]][c2_row[r]][c1_row[r]].empty()) {
                                                ok1 = false; break;
                                            }
                                        }
                                        if (!ok1) continue;

                                        const auto& R0 = J.by_c3_c2_c1[c3_row[0]][c2_row[0]][c1_row[0]];
                                        const auto& R1 = J.by_c3_c2_c1[c3_row[1]][c2_row[1]][c1_row[1]];
                                        const auto& R2 = J.by_c3_c2_c1[c3_row[2]][c2_row[2]][c1_row[2]];
                                        const auto& R3 = J.by_c3_c2_c1[c3_row[3]][c2_row[3]][c1_row[3]];
                                        for (const auto& r0 : R0) {
                                            int f0 = (r0.c0 * I.gp[0]) % P;
                                            for (const auto& r1 : R1) {
                                                int f1 = (r1.c0 * I.gp[1]) % P;
                                                for (const auto& r2 : R2) {
                                                    int f2 = (r2.c0 * I.gp[2]) % P;
                                                    for (const auto& r3 : R3) {
                                                        int f3 = (r3.c0 * I.gp[3]) % P;
                                                        uint8_t M[K][K];
                                                        for (int c = 0; c < K; ++c) {
                                                            M[0][c] = r0.vals[c];
                                                            M[1][c] = r1.vals[c];
                                                            M[2][c] = r2.vals[c];
                                                            M[3][c] = r3.vals[c];
                                                        }
                                                        bool ok = true;
                                                        for (int r = 4; r < K; ++r) {
                                                            int fr = (L[r][0]*f0 + L[r][1]*f1 + L[r][2]*f2 + L[r][3]*f3) % P;
                                                            int need_c0 = (fr * I.inv_gp[r]) % P;
                                                            const auto& Rr = J.by_c3_c2_c1[c3_row[r]][c2_row[r]][c1_row[r]];
                                                            bool found = false;
                                                            for (const auto& cand : Rr) {
                                                                if (cand.c0 == need_c0) {
                                                                    for (int c = 0; c < K; ++c) M[r][c] = cand.vals[c];
                                                                    found = true; break;
                                                                }
                                                            }
                                                            if (!found) { ok = false; break; }
                                                        }
                                                        if (!ok) continue;
                                                        for (int c = 0; c < K; ++c) {
                                                            int cs = 0;
                                                            for (int r = 0; r < K; ++r) cs += M[r][c];
                                                            if (cs != P) { ok = false; break; }
                                                        }
                                                        if (!ok) continue;
                                                        loc_valid++;
                                                        int bal = count_balanced_slopes(I.elems, J.elems, M);
                                                        if (bal < 20) loc_hist[bal]++;
                                                        if (bal > loc_max_bal) loc_max_bal = bal;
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
            }
        }
        #pragma omp critical
        {
            total_valid_matrices += loc_valid;
            for (int b = 0; b < 20; ++b) bal_hist[b] += loc_hist[b];
            if (loc_max_bal > max_bal) max_bal = loc_max_bal;
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "DONE in " << dt << "s: ordered_pairs=" << (nO * nO)
              << ", total_valid_matrices=" << total_valid_matrices
              << ", max_balanced_slopes=" << max_bal << "\n";
    for (int b = 0; b < 20; ++b)
        if (bal_hist[b] > 0) std::cout << "  bal=" << b << ": " << bal_hist[b] << "\n";
    return 0;
}
