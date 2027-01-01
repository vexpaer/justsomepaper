#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

static constexpr int P = 19;
static constexpr int K = 5;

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

std::vector<std::vector<int>> get_orbits() {
    std::set<uint32_t> orbs;
    int total = 0;
    std::vector<int> comb(P, 0);
    std::fill(comb.end() - K, comb.end(), 1);
    do {
        uint32_t mask = 0;
        for (int i = 0; i < P; ++i) if (comb[i]) mask |= (1u << i);
        orbs.insert(canon_mask(mask));
        total++;
    } while (std::next_permutation(comb.begin(), comb.end()));
    assert(total == 11628);
    std::vector<std::vector<int>> res;
    for (uint32_t m : orbs) {
        std::vector<int> v;
        for (int x = 0; x < P; ++x) if ((m >> x) & 1) v.push_back(x);
        res.push_back(std::move(v));
    }
    return res;
}

struct RowInfo { int c0, vals[K]; };
struct OrbitData {
    int elems[K], inv_gp[K];
    std::vector<RowInfo> by_c1[P];
};

int count_balanced_slopes(const int I[K], const int J[K], const int M[K][K]) {
    int bal = 0;
    for (int lam = 1; lam < P; ++lam) {
        int cnt[P] = {};
        for (int r = 0; r < K; ++r)
            for (int c = 0; c < K; ++c)
                cnt[(I[r] + lam * J[c]) % P] += M[r][c];
        bool ok = true;
        for (int t = 0; t < P; ++t) if (cnt[t] != K) { ok = false; break; }
        if (ok) bal++;
    }
    return bal;
}

int main() {
    init_inv();
    auto orbs = get_orbits();
    int nO = (int)orbs.size();
    std::cout << "Verified all 11628 5-subsets of F_19 partition into " << nO << " affine orbits.\n";
    std::vector<OrbitData> od(nO);
    for (int oi = 0; oi < nO; ++oi) {
        for (int i = 0; i < K; ++i) od[oi].elems[i] = orbs[oi][i];
        for (int i = 0; i < K; ++i) {
            int prod = 1;
            for (int j = 0; j < K; ++j) if (i != j)
                prod = (prod * ((od[oi].elems[i] - od[oi].elems[j] + P) % P)) % P;
            od[oi].inv_gp[i] = inv_mod[prod];
        }
        for (int c1 = 0; c1 < P; ++c1) {
            for (int c0 = 0; c0 < P; ++c0) {
                RowInfo ri; ri.c0 = c0;
                int s = 0; bool ok = true;
                for (int j = 0; j < K; ++j) {
                    int v = ((c0 + c1 * od[oi].elems[j]) % P) * od[oi].inv_gp[j] % P;
                    if (v > K) { ok = false; break; }
                    ri.vals[j] = v; s += v;
                    if (s > P) { ok = false; break; }
                }
                if (ok && s == P) od[oi].by_c1[c1].push_back(ri);
            }
        }
    }
    // deg(H_0) <= 1 (d >= 2*5 - 2 - 1 = 7):
    // c1_row[r] = a0 * I.inv_gp[r], and f(x) = c0_row[r] * gp_I[r] has deg <= 1 in x!
    int total_valid = 0, max_bal = -1;
    for (int oi = 0; oi < nO; ++oi) {
        const auto& I = od[oi];
        int gp_I[K];
        for (int r = 0; r < K; ++r) gp_I[r] = inv_mod[I.inv_gp[r]];
        int L[K][2];
        for (int r = 2; r < K; ++r) {
            int num0 = (I.elems[r] - I.elems[1] + P) % P;
            int den0 = (I.elems[0] - I.elems[1] + P) % P;
            int num1 = (I.elems[r] - I.elems[0] + P) % P;
            int den1 = (I.elems[1] - I.elems[0] + P) % P;
            L[r][0] = (num0 * inv_mod[den0]) % P;
            L[r][1] = (num1 * inv_mod[den1]) % P;
        }
        for (int oj = 0; oj < nO; ++oj) {
            const auto& J = od[oj];
            for (int a0 = 0; a0 < P; ++a0) {
                int c1_row[K];
                bool ok = true;
                for (int r = 0; r < K; ++r) {
                    c1_row[r] = (a0 * I.inv_gp[r]) % P;
                    if (J.by_c1[c1_row[r]].empty()) { ok = false; break; }
                }
                if (!ok) continue;
                for (const auto& r0 : J.by_c1[c1_row[0]]) {
                    int f0 = (r0.c0 * gp_I[0]) % P;
                    for (const auto& r1 : J.by_c1[c1_row[1]]) {
                        int f1 = (r1.c0 * gp_I[1]) % P;
                        int M[K][K];
                        for (int c = 0; c < K; ++c) { M[0][c] = r0.vals[c]; M[1][c] = r1.vals[c]; }
                        bool rok = true;
                        for (int r = 2; r < K; ++r) {
                            int fr = (L[r][0] * f0 + L[r][1] * f1) % P;
                            int need_c0 = (fr * I.inv_gp[r]) % P;
                            bool found = false;
                            for (const auto& cand : J.by_c1[c1_row[r]]) {
                                if (cand.c0 == need_c0) {
                                    for (int c = 0; c < K; ++c) M[r][c] = cand.vals[c];
                                    found = true; break;
                                }
                            }
                            if (!found) { rok = false; break; }
                        }
                        if (!rok) continue;
                        for (int c = 0; c < K; ++c) {
                            int cs = 0;
                            for (int r = 0; r < K; ++r) cs += M[r][c];
                            if (cs != P) { rok = false; break; }
                        }
                        if (!rok) continue;
                        total_valid++;
                        int bal = count_balanced_slopes(I.elems, J.elems, M);
                        if (bal > max_bal) max_bal = bal;
                    }
                }
            }
        }
    }
    std::cout << "k=5, d>=7 (deg<=1): total_valid_matrices=" << total_valid << ", max_balanced_slopes=" << max_bal << "\n";
    return 0;
}
