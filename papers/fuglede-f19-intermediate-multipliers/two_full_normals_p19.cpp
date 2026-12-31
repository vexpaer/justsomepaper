// Exact C++17 verifier for Peng-Wu Section 8.3 (Eq. 8.5): Two full normals at p = 19
// For k in {8, 9, 10} and d = 2k - 4 (degree <= 2 in numerator, 19^3 = 6859 triples):
//   Enumerate all AGL(1, 19)-orbits of k-element subsets J subset F_19.
//   For each J, find all triples (A, B, C) in F_19^3 such that
//     m_j = [(A + B*j + C*j^2) / prod_{v in J\{j}} (j - v)] mod 19
//   satisfies 0 <= m_j <= h = min(k, 19-k) for all j in J, AND sum_{j in J} m_j == 19.
//   Then check if ANY multiset of k surviving rows has all column sums == 19!
// Also tests d = 2k - 3 (degree <= 1) and d = 2k - 5 (degree <= 3) if needed.
#include <iostream>
#include <vector>
#include <set>
#include <array>
#include <algorithm>
#include <chrono>

static constexpr int P = 19;

int inv_mod[P];

void init_inv() {
    inv_mod[0] = 0;
    for (int a = 1; a < P; ++a) {
        for (int b = 1; b < P; ++b) {
            if ((a * b) % P == 1) { inv_mod[a] = b; break; }
        }
    }
}

uint32_t canon_mask(uint32_t mask) {
    uint32_t best = mask;
    for (int a = 1; a < P; ++a) {
        for (int b = 0; b < P; ++b) {
            uint32_t m2 = 0;
            for (int x = 0; x < P; ++x) {
                if ((mask >> x) & 1) {
                    int y = (a * x + b) % P;
                    m2 |= (1u << y);
                }
            }
            if (m2 < best) best = m2;
        }
    }
    return best;
}

std::vector<uint32_t> get_orbits(int k) {
    std::set<uint32_t> orbs;
    // Generate all k-subsets of 0..18
    std::vector<int> comb(P, 0);
    std::fill(comb.end() - k, comb.end(), 1);
    do {
        uint32_t mask = 0;
        for (int i = 0; i < P; ++i) if (comb[i]) mask |= (1u << i);
        // Only canonicalize if bit 0 is set and bit 1 is set? No, AGL(1,19) is 2-transitive!
        // Every k-subset (k >= 2) has a representative containing BOTH 0 and 1!
        // Wait: just fix 0 and 1 in the subset, then canonicalize! That reduces C(19,k) by 19*18/k/(k-1)!
        orbs.insert(canon_mask(mask));
    } while (std::next_permutation(comb.begin(), comb.end()));
    return std::vector<uint32_t>(orbs.begin(), orbs.end());
}

// Fast orbit generation using 2-transitivity of AGL(1,19): fix 0 and 1 in J!
std::vector<uint32_t> get_orbits_fast(int k) {
    std::set<uint32_t> orbs;
    std::vector<int> comb(P - 2, 0);
    std::fill(comb.end() - (k - 2), comb.end(), 1);
    do {
        uint32_t mask = 3u; // bits 0 and 1 set
        for (int i = 0; i < P - 2; ++i) if (comb[i]) mask |= (1u << (i + 2));
        orbs.insert(canon_mask(mask));
    } while (std::next_permutation(comb.begin(), comb.end()));
    return std::vector<uint32_t>(orbs.begin(), orbs.end());
}

bool can_sum_to_19(const std::vector<std::vector<int>>& rows, int k, int idx, int chosen, std::vector<int>& col_sum) {
    if (chosen == k) {
        for (int c = 0; c < k; ++c) if (col_sum[c] != P) return false;
        return true;
    }
    int rem = k - chosen;
    for (int i = idx; i < (int)rows.size(); ++i) {
        bool ok = true;
        for (int c = 0; c < k; ++c) {
            if (col_sum[c] + rows[i][c] > P) { ok = false; break; }
        }
        if (!ok) continue;
        // Also prune: if max possible from remaining rows < P - col_sum[c]? Rows are small, simple check suffices.
        for (int c = 0; c < k; ++c) col_sum[c] += rows[i][c];
        if (can_sum_to_19(rows, k, i, chosen + 1, col_sum)) return true;
        for (int c = 0; c < k; ++c) col_sum[c] -= rows[i][c];
    }
    return false;
}

void test_case(int k, int max_num_deg) {
    auto t0 = std::chrono::steady_clock::now();
    int h = std::min(k, P - k);
    int d_thresh = 2 * k - 2 - max_num_deg;
    auto orbs = get_orbits_fast(k);
    int max_rows = 0;
    int admitting = 0;
    for (uint32_t mask : orbs) {
        std::vector<int> J;
        for (int x = 0; x < P; ++x) if ((mask >> x) & 1) J.push_back(x);
        std::vector<int> inv_g(k);
        for (int i = 0; i < k; ++i) {
            int prod = 1;
            for (int j = 0; j < k; ++j) if (i != j) {
                int diff = (J[i] - J[j] + P) % P;
                prod = (prod * diff) % P;
            }
            inv_g[i] = inv_mod[prod];
        }
        // Precompute j^r * inv_g[i] mod P
        int basis[4][12];
        for (int i = 0; i < k; ++i) {
            int pw = 1;
            for (int r = 0; r <= max_num_deg; ++r) {
                basis[r][i] = (pw * inv_g[i]) % P;
                pw = (pw * J[i]) % P;
            }
        }
        std::vector<std::vector<int>> rows;
        if (max_num_deg == 2) {
            for (int A = 0; A < P; ++A) {
                for (int B = 0; B < P; ++B) {
                    int baseAB[12];
                    for (int i = 0; i < k; ++i) baseAB[i] = (A * basis[0][i] + B * basis[1][i]) % P;
                    for (int C = 0; C < P; ++C) {
                        int s = 0;
                        bool ok = true;
                        std::vector<int> row(k);
                        for (int i = 0; i < k; ++i) {
                            int v = (baseAB[i] + C * basis[2][i]) % P;
                            if (v > h) { ok = false; break; }
                            row[i] = v;
                            s += v;
                            if (s > P) { ok = false; break; }
                        }
                        if (ok && s == P) rows.push_back(std::move(row));
                    }
                }
            }
        } else if (max_num_deg == 3) {
            for (int A = 0; A < P; ++A) {
                for (int B = 0; B < P; ++B) {
                    int baseAB[12];
                    for (int i = 0; i < k; ++i) baseAB[i] = (A * basis[0][i] + B * basis[1][i]) % P;
                    for (int C = 0; C < P; ++C) {
                        int baseABC[12];
                        for (int i = 0; i < k; ++i) baseABC[i] = (baseAB[i] + C * basis[2][i]) % P;
                        for (int D = 0; D < P; ++D) {
                            int s = 0;
                            bool ok = true;
                            std::vector<int> row(k);
                            for (int i = 0; i < k; ++i) {
                                int v = (baseABC[i] + D * basis[3][i]) % P;
                                if (v > h) { ok = false; break; }
                                row[i] = v;
                                s += v;
                                if (s > P) { ok = false; break; }
                            }
                            if (ok && s == P) rows.push_back(std::move(row));
                        }
                    }
                }
            }
        }
        if ((int)rows.size() > max_rows) max_rows = (int)rows.size();
        if (!rows.empty()) {
            std::vector<int> col_sum(k, 0);
            if (can_sum_to_19(rows, k, 0, 0, col_sum)) admitting++;
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "k=" << k << " (h=" << h << "), deg<=" << max_num_deg
              << " (d>=" << d_thresh << "): orbits=" << orbs.size()
              << ", max_rows=" << max_rows
              << ", admitting=" << admitting
              << " (" << dt << "s)\n";
}

int main() {
    init_inv();
    test_case(8, 2);   // d >= 12
    test_case(9, 2);   // d >= 14
    test_case(10, 2);  // d >= 16
    test_case(10, 3);  // d >= 15
    return 0;
}
