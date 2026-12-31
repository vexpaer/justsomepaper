#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <algorithm>
#include <map>
static constexpr int P = 19;
int inv_mod[P];
void init_inv() {
    for (int a = 1; a < P; ++a)
        for (int b = 1; b < P; ++b)
            if ((a * b) % P == 1) { inv_mod[a] = b; break; }
}
uint32_t canon_mask(uint32_t mask) {
    uint32_t best = mask;
    for (int a = 1; a < P; ++a)
        for (int b = 0; b < P; ++b) {
            uint32_t m2 = 0;
            for (int x = 0; x < P; ++x)
                if ((mask >> x) & 1) m2 |= (1u << ((a * x + b) % P));
            if (m2 < best) best = m2;
        }
    return best;
}
void find_sols(const std::vector<std::vector<int>>& rows, int k, int idx, int chosen,
               std::vector<int>& col_sum, std::vector<int>& pick, std::vector<std::vector<int>>& sols) {
    if (chosen == k) {
        for (int c = 0; c < k; ++c) if (col_sum[c] != P) return;
        sols.push_back(pick);
        return;
    }
    for (int i = idx; i < (int)rows.size(); ++i) {
        bool ok = true;
        for (int c = 0; c < k; ++c) if (col_sum[c] + rows[i][c] > P) { ok = false; break; }
        if (!ok) continue;
        for (int c = 0; c < k; ++c) col_sum[c] += rows[i][c];
        pick.push_back(i);
        find_sols(rows, k, i, chosen + 1, col_sum, pick, sols);
        pick.pop_back();
        for (int c = 0; c < k; ++c) col_sum[c] -= rows[i][c];
    }
}
int main() {
    init_inv();
    int k = 10, h = 9;
    std::set<uint32_t> orbs;
    std::vector<int> comb(P - 2, 0);
    std::fill(comb.end() - (k - 2), comb.end(), 1);
    do {
        uint32_t mask = 3u;
        for (int i = 0; i < P - 2; ++i) if (comb[i]) mask |= (1u << (i + 2));
        orbs.insert(canon_mask(mask));
    } while (std::next_permutation(comb.begin(), comb.end()));

    // Collect all admitting orbits, their allowed row multisets, and their solutions
    struct OrbData {
        std::vector<int> J;
        std::vector<std::vector<int>> rows;
        std::set<std::vector<int>> row_msets;
        std::vector<std::vector<int>> sols;
    };
    std::vector<OrbData> adms;
    for (uint32_t mask : orbs) {
        std::vector<int> J;
        for (int x = 0; x < P; ++x) if ((mask >> x) & 1) J.push_back(x);
        std::vector<int> inv_g(k);
        for (int i = 0; i < k; ++i) {
            int prod = 1;
            for (int j = 0; j < k; ++j) if (i != j) prod = (prod * ((J[i] - J[j] + P) % P)) % P;
            inv_g[i] = inv_mod[prod];
        }
        int basis[4][10];
        for (int i = 0; i < k; ++i) {
            int pw = 1;
            for (int r = 0; r <= 3; ++r) { basis[r][i] = (pw * inv_g[i]) % P; pw = (pw * J[i]) % P; }
        }
        std::vector<std::vector<int>> rows;
        for (int A = 0; A < P; ++A)
          for (int B = 0; B < P; ++B) {
            int ab[10]; for (int i = 0; i < k; ++i) ab[i] = (A*basis[0][i] + B*basis[1][i]) % P;
            for (int C = 0; C < P; ++C) for (int D = 0; D < P; ++D) {
              int s = 0; bool ok = true; std::vector<int> row(k);
              for (int i = 0; i < k; ++i) {
                int v = (ab[i] + C*basis[2][i]+ D*basis[3][i]) % P;
                if (v > h) { ok = false; break; }
                row[i] = v; s += v; if (s > P) { ok = false; break; }
              }
              if (ok && s == P) rows.push_back(std::move(row));
            }
          }
        std::vector<int> col_sum(k, 0), pick;
        std::vector<std::vector<int>> sols;
        find_sols(rows, k, 0, 0, col_sum, pick, sols);
        if (!sols.empty()) {
            OrbData od;
            od.J = J; od.rows = rows; od.sols = sols;
            for (auto r : rows) { std::sort(r.begin(), r.end()); od.row_msets.insert(r); }
            adms.push_back(std::move(od));
        }
    }
    std::cout << "Total admitting orbits at k=10, d=15: " << adms.size() << "\n";
    // For each admitting orbit J, check if ANY solution has ALL k column multisets in SOME admitting orbit I's row_msets!
    int pair_ok = 0;
    for (size_t a = 0; a < adms.size(); ++a) {
        std::cout << "Orbit " << a << ": J={";
        for (int x : adms[a].J) std::cout << x << " ";
        std::cout << "}, #rows=" << adms[a].rows.size() << ", #sols=" << adms[a].sols.size() << "\n";
        for (size_t si = 0; si < adms[a].sols.size(); ++si) {
            auto& sol = adms[a].sols[si];
            std::vector<std::vector<int>> col_msets(k, std::vector<int>(k));
            for (int c = 0; c < k; ++c) {
                for (int r = 0; r < k; ++r) col_msets[c][r] = adms[a].rows[sol[r]][c];
                std::sort(col_msets[c].begin(), col_msets[c].end());
            }
            for (size_t b = 0; b < adms.size(); ++b) {
                bool all_in = true;
                for (int c = 0; c < k; ++c) {
                    if (adms[b].row_msets.find(col_msets[c]) == adms[b].row_msets.end()) {
                        all_in = false; break;
                    }
                }
                if (all_in) {
                    pair_ok++;
                    std::cout << "  [MATCH] J=Orbit " << a << " sol " << si << " <-> I=Orbit " << b << "\n";
                }
            }
        }
    }
    std::cout << "Total (J, sol, I) column-consistent matches: " << pair_ok << "\n";
}
