#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <algorithm>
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
bool find_sols(const std::vector<std::vector<int>>& rows, int k, int idx, int chosen,
               std::vector<int>& col_sum, std::vector<int>& pick, std::vector<std::vector<int>>& sols) {
    if (chosen == k) {
        for (int c = 0; c < k; ++c) if (col_sum[c] != P) return false;
        sols.push_back(pick);
        return true;
    }
    bool found = false;
    for (int i = idx; i < (int)rows.size(); ++i) {
        bool ok = true;
        for (int c = 0; c < k; ++c) if (col_sum[c] + rows[i][c] > P) { ok = false; break; }
        if (!ok) continue;
        for (int c = 0; c < k; ++c) col_sum[c] += rows[i][c];
        pick.push_back(i);
        if (find_sols(rows, k, i, chosen + 1, col_sum, pick, sols)) found = true;
        pick.pop_back();
        for (int c = 0; c < k; ++c) col_sum[c] -= rows[i][c];
    }
    return found;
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
            for (int C = 0; C < P; ++C) {
              int abc[10]; for (int i = 0; i < k; ++i) abc[i] = (ab[i] + C*basis[2][i]) % P;
              for (int D = 0; D < P; ++D) {
                int s = 0; bool ok = true; std::vector<int> row(k);
                for (int i = 0; i < k; ++i) {
                  int v = (abc[i] + D*basis[3][i]) % P;
                  if (v > h) { ok = false; break; }
                  row[i] = v; s += v; if (s > P) { ok = false; break; }
                }
                if (ok && s == P) rows.push_back(std::move(row));
              }
            }
          }
        std::vector<int> col_sum(k, 0), pick;
        std::vector<std::vector<int>> sols;
        if (find_sols(rows, k, 0, 0, col_sum, pick, sols)) {
            std::cout << "Admitting J = {";
            for (int x : J) std::cout << x << " ";
            std::cout << "}, #rows=" << rows.size() << ", #sols=" << sols.size() << "\n";
            for (size_t r = 0; r < rows.size(); ++r) {
                std::cout << "  row " << r << ": [";
                for (int v : rows[r]) std::cout << v << " ";
                std::cout << "]\n";
            }
            for (auto& sol : sols) {
                std::cout << "  sol row-indices: ";
                for (int idx : sol) std::cout << idx << " ";
                std::cout << "\n";
            }
        }
    }
}
