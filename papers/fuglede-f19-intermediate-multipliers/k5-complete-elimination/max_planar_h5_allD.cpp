#include <algorithm>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <omp.h>

static constexpr int P = 19;
static constexpr int HCAP = 5;

int inv_mod[P];
uint8_t pair_dir[361][361];
uint16_t pt_dir_line[361][20];

void init_geom() {
    inv_mod[0] = 0;
    for (int a = 1; a < P; ++a)
        for (int b = 1; b < P; ++b)
            if ((a * b) % P == 1) { inv_mod[a] = b; break; }
    for (int u = 0; u < 361; ++u) {
        int ux = u / P, uy = u % P;
        for (int v = 0; v < 361; ++v) {
            if (u == v) { pair_dir[u][v] = 255; continue; }
            int dx = (v / P - ux + P) % P;
            int dy = (v % P - uy + P) % P;
            pair_dir[u][v] = (dx == 0) ? 19 : (uint8_t)((dy * inv_mod[dx]) % P);
        }
        for (int s = 0; s < P; ++s) {
            int c = (uy - s * ux) % P;
            if (c < 0) c += P;
            pt_dir_line[u][s] = (uint16_t)(s * P + c);
        }
        pt_dir_line[u][19] = (uint16_t)(19 * P + ux);
    }
}

struct Solver {
    int best;
    uint32_t mask;
    int allowed_dirs[20];
    int n_allowed;
    std::bitset<361> adj_bits[361];
    uint8_t line_cnt[380];

    int color_ub(const std::vector<int>& cands) {
        int colors = 0;
        std::vector<int> rem = cands;
        while (!rem.empty()) {
            colors++;
            std::vector<int> next_rem;
            std::bitset<361> used;
            for (int v : rem) {
                if (!used.test(v)) used |= adj_bits[v];
                else next_rem.push_back(v);
            }
            rem.swap(next_rem);
        }
        return colors;
    }

    void dfs(int cur_sz, const std::vector<int>& cands) {
        if (cur_sz > best) best = cur_sz;
        int rem = (int)cands.size();
        if (cur_sz + rem <= best) return;
        int ub = color_ub(cands);
        if (cur_sz + ub <= best) return;

        std::bitset<361> alive;
        for (int v : cands) alive.set(v);
        for (int i = 0; i < rem; ++i) {
            if (cur_sz + (rem - i) <= best) return;
            int v = cands[i];
            alive.reset(v);
            bool ok = true;
            for (int di = 0; di < n_allowed; ++di) {
                if (line_cnt[pt_dir_line[v][allowed_dirs[di]]] >= HCAP) { ok = false; break; }
            }
            if (!ok) continue;
            for (int di = 0; di < n_allowed; ++di) line_cnt[pt_dir_line[v][allowed_dirs[di]]]++;
            std::bitset<361> next_mask = alive & adj_bits[v];
            std::vector<int> next_cands;
            next_cands.reserve(next_mask.count());
            for (int j = i + 1; j < rem; ++j) {
                int u = cands[j];
                if (!next_mask.test(u)) continue;
                int d = pair_dir[v][u];
                if (line_cnt[pt_dir_line[u][d]] >= HCAP) continue;
                next_cands.push_back(u);
            }
            dfs(cur_sz + 1, next_cands);
            for (int di = 0; di < n_allowed; ++di) line_cnt[pt_dir_line[v][allowed_dirs[di]]]--;
        }
    }

    int solve(uint32_t m) {
        mask = m;
        n_allowed = 0;
        for (int d = 0; d < 20; ++d) if ((mask >> d) & 1) allowed_dirs[n_allowed++] = d;
        for (int u = 0; u < 361; ++u) {
            adj_bits[u].reset();
            for (int v = 0; v < 361; ++v) {
                if (u != v && ((mask >> pair_dir[u][v]) & 1)) adj_bits[u].set(v);
            }
        }
        std::fill(std::begin(line_cnt), std::end(line_cnt), 0);
        best = HCAP;
        for (int di = 0; di < n_allowed; ++di) line_cnt[pt_dir_line[0][allowed_dirs[di]]]++;
        int d0 = allowed_dirs[0];
        int p1 = (d0 == 19) ? 1 : (1 * P + d0);
        for (int di = 0; di < n_allowed; ++di) line_cnt[pt_dir_line[p1][allowed_dirs[di]]]++;
        std::vector<int> cands;
        for (int u = 1; u < 361; ++u) {
            if (u == p1) continue;
            if (adj_bits[0].test(u) && adj_bits[p1].test(u)) cands.push_back(u);
        }
        dfs(2, cands);
        return best;
    }
};

struct Perm20 { uint8_t map[20]; };

int main() {
    init_geom();
    std::vector<Perm20> pgl;
    for (int a = 0; a < P; ++a)
    for (int b = 0; b < P; ++b)
    for (int c = 0; c < P; ++c)
    for (int d = 0; d < P; ++d) {
        int det = (a * d - b * c) % P;
        if (det == 0) continue;
        if (a == 0) { if (b != 1) continue; }
        else { if (a != 1) continue; }
        Perm20 pm;
        for (int x = 0; x < P; ++x) {
            int den = (c * x + d) % P;
            pm.map[x] = (den == 0) ? 19 : (uint8_t)(((a * x + b) % P) * inv_mod[den] % P);
        }
        pm.map[19] = (c == 0) ? 19 : (uint8_t)((a * inv_mod[c]) % P);
        pgl.push_back(pm);
    }

    for (int D : {7, 8, 9, 10}) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<int> comb(20, 0);
        std::fill(comb.end() - D, comb.end(), 1);
        std::set<uint32_t> orb_set;
        do {
            uint32_t m = 0;
            for (int i = 0; i < 20; ++i) if (comb[i]) m |= (1u << i);
            uint32_t best_m = m;
            for (const auto& pm : pgl) {
                uint32_t m2 = 0;
                uint32_t tmp = m;
                while (tmp) {
                    int bit = __builtin_ctz(tmp);
                    tmp &= tmp - 1;
                    m2 |= (1u << pm.map[bit]);
                }
                if (m2 < best_m) best_m = m2;
            }
            orb_set.insert(best_m);
        } while (std::next_permutation(comb.begin(), comb.end()));
        std::vector<uint32_t> orbs(orb_set.begin(), orb_set.end());
        int gmax = 0;
        #pragma omp parallel for schedule(dynamic, 1) reduction(max:gmax)
        for (size_t i = 0; i < orbs.size(); ++i) {
            Solver s;
            int r = s.solve(orbs[i]);
            if (r > gmax) gmax = r;
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "D=" << D << " (avoid " << (20 - D) << " dirs, h=5): orbits=" << orbs.size()
                  << ", MAX_PLANAR_CAP=" << gmax << " (" << dt << "s)\n";
    }
    return 0;
}
