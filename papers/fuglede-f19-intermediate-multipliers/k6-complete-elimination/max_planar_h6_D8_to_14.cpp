#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <bitset>
#include <chrono>
#include <omp.h>

static constexpr int P = 19;
static constexpr int DIRS = 20; // 0..18 are slopes dy/dx, 19 is infinity (dx=0)
static constexpr int HCAP = 6;  // line cap h = k = 6

int inv_mod[P];

// Direction of vector (dx, dy) mod 19, where (dx, dy) != (0, 0)
inline int vec_dir(int dx, int dy) {
    dx %= P; if (dx < 0) dx += P;
    dy %= P; if (dy < 0) dy += P;
    if (dx == 0) return 19;
    return (dy * inv_mod[dx]) % P;
}

// Apply 2x2 matrix [[a,b],[c,d]] to direction s in 0..19:
// s in 0..18 represents vector (1, s); s = 19 represents vector (0, 1).
inline int apply_mat(int a, int b, int c, int d, int s) {
    int x = (s == 19) ? 0 : 1;
    int y = (s == 19) ? 1 : s;
    int nx = (a * x + b * y) % P;
    int ny = (c * x + d * y) % P;
    return vec_dir(nx, ny);
}

// Precomputed pairwise direction between points u, v in 0..360 (u = x*19 + y)
uint8_t pair_dir[361][361];
// Line ID for each (point, direction): 20*19 = 380 lines total
uint16_t pt_dir_line[361][20];

void init_geom() {
    inv_mod[0] = 0;
    for (int i = 1; i < P; ++i) {
        int r = 1;
        for (int e = 0; e < P - 2; ++e) r = (r * i) % P;
        inv_mod[i] = r;
    }
    for (int u = 0; u < 361; ++u) {
        int ux = u / P, uy = u % P;
        for (int v = 0; v < 361; ++v) {
            if (u == v) { pair_dir[u][v] = 255; continue; }
            pair_dir[u][v] = (uint8_t)vec_dir(v / P - ux, v % P - uy);
        }
        for (int s = 0; s < 19; ++s) {
            // line y - s*x = c (mod 19)
            int c = (uy - s * ux) % P; if (c < 0) c += P;
            pt_dir_line[u][s] = (uint16_t)(s * P + c);
        }
        // s = 19: vertical line x = ux
        pt_dir_line[u][19] = (uint16_t)(19 * P + ux);
    }
}

struct Solver {
    int best;
    uint32_t mask;
    uint8_t allowed[20];
    uint8_t line_cnt[380];
    std::vector<int> adj[361];
    std::bitset<361> adj_bits[361];

    // Greedy coloring upper bound on candidate set C (sorted)
    int color_ub(const std::vector<int>& cand, std::vector<int>& order, std::vector<int>& col_ub) {
        int n = (int)cand.size();
        order.clear();
        col_ub.clear();
        order.reserve(n);
        col_ub.reserve(n);
        // Greedy sequential coloring into independent sets
        std::vector<int> rem = cand;
        int color = 0;
        while (!rem.empty()) {
            color++;
            std::vector<int> next_rem;
            std::bitset<361> used;
            for (int v : rem) {
                if (!used.test(v)) {
                    order.push_back(v);
                    col_ub.push_back(color);
                    used |= adj_bits[v];
                } else {
                    next_rem.push_back(v);
                }
            }
            rem.swap(next_rem);
        }
        return color;
    }

    void dfs(int cur_sz, const std::vector<int>& cand) {
        if (cur_sz + (int)cand.size() <= best) return;
        if (cand.empty()) {
            if (cur_sz > best) best = cur_sz;
            return;
        }
        std::vector<int> order, col_ub;
        color_ub(cand, order, col_ub);
        // Process in reverse order
        std::bitset<361> alive;
        for (int v : cand) alive.set(v);

        for (int idx = (int)order.size() - 1; idx >= 0; --idx) {
            if (cur_sz + col_ub[idx] <= best) return;
            int v = order[idx];
            alive.reset(v);
            // Check line cap when adding v
            bool ok = true;
            for (int s = 0; s < 20; ++s) {
                if (allowed[s] && line_cnt[pt_dir_line[v][s]] >= HCAP) {
                    ok = false; break;
                }
            }
            if (!ok) continue;
            // Increment line counts
            for (int s = 0; s < 20; ++s) {
                if (allowed[s]) line_cnt[pt_dir_line[v][s]]++;
            }
            // Build next candidate list: neighbors of v in alive that don't violate any saturated line
            std::vector<int> next_cand;
            next_cand.reserve(idx);
            for (int j = 0; j < idx; ++j) {
                int u = order[j];
                if (!adj_bits[v].test(u)) continue;
                int d = pair_dir[v][u];
                if (line_cnt[pt_dir_line[u][d]] >= HCAP) continue;
                next_cand.push_back(u);
            }
            if (cur_sz + 1 > best) best = cur_sz + 1;
            dfs(cur_sz + 1, next_cand);
            for (int s = 0; s < 20; ++s) {
                if (allowed[s]) line_cnt[pt_dir_line[v][s]]--;
            }
        }
    }

    int solve_orbit(uint32_t m, const std::vector<std::array<int, 20>>& pgl) {
        mask = m;
        for (int s = 0; s < 20; ++s) allowed[s] = (m >> s) & 1;
        // Build adjacency graph on 361 points
        for (int u = 0; u < 361; ++u) {
            adj_bits[u].reset();
            for (int v = 0; v < 361; ++v) {
                if (u != v && allowed[pair_dir[u][v]]) adj_bits[u].set(v);
            }
        }
        // Compute stabilizer of mask in PGL(2,19) to pick anchor direction orbit representatives!
        uint32_t anchor_covered = 0;
        std::vector<int> anchor_reps;
        std::vector<std::array<int, 20>> stab;
        for (const auto& g : pgl) {
            uint32_t nm = 0;
            for (int s = 0; s < 20; ++s) if ((m >> s) & 1) nm |= (1u << g[s]);
            if (nm == m) stab.push_back(g);
        }
        for (int s = 0; s < 20; ++s) {
            if (!allowed[s] || ((anchor_covered >> s) & 1)) continue;
            anchor_reps.push_back(s);
            for (const auto& g : stab) anchor_covered |= (1u << g[s]);
        }

        best = HCAP; // collinear set of size 7 always exists
        for (int s0 : anchor_reps) {
            // Put first two points at p0 = (0,0) and p1 = (1, s0) (or (0,1) if s0 == 19)
            int p0 = 0;
            int p1 = (s0 == 19) ? 1 : (1 * P + s0);
            std::fill(std::begin(line_cnt), std::end(line_cnt), 0);
            for (int s = 0; s < 20; ++s) {
                if (allowed[s]) {
                    line_cnt[pt_dir_line[p0][s]]++;
                    line_cnt[pt_dir_line[p1][s]]++;
                }
            }
            std::vector<int> cand;
            for (int u = 0; u < 361; ++u) {
                if (u == p0 || u == p1) continue;
                if (adj_bits[p0].test(u) && adj_bits[p1].test(u)) cand.push_back(u);
            }
            dfs(2, cand);
        }
        return best;
    }
};

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_geom();

    // Build PGL(2, 19) acting on 0..19 (size 6840)
    // Normalize first nonzero entry of (a, b, c, d) to 1
    std::vector<std::array<int, 20>> pgl;
    pgl.reserve(6840);
    for (int a = 0; a < P; ++a) {
        for (int b = 0; b < P; ++b) {
            for (int c = 0; c < P; ++c) {
                for (int d = 0; d < P; ++d) {
                    int first = (a != 0) ? a : ((b != 0) ? b : ((c != 0) ? c : d));
                    if (first != 1) continue;
                    int det = (a * d - b * c) % P;
                    if (det == 0) continue;
                    std::array<int, 20> perm;
                    for (int s = 0; s < 20; ++s) perm[s] = apply_mat(a, b, c, d, s);
                    pgl.push_back(perm);
                }
            }
        }
    }
    std::cout << "PGL(2, 19) size = " << pgl.size() << "\n";

    for (int D : {8, 9, 10, 11, 12, 13, 14}) {
        std::vector<uint8_t> seen(1 << 20, 0);
        std::vector<uint32_t> orbits;
        int64_t total_masks = 0;
        uint32_t mask = (1u << D) - 1;
        while (mask < (1u << 20)) {
            if (!seen[mask]) {
                orbits.push_back(mask);
                for (const auto& g : pgl) {
                    uint32_t nm = 0;
                    for (int s = 0; s < 20; ++s) if ((mask >> s) & 1) nm |= (1u << g[s]);
                    if (!seen[nm]) { seen[nm] = 1; total_masks++; }
                }
            }
            uint32_t c = mask & -mask;
            uint32_t r = mask + c;
            mask = (((r ^ mask) >> 2) / c) | r;
        }
        std::vector<int> max_sz(orbits.size(), 0);
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t i = 0; i < orbits.size(); ++i) {
            Solver sv;
            max_sz[i] = sv.solve_orbit(orbits[i], pgl);
        }
        int global_max = 0;
        for (size_t i = 0; i < orbits.size(); ++i)
            if (max_sz[i] > global_max) global_max = max_sz[i];
        auto t1 = std::chrono::steady_clock::now();
        double sec = std::chrono::duration<double>(t1 - t0).count();
        std::cout << "D=" << D << " total_subsets=" << total_masks
                  << " orbits=" << orbits.size()
                  << " GLOBAL_MAX=" << global_max << " (" << sec << "s)\n";
        std::cout << "SUMMARY_MAX_PLANAR_H6_D" << D << " " << global_max << "\n";
    }
    return 0;
}
