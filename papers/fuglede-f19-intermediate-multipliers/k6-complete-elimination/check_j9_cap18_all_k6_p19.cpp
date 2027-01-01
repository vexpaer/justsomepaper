#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <omp.h>

static constexpr int P = 19;
static constexpr int K = 6;
static constexpr int N = K * P; // 114

// Exhaustively compute the exact maximum of e(f) = sum_{t in F_19} (f(t) - 6)^2
// over ALL polynomials f(t) of degree <= 9 over F_19 satisfying:
//   0 <= f(t) <= 18 for all t in F_19, sum_t f(t) = 114,
//   and max_{v in F_19} #{t : f(t) = v} >= 6.
// NO integrality assumption on z = e / 38 is made!
// For any such f(t), let v0 be a value with >= 6 occurrences; then g(t) = (f(t) - v0) mod 19
// has >= 6 roots in F_19, and by affine invariance we map 2 roots to {0, 1}.
// Checking all 19 constant shifts f_c(t) = (g(t) + c) mod 19 covers ALL such f(t).

int main() {
    std::vector<std::vector<int>> subsets;
    subsets.reserve(2380);
    for (int a = 2; a < P; ++a)
      for (int b = a + 1; b < P; ++b)
        for (int c = b + 1; c < P; ++c)
          for (int d = c + 1; d < P; ++d)
            subsets.push_back({0, 1, a, b, c, d});

    int max_e_cap18 = -1;

    #pragma omp parallel for schedule(dynamic, 16) reduction(max:max_e_cap18)
    for (size_t si = 0; si < subsets.size(); ++si) {
        const auto& R = subsets[si];
        bool is_root[P] = {};
        for (int r : R) is_root[r] = true;
        int prod[13], p1[13], p2[13], p3[13];
        int m = 0;
        for (int t = 0; t < P; ++t) {
            if (is_root[t]) continue;
            int v = 1;
            for (int r : R) v = (v * (t - r + P)) % P;
            prod[m] = v;
            p1[m] = (v * t) % P;
            p2[m] = (p1[m] * t) % P;
            p3[m] = (p2[m] * t) % P;
            m++;
        }
        for (int q3 = 0; q3 < P; ++q3) {
            int b3[13];
            for (int i = 0; i < 13; ++i) b3[i] = (q3 * p3[i]) % P;
            for (int q2 = 0; q2 < P; ++q2) {
                int b2[13];
                for (int i = 0; i < 13; ++i) b2[i] = (b3[i] + q2 * p2[i]) % P;
                for (int q1 = 0; q1 < P; ++q1) {
                    int b1[13];
                    for (int i = 0; i < 13; ++i) b1[i] = (b2[i] + q1 * p1[i]) % P;
                    for (int q0 = 0; q0 < P; ++q0) {
                        if (q3 == 0 && q2 == 0 && q1 == 0 && q0 == 0) continue;
                        int cnt[P] = {};
                        cnt[0] = 6;
                        int sum_g = 0;
                        int sq_g = 0;
                        for (int i = 0; i < 13; ++i) {
                            int gv = (b1[i] + q0 * prod[i]) % P;
                            cnt[gv]++;
                            sum_g += gv;
                            sq_g += gv * gv;
                        }
                        // Incrementally update sum and sum-of-squares for c = 0..18:
                        // When c -> c + 1, values currently equal to 18 (i.e. g == 18 - c)
                        // wrap from 18 -> 0, and all other values increase by 1!
                        // Specifically, let S = sum f_c, Q = sum f_c^2.
                        // At c = 0: S = sum_g, Q = sq_g.
                        // Note: e(f_c) = Q - 12*S + 19*36 = Q - 684 when S == 114.
                        int S = sum_g;
                        int Q = sq_g;
                        for (int c = 0; c < P; ++c) {
                            if (S == N) {
                                int e = Q - 684;
                                if (e > max_e_cap18) max_e_cap18 = e;
                            }
                            int wrap = cnt[(P - 1 - c) % P]; // count of entries currently == 18
                            // New S: +1 for (19 - wrap) entries, -18 for wrap entries => +19 - 19*wrap
                            // New Q: for each non-wrap x -> x+1 (+2x+1); for each wrap 18 -> 0 (-324).
                            // Total delta Q = 2*(S - 18*wrap) + (19 - wrap) - 324*wrap
                            //               = 2*S + 19 - 361*wrap
                            Q = Q + 2 * S + P - 361 * wrap;
                            S = S + P - P * wrap;
                        }
                    }
                }
            }
        }
    }

    // Convexity bound when max_v cnt[v] <= 5 (0<=f(t)<=18, sum=114):
    // 5*18 + 5*0 + 5*1 + 3*2 + 1*13 = 114 => e = 5*144 + 5*36 + 5*25 + 3*16 + 49 = 1122.
    int overall_max_e = std::max(1122, max_e_cap18);
    std::cout << "MAX_E_J9_MAXFREQ_GE6_CAP18 " << max_e_cap18 << "\n";
    std::cout << "CONVEXITY_MAX_E_MAXFREQ_LE5 1122\n";
    std::cout << "OVERALL_MAX_E_J9_CAP18 " << overall_max_e << "\n";
    return 0;
}
