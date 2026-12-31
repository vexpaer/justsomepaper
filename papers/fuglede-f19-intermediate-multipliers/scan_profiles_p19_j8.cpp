// Fast exact univariate profile scanner at p = 19 for degree j = 8 (d = 10)
// Exploits:
//   1. Translation t -> t + s to kill t^7 (c_7 = 0)
//   2. Scaling t -> a*t to reduce c_8 to F_19^* / (F_19^*)^8 coset reps ({1, 2})
//   3. Negation t -> -t (preserves c_8 t^8 and c_6, c_4, c_2, flips c_5, c_3, c_1):
//      restrict c_5 in [0..9] (if c_5 == 0, restrict c_3 in [0..9]; if c_3 == 0, c_1 in [0..9])
//   4. O(1) output-shift recurrence over c_0 in 0..18 + O(1) bitmask recording + OpenMP
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <chrono>
#include <omp.h>

static constexpr int P = 19;
static constexpr int MAX_E = 19 * 9 * 10 + 100; // 1810

int main() {
    auto t0 = std::chrono::steady_clock::now();

    int pow_t[9][P];
    for (int t = 0; t < P; ++t) {
        pow_t[0][t] = 1;
        for (int e = 1; e <= 8; ++e) pow_t[e][t] = (pow_t[e - 1][t] * t) % P;
    }

    // Coset reps of F_19^* / (F_19^*)^8: since gcd(8, 18) = 2, reps are {1, 2} (1 is QR, 2 is NQR)
    int reps[2] = {1, 2};

    // Global bitmask: seen[k][e]
    uint8_t global_seen[19][MAX_E] = {};

    #pragma omp parallel
    {
        uint8_t local_seen[19][MAX_E] = {};

        #pragma omp for schedule(dynamic) collapse(2)
        for (int ri = 0; ri < 2; ++ri) {
            for (int c6 = 0; c6 < P; ++c6) {
                int a = reps[ri];
                int b6[P];
                for (int t = 0; t < P; ++t) b6[t] = (a * pow_t[8][t] + c6 * pow_t[6][t]) % P;

                for (int c5 = 0; c5 <= 9; ++c5) {
                    int b5[P];
                    for (int t = 0; t < P; ++t) b5[t] = (b6[t] + c5 * pow_t[5][t]) % P;

                    for (int c4 = 0; c4 < P; ++c4) {
                        int b4[P];
                        for (int t = 0; t < P; ++t) b4[t] = (b5[t] + c4 * pow_t[4][t]) % P;

                        int c3_max = (c5 == 0) ? 9 : (P - 1);
                        for (int c3 = 0; c3 <= c3_max; ++c3) {
                            int b3[P];
                            for (int t = 0; t < P; ++t) b3[t] = (b4[t] + c3 * pow_t[3][t]) % P;

                            for (int c2 = 0; c2 < P; ++c2) {
                                int b2[P];
                                for (int t = 0; t < P; ++t) b2[t] = (b3[t] + c2 * pow_t[2][t]) % P;

                                int c1_max = (c5 == 0 && c3 == 0) ? 9 : (P - 1);
                                for (int c1 = 0; c1 <= c1_max; ++c1) {
                                    int cnt[P] = {};
                                    int S1 = 0, S2 = 0;
                                    for (int t = 0; t < P; ++t) {
                                        int v = b2[t] + c1 * t;
                                        v %= P;
                                        cnt[v]++;
                                        S1 += v;
                                        S2 += v * v;
                                    }
                                    // O(1) output-shift recurrence over c_0 = 0..18:
                                    // Shifting v -> (v + 1) mod 19:
                                    //   values == 18 wrap to 0: let w = cnt[18]
                                    //   S1' = S1 + 19 - 19 * w
                                    //   S2' = S2 + 2 * S1 + 19 - 361 * w
                                    //   zcnt' = cnt[18] (after shift, old 18 becomes new 0)
                                    for (int shift = 0; shift < P; ++shift) {
                                        // At current shift, zero-count is cnt[(P - shift) % P]
                                        int z_idx = (shift == 0) ? 0 : (P - shift);
                                        int zcnt = cnt[z_idx];
                                        if (S1 % P == 0) {
                                            int q = S1 / P;
                                            // For k in 2..14, L = k - q must be in [0, zcnt]
                                            int k_lo = std::max(2, q);
                                            int k_hi = std::min(14, q + zcnt);
                                            for (int k = k_lo; k <= k_hi; ++k) {
                                                int L = k - q;
                                                int e = S2 - P * k * k + P * P * L;
                                                if (e >= 0 && e < MAX_E) {
                                                    local_seen[k][e] = 1;
                                                }
                                            }
                                        }
                                        // Advance shift by +1
                                        int wrap_idx = P - 1 - shift; // becomes 0 after next +1
                                        int w = cnt[wrap_idx];
                                        S2 = S2 + 2 * S1 + P - P * P * w;
                                        S1 = S1 + P - P * w;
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
            for (int k = 2; k <= 14; ++k)
                for (int e = 0; e < MAX_E; ++e)
                    global_seen[k][e] |= local_seen[k][e];
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cerr << "Finished degree j=8 (d=10) at p=19 in " << dt << "s\n";

    for (int k : {2, 4, 5, 6, 7, 8, 9, 10, 11, 12}) {
        int M = 19 * k * (19 - k);
        std::cout << "k=" << k << " M=" << M << " H=" << (M / 38) << "\n";
        std::cout << "  j=8 (d=10):";
        for (int e = 0; e < MAX_E; ++e) {
            if (global_seen[k][e]) {
                if (e % 38 == 0) std::cout << " " << (e / 38);
                else std::cout << " [" << e << "]";
            }
        }
        std::cout << "\n";
    }
    return 0;
}
