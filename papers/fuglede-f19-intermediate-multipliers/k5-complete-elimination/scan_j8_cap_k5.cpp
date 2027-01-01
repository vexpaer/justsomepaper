#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <omp.h>

static constexpr int P = 19;
static constexpr int K = 5;
static constexpr int N = K * P;

int main() {
    int pow_t[9][P];
    for (int t = 0; t < P; ++t) {
        pow_t[0][t] = 1;
        for (int e = 1; e <= 8; ++e) pow_t[e][t] = (pow_t[e - 1][t] * t) % P;
    }
    // Exact affine reduction for deg = 8 over F_19 preserving multiset {f(t)}:
    // 1) Shift t -> t + b sets c_7 = 0 (since 8 != 0 mod 19).
    // 2) Dilation t -> a*t scales c_8 by a^8; since gcd(8, 18) = 2, coset reps are {1 (QR), 2 (QNR)}.
    // 3) Reflection t -> -t fixes even-degree terms and negates (c_5, c_3, c_1), so the first
    //    nonzero odd coefficient lies in {1..9}.
    int reps[2] = {1, 2};
    int global_min_cap[45];
    for (int i = 0; i < 45; ++i) global_min_cap[i] = 99;

    #pragma omp parallel
    {
        int local_min_cap[45];
        for (int i = 0; i < 45; ++i) local_min_cap[i] = 99;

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
                                    int freq[P] = {};
                                    for (int t = 0; t < P; ++t) {
                                        int v = (b2[t] + c1 * t) % P;
                                        freq[v]++;
                                    }
                                    for (int c0 = 0; c0 < P; ++c0) {
                                        int sum_r = 0, sum_sq = 0, mx = 0;
                                        int zeros = freq[(P - c0) % P];
                                        for (int r = 1; r < P; ++r) {
                                            int f = freq[(r - c0 + P) % P];
                                            if (f) {
                                                sum_r += f * r;
                                                sum_sq += f * r * r;
                                                if (r > mx) mx = r;
                                            }
                                        }
                                        if (sum_r > N) continue;
                                        int diff = N - sum_r;
                                        if (diff % P != 0) continue;
                                        int lifts = diff / P;
                                        if (lifts > zeros) continue;
                                        int z = (sum_sq + lifts * P * P - K * N) / 38;
                                        int cap = (lifts > 0) ? P : mx;
                                        if (z >= 1 && z < 45 && cap < local_min_cap[z]) {
                                            local_min_cap[z] = cap;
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
        for (int z = 0; z < 45; ++z) {
            if (local_min_cap[z] < global_min_cap[z]) global_min_cap[z] = local_min_cap[z];
        }
    }

    int zmax_cap15 = 0, zmax_cap17 = 0;
    for (int z = 1; z < 45; ++z) {
        if (global_min_cap[z] < 99) {
            std::cout << "Z " << z << " MIN_CAP " << global_min_cap[z] << "\n";
            if (global_min_cap[z] <= 15) zmax_cap15 = z;
            if (global_min_cap[z] <= 17) zmax_cap17 = z;
        }
    }
    std::cout << "SUMMARY_J8_ZMAX_CAP15 " << zmax_cap15 << " ZMAX_CAP17 " << zmax_cap17 << "\n";
    return 0;
}
