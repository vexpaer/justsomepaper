#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <omp.h>

static constexpr int P = 19;
static constexpr int K = 5;
static constexpr int N = K * P;

int main() {
    int pow_t[8][P];
    for (int t = 0; t < P; ++t) {
        pow_t[0][t] = 1;
        for (int e = 1; e <= 7; ++e) pow_t[e][t] = (pow_t[e - 1][t] * t) % P;
    }
    int global_min_cap[45];
    for (int i = 0; i < 45; ++i) global_min_cap[i] = 99;

    for (int deg = 1; deg <= 6; ++deg) {
        int deg_min_cap[45];
        for (int i = 0; i < 45; ++i) deg_min_cap[i] = 99;

        if (deg <= 5) {
            int64_t total = 18;
            for (int i = 1; i < deg; ++i) total *= P;
            #pragma omp parallel
            {
                int loc[45];
                for (int i = 0; i < 45; ++i) loc[i] = 99;
                #pragma omp for schedule(dynamic, 1024)
                for (int64_t idx = 0; idx < total; ++idx) {
                    int64_t tmp = idx;
                    int coeff[6] = {};
                    for (int i = 1; i < deg; ++i) { coeff[i] = static_cast<int>(tmp % P); tmp /= P; }
                    coeff[deg] = static_cast<int>(tmp) + 1;
                    int freq[P] = {};
                    for (int t = 0; t < P; ++t) {
                        int v = 0;
                        for (int i = 1; i <= deg; ++i) v += coeff[i] * pow_t[i][t];
                        freq[v % P]++;
                    }
                    for (int c0 = 0; c0 < P; ++c0) {
                        int sum_r = 0, sum_sq = 0, mx = 0;
                        int zeros = freq[(P - c0) % P];
                        for (int r = 1; r < P; ++r) {
                            int f = freq[(r - c0 + P) % P];
                            if (f) { sum_r += f * r; sum_sq += f * r * r; if (r > mx) mx = r; }
                        }
                        if (sum_r > N) continue;
                        int diff = N - sum_r;
                        if (diff % P != 0) continue;
                        int lifts = diff / P;
                        if (lifts > zeros) continue;
                        int z = (sum_sq + lifts * P * P - K * N) / 38;
                        int cap = (lifts > 0) ? P : mx;
                        if (z >= 1 && z < 45 && cap < loc[z]) loc[z] = cap;
                    }
                }
                #pragma omp critical
                for (int z = 0; z < 45; ++z) if (loc[z] < deg_min_cap[z]) deg_min_cap[z] = loc[z];
            }
        } else {
            // Exact affine reduction preserving the multiset {f(t) : t in F_19}:
            // Shift t -> t + b eliminates c_{deg-1} (since deg in {6,7} is coprime to 19).
            // Dilation t -> a*t scales c_deg by a^deg:
            //   deg = 7: gcd(7, 18) = 1 -> all nonzero residues in 1 orbit {1}.
            //   deg = 6: gcd(6, 18) = 6 -> 6 cosets {1, 2, 4, 8, 16, 13} (powers of primitive root 2).
            std::vector<int> lead_reps = (deg == 7) ? std::vector<int>{1} : std::vector<int>{1, 2, 4, 8, 16, 13};
            int64_t inner = 1;
            for (int i = 1; i <= deg - 2; ++i) inner *= P;
            #pragma omp parallel
            {
                int loc[45];
                for (int i = 0; i < 45; ++i) loc[i] = 99;
                #pragma omp for schedule(dynamic, 1024) collapse(2)
                for (size_t ri = 0; ri < lead_reps.size(); ++ri) {
                    for (int64_t idx = 0; idx < inner; ++idx) {
                        int64_t tmp = idx;
                        int coeff[8] = {};
                        for (int i = 1; i <= deg - 2; ++i) { coeff[i] = static_cast<int>(tmp % P); tmp /= P; }
                        coeff[deg] = lead_reps[ri];
                        int freq[P] = {};
                        for (int t = 0; t < P; ++t) {
                            int v = coeff[deg] * pow_t[deg][t];
                            for (int i = 1; i <= deg - 2; ++i) v += coeff[i] * pow_t[i][t];
                            freq[v % P]++;
                        }
                        for (int c0 = 0; c0 < P; ++c0) {
                            int sum_r = 0, sum_sq = 0, mx = 0;
                            int zeros = freq[(P - c0) % P];
                            for (int r = 1; r < P; ++r) {
                                int f = freq[(r - c0 + P) % P];
                                if (f) { sum_r += f * r; sum_sq += f * r * r; if (r > mx) mx = r; }
                            }
                            if (sum_r > N) continue;
                            int diff = N - sum_r;
                            if (diff % P != 0) continue;
                            int lifts = diff / P;
                            if (lifts > zeros) continue;
                            int z = (sum_sq + lifts * P * P - K * N) / 38;
                            int cap = (lifts > 0) ? P : mx;
                            if (z >= 1 && z < 45 && cap < loc[z]) loc[z] = cap;
                        }
                    }
                }
                #pragma omp critical
                for (int z = 0; z < 45; ++z) if (loc[z] < deg_min_cap[z]) deg_min_cap[z] = loc[z];
            }
        }
        int zmax_cap15 = 0;
        for (int z = 1; z < 45; ++z) {
            if (deg_min_cap[z] <= 15) zmax_cap15 = z;
            if (deg_min_cap[z] < global_min_cap[z]) global_min_cap[z] = deg_min_cap[z];
        }
        std::cout << "DEG " << deg << " ZMAX_CAP15 " << zmax_cap15 << "\n";
    }
    int global_zmax_cap15 = 0;
    for (int z = 1; z < 45; ++z) {
        if (global_min_cap[z] < 99) {
            std::cout << "Z " << z << " MIN_CAP " << global_min_cap[z] << "\n";
            if (global_min_cap[z] <= 15) global_zmax_cap15 = z;
        }
    }
    std::cout << "SUMMARY_J1_6_ZMAX_CAP15 " << global_zmax_cap15 << "\n";
    return 0;
}
