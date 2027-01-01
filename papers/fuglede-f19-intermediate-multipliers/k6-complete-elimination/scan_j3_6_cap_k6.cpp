#include <algorithm>
#include <cstdint>
#include <iostream>
#include <omp.h>

static constexpr int P = 19;
static constexpr int K = 6;
static constexpr int N = K * P;

int main() {
    int pow_t[7][P];
    for (int t = 0; t < P; ++t) {
        pow_t[0][t] = 1;
        for (int e = 1; e <= 6; ++e) pow_t[e][t] = (pow_t[e - 1][t] * t) % P;
    }
    int min_cap[7][45];
    for (int j = 0; j <= 6; ++j)
        for (int z = 0; z < 45; ++z) min_cap[j][z] = 99;

    // Exact scan over all deg <= 6 polynomials (up to c0 shift; exact, no symmetry shortcut needed for j<=5, and c6 in {1..18} or cosets for j=6)
    // Actually for j<=5: only 19^5 = 2.47M polynomials! Takes 0.02s!
    // For j=6: shift t -> t+b kills c5; scale t -> a*t reduces c6 to {1,2,3,4,6,8} (gcd(6,18)=6 cosets); 6 * 19^4 = 782K polynomials! Takes 0.01s!
    for (int j = 3; j <= 6; ++j) {
        int reps[6] = {1, 2, 3, 4, 6, 8};
        int nreps = (j == 6) ? 6 : ((j == 5) ? 1 : ((j == 4) ? 2 : 3));
        if (j == 3) { reps[0] = 1; reps[1] = 2; reps[2] = 4; } // gcd(3,18)=3 -> 2^0, 2^1, 2^2
        if (j == 4) { reps[0] = 1; reps[1] = 2; }             // gcd(4,18)=2 -> 2^0, 2^1
        if (j == 5) { reps[0] = 1; }                          // gcd(5,18)=1 -> 1
        // For j=6: primitive root 2: 2^0=1, 2^1=2, 2^2=4, 2^3=8, 2^4=16, 2^5=13
        if (j == 6) { reps[0] = 1; reps[1] = 2; reps[2] = 4; reps[3] = 8; reps[4] = 16; reps[5] = 13; }

        int total_lower = 1;
        for (int e = 1; e <= j - 2; ++e) total_lower *= P;

        #pragma omp parallel
        {
            int loc[45];
            for (int z = 0; z < 45; ++z) loc[z] = 99;
            #pragma omp for schedule(dynamic)
            for (int idx = 0; idx < nreps * total_lower; ++idx) {
                int ri = idx / total_lower;
                int rem = idx % total_lower;
                int c[7] = {};
                c[j] = reps[ri];
                c[j - 1] = 0; // shift t -> t+b kills c_{j-1} since gcd(j, 19) = 1
                for (int e = 1; e <= j - 2; ++e) {
                    c[e] = rem % P;
                    rem /= P;
                }
                int freq[P] = {};
                for (int t = 0; t < P; ++t) {
                    int v = 0;
                    for (int e = 1; e <= j; ++e) v += c[e] * pow_t[e][t];
                    freq[v % P]++;
                }
                for (int c0 = 0; c0 < P; ++c0) {
                    int s = 0, s2 = 0, mx = 0;
                    for (int v = 0; v < P; ++v) {
                        int val = (v + c0) % P;
                        int f = freq[v];
                        if (f) {
                            s += f * val;
                            s2 += f * val * val;
                            if (val > mx) mx = val;
                        }
                    }
                    if (s == N) {
                        int e = s2 - N * K;
                        if (e > 0 && e % (2 * P) == 0) {
                            int z = e / (2 * P);
                            if (z < 45 && mx < loc[z]) loc[z] = mx;
                        }
                    }
                }
            }
            #pragma omp critical
            {
                for (int z = 0; z < 45; ++z)
                    if (loc[z] < min_cap[j][z]) min_cap[j][z] = loc[z];
            }
        }
        int best11 = -1, best12 = -1, best13 = -1, best14 = -1;
        for (int z = 0; z < 45; ++z) {
            if (min_cap[j][z] <= 11) best11 = z;
            if (min_cap[j][z] <= 12) best12 = z;
            if (min_cap[j][z] <= 13) best13 = z;
            if (min_cap[j][z] <= 14) best14 = z;
        }
        std::cout << "j=" << j << " (d=" << (18 - j) << "): c11=" << best11
                  << " c12=" << best12 << " c13=" << best13 << " c14=" << best14 << "\n";
    }
    return 0;
}
