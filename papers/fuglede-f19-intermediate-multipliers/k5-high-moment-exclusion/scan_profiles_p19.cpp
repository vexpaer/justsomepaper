// Fast exact univariate profile scanner at p = 19 (degrees j = 1..6)
// Follows Peng-Wu (hexagon:2612.01266v1) Section 8.1:
// For each exact degree j >= 1, translate t to kill t^{j-1} (for j >= 2),
// scale input to reduce leading coeff to j-th power coset reps mod 19,
// enumerate lower coeffs (c_{j-2}, ..., c_1), and use O(1) output-shift
// recurrence over c_0 in 0..18 to compute exact (sum v_i, sum v_i^2, #zeros).
// For each k in 2..18, checks if L = (k*19 - S1)/19 is an integer in [0, zcnt],
// and records achievable energies e = sum (v_i - k)^2 + L * 19 * (19 - 2k).
// Notice: e = S2 - 2*k*S1 + 19*k^2 + L*19*(19 - 2*k)
//           = S2 + 19*k^2 - 2*k*(S1 + 19*L) + 19*19*L
//           = S2 - 19*k^2 + 361*L (since S1 + 19*L = 19*k)!
#include <iostream>
#include <vector>
#include <set>
#include <algorithm>
#include <cstdint>
#include <chrono>

static constexpr int P = 19;

int mod_pow(int a, int e) {
    int r = 1;
    a %= P;
    while (e > 0) {
        if (e & 1) r = (r * a) % P;
        a = (a * a) % P;
        e >>= 1;
    }
    return r;
}

std::vector<int> coset_reps(int j) {
    // Representatives of F_19^* / (F_19^*)^j
    std::vector<bool> seen(P, false);
    std::vector<int> reps;
    std::vector<int> powers;
    for (int x = 1; x < P; ++x) powers.push_back(mod_pow(x, j));
    for (int a = 1; a < P; ++a) {
        if (!seen[a]) {
            reps.push_back(a);
            for (int pw : powers) seen[(a * pw) % P] = true;
        }
    }
    return reps;
}

int main(int argc, char** argv) {
    int max_deg = (argc > 1) ? std::stoi(argv[1]) : 6;
    auto t0 = std::chrono::steady_clock::now();

    // Precompute t^r mod 19
    int pow_t[8][P];
    for (int t = 0; t < P; ++t) {
        pow_t[0][t] = 1;
        for (int r = 1; r <= 7; ++r) pow_t[r][t] = (pow_t[r - 1][t] * t) % P;
    }

    // energies[k][j] = set of achievable energies e (exact integers)
    // We also track min_mass[j] = minimum achievable S1 (since lift can only add multiples of 19)
    std::set<int> energies[P][8];

    auto process_poly = [&](int j, const int vals[P]) {
        int hist[P] = {0};
        int S1 = 0, S2 = 0;
        for (int t = 0; t < P; ++t) {
            int v = vals[t];
            hist[v]++;
            S1 += v;
            S2 += v * v;
        }
        // Shift output by c0 = 0..18
        for (int c0 = 0; c0 < P; ++c0) {
            // Current value histogram: residue r occurs hist[(r - c0) mod P] times
            // Zero count is hist[(P - c0) % P]
            int zcnt = hist[(P - c0) % P];
            // Check all k in 2..18
            // Need (k*P - S1) % P == 0, i.e., S1 % P == 0!
            // Wait: S1 is ALWAYS divisible by P for degree < P-1 (since sum_{t} t^r = 0 mod P for 0<=r<=P-2)!
            // Let's assert S1 % P == 0!
            int base_k = S1 / P; // S1 = base_k * P
            for (int k = base_k; k <= base_k + zcnt && k < P; ++k) {
                if (k >= 2) {
                    int L = k - base_k;
                    int e = S2 - P * k * k + P * P * L;
                    energies[k][j].insert(e);
                }
            }
            // Advance c0 -> c0 + 1: every value v != P-1 increases by 1; value P-1 wraps to 0!
            int top_cnt = hist[(P - 1 - c0 + P) % P];
            int new_S1 = S1 + P - P * top_cnt;
            int new_S2 = S2 + 2 * S1 + P - P * P * top_cnt;
            S1 = new_S1;
            S2 = new_S2;
        }
    };

    // j = 1: f(t) = t
    {
        int vals[P];
        for (int t = 0; t < P; ++t) vals[t] = t;
        process_poly(1, vals);
    }

    // j = 2..max_deg
    for (int j = 2; j <= max_deg; ++j) {
        auto reps = coset_reps(j);
        int vals[P];
        if (j == 2) {
            for (int a : reps) {
                for (int t = 0; t < P; ++t) vals[t] = (a * pow_t[2][t]) % P;
                process_poly(2, vals);
            }
        } else if (j == 3) {
            for (int a : reps) {
                int base3[P];
                for (int t = 0; t < P; ++t) base3[t] = (a * pow_t[3][t]) % P;
                for (int c1 = 0; c1 < P; ++c1) {
                    for (int t = 0; t < P; ++t) vals[t] = (base3[t] + c1 * t) % P;
                    process_poly(3, vals);
                }
            }
        } else if (j == 4) {
            for (int a : reps) {
                int b4[P];
                for (int t = 0; t < P; ++t) b4[t] = (a * pow_t[4][t]) % P;
                for (int c2 = 0; c2 < P; ++c2) {
                    int b2[P];
                    for (int t = 0; t < P; ++t) b2[t] = (b4[t] + c2 * pow_t[2][t]) % P;
                    for (int c1 = 0; c1 < P; ++c1) {
                        for (int t = 0; t < P; ++t) vals[t] = (b2[t] + c1 * t) % P;
                        process_poly(4, vals);
                    }
                }
            }
        } else if (j == 5) {
            for (int a : reps) {
                int b5[P];
                for (int t = 0; t < P; ++t) b5[t] = (a * pow_t[5][t]) % P;
                for (int c3 = 0; c3 < P; ++c3) {
                    int b3[P];
                    for (int t = 0; t < P; ++t) b3[t] = (b5[t] + c3 * pow_t[3][t]) % P;
                    for (int c2 = 0; c2 < P; ++c2) {
                        int b2[P];
                        for (int t = 0; t < P; ++t) b2[t] = (b3[t] + c2 * pow_t[2][t]) % P;
                        for (int c1 = 0; c1 < P; ++c1) {
                            for (int t = 0; t < P; ++t) vals[t] = (b2[t] + c1 * t) % P;
                            process_poly(5, vals);
                        }
                    }
                }
            }
        } else if (j == 6) {
            for (int a : reps) {
                int b6[P];
                for (int t = 0; t < P; ++t) b6[t] = (a * pow_t[6][t]) % P;
                for (int c4 = 0; c4 < P; ++c4) {
                    int b4[P];
                    for (int t = 0; t < P; ++t) b4[t] = (b6[t] + c4 * pow_t[4][t]) % P;
                    for (int c3 = 0; c3 < P; ++c3) {
                        int b3[P];
                        for (int t = 0; t < P; ++t) b3[t] = (b4[t] + c3 * pow_t[3][t]) % P;
                        for (int c2 = 0; c2 < P; ++c2) {
                            int b2[P];
                            for (int t = 0; t < P; ++t) b2[t] = (b3[t] + c2 * pow_t[2][t]) % P;
                            for (int c1 = 0; c1 < P; ++c1) {
                                for (int t = 0; t < P; ++t) vals[t] = (b2[t] + c1 * t) % P;
                                process_poly(6, vals);
                            }
                        }
                    }
                }
            }
        } else if (j == 7) {
            for (int a : reps) {
                int b7[P];
                for (int t = 0; t < P; ++t) b7[t] = (a * pow_t[7][t]) % P;
                for (int c5 = 0; c5 < P; ++c5) {
                    int b5[P];
                    for (int t = 0; t < P; ++t) b5[t] = (b7[t] + c5 * pow_t[5][t]) % P;
                    for (int c4 = 0; c4 < P; ++c4) {
                        int b4[P];
                        for (int t = 0; t < P; ++t) b4[t] = (b5[t] + c4 * pow_t[4][t]) % P;
                        for (int c3 = 0; c3 < P; ++c3) {
                            int b3[P];
                            for (int t = 0; t < P; ++t) b3[t] = (b4[t] + c3 * pow_t[3][t]) % P;
                            for (int c2 = 0; c2 < P; ++c2) {
                                int b2[P];
                                for (int t = 0; t < P; ++t) b2[t] = (b3[t] + c2 * pow_t[2][t]) % P;
                                for (int c1 = 0; c1 < P; ++c1) {
                                    for (int t = 0; t < P; ++t) vals[t] = (b2[t] + c1 * t) % P;
                                    process_poly(7, vals);
                                }
                            }
                        }
                    }
                }
            }
        }
        auto t1 = std::chrono::steady_clock::now();
        double dt = std::chrono::duration<double>(t1 - t0).count();
        std::cerr << "Finished degree j=" << j << " (" << reps.size() << " cosets) in " << dt << "s\n";
    }

    // Print results in machine-readable format for k = 2..14
    for (int k : {2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14}) {
        int M = 19 * k * (19 - k);
        std::cout << "k=" << k << " M=" << M << " H=" << (M / 38) << "\n";
        for (int j = 1; j <= max_deg; ++j) {
            std::cout << "  j=" << j << " (d=" << (18 - j) << "):";
            for (int e : energies[k][j]) {
                if (e % 38 == 0) std::cout << " " << (e / 38);
                else std::cout << " [" << e << "]";
            }
            std::cout << "\n";
        }
    }
    return 0;
}
