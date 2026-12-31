// Exact C++17 verifier for k = 6, d = 11 (j = 7, N = 114, H = 39),
// top length-9 partition [2^8, 23] (sq = 561).
// Uses PGL_2 normalization: z=23 at infinity (L_8 = y), two z=2 at L_0 = x (s=0) and L_1 = x+y (s=1),
// remaining six z=2 at L_i = x + s_i y for 6-subsets of {2..18} (C(17,6) = 12376).
// Meet-in-the-middle on the 6 homogeneous degree-5 equations: sum_{i=0}^8 c5_i L_i^5 = 0.
#include <iostream>
#include <vector>
#include <array>
#include <unordered_map>
#include <algorithm>
#include <chrono>
#include <cstdint>

static constexpr int P = 19;
static constexpr int K = 6;
static constexpr int N = K * P; // 114

int inv_mod[P], root7[P];
int xp[P][10];
int binom[10][10];

void init_tables() {
    inv_mod[0] = 0;
    for (int a = 1; a < P; ++a)
        for (int b = 1; b < P; ++b)
            if ((a * b) % P == 1) { inv_mod[a] = b; break; }
    for (int x = 0; x < P; ++x) {
        xp[x][0] = 1;
        for (int d = 1; d < 10; ++d) xp[x][d] = (xp[x][d-1] * x) % P;
    }
    for (int a = 1; a < P; ++a) root7[xp[a][7]] = a;
    for (int n = 0; n < 10; ++n) {
        binom[n][0] = binom[n][n] = 1;
        for (int k = 1; k < n; ++k) binom[n][k] = (binom[n-1][k-1] + binom[n-1][k]) % P;
    }
}

struct OddSeptic {
    int c5, c3, c1; // for c7 = 1, c6=c4=c2=0; c0 = 6 (for z=2) or 0 (for z=23)
    int L;          // lift count
    int vals[P];    // raw values mod 19 (0..18)
};

int main() {
    init_tables();
    auto t0 = std::chrono::high_resolution_clock::now();

    // 1. Collect exact z=2 (c0=6, L=0) and purely odd z=23 (c0=0) septics for c7=1
    std::vector<OddSeptic> z2_list, z23_list;
    for (int c5 = 0; c5 < P; ++c5)
        for (int c3 = 0; c3 < P; ++c3)
            for (int c1 = 0; c1 < P; ++c1) {
                // Check z=2 with c0=6
                {
                    int s = 0, sq = 0, zeros = 0;
                    OddSeptic os{c5, c3, c1, 0, {}};
                    for (int x = 0; x < P; ++x) {
                        int v = (xp[x][7] + c5*xp[x][5] + c3*xp[x][3] + c1*x + 6) % P;
                        os.vals[x] = v;
                        s += v; sq += v*v;
                        if (v == 0) zeros++;
                    }
                    if (s == N && sq - N*K == 2 * 2 * P) z2_list.push_back(os);
                }
                // Check z=23 with c0=0
                {
                    int s = 0, sq = 0, zeros = 0;
                    OddSeptic os{c5, c3, c1, 0, {}};
                    for (int x = 0; x < P; ++x) {
                        int v = (xp[x][7] + c5*xp[x][5] + c3*xp[x][3] + c1*x) % P;
                        os.vals[x] = v;
                        s += v; sq += v*v;
                        if (v == 0) zeros++;
                    }
                    int diff = N - s;
                    if (diff >= 0 && diff % P == 0) {
                        int m = diff / P;
                        if (m <= zeros) {
                            int sq_tot = sq + m * P * P;
                            if (sq_tot - N*K == 23 * 2 * P) {
                                os.L = m;
                                z23_list.push_back(os);
                            }
                        }
                    }
                }
            }
    std::cout << "[SELF-TEST] z=2 odd septics (c7=1): " << z2_list.size()
              << " (expected 4), z=23 odd septics (c7=1): " << z23_list.size() << " (expected 6)\n";

    // Precompute degree-7 kernel:
    // L_i = x + s_i y for i=0..7 (s_0=0, s_1=1, s_2..s_7 in {2..18}), L_8 = y.
    // sum_{i=0}^7 a_i (x + s_i y)^7 + a_8 y^7 = 0
    // Coeffs of x^{7-r} y^r for r=0..6: sum_{i=0}^7 a_i s_i^r = 0 (7 equations in 8 unknowns -> 1D kernel!)
    // By Lagrange interpolation, a_i = prod_{j!=i, j<8} (s_i - s_j)^{-1} (mod 19)!
    // And r=7: a_8 = - sum_{i=0}^7 a_i s_i^7 (mod 19)!
    // Wait: CHECK if a_8 can be 0! If a_8 == 0, then y^7 has 0 coeff, impossible since z=23 is an exact septic!
    // Self-test Lagrange formula on s = {0,1,2,3,4,5,6,7}:
    {
        int s[8] = {0,1,2,3,4,5,6,7};
        int a[9];
        for (int i = 0; i < 8; ++i) {
            int prod = 1;
            for (int j = 0; j < 8; ++j) if (j != i) prod = (prod * (s[i] - s[j] + P)) % P;
            a[i] = inv_mod[prod];
        }
        int s7 = 0;
        for (int i = 0; i < 8; ++i) s7 = (s7 + a[i] * xp[s[i]][7]) % P;
        a[8] = (P - s7) % P;
        for (int r = 0; r <= 7; ++r) {
            int tot = (r == 7) ? a[8] : 0;
            for (int i = 0; i < 8; ++i) tot = (tot + a[i] * xp[s[i]][r]) % P;
            if (tot != 0) { std::cerr << "KERNEL SELF-TEST FAILED!\n"; return 1; }
        }
        std::cout << "[SELF-TEST PASS] Degree-7 Lagrange kernel verified.\n";
    }

    // Enumerate all C(17, 6) = 12376 slope sets for s_2..s_7
    std::vector<int> comb(17, 0);
    std::fill(comb.end() - 6, comb.end(), 1);
    long long valid_deg5 = 0, valid_deg3 = 0, valid_deg1 = 0, valid_grid = 0, genuine_sets = 0;

    // Pack 6 mod-19 values into uint64_t (5 bits each = 30 bits)
    auto pack6 = [](const int v[6]) -> uint32_t {
        return (uint32_t)v[0] | ((uint32_t)v[1] << 5) | ((uint32_t)v[2] << 10)
             | ((uint32_t)v[3] << 15) | ((uint32_t)v[4] << 20) | ((uint32_t)v[5] << 25);
    };

    do {
        int s[8];
        s[0] = 0; s[1] = 1;
        int idx = 2;
        for (int i = 0; i < 17; ++i) if (comb[i]) s[idx++] = i + 2;

        // Compute unique degree-7 kernel a[0..8] up to scalar lambda in 1..18!
        // WAIT: scaling a[0..8] -> lambda * a[0..8] scales alpha_i -> root7[lambda] * alpha_i,
        // which just scales (x, y) -> root7[lambda]^{-1} (x, y)!
        // Since x, y scaling is a symmetry of F_19^2 fixing 0, 1, inf, we ONLY need lambda = 1!!
        // DOUBLE CHECK: if f_i(L_i) has leading coeff a_i, scaling (x,y) -> c*(x,y) multiplies L_i by c,
        // so a_i L_i^7 -> a_i c^7 L_i^7! Since c^7 takes ALL 18 nonzero values mod 19, lambda = 1 covers ALL 18 scalars!!
        int a[9];
        for (int i = 0; i < 8; ++i) {
            int prod = 1;
            for (int j = 0; j < 8; ++j) if (j != i) prod = (prod * (s[i] - s[j] + P)) % P;
            a[i] = inv_mod[prod];
        }
        int s7 = 0;
        for (int i = 0; i < 8; ++i) s7 = (s7 + a[i] * xp[s[i]][7]) % P;
        a[8] = (P - s7) % P;
        if (a[8] == 0) continue;

        int alpha[9];
        for (int i = 0; i < 9; ++i) alpha[i] = root7[a[i]];

        // For each i in 0..7, 4 choices of c5_i * (x + s_i y)^5 -> 6-tuple of coeffs of x^{5-r} y^r (r=0..5)
        // Note: binom(5, r) is nonzero mod 19, so we can drop binom(5, r) and just check sum c5_i * s_i^r == 0 (r=0..4)
        // and sum c5_i * s_i^5 + c5_8 == 0!
        // Precompute scaled coeffs for each i=0..7 (4 choices) and i=8 (6 choices):
        int C5[8][4], C3[8][4], C1[8][4];
        for (int i = 0; i < 8; ++i) {
            int al = alpha[i];
            int al3 = xp[al][3], al5 = xp[al][5];
            for (int t = 0; t < 4; ++t) {
                C5[i][t] = (z2_list[t].c5 * al5) % P;
                C3[i][t] = (z2_list[t].c3 * al3) % P;
                C1[i][t] = (z2_list[t].c1 * al) % P;
            }
        }
        int C5_8[6], C3_8[6], C1_8[6];
        {
            int al = alpha[8], al3 = xp[al][3], al5 = xp[al][5];
            for (int t = 0; t < 6; ++t) {
                C5_8[t] = (z23_list[t].c5 * al5) % P;
                C3_8[t] = (z23_list[t].c3 * al3) % P;
                C1_8[t] = (z23_list[t].c1 * al) % P;
            }
        }

        // Meet-in-the-middle:
        // Left: i = 0..4 (4^5 = 1024 combos) -> hash table key = pack6(sum_{i=0}^4 C5[i][t_i] * s[i]^r)
        // Right: i = 5..7 (4^3 = 64) x i=8 (6) = 384 combos -> look up negated key!
        std::unordered_map<uint32_t, std::vector<int>> mp;
        mp.reserve(1024);
        for (int mask = 0; mask < 1024; ++mask) {
            int v[6] = {0,0,0,0,0,0};
            int m = mask;
            for (int i = 0; i < 5; ++i) {
                int t = m & 3; m >>= 2;
                int c = C5[i][t];
                for (int r = 0; r < 6; ++r) v[r] = (v[r] + c * xp[s[i]][r]) % P;
            }
            mp[pack6(v)].push_back(mask);
        }

        for (int rmask = 0; rmask < 64; ++rmask) {
            int vr[6] = {0,0,0,0,0,0};
            int m = rmask;
            for (int i = 5; i < 8; ++i) {
                int t = m & 3; m >>= 2;
                int c = C5[i][t];
                for (int r = 0; r < 6; ++r) vr[r] = (vr[r] + c * xp[s[i]][r]) % P;
            }
            for (int t8 = 0; t8 < 6; ++t8) {
                int need[6];
                for (int r = 0; r < 5; ++r) need[r] = (P - vr[r]) % P;
                need[5] = (P - (vr[5] + C5_8[t8]) % P) % P;
                auto it = mp.find(pack6(need));
                if (it == mp.end()) continue;
                for (int lmask : it->second) {
                    valid_deg5++;
                    int tt[9];
                    int lm = lmask;
                    for (int i = 0; i < 5; ++i) { tt[i] = lm & 3; lm >>= 2; }
                    int rm = rmask;
                    for (int i = 5; i < 8; ++i) { tt[i] = rm & 3; rm >>= 2; }
                    tt[8] = t8;

                    // Check deg 3: sum_{i=0}^7 C3[i] s_i^r == 0 (r=0..2), and r=3: + C3_8 == 0
                    bool ok3 = true;
                    for (int r = 0; r <= 3; ++r) {
                        int tot = (r == 3) ? C3_8[t8] : 0;
                        for (int i = 0; i < 8; ++i) tot = (tot + C3[i][tt[i]] * xp[s[i]][r]) % P;
                        if (tot % P != 0) { ok3 = false; break; }
                    }
                    if (!ok3) continue;
                    valid_deg3++;

                    // Check deg 1: sum_{i=0}^7 C1[i] == 0 and sum_{i=0}^7 C1[i]*s_i + C1_8 == 0
                    int d1_0 = 0, d1_1 = C1_8[t8];
                    for (int i = 0; i < 8; ++i) {
                        d1_0 = (d1_0 + C1[i][tt[i]]) % P;
                        d1_1 = (d1_1 + C1[i][tt[i]] * s[i]) % P;
                    }
                    if (d1_0 != 0 || d1_1 != 0) continue;
                    valid_deg1++;

                    // Check 0/1 grid (all 361 points of F_19^2)!
                    // On a planar set M of size 114, for each (x, y):
                    //   sum_{all 20 dirs} n_d(L_d(x,y)) = N + 19 * M(x, y) = 114 + 19 * M(x, y).
                    //   11 balanced dirs contribute 11 * 6 = 66.
                    //   So sum_{i=0}^8 n_i(L_i(x,y)) = 48 + 19 * M(x, y) in {48, 67}!
                    // Note: z=2 normals have L=0 (exact values in vals[]), z=23 normal has raw vals[] + 19*lift(y)!
                    // For each y, lift(y) in {0, 1} ONLY if raw_val_8(y) == 0, and sum_y lift(y) == z23_list[t8].L!
                    // For each fixed y, as x varies over 0..18, S_raw(x,y) = sum_{i=0}^7 n_i(x + s_i y) + raw_8(y).
                    // If lift(y) == 0, every S_raw(x,y) must be in {48, 67}.
                    // If lift(y) == 1 (allowed only if raw_8(y) == 0), every S_raw(x,y) + 19 must be in {48, 67},
                    // i.e. S_raw(x,y) in {29, 48}!
                    int n8_raw[P];
                    for (int y = 0; y < P; ++y) n8_raw[y] = z23_list[t8].vals[(alpha[8] * y) % P];
                    int n_i[8][P];
                    for (int i = 0; i < 8; ++i)
                        for (int t = 0; t < P; ++t) n_i[i][t] = z2_list[tt[i]].vals[(alpha[i] * t) % P];

                    int min_lifts = 0, max_lifts = 0;
                    bool grid_ok = true;
                    int lift_choice[P]; // 0=must 0, 1=must 1, 2=either
                    for (int y = 0; y < P; ++y) {
                        bool can0 = true, can1 = (n8_raw[y] == 0);
                        for (int x = 0; x < P; ++x) {
                            int sumv = n8_raw[y];
                            for (int i = 0; i < 8; ++i) sumv += n_i[i][(x + s[i] * y) % P];
                            if (sumv != 48 && sumv != 67) can0 = false;
                            if (sumv != 29 && sumv != 48) can1 = false;
                        }
                        if (!can0 && !can1) { grid_ok = false; break; }
                        if (can0 && can1) { lift_choice[y] = 2; max_lifts++; }
                        else if (can1) { lift_choice[y] = 1; min_lifts++; max_lifts++; }
                        else { lift_choice[y] = 0; }
                    }
                    if (grid_ok && z23_list[t8].L >= min_lifts && z23_list[t8].L <= max_lifts) {
                        valid_grid++;
                        // Verify exact 114-pt set if lift is unique (or try first valid lift)
                        int need_extra = z23_list[t8].L - min_lifts;
                        int grid[P][P];
                        int tot_pts = 0;
                        for (int y = 0; y < P; ++y) {
                            int lf = (lift_choice[y] == 1) ? 1 : 0;
                            if (lift_choice[y] == 2 && need_extra > 0) { lf = 1; need_extra--; }
                            for (int x = 0; x < P; ++x) {
                                int sumv = n8_raw[y] + lf * P;
                                for (int i = 0; i < 8; ++i) sumv += n_i[i][(x + s[i] * y) % P];
                                grid[x][y] = (sumv - 48) / P;
                                tot_pts += grid[x][y];
                            }
                        }
                        // Verify all 20 directions!
                        bool all20 = (tot_pts == N);
                        if (all20) {
                            int unbal = 0;
                            // 19 finite slopes + inf
                            for (int sl = 0; sl < P; ++sl) {
                                int cnts[P] = {0};
                                for (int x = 0; x < P; ++x)
                                    for (int y = 0; y < P; ++y)
                                        if (grid[x][y]) cnts[(x + sl * y) % P]++;
                                bool bal = true;
                                for (int t = 0; t < P; ++t) if (cnts[t] != K) bal = false;
                                if (!bal) unbal++;
                            }
                            {
                                int cnts[P] = {0};
                                for (int x = 0; x < P; ++x)
                                    for (int y = 0; y < P; ++y)
                                        if (grid[x][y]) cnts[y]++;
                                bool bal = true;
                                for (int t = 0; t < P; ++t) if (cnts[t] != K) bal = false;
                                if (!bal) unbal++;
                            }
                            if (unbal == 9) genuine_sets++;
                        }
                    }
                }
            }
        }
    } while (std::next_permutation(comb.begin(), comb.end()));

    auto t1 = std::chrono::high_resolution_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "k=6, d=11 [2^8, 23] (len=9, sq=561) in " << dt << "s:\n"
              << "  valid_deg5=" << valid_deg5
              << ", valid_deg3=" << valid_deg3
              << ", valid_deg1=" << valid_deg1
              << ", valid_grid=" << valid_grid
              << ", genuine_114pt_sets=" << genuine_sets << "\n";
    return 0;
}
