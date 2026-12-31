// Exact exhaustive PGL(2,19) verifier for k=5, j=4 (d=14), length-7 partition [5,5,5,5,5,5,5]!
// Every z=5 quartic at k=5, j=4 has c4 in NQR_19 and is uniquely determined by (c4, center t0)!
// For L0=x, L1=y, L2=x+y, L3=x+s3*y, L4=x+s4*y, L5=x+s5*y, L6=x+s6*y:
//   - Degree-4 kernel sum_{i=0}^6 a_i L_i^4 = 0 is 2-dimensional (7 unknowns, 5 equations).
//   - Translate (x,y) so L0, L1 are centered (c3_0 = c3_1 = 0).
//   - Degree-3 kernel sum_{r=2}^6 c3_r (x + s_r y)^3 = 0 is 1-dimensional (5 unknowns, 4 equations)!
//   - Every (a_i, c3_i) uniquely determines the entire quartic P_i(t) (with L=0)!
#include <iostream>
#include <vector>
#include <array>
#include <chrono>
#include <cassert>

static constexpr int P = 19, K = 5;
int inv_mod[P], pow_mod[P][5];
bool is_nqr[P];
int base_c2[P]; // for each NQR c4, unique centered c2 (and c1=0, c0=11)

void init_tables() {
    inv_mod[0] = 0;
    for (int a = 1; a < P; ++a)
        for (int b = 1; b < P; ++b)
            if ((a * b) % P == 1) { inv_mod[a] = b; break; }
    for (int x = 0; x < P; ++x) {
        pow_mod[x][0] = 1;
        for (int e = 1; e <= 4; ++e) pow_mod[x][e] = (pow_mod[x][e - 1] * x) % P;
    }
    // Build ALL centered z=5 quartics at k=5, j=4 from scratch (no hardcoding!)
    int cnt = 0;
    for (int c4 = 1; c4 < P; ++c4)
    for (int c2 = 0; c2 < P; ++c2)
    for (int c1 = 0; c1 < P; ++c1)
    for (int c0 = 0; c0 < P; ++c0) {
        int S1 = 0, S2 = 0, zcnt = 0;
        for (int t = 0; t < P; ++t) {
            int x = (c4 * pow_mod[t][4] + c2 * pow_mod[t][2] + c1 * t + c0) % P;
            S1 += x; S2 += x * x; if (x == 0) zcnt++;
        }
        if (S1 % P != 0) continue;
        int L = K - S1 / P;
        if (L < 0 || L > zcnt) continue;
        int z = (S2 - P * K * K + P * P * L) / 38;
        if (z == 5) {
            assert(c1 == 0 && c0 == 11 && L == 0);
            assert(!is_nqr[c4]);
            is_nqr[c4] = true;
            base_c2[c4] = c2;
            cnt++;
        }
    }
    assert(cnt == 9);
    std::cout << "[SELF-TEST PASS] Found exact " << cnt << " centered z=5 quartics (all c1=0, c0=11, L=0).\n";
}

// Given centered P(t) = a*t^4 + b*t^2 + 11, shift to P(t + u) = a*(t+u)^4 + b*(t+u)^2 + 11
// = a*t^4 + (4*a*u)*t^3 + (6*a*u^2 + b)*t^2 + (4*a*u^3 + 2*b*u)*t + (a*u^4 + b*u^2 + 11).
// So given (a, c3), u = c3 / (4*a) mod P!
struct Poly4 { int c4, c3, c2, c1, c0; };
Poly4 make_shifted(int a, int c3) {
    int u = (c3 * inv_mod[(4 * a) % P]) % P;
    int u2 = (u * u) % P, u3 = (u2 * u) % P, u4 = (u2 * u2) % P;
    int b = base_c2[a];
    int c2 = (6 * a * u2 + b) % P;
    int c1 = (4 * a * u3 + 2 * b * u) % P;
    int c0 = (a * u4 + b * u2 + 11) % P;
    return {a, c3, c2, c1, c0};
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_tables();

    // Exact spectral sum for k=5, len=7: (7-1)*5 = 30, +19 = 49; target_c0 = 30 % 19 = 11.
    const int lo = 30, hi = 49, target_c0 = 11;
    long long valid_deg4 = 0, valid_deg2 = 0, valid_deg1 = 0, valid_grid = 0;

    // All C(17, 4) = 2380 sorted 4-tuples 2 <= s3 < s4 < s5 < s6 <= 18
    for (int s3 = 2; s3 < P; ++s3)
    for (int s4 = s3 + 1; s4 < P; ++s4)
    for (int s5 = s4 + 1; s5 < P; ++s5)
    for (int s6 = s5 + 1; s6 < P; ++s6) {
        int s[5] = {1, s3, s4, s5, s6};

        // 1. Degree-4 kernel: 5 equations in a[0..6] -> 2D space!
        // Specifically, for e=1,2,3: sum_{r=0}^4 s[r]^e * a[r+2] = 0 (3 eqs in 5 unknowns a[2..6] -> 2D!)
        // Pick basis of a[2..6]:
        //   Set (a[5], a[6]) = (1, 0) and solve 3x3 Vandermonde for (a[2], a[3], a[4]),
        //   Set (a[5], a[6]) = (0, 1) and solve 3x3 Vandermonde for (a[2], a[3], a[4])!
        auto solve3 = [&](int A1, int A2, int A3, int out[3]) {
            // s[0]^e*x0 + s[1]^e*x1 + s[2]^e*x2 = A_e (e=1,2,3)
            int u0 = s[0], u1 = s[1], u2 = s[2];
            auto one = [&](int u, int v, int w) {
                int num = (((v * w) % P) * A1 - ((v + w) % P) * A2 + A3) % P;
                if (num < 0) num += P;
                int den = (u * ((u - v + P) % P) % P * ((u - w + P) % P)) % P;
                return (num * inv_mod[den]) % P;
            };
            out[0] = one(u0, u1, u2);
            out[1] = one(u1, u0, u2);
            out[2] = one(u2, u0, u1);
        };

        int bas[2][7] = {};
        for (int b = 0; b < 2; ++b) {
            int r_idx = 3 + b; // 3 -> s5, 4 -> s6
            bas[b][2 + r_idx] = 1;
            int A1 = (P - s[r_idx]) % P;
            int A2 = (P - pow_mod[s[r_idx]][2]) % P;
            int A3 = (P - pow_mod[s[r_idx]][3]) % P;
            int sol[3];
            solve3(A1, A2, A3, sol);
            bas[b][2] = sol[0]; bas[b][3] = sol[1]; bas[b][4] = sol[2];
            int sx = 0, sy = 0;
            for (int r = 0; r < 5; ++r) {
                sx = (sx + bas[b][r + 2]) % P;
                sy = (sy + bas[b][r + 2] * pow_mod[s[r]][4]) % P;
            }
            bas[b][0] = (P - sx) % P;
            bas[b][1] = (P - sy) % P;
        }

        // 2. Degree-3 kernel: sum_{r=0}^4 c3_{r+2} s[r]^e = 0 for e=0,1,2,3 (4 eqs in 5 unknowns -> 1D!)
        // Unique up to scalar mu: w_r = (prod_{m != r} (s[r] - s[m]))^{-1} mod P!
        int d3_bas[5];
        for (int r = 0; r < 5; ++r) {
            int prod = 1;
            for (int m = 0; m < 5; ++m) if (m != r)
                prod = (prod * ((s[r] - s[m] + P) % P)) % P;
            d3_bas[r] = inv_mod[prod];
        }

        // Enumerate all (l0, l1) in F_19^2 \ {(0,0)}
        for (int l0 = 0; l0 < P; ++l0)
        for (int l1 = 0; l1 < P; ++l1) {
            if (l0 == 0 && l1 == 0) continue;
            int a[7];
            bool ok = true;
            for (int i = 0; i < 7; ++i) {
                a[i] = (l0 * bas[0][i] + l1 * bas[1][i]) % P;
                if (!is_nqr[a[i]]) { ok = false; break; }
            }
            if (!ok) continue;
            valid_deg4++;

            // Enumerate all mu in 0..18 for c3_2..c3_6 (with c3_0 = c3_1 = 0)
            for (int mu = 0; mu < P; ++mu) {
                Poly4 E[7];
                E[0] = make_shifted(a[0], 0);
                E[1] = make_shifted(a[1], 0);
                for (int r = 0; r < 5; ++r) E[r + 2] = make_shifted(a[r + 2], (mu * d3_bas[r]) % P);

                // Check degree-2 equations: x^2, xy, y^2
                int sx2 = E[0].c2, sxy = 0, sy2 = E[1].c2;
                for (int r = 0; r < 5; ++r) {
                    sx2 = (sx2 + E[r + 2].c2) % P;
                    sxy = (sxy + s[r] * E[r + 2].c2) % P;
                    sy2 = (sy2 + pow_mod[s[r]][2] * E[r + 2].c2) % P;
                }
                if (sx2 != 0 || sxy != 0 || sy2 != 0) continue;
                valid_deg2++;

                // Check degree-1 equations: x, y
                int sx1 = E[0].c1, sy1 = E[1].c1;
                for (int r = 0; r < 5; ++r) {
                    sx1 = (sx1 + E[r + 2].c1) % P;
                    sy1 = (sy1 + s[r] * E[r + 2].c1) % P;
                }
                if (sx1 != 0 || sy1 != 0) continue;
                valid_deg1++;

                // Check degree-0 + 361-point grid (all L=0!)
                int sc0 = 0;
                for (int i = 0; i < 7; ++i) sc0 = (sc0 + E[i].c0) % P;
                if (sc0 != target_c0) continue;

                int vals[7][P];
                for (int i = 0; i < 7; ++i)
                    for (int t = 0; t < P; ++t)
                        vals[i][t] = (E[i].c4*pow_mod[t][4] + E[i].c3*pow_mod[t][3] + E[i].c2*pow_mod[t][2] + E[i].c1*t + E[i].c0) % P;

                bool ok_grid = true;
                for (int x = 0; x < P && ok_grid; ++x)
                for (int y = 0; y < P; ++y) {
                    int sv = vals[0][x] + vals[1][y];
                    for (int r = 0; r < 5; ++r) sv += vals[r + 2][(x + s[r] * y) % P];
                    if (sv != lo && sv != hi) { ok_grid = false; break; }
                }
                if (ok_grid) valid_grid++;
            }
        }
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "k=5 d=14 [5,5,5,5,5,5,5] (len=7) in " << dt << "s: valid_deg4=" << valid_deg4
              << ", valid_deg2=" << valid_deg2 << ", valid_deg1=" << valid_deg1 << ", valid_grid=" << valid_grid << "\n";
    return 0;
}
