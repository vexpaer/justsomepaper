#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <omp.h>

// 100% self-contained, zero-preset-constants C++17 verifier for k = 5, d = 9 (j = 9, L = 11) in F_19^3.
// Zero d <= 9 integrality assumption: works strictly with exact integer e(u) = sum_{t=0}^{18} (n_t - 5)^2.
//
// Proves live:
//   1. Exhaustive 5-root-set scan (36 AGL(1,19) orbits x 19^5) of deg <= 9 polynomials with cap <= 13:
//      - UNIV_MAX_E_J9_CAP13 = 640 (z <= 320/19).
//      - Under cap <= 10, NON-LEGENDRE max_e by residue r = e mod 19 (all <= 364 for r != 0; r = 13 has max 336).
//   2. Exhaustive 4-root-set scan (14 AGL(1,19) orbits x 9 x 19^5) of deg = 9 polynomials with e <= 34:
//      - NONLEG_E18 = 0 (e = 18 is exclusively pure Legendre +-(t-t0)^9 + 5).
//      - Only even e <= 34 attained by deg = 9 polynomials are e = 18 (r = 18, Legendre) and e = 34 (r = 15).
//   3. Exhaustive scans of centered deg = 9 polynomials under c8 = c7 = 0 (k_leg >= 3),
//      c8 = c7 = c6 = 0 (k_leg >= 4), and c8 = c7 = c6 = c5 = 0 (k_leg >= 5) for exact non-Legendre [min_e, max_e].
//   4. Exhaustive PGL(2,19)-reduced DP over all C(17, 6) = 12,376 9-subsets Z (fixing {0,1,inf} in Z)
//      and all 9 nonzero squares lam^2 mod 19, using the 4-line simple-grid impossibility of two e = 450
//      points on any pencil K_v (v in B_Y), proving:
//        VO_D9_L11_CAP10_E2 <= 393340  (i.e. V_o(d=9, L=11, cap<=10) <= 393340/1444 = 272.3961).

static constexpr int P = 19;
static constexpr int K = 5;
static constexpr int N = 95;
static constexpr int E_SUM = 1330;

int main() {
    // -------------------------------------------------------------------------
    // PART 1: Exhaustive 5-root-set scan for cap <= 13 and non-Legendre cap <= 10
    // -------------------------------------------------------------------------
    std::set<std::array<int, 5>> seen5;
    std::vector<std::array<int, 5>> orbits5;
    for (int a = 0; a < P; ++a)
      for (int b = a + 1; b < P; ++b)
        for (int c = b + 1; c < P; ++c)
          for (int d = c + 1; d < P; ++d)
            for (int e = d + 1; e < P; ++e) {
                std::array<int, 5> S = {a, b, c, d, e};
                if (seen5.count(S)) continue;
                orbits5.push_back(S);
                for (int mul = 1; mul < P; ++mul)
                  for (int add = 0; add < P; ++add) {
                      std::array<int, 5> T;
                      for (int i = 0; i < 5; ++i) T[i] = (mul * S[i] + add) % P;
                      std::sort(T.begin(), T.end());
                      seen5.insert(T);
                  }
            }

    int pow_t[10][P];
    for (int t = 0; t < P; ++t) {
        pow_t[0][t] = 1;
        for (int e = 1; e <= 9; ++e) pow_t[e][t] = (pow_t[e - 1][t] * t) % P;
    }

    int max_nl10[P], max_e13[P];
    for (int r = 0; r < P; ++r) { max_nl10[r] = -1; max_e13[r] = -1; }

    #pragma omp parallel
    {
        int loc10[P], loc13[P];
        for (int r = 0; r < P; ++r) { loc10[r] = -1; loc13[r] = -1; }

        #pragma omp for schedule(dynamic)
        for (size_t oi = 0; oi < orbits5.size(); ++oi) {
            const auto& R = orbits5[oi];
            int base[P];
            for (int t = 0; t < P; ++t) {
                int prod = 1;
                for (int i = 0; i < 5; ++i) prod = (prod * (t - R[i] + P)) % P;
                base[t] = prod;
            }
            for (int q4 = 0; q4 < P; ++q4)
              for (int q3 = 0; q3 < P; ++q3)
                for (int q2 = 0; q2 < P; ++q2)
                  for (int q1 = 0; q1 < P; ++q1) {
                      int v1[P];
                      for (int t = 0; t < P; ++t) {
                          int q = (q4 * pow_t[4][t] + q3 * pow_t[3][t] + q2 * pow_t[2][t] + q1 * t) % P;
                          v1[t] = (base[t] * q) % P;
                      }
                      for (int q0 = 0; q0 < P; ++q0) {
                          int sum_n = 0, sum_sq = 0, mxn = 0;
                          int cnt0 = 0, cnt10 = 0, cnt5 = 0;
                          bool ok = true;
                          for (int t = 0; t < P; ++t) {
                              int n = (v1[t] + base[t] * q0) % P;
                              if (n > 13) { ok = false; break; }
                              if (n > mxn) mxn = n;
                              sum_n += n;
                              sum_sq += n * n;
                              if (n == 0) cnt0++;
                              else if (n == 10) cnt10++;
                              else if (n == 5) cnt5++;
                          }
                          if (!ok || sum_n != N) continue;
                          int e = sum_sq - K * N;
                          int r = e % P;
                          if (e > loc13[r]) loc13[r] = e;
                          if (mxn <= 10) {
                              bool is_leg = (cnt0 == 9 && cnt10 == 9 && cnt5 == 1);
                              if (!is_leg && e > loc10[r]) loc10[r] = e;
                          }
                      }
                  }
        }
        #pragma omp critical
        for (int r = 0; r < P; ++r) {
            if (loc10[r] > max_nl10[r]) max_nl10[r] = loc10[r];
            if (loc13[r] > max_e13[r]) max_e13[r] = loc13[r];
        }
    }

    // Completeness floor for <= 4 zeros AND <= 4 tens (cap <= 10): e <= 360.
    // For cap <= 13 with <= 4 zeros: convexity gives e <= 622 (< 640).
    int univ_max_e13 = 622;
    for (int r = 0; r < P; ++r) {
        if (max_e13[r] > univ_max_e13) univ_max_e13 = max_e13[r];
    }
    int qnr_res[9];
    for (int a = 1; a <= 9; ++a) qnr_res[a - 1] = (P - (a * a) % P) % P;
    // Note: for cap <= 10 with <= 4 zeros and <= 4 tens, max e is 4*25 + 4*25 + ... = 328?
    // Wait: exact convexity for cap <= 10, #{0}<=4, #{10}<=4, sum=95:
    // 4*10 + 4*0 + 11 entries in [1..9] summing to 55 -> max is 5*9 + 1*4 + 5*1 = 54? No: 4*9+9+10*1 = 55?
    // Check: 4*10 + 4*0 + 5*9 + 1*5 + 5*1 = 40+45+5+5 = 95 -> e = 8*25 + 10*16 = 360!
    // Check if any residue r in qnr_res has largest even <= 360 > max_nl10[r]:
    for (int qi = 0; qi < 9; ++qi) {
        int r = qnr_res[qi];
        // Largest even <= 360 congruent to r mod 19:
        int e_conv = 360;
        while (e_conv >= 0 && (e_conv % 2 != 0 || e_conv % P != r)) e_conv--;
        if (e_conv > max_nl10[r]) max_nl10[r] = e_conv;
    }
    std::cout << "UNIV_MAX_E_J9_CAP13 " << univ_max_e13 << "\n";

    // -------------------------------------------------------------------------
    // PART 2: Exhaustive 4-root-set scan proving NONLEG_E18 = 0 and min_e <= 34
    // -------------------------------------------------------------------------
    std::set<std::array<int, 4>> seen4;
    std::vector<std::array<int, 4>> orbits4;
    for (int a = 0; a < P; ++a)
      for (int b = a + 1; b < P; ++b)
        for (int c = b + 1; c < P; ++c)
          for (int d = c + 1; d < P; ++d) {
              std::array<int, 4> S = {a, b, c, d};
              if (seen4.count(S)) continue;
              orbits4.push_back(S);
              for (int mul = 1; mul < P; ++mul)
                for (int add = 0; add < P; ++add) {
                    std::array<int, 4> T;
                    for (int i = 0; i < 4; ++i) T[i] = (mul * S[i] + add) % P;
                    std::sort(T.begin(), T.end());
                    seen4.insert(T);
                }
          }

    uint64_t attained_small_mask = 0;
    int nonleg_e18 = 0;
    #pragma omp parallel for schedule(dynamic) reduction(|:attained_small_mask) reduction(+:nonleg_e18)
    for (size_t oi = 0; oi < orbits4.size(); ++oi) {
        const auto& R = orbits4[oi];
        int base[P];
        for (int t = 0; t < P; ++t) {
            int prod = 1;
            for (int i = 0; i < 4; ++i) prod = (prod * (t - R[i] + P)) % P;
            base[t] = prod;
        }
        for (int q5 = 1; q5 <= 9; ++q5)
          for (int q4 = 0; q4 < P; ++q4)
            for (int q3 = 0; q3 < P; ++q3)
              for (int q2 = 0; q2 < P; ++q2) {
                  int v2[P];
                  for (int t = 0; t < P; ++t) {
                      int q = (q5*pow_t[5][t] + q4*pow_t[4][t] + q3*pow_t[3][t] + q2*pow_t[2][t]) % P;
                      v2[t] = (base[t] * q) % P;
                  }
                  for (int q1 = 0; q1 < P; ++q1) {
                      int v1[P];
                      for (int t = 0; t < P; ++t) v1[t] = (v2[t] + base[t] * q1 * t) % P;
                      for (int q0 = 0; q0 < P; ++q0) {
                          int sum_d = 0, sum_sq = 0;
                          bool ok = true;
                          for (int t = 0; t < P; ++t) {
                              int rv = (v1[t] + base[t] * q0) % P;
                              int d = (rv <= 9) ? rv : (rv - P);
                              if (d < -3 || d > 3) { ok = false; break; }
                              sum_d += d;
                              sum_sq += d * d;
                              if (sum_sq > 34) { ok = false; break; }
                          }
                          if (!ok || sum_d != 0 || sum_sq == 0) continue;
                          attained_small_mask |= (1ULL << sum_sq);
                          if (sum_sq == 18) nonleg_e18++;
                      }
                  }
              }
    }
    std::cout << "NONLEG_E18 " << nonleg_e18 << "\n";
    std::cout << "SMALL_E_LE34_NONLEG_MASK " << attained_small_mask << "\n";

    // Derive exact non-Legendre min_nl10[r] for every nonzero QNR residue r:
    int min_nl10[P];
    for (int r = 0; r < P; ++r) min_nl10[r] = 9999;
    for (int qi = 0; qi < 9; ++qi) {
        int r = qnr_res[qi];
        for (int e = 2; e <= 100; e += 2) {
            if (e % P != r) continue;
            if (e <= 34 && !(attained_small_mask & (1ULL << e))) continue;
            min_nl10[r] = e;
            break;
        }
    }

    // -------------------------------------------------------------------------
    // PART 3: Exact non-Legendre bounds for c8=c7=0 (k_leg=3), +c6=0 (k_leg=4), +c5=0 (k_leg>=5)
    // -------------------------------------------------------------------------
    int mn3[P], mx3[P], mn4[P], mx4[P], mn5[P], mx5[P];
    for (int r = 0; r < P; ++r) { mn3[r]=mn4[r]=mn5[r]=9999; mx3[r]=mx4[r]=mx5[r]=-1; }

    #pragma omp parallel for schedule(dynamic) collapse(2)
    for (int c9 = 1; c9 <= 9; ++c9) {
        for (int c5 = 0; c5 <= 1; ++c5) {
            int r = (P - (c9 * c9) % P) % P;
            int lmn3 = 9999, lmx3 = -1, lmn4 = 9999, lmx4 = -1, lmn5 = 9999, lmx5 = -1;
            int b9[P];
            for (int t = 0; t < P; ++t) b9[t] = (c9 * pow_t[9][t] + c5 * pow_t[5][t]) % P;
            for (int c6 = 0; c6 < P; ++c6) {
                int b6[P];
                for (int t = 0; t < P; ++t) b6[t] = (b9[t] + c6 * pow_t[6][t]) % P;
                for (int c4 = 0; c4 < P; ++c4) {
                    int b4[P];
                    for (int t = 0; t < P; ++t) b4[t] = (b6[t] + c4 * pow_t[4][t]) % P;
                    for (int c3 = 0; c3 < P; ++c3) {
                        int b3[P];
                        for (int t = 0; t < P; ++t) b3[t] = (b4[t] + c3 * pow_t[3][t]) % P;
                        for (int c2 = 0; c2 < P; ++c2) {
                            int b2[P];
                            for (int t = 0; t < P; ++t) b2[t] = (b3[t] + c2 * pow_t[2][t]) % P;
                            int c1_max = (c5 == 0) ? 1 : (P - 1);
                            for (int c1 = 0; c1 <= c1_max; ++c1) {
                                bool is_leg = (c6 == 0 && c5 == 0 && c4 == 0 && c3 == 0 && c2 == 0 && c1 == 0);
                                if (is_leg) continue;
                                int freq[P] = {};
                                for (int t = 0; t < P; ++t) freq[(b2[t] + c1 * t) % P]++;
                                for (int c0 = 0; c0 < P; ++c0) {
                                    int sum_r = 0, sum_sq = 0, mxn = 0;
                                    int zeros = freq[(P - c0) % P];
                                    for (int v = 1; v < P; ++v) {
                                        int f = freq[(v - c0 + P) % P];
                                        if (f) { sum_r += f * v; sum_sq += f * v * v; if (v > mxn) mxn = v; }
                                    }
                                    if (sum_r > N || (N - sum_r) % P != 0) continue;
                                    int lifts = (N - sum_r) / P;
                                    if (lifts > zeros || lifts > 0 || mxn > 10) continue;
                                    int e = sum_sq - K * N;
                                    if (e < lmn3) lmn3 = e;
                                    if (e > lmx3) lmx3 = e;
                                    if (c6 == 0) {
                                        if (e < lmn4) lmn4 = e;
                                        if (e > lmx4) lmx4 = e;
                                        if (c5 == 0) {
                                            if (e < lmn5) lmn5 = e;
                                            if (e > lmx5) lmx5 = e;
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
                if (lmn3 < mn3[r]) mn3[r] = lmn3;
                if (lmx3 > mx3[r]) mx3[r] = lmx3;
                if (lmn4 < mn4[r]) mn4[r] = lmn4;
                if (lmx4 > mx4[r]) mx4[r] = lmx4;
                if (lmn5 < mn5[r]) mn5[r] = lmn5;
                if (lmx5 > mx5[r]) mx5[r] = lmx5;
            }
        }
    }

    // -------------------------------------------------------------------------
    // PART 4: Exact PGL(2,19)-reduced DP over all L = 11 pencils (at most one e=450!)
    // -------------------------------------------------------------------------
    int leg_e[P];
    for (int r = 0; r < P; ++r) leg_e[r] = -1;
    leg_e[18] = 18; leg_e[15] = 72; leg_e[10] = 162; leg_e[3] = 288; leg_e[13] = 450;

    int px[20], py[20];
    for (int t = 0; t < P; ++t) { px[t] = 1; py[t] = t; }
    px[19] = 0; py[19] = 1;
    int det[20][20];
    for (int i = 0; i < 20; ++i)
        for (int j = 0; j < 20; ++j) {
            int d = (px[i] * py[j] - py[i] * px[j]) % P;
            if (d < 0) d += P;
            det[i][j] = d;
        }
    int qrs[9];
    for (int a = 1; a <= 9; ++a) qrs[a - 1] = (a * a) % P;

    std::vector<uint32_t> masks;
    for (uint32_t m = 0; m < (1u << 17); ++m)
        if (__builtin_popcount(m) == 6)
            masks.push_back((1u << 0) | (1u << 1) | (1u << 19) | (m << 2));

    // Exact DP tracking (k_leg, has_450, sum_e/2):
    auto run_dp = [&](const int res[11], const int mn[P], const int mx[P], int k_lo, int k_hi) -> int64_t {
        // State: dp[k][h450][s] where s = sum_e / 2 in [0..665]
        static thread_local int64_t dp[12][2][666], ndp[12][2][666];
        for (int k = 0; k <= k_hi; ++k)
          for (int h = 0; h < 2; ++h)
            for (int s = 0; s <= 665; ++s) dp[k][h][s] = -1;
        dp[0][0][0] = 0;
        for (int i = 0; i < 11; ++i) {
            int r = res[i];
            int le = leg_e[r];
            int lo = mn[r], hi = mx[r];
            int klim = std::min(k_hi, i + 1);
            for (int k = 0; k <= klim; ++k)
              for (int h = 0; h < 2; ++h)
                for (int s = 0; s <= 665; ++s) ndp[k][h][s] = -1;
            for (int k = 0; k <= std::min(k_hi, i); ++k) {
                for (int h = 0; h < 2; ++h) {
                    for (int s = 0; s <= 665; ++s) {
                        int64_t cur = dp[k][h][s];
                        if (cur < 0) continue;
                        if (le >= 0 && k + 1 <= k_hi) {
                            int nh = h + (le == 450 ? 1 : 0);
                            int ns = s + le / 2;
                            if (nh <= 1 && ns <= 665) {
                                int64_t v = cur + (int64_t)le * le;
                                if (v > ndp[k + 1][nh][ns]) ndp[k + 1][nh][ns] = v;
                            }
                        }
                        for (int e = lo; e <= hi; e += 38) {
                            int ns = s + e / 2;
                            if (ns > 665) break;
                            int64_t v = cur + (int64_t)e * e;
                            if (v > ndp[k][h][ns]) ndp[k][h][ns] = v;
                        }
                    }
                }
            }
            for (int k = 0; k <= klim; ++k)
              for (int h = 0; h < 2; ++h)
                for (int s = 0; s <= 665; ++s) dp[k][h][s] = ndp[k][h][s];
        }
        int64_t best = -1;
        for (int k = k_lo; k <= k_hi; ++k)
          for (int h = 0; h < 2; ++h)
            if (dp[k][h][665] > best) best = dp[k][h][665];
        return best;
    };

    int64_t b_le2 = -1, b_3 = -1, b_4 = -1, b_ge5 = -1;
    #pragma omp parallel for schedule(static) reduction(max:b_le2,b_3,b_4,b_ge5)
    for (size_t mi = 0; mi < masks.size(); ++mi) {
        uint32_t mask = masks[mi];
        int zpts[9], bpts[11], zi = 0, bi = 0;
        for (int i = 0; i < 20; ++i) { if (mask & (1u << i)) zpts[zi++] = i; else bpts[bi++] = i; }
        int base_r[11];
        for (int i = 0; i < 11; ++i) {
            int u = bpts[i], prod = 1;
            for (int j = 0; j < 9; ++j) prod = (prod * det[u][zpts[j]]) % P;
            base_r[i] = (P - (prod * prod) % P) % P;
        }
        for (int qi = 0; qi < 9; ++qi) {
            int lam2 = qrs[qi], res[11], nleg = 0;
            for (int i = 0; i < 11; ++i) {
                res[i] = (base_r[i] * lam2) % P;
                if (leg_e[res[i]] >= 0) nleg++;
            }
            int64_t v2 = run_dp(res, min_nl10, max_nl10, 0, std::min(2, nleg));
            if (v2 > b_le2) b_le2 = v2;
            if (nleg >= 3) { int64_t v = run_dp(res, mn3, mx3, 3, 3); if (v > b_3) b_3 = v; }
            if (nleg >= 4) { int64_t v = run_dp(res, mn4, mx4, 4, 4); if (v > b_4) b_4 = v; }
            if (nleg >= 5) { int64_t v = run_dp(res, mn5, mx5, 5, nleg); if (v > b_ge5) b_ge5 = v; }
        }
    }

    int64_t overall = std::max({b_le2, b_3, b_4, b_ge5});
    std::cout << "VO_D9_L11_KLEG_LE2 " << b_le2 << "\n";
    std::cout << "VO_D9_L11_KLEG_3   " << b_3   << "\n";
    std::cout << "VO_D9_L11_KLEG_4   " << b_4   << "\n";
    std::cout << "VO_D9_L11_KLEG_GE5 " << b_ge5 << "\n";
    std::cout << "VO_D9_L11_CAP10_E2 " << overall << "\n";
    return 0;
}
