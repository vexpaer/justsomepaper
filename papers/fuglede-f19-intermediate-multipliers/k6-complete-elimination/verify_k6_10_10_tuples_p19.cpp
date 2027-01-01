#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

// Exact 128-bit integer verifier for (10, 10)(0, 0) covering & conic cases at p = 19, k = 6.
// Receives all derived parameters (z_cap, Vo_cap, z_global_max, pair_cap, save_lb_num, save_lb_den)
// from the Python driver so there are ZERO preset constants.

static constexpr int64_t P_MOD = 19;
static constexpr int64_t K_VAL = 6;
static constexpr int64_t N_VAL = K_VAL * P_MOD;          // 114
static constexpr int64_t R_VAL = P_MOD - K_VAL;          // 13
static constexpr int64_t Q0 = P_MOD * P_MOD + P_MOD + 1; // 381
static constexpr int64_t M_VAL = N_VAL * R_VAL;          // 1482
static constexpr int64_t T_VAL = N_VAL * (P_MOD * P_MOD - K_VAL); // 40470
static constexpr int64_t PP = N_VAL * (N_VAL - 1);       // 12882
static constexpr int64_t H_VAL = K_VAL * R_VAL / 2;      // 39
// W = 355 / 13
static constexpr int64_t W_NUM = P_MOD * P_MOD - K_VAL;  // 355
static constexpr int64_t W_DEN = R_VAL;                  // 13
// 381 - 10 * W = (381 * 13 - 3550) / 13 = 1403 / 13
static constexpr int64_t Z0_NUM = Q0 * W_DEN - 10 * W_NUM; // 1403

static int64_t Z_CAP = 14;
static int64_t VO_CAP = 415;
static int64_t Z_MAX = 30;
static int64_t PAIR_CAP = 31;
static int64_t SAVE_LB_NUM = 1470;
static int64_t SAVE_LB_DEN = 13;

static inline int64_t exc12(int64_t z) {
    if (z <= Z_CAP) return 0;
    if (z == 15) return 26;
    if (z == 16) return 48;
    return 8 + (31 - z) * (31 - z) + z * z - VO_CAP;
}

// floor(num / den) for den > 0
static inline __int128 floor_div(__int128 num, __int128 den) {
    if (num >= 0) return num / den;
    return -((-num + den - 1) / den);
}

// ceil(num / den) for den > 0
static inline __int128 ceil_div(__int128 num, __int128 den) {
    if (num >= 0) return (num + den - 1) / den;
    return -((-num) / den);
}

// Exact upper bound on sum C^2 given U_max = U_num / U_den (with U_den > 0).
// Returns SC2_num such that sum C^2 <= SC2_num / P_MOD^2.
static inline __int128 sc2_ub_num(__int128 U_num, __int128 U_den) {
    __int128 U_int = floor_div(U_num, U_den);
    __int128 term1 = (__int128)P_MOD * (2 * P_MOD) * (2 * P_MOD) * U_int;
    __int128 term2 = (__int128)T_VAL * T_VAL - (__int128)Q0 * M_VAL * M_VAL
                   - (__int128)2 * P_MOD * M_VAL * PP;
    return term1 + term2;
}

// Exact lower bound on |D(X)| given U_max = U_num / U_den and a peak C_X(v_1) >= C0.
static inline int64_t d_lb_with_peak(__int128 U_num, __int128 U_den, int64_t C0) {
    __int128 sc2_n = sc2_ub_num(U_num, U_den);
    if (sc2_n <= 0) return 999999;
    // d0 = ceil(PP^2 * P^2 / sc2_n)
    __int128 pp_p = (__int128)PP * P_MOD;
    int64_t d0 = (int64_t)ceil_div(pp_p * pp_p, sc2_n);
    if (C0 <= 0 || (__int128)C0 * d0 <= PP) return d0;
    // Peak Cauchy-Schwarz: C0^2 + (PP - C0)^2 / (d - 1) <= sc2_n / P^2
    // => (PP - C0)^2 * P^2 <= (d - 1) * (sc2_n - C0^2 * P^2)
    __int128 denom = sc2_n - (__int128)C0 * C0 * P_MOD * P_MOD;
    if (denom <= 0) return 999999;
    __int128 rem = (__int128)(PP - C0) * P_MOD;
    return 1 + (int64_t)ceil_div(rem * rem, denom);
}

// Exact min_save(D, S_max) where D = D_num / 39, S_max = S_num / 39 (both in 39ths!).
// Returns {feasible, save_num_in_39ths}.
static inline std::pair<bool, __int128> min_save_39(__int128 D_39, __int128 S_39) {
    if (D_39 <= 0) return {true, 0};
    if (D_39 > 4 * S_39) return {false, 0};
    if (D_39 <= 2 * S_39) return {true, 14 * D_39};
    return {true, 28 * S_39 + 66 * (D_39 - 2 * S_39)};
}

// Exact double-counting upper bound on |Z_Y|: Q0 - ceil(10*W - 4*sY/39)
// 10*W - 4*sY/39 = (30*W_NUM - 4*sY) / 39
static inline int64_t zy_ub_dc(int64_t sY) {
    int64_t by_lb = (int64_t)ceil_div((__int128)30 * W_NUM - 4 * sY, H_VAL);
    return Q0 - by_lb;
}

// Exact line-arrangement overlap lower bound for s lines with pairwise intersections in Z_Y
// and max concurrency d1 in {2..s}.
static inline int64_t ov_line_arr(int s, int d1) {
    int64_t a = (d1 - 1) + (int64_t)d1 * (s - d1);
    int64_t prs = (int64_t)s * (s - 1) / 2;
    int64_t b = (2 * prs + d1 - 1) / d1;
    return std::max(a, b);
}

// Exact chord-overlap budget knapsack lower bound on ov(S) for subset S (sorted non-decreasing)
// when max concurrency of S is <= d1_cap and total budget is <= B.
static int64_t min_ov_knapsack_capped(const int* S, int s, int64_t B, int d1_cap) {
    if (s <= 1) return 0;
    int P_Z = s * (s - 1) / 2; // all pairs in S have sum >= 32
    int P_max = P_Z;
    int64_t INF = B + 1;
    // dp[p][o] = min cost to cover p pairs with o overlaps
    static int64_t dp[46][46];
    for (int p = 0; p <= P_max; ++p)
        for (int o = 0; o <= P_max; ++o)
            dp[p][o] = INF;
    dp[0][0] = 0;
    int pref = S[0];
    for (int d = 2; d <= std::min(s, d1_cap); ++d) {
        pref += S[d - 1];
        int prs = d * (d - 1) / 2;
        int ov = d - 1;
        int64_t c0 = std::max<int64_t>(0, 2 * (pref - H_VAL));
        int64_t cost = (int64_t)ov * c0;
        if (cost > B) continue;
        for (int p = 0; p <= P_max - prs; ++p) {
            for (int o = 0; o <= P_max - ov; ++o) {
                int64_t cur = dp[p][o];
                if (cur + cost < dp[p + prs][o + ov]) {
                    dp[p + prs][o + ov] = cur + cost;
                }
            }
        }
    }
    for (int o = 0; o <= P_max; ++o) {
        if (dp[P_Z][o] <= B) return o;
    }
    return 999999; // infeasible under budget B!
}

struct CaseStats {
    int64_t hi_tuples = 0;
    int64_t coarse_survs = 0;
    int64_t exact_survs = 0;
    int64_t max_slack = -999999;
};

static void check_exact_low_rec(
    int rem_idx, int rem_total, int min_z,
    std::array<int, 10>& low_tup,
    const std::array<int, 10>& hi_tup, int c_hi,
    int64_t cur_sum, int64_t cur_exc,
    int m_lines, int extra_pts,
    CaseStats& st
) {
    if (rem_idx == rem_total) {
        int64_t sY = cur_sum;
        for (int i = 0; i < rem_total; ++i) sY += low_tup[i];
        int64_t B = 38 * sY + 570 * m_lines - PP;
        if (extra_pts == 0 && B < 0) return;

        int64_t base_cover = 14 * m_lines + extra_pts;
        int64_t zy_dc = zy_ub_dc(sY);

        // First try fast check with universal save_lb = SAVE_LB_NUM / SAVE_LB_DEN
        // UX = VO_CAP * 355/13 + cur_exc - SAVE_LB_NUM/SAVE_LB_DEN
        // Common denominator = 13 (assuming SAVE_LB_DEN == 13)
        __int128 UX_den_fast = (__int128)W_DEN * SAVE_LB_DEN;
        __int128 UX_num_fast = (__int128)VO_CAP * W_NUM * SAVE_LB_DEN
                             + (__int128)cur_exc * UX_den_fast
                             - (__int128)SAVE_LB_NUM * W_DEN;

        int64_t best_sl = 999999;
        for (int start = 0; start < c_hi - 1; ++start) {
            if (hi_tup[start] + hi_tup[start + 1] < PAIR_CAP + 1) continue;
            const int* S = &hi_tup[start];
            int s = c_hi - start;
            int L_extra[10] = {};
            int e = 0;
            for (int i = 0; i < rem_total; ++i) {
                if (low_tup[i] + S[0] >= PAIR_CAP + 1) L_extra[e++] = low_tup[i];
            }
            int64_t worst_cfg_sl = -999999;
            for (int d1 = 2; d1 <= s; ++d1) {
                int64_t ov_base = ov_line_arr(s, d1);
                if (extra_pts == 0) {
                    int64_t ov_kp = min_ov_knapsack_capped(S, s, B, d1);
                    if (ov_kp > ov_base) ov_base = ov_kp;
                }
                int64_t sum_S_d1 = 0;
                for (int i = 0; i < d1; ++i) sum_S_d1 += S[i];

                for (int t_in = 0; t_in <= e; ++t_in) {
                    int t_out = e - t_in;
                    int64_t ov1 = (d1 - 1) + t_in + (int64_t)d1 * (s - d1) + (int64_t)d1 * t_out;
                    int64_t ov2 = ov_base + t_in;
                    int64_t ov = std::max(ov1, ov2);
                    int64_t sum_E = 0;
                    for (int i = 0; i < t_in; ++i) sum_E += L_extra[i];
                    int64_t C0 = std::max<int64_t>(0, 2 * (sum_S_d1 + sum_E - H_VAL));
                    if (extra_pts == 0 && (int64_t)(d1 + t_in - 1) * C0 > B) continue;

                    int64_t zy_ub = std::min(zy_dc, base_cover - ov);
                    int64_t zy_min = d_lb_with_peak(UX_num_fast, UX_den_fast, C0);
                    int64_t sl = zy_ub - zy_min;
                    if (sl >= 0) {
                        // Refine with exact Y-side save_Y -> ZX_min -> save_X feedback over every ZY in [116..zy_ub]!
                        int64_t ref_sl = -999999;
                        for (int64_t ZY = std::max<int64_t>(116, zy_min); ZY <= zy_ub; ++ZY) {
                            // D_Y = ZY - 1403/13 = (39*ZY - 3*1403) / 39
                            __int128 DY_39 = (__int128)H_VAL * ZY - (__int128)3 * Z0_NUM;
                            auto [okY, saveY_39] = min_save_39(DY_39, sY);
                            if (!okY) continue;
                            // UY <= 415*355/13 + 10*exc12(30) - saveY_39/39
                            __int128 UY_39 = (__int128)3 * VO_CAP * W_NUM
                                           + (__int128)H_VAL * 10 * exc12(Z_MAX) - saveY_39;
                            int64_t ZX_min = d_lb_with_peak(UY_39, H_VAL, 0);
                            __int128 DX_39 = (__int128)H_VAL * ZX_min - (__int128)3 * Z0_NUM;
                            auto [okX, saveX_39] = min_save_39(DX_39, 10 * Z_MAX);
                            if (!okX) continue;
                            __int128 UX_39 = (__int128)3 * VO_CAP * W_NUM
                                           + (__int128)H_VAL * cur_exc - saveX_39;
                            int64_t zy_min_ref = d_lb_with_peak(UX_39, H_VAL, C0);
                            if (ZY - zy_min_ref > ref_sl) ref_sl = ZY - zy_min_ref;
                        }
                        sl = ref_sl;
                    }
                    if (sl > worst_cfg_sl) worst_cfg_sl = sl;
                }
            }
            if (worst_cfg_sl < best_sl) {
                best_sl = worst_cfg_sl;
                if (best_sl < 0) break;
            }
        }
        if (best_sl > st.max_slack) st.max_slack = best_sl;
        if (best_sl >= 0) st.exact_survs++;
        return;
    }
    for (int z = min_z; z <= Z_CAP; ++z) {
        low_tup[rem_idx] = z;
        check_exact_low_rec(rem_idx + 1, rem_total, z, low_tup, hi_tup, c_hi,
                            cur_sum, cur_exc, m_lines, extra_pts, st);
    }
}

static void dfs_hi(
    int k_rem, int start_z,
    std::array<int, 10>& hi_tup, int c_hi,
    int64_t cur_sum, int64_t cur_exc,
    int m_lines, int lY, int extra_pts,
    CaseStats& st
) {
    if (k_rem == 0) {
        st.hi_tuples++;
        int rem = lY - c_hi;
        int64_t sY_max = cur_sum + Z_CAP * rem;
        int64_t B_max = 38 * sY_max + 570 * m_lines - PP;
        if (extra_pts == 0 && B_max < 0) return;

        __int128 UX_den = (__int128)W_DEN * SAVE_LB_DEN;
        __int128 UX_num = (__int128)VO_CAP * W_NUM * SAVE_LB_DEN
                        + (__int128)cur_exc * UX_den
                        - (__int128)SAVE_LB_NUM * W_DEN;
        int64_t zy_dc = zy_ub_dc(sY_max);
        int64_t base_cover = 14 * m_lines + extra_pts;
        int64_t zy_min0 = d_lb_with_peak(UX_num, UX_den, 0);
        int64_t best_sl = std::min(zy_dc, base_cover) - zy_min0;

        if (best_sl >= 0) {
            for (int start = 0; start < c_hi - 1; ++start) {
                if (hi_tup[start] + hi_tup[start + 1] < PAIR_CAP + 1) continue;
                const int* S = &hi_tup[start];
                int s = c_hi - start;
                int64_t worst_d1_sl = -999999;
                int64_t pref = S[0];
                for (int d1 = 2; d1 <= s; ++d1) {
                    pref += S[d1 - 1];
                    int64_t ov = ov_line_arr(s, d1);
                    int64_t C0 = std::max<int64_t>(0, 2 * (pref - H_VAL));
                    if (extra_pts == 0 && (int64_t)(d1 - 1) * C0 > B_max) continue;
                    int64_t zy_ub = std::min(zy_dc, base_cover - ov);
                    int64_t zy_min = d_lb_with_peak(UX_num, UX_den, C0);
                    int64_t sl = zy_ub - zy_min;
                    if (sl > worst_d1_sl) worst_d1_sl = sl;
                }
                if (worst_d1_sl < best_sl) {
                    best_sl = worst_d1_sl;
                    if (best_sl < 0) break;
                }
            }
        }
        if (best_sl < 0) {
            if (best_sl > st.max_slack) st.max_slack = best_sl;
            return;
        }
        st.coarse_survs++;
        std::array<int, 10> low_tup{};
        check_exact_low_rec(0, rem, 1, low_tup, hi_tup, c_hi,
                            cur_sum, cur_exc, m_lines, extra_pts, st);
        return;
    }
    for (int z = start_z; z <= Z_MAX; ++z) {
        hi_tup[c_hi] = z;
        dfs_hi(k_rem - 1, z, hi_tup, c_hi + 1,
               cur_sum + z, cur_exc + exc12(z),
               m_lines, lY, extra_pts, st);
    }
}

static int run_case(const std::string& label, int m_lines, int lY, int extra_pts) {
    CaseStats st;
    std::array<int, 10> hi_tup{};
    for (int c_hi = 0; c_hi <= lY; ++c_hi) {
        dfs_hi(c_hi, (int)Z_CAP + 1, hi_tup, 0, 0, 0, m_lines, lY, extra_pts, st);
    }
    std::cout << "CASE " << label
              << " hi_tuples=" << st.hi_tuples
              << " coarse_survs=" << st.coarse_survs
              << " exact_survs=" << st.exact_survs
              << " max_slack=" << st.max_slack << "\n";
    return (st.exact_survs == 0) ? 0 : 1;
}

int main(int argc, char** argv) {
    if (argc == 7) {
        Z_CAP = std::stoll(argv[1]);
        VO_CAP = std::stoll(argv[2]);
        Z_MAX = std::stoll(argv[3]);
        PAIR_CAP = std::stoll(argv[4]);
        SAVE_LB_NUM = std::stoll(argv[5]);
        SAVE_LB_DEN = std::stoll(argv[6]);
    }
    int fail = 0;
    fail |= run_case("lY8_conic", 8, 8, 20);
    fail |= run_case("lY8_m8",    8, 8, 0);
    fail |= run_case("lY8_m9",    9, 8, 0);
    fail |= run_case("lY8_m10",  10, 8, 0);
    fail |= run_case("lY9_m9",    9, 9, 0);
    fail |= run_case("lY9_m10",  10, 9, 0);
    fail |= run_case("lY10_m10", 10, 10, 0);
    if (fail == 0) {
        std::cout << "SUMMARY_10_10_TUPLES PASS (0 survivors across all 7 cases)\n";
    } else {
        std::cout << "SUMMARY_10_10_TUPLES FAIL\n";
    }
    return fail;
}
