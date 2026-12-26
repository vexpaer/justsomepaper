#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using namespace std;

// Standalone verifier for v31 (G2-03 Catch-Up: Unconditional All-N Quadratic Deficit Exclusion
// for the Original a = 1 Game M([1..N], d)):
//
//  - Note on v30: v30 is marked HOLD by dot (N - 6 only gave independent finite nonloss tests for
//                 N = 8..23; 7,471,385 symbolic states gave no all-parameter cert).
//                 We do NOT claim the 7th endpoint is proved.
//  - Credits: Cowgill (4th/5th endpoints); A/67 (d14d5a1c2c6d01d6a5fb6ba3844a3c0244795a1b,
//             1 -> N-5 for N >= 26); Cairn C-154 (Dec 12, long-shift parity draws);
//             external unmerged LTS PR #373874 (whole-turn minimax & H2, external context only).
//
//  Theorem 1 (G_even_pairing_exclusion, UNCONDITIONAL for all m >= 1):
//    Let B = union_{i=1}^m {u_i, v_i} (2m distinct positive ints, u_i < v_i),
//    g_i = v_i - u_i, G = sum g_i, g_min = min g_i, u_min = min u_i.
//    If G <= d <= u_min - G + g_min, then M(B, d) <= 0.
//
//  Corollary 1 (G_3element_window, UNCONDITIONAL for all 1 <= x < y < z):
//    If x + z - y <= d <= y, then M({x, y, z}, d) <= 0.
//
//  Theorem 2 (G_quadratic_deficit_exclusion, UNCONDITIONAL for all N >= 7):
//    With M = floor((N - 1) / 6) and R*(N) = (2M + 1)N - 2M^2 - 4M + 1 = (5/9)T_N - O(N),
//    every deficit d in [T_N - R*(N), T_N] satisfies M([1..N], d) >= 0 unconditionally.
//    (Proof: explicit 1-turn finish leaving B = empty, {ell}, or consecutive block
//    [L..L+2m-1] subset [1..N-1] with 1 <= m <= M and 4m-2 <= L <= N-2m.)

static vector<int> gVals;
static int gK = 0;

struct Key {
    uint32_t mask; int d;
    bool operator==(const Key& o) const { return mask == o.mask && d == o.d; }
};
struct KHash {
    size_t operator()(const Key& k) const {
        return (size_t(k.mask) * 0x9e3779b97f4a7c15ULL) ^ size_t(k.d + 4096);
    }
};
static unordered_map<Key, int, KHash> memo;

int solveExact(uint32_t mask, int d, bool ts) {
    if (mask == 0) return -d;
    int s = 0;
    for (int i = 0; i < gK; ++i) if (mask & (1u << i)) s += gVals[i];
    if (d > 0 && s <= d) return s - d;
    Key k{mask, (d == 0 && ts) ? -1 : d};
    auto it = memo.find(k);
    if (it != memo.end()) return it->second;
    int best = -1000000;
    if (d == 0 && ts) {
        for (int i = 0; i < gK; ++i) {
            if (!(mask & (1u << i))) continue;
            best = max(best, -solveExact(mask ^ (1u << i), gVals[i], true));
        }
    } else {
        for (int i = 0; i < gK; ++i) {
            if (!(mask & (1u << i))) continue;
            int x = gVals[i];
            if (x >= d) best = max(best, -solveExact(mask ^ (1u << i), x - d, true));
            else best = max(best, solveExact(mask ^ (1u << i), d - x, false));
        }
    }
    memo[k] = best;
    return best;
}

int exactM(const vector<int>& S, int d) {
    gVals = S; gK = int(S.size()); memo.clear();
    return solveExact((1u << gK) - 1, d, true);
}

int Rstar(int N) {
    int M = (N - 1) / 6;
    return (2 * M + 1) * N - 2 * M * M - 4 * M + 1;
}

int main() {
    cout << "=== Part 1: Theorem 1 (G_even_pairing_exclusion) Exact Checks ===\n";
    int tot1 = 0, fail1 = 0;
    for (int v = 2; v <= 30; ++v)
        for (int u = 1; u < v; ++u)
            for (int d = 0; d <= u + v + 2; ++d) {
                int val = exactM({u, v}, d);
                bool pred = (d >= u + v) || (d >= v - u && d <= u);
                ++tot1;
                if ((val <= 0) != pred) ++fail1;
            }
    cout << "  m=1 exact iff M({u,v},d)<=0 (1<=u<v<=30): " << (tot1 - fail1) << " / " << tot1
         << " (fails=" << fail1 << ")\n";
    if (fail1) return 1;

    int tot2 = 0, fail2 = 0;
    for (int a4 = 4; a4 <= 18; ++a4)
        for (int a3 = 3; a3 < a4; ++a3)
            for (int a2 = 2; a2 < a3; ++a2)
                for (int a1 = 1; a1 < a2; ++a1) {
                    int g1 = a2 - a1, g2 = a4 - a3, G = g1 + g2, mg = min(g1, g2);
                    int lo = G, hi = a1 - G + mg;
                    for (int d = lo; d <= hi; ++d) {
                        ++tot2;
                        if (exactM({a1, a2, a3, a4}, d) > 0) ++fail2;
                    }
                }
    cout << "  m=2 G<=d<=u_min-G+g_min (1<=a1<a2<a3<a4<=18): " << (tot2 - fail2) << " / " << tot2
         << " (fails=" << fail2 << ")\n";
    if (fail2) return 1;

    int tot3 = 0, fail3 = 0;
    for (int shift : {6, 10, 20})
        for (int g1 = 1; g1 <= 3; ++g1)
            for (int g2 = 1; g2 <= 3; ++g2)
                for (int g3 = 1; g3 <= 3; ++g3) {
                    int a1 = shift, a2 = a1 + g1;
                    int a3 = a2 + 1, a4 = a3 + g2;
                    int a5 = a4 + 1, a6 = a5 + g3;
                    int G = g1 + g2 + g3, mg = min({g1, g2, g3});
                    int lo = G, hi = a1 - G + mg;
                    for (int d = lo; d <= hi; ++d) {
                        ++tot3;
                        if (exactM({a1, a2, a3, a4, a5, a6}, d) > 0) ++fail3;
                    }
                }
    cout << "  m=3 G<=d<=u_min-G+g_min (shifts 6,10,20; gaps 1..3): " << (tot3 - fail3) << " / " << tot3
         << " (fails=" << fail3 << ")\n";
    if (fail3) return 1;

    cout << "\n=== Part 2: Corollary 1 (G_3element_window) Exact Checks ===\n";
    int tot3e = 0, fail3e = 0;
    for (int z = 3; z <= 25; ++z)
        for (int y = 2; y < z; ++y)
            for (int x = 1; x < y; ++x)
                for (int d = x + z - y; d <= y; ++d) {
                    ++tot3e;
                    if (exactM({x, y, z}, d) > 0) ++fail3e;
                }
    cout << "  x+z-y <= d <= y => M({x,y,z},d)<=0 (1<=x<y<z<=25): " << (tot3e - fail3e) << " / " << tot3e
         << " (fails=" << fail3e << ")\n";
    if (fail3e) return 1;

    cout << "\n=== Part 3: Theorem 2 (G_quadratic_deficit_exclusion) Overlap & Exact Checks ===\n";
    int ovFail = 0;
    for (int N = 7; N <= 500; ++N) {
        int curHi = 2 * N - 2;
        int M = (N - 1) / 6;
        for (int m = 1; m <= M; ++m) {
            int Llo = 4 * m - 2, Lhi = N - 2 * m;
            if (Llo > Lhi) { ++ovFail; break; }
            int rLo = 2 * m * (Llo + m);
            int rHi = m * (2 * Lhi + 2 * m - 1) + (Lhi - m + 1);
            // Check overlap with previous and internal L-step overlap and legality (d' < N)
            if (rLo > curHi + 1) { ++ovFail; break; }
            if ((Llo - 2 * m + 1) < (2 * m - 1)) { ++ovFail; break; }
            if ((Lhi - m + 1) >= N) { ++ovFail; break; }
            if (Lhi + 2 * m - 1 >= N) { ++ovFail; break; }
            curHi = max(curHi, rHi);
        }
        if (curHi != Rstar(N)) ++ovFail;
    }
    cout << "  Analytic zero-gap overlap & legality checks (N=7..500): " << (494 - ovFail) << " / 494"
         << " (fails=" << ovFail << ")\n";
    if (ovFail) return 1;

    cout << "  Selected R*(N) / T_N values:\n";
    for (int N : {7, 12, 16, 20, 30, 50, 100, 200, 500}) {
        long long TN = 1LL * N * (N + 1) / 2;
        long long rs = Rstar(N);
        double frac = double(rs) / double(TN);
        double dmin = double(TN - rs) / double(TN);
        cout << "    N=" << N << " (M=" << (N - 1) / 6 << "): R*=" << rs << " / T_N=" << TN
             << " (" << frac << " T_N), excluded d >= " << (TN - rs) << " (" << dmin << " T_N)\n";
    }

    int exTot = 0, exFail = 0;
    for (int N = 7; N <= 12; ++N) {
        vector<int> S; for (int i = 1; i <= N; ++i) S.push_back(i);
        gVals = S; gK = N; memo.clear();
        uint32_t full = (1u << N) - 1;
        int TN = N * (N + 1) / 2;
        int rs = Rstar(N);
        for (int r = 0; r <= rs; ++r) {
            ++exTot;
            if (solveExact(full, TN - r, true) < 0) ++exFail;
        }
    }
    cout << "  Exact game checks M([1..N], T_N - r) >= 0 for ALL r in [0..R*(N)], N=7..12: "
         << (exTot - exFail) << " / " << exTot << " (fails=" << exFail << ")\n";
    if (exFail) return 1;

    cout << "\n=== Part 4: Preserved Status Boundaries & Counterexamples ===\n";
    vector<int> S9, S10;
    for (int i = 1; i <= 9; ++i) S9.push_back(i);
    for (int i = 1; i <= 10; ++i) S10.push_back(i);
    int m6 = exactM({86, 158, 162, 332, 361, 400, 492}, 34);
    int m9 = exactM(S9, 0), m10 = exactM(S10, 0);
    int m0 = exactM({10, 17, 20, 27, 44, 47}, 0);
    int m15 = exactM({2, 3, 10, 11}, 6);
    cout << "  v6 (d=34, L* FALSE): " << m6 << "\n";
    cout << "  Odd-T_N: N=9 -> " << m9 << ", N=10 -> " << m10 << "\n";
    cout << "  S0 (d=0) -> " << m0 << ", v15 (d=6) -> " << m15 << "\n";
    if (m6 != -53 || m9 != -1 || m10 != -1 || m0 != -3 || m15 != 0) return 1;

    cout << "\nOVERALL: ALL_PASS\n";
    cout << "(NOTE: v30 is HOLD; 7th endpoint N-6 is NOT claimed proved. Cowgill 4th/5th & A/67\n";
    cout << " (N>=26, N-5) credited; Cairn C-154 covers long-shift parity draws; external unmerged\n";
    cout << " LTS PR #373874 is external context only. Global (L*) is FALSE per v6; odd-T_N N=9,10\n";
    cout << " give M=-1; original even-T_N conjecture (C) remains OPEN.)\n";
    return 0;
}
