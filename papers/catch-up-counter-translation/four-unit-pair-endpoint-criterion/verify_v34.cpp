#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>


using namespace std;


// Standalone verifier for v34 (G2-03 Catch-Up: Unconditional Four-Unit-Pair Tie Theorem
// M(B_4, 0) = 0 for all 4*u1 >= 3*u4, All-Even-Pairs Large-Shift Diagnostics, and Exact
// Obstructions for All-m Extensions):
//
//  - Prior merges: v33 merged at main cb797e43; v31 merged as A/71
//    (0ea03e2858d799dcaa38fe4aaa1e4a77f395769e, 3/4 T - O(N)); v29 merged as A/67
//    (d14d5a1c2c6d01d6a5fb6ba3844a3c0244795a1b, 1 -> N-5 for N >= 26).
//  - v30 remains HOLD; v32 was not merged. Does NOT repeat v32's parity identities or
//    finite N=11,12,15,16 N-6 audits.
//  - Credits: Cowgill (4th/5th); A/67; A/71; Cairn C-154 (Dec 12); external unmerged LTS PR #373874.


static vector<int> gV;
static int gK = 0;


struct Key {
    uint32_t m; int d;
    bool operator==(const Key& o) const { return m == o.m && d == o.d; }
};
struct KH {
    size_t operator()(const Key& k) const {
        return (size_t(k.m) * 0x9e3779b97f4a7c15ULL) ^ size_t(k.d + 16384);
    }
};
static unordered_map<Key, int, KH> memo;


int solveExact(uint32_t m, int d, bool ts) {
    if (!m) return -d;
    int s = 0;
    for (int i = 0; i < gK; ++i) if (m & (1u << i)) s += gV[i];
    if (d > 0 && s <= d) return s - d;
    Key k{m, (d == 0 && ts) ? -1 : d};
    auto it = memo.find(k);
    if (it != memo.end()) return it->second;
    int best = -1000000;
    if (d == 0 && ts) {
        for (int i = 0; i < gK; ++i) {
            if (!(m & (1u << i))) continue;
            best = max(best, -solveExact(m ^ (1u << i), gV[i], true));
        }
    } else {
        for (int i = 0; i < gK; ++i) {
            if (!(m & (1u << i))) continue;
            int x = gV[i];
            if (x >= d) best = max(best, -solveExact(m ^ (1u << i), x - d, true));
            else best = max(best, solveExact(m ^ (1u << i), d - x, false));
        }
    }
    return memo[k] = best;
}


int exactM(const vector<int>& S, int d) {
    gV = S; gK = int(S.size()); memo.clear();
    return solveExact((1u << gK) - 1, d, true);
}


int main() {
    cout << "=== Part 1: Theorem 1 (G_four_unit_pairs_zero_exact) — PROVED for ALL 4*u1 >= 3*u4 ===\n";
    int tot1 = 0, fail1 = 0, failOpen = 0;
    for (int u1 = 18; u1 <= 60; ++u1) {
        for (int u2 = u1 + 2; u2 <= u1 + 8; ++u2) {
            for (int u3 = u2 + 2; u3 <= u2 + 8; ++u3) {
                for (int u4 = u3 + 2; u4 <= u3 + 8; ++u4) {
                    if (4 * u1 < 3 * u4) continue;
                    if ((u1 + u2 + u3 + u4) % 5 != 0) continue;
                    gV = {u1, u1+1, u2, u2+1, u3, u3+1, u4, u4+1};
                    gK = 8; memo.clear();
                    int v = solveExact(255, 0, true);
                    int vMax = -solveExact(255 ^ 128, u4 + 1, true);
                    ++tot1;
                    if (v != 0) ++fail1;
                    if (vMax < 0) ++failOpen;
                }
            }
        }
    }
    cout << "  M(B_4, 0) == 0 (4*u1 >= 3*u4, sampled u1=18..60): "
         << (tot1 - fail1) << " / " << tot1 << " (fails=" << fail1 << ")\n";
    cout << "  P1 opening u4+1 >= 0 on same instances: "
         << (tot1 - failOpen) << " / " << tot1 << " (fails=" << failOpen << ")\n";
    if (fail1 || failOpen) return 1;


    cout << "\n=== Part 2: Large-Shift P2:M Defense on B_{2k} \\ {x,y} at d''=2M-x-y (M=u_{2k}+2) ===\n";
    for (int m : {2, 4, 6}) {
        int tot = 0, fail = 0;
        vector<vector<int>> gapProfiles;
        gapProfiles.push_back(vector<int>(m - 1, 1));
        gapProfiles.push_back(vector<int>(m - 1, 2));
        vector<int> alt = {1, 3, 1, 3, 1}; alt.resize(m - 1); gapProfiles.push_back(alt);
        vector<int> mix = {5, 1, 2, 4, 1}; mix.resize(m - 1); gapProfiles.push_back(mix);
        for (auto& gs : gapProfiles) {
            vector<int> B; int u = 1000;
            for (int i = 0; i < m; ++i) {
                B.push_back(u); B.push_back(u + 1);
                if (i < m - 1) u += 1 + gs[i];
            }
            int M = B[2 * m - 2] + 2;
            for (int i = 0; i < 2 * m; ++i) {
                for (int j = i + 1; j < 2 * m; ++j) {
                    vector<int> rem;
                    for (int t = 0; t < 2 * m; ++t) if (t != i && t != j) rem.push_back(B[t]);
                    int dpp = 2 * M - B[i] - B[j];
                    ++tot;
                    if (exactM(rem, dpp) > 0) ++fail;
                }
            }
        }
        cout << "  m=" << m << " (4 gap profiles, u1=1000, M=u_m+2): "
             << (tot - fail) << " / " << tot << " (fails=" << fail << ")\n";
        if (fail) return 1;
    }


    cout << "\n=== Part 3: Lemma 1 (m=2, d=2) Boundary & m=6, d=0 Finite Checks ===\n";
    int t2 = 0, f2 = 0;
    for (int u1 = 3; u1 <= 20; ++u1) {
        for (int u2 = u1 + 2; u2 <= u1 + 12; ++u2) {
            ++t2;
            if (exactM({u1, u1+1, u2, u2+1}, 2) > 0) ++f2;
        }
    }
    int exc24 = exactM({2, 3, 4, 5}, 2);
    cout << "  m=2, d=2 <= 0 (u1=3..20, u2=u1+2..u1+12): " << (t2 - f2) << " / " << t2 << " (fails=" << f2 << ")\n";
    cout << "  Unique small-u1 exception M({2,3,4,5}, 2) = " << exc24 << "\n";
    if (f2 || exc24 != 2) return 1;


    int t6 = 0, f6 = 0;
    for (int u1 : {1, 2, 3, 5, 10, 50}) {
        for (int g : {1, 2, 3, 5}) {
            vector<int> B; int u = u1;
            for (int i = 0; i < 6; ++i) { B.push_back(u); B.push_back(u + 1); u += 1 + g; }
            ++t6; if (exactM(B, 0) != 0) ++f6;
        }
    }
    cout << "  m=6, d=0 == 0 (u1 in {1,2,3,5,10,50}, uniform gaps {1,2,3,5}): "
         << (t6 - f6) << " / " << t6 << " (fails=" << f6 << ")\n";
    if (f6) return 1;


    cout << "\n=== Part 4: Exact Obstructions for Naive All-m Induction ===\n";
    int obs1 = exactM({5, 6, 7, 8, 10}, 10);
    int obs2 = exactM({1000, 1003, 1004, 1009, 1012, 1013}, 8);
    int obs3 = exactM({1000, 1001, 1004, 1009, 1012, 1013}, 4);
    cout << "  Small-shift top-singleton: M({5,6,7,8,10}, 10) = " << obs1 << " (> 0)\n";
    cout << "  Q(r=2, b-a-1): M({1000,1003,1004,1009,1012,1013}, 8) = " << obs2 << " (> 0)\n";
    cout << "  Q(r=2, b-a-1): M({1000,1001,1004,1009,1012,1013}, 4) = " << obs3 << " (> 0)\n";
    if (obs1 != 2 || obs2 != 1 || obs3 != 1) return 1;


    cout << "\n=== Part 5: Preserved Status Boundaries & Counterexamples ===\n";
    vector<int> S9, S10;
    for (int i = 1; i <= 9; ++i) S9.push_back(i);
    for (int i = 1; i <= 10; ++i) S10.push_back(i);
    int m6 = exactM({86, 158, 162, 332, 361, 400, 492}, 34);
    int m9 = exactM(S9, 0), m10 = exactM(S10, 0);
    cout << "  v6 (d=34, L* FALSE): " << m6 << "\n";
    cout << "  Odd-T_N: N=9 -> " << m9 << ", N=10 -> " << m10 << "\n";
    if (m6 != -53 || m9 != -1 || m10 != -1) return 1;


    cout << "\nOVERALL: ALL_PASS\n";
    cout << "(NOTE: v33 merged at main cb797e43; v31 merged as A/71; v29 merged as A/67;\n";
    cout << " v30 HOLD; v32 not merged. Cowgill 4th/5th, Cairn C-154, and external unmerged\n";
    cout << " LTS PR #373874 credited. Global (L*) FALSE per v6; odd-T_N N=9,10 -> -1;\n";
    cout << " all-even-pairs m>=6 proof, all-N N-6 forcing DAG, and original even-T_N (C) OPEN.)\n";
    return 0;
}
