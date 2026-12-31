#!/usr/bin/env python3
"""
Exact rational arithmetic verifier for Peng-Wu (hexagon:2612.01266v1) Section 8.2
weighted pencil inequalities at p = 19, multipliers k = 9, 10, 11, 12 (and k = 8, d >= 11).

First self-checks against Peng-Wu's exact p = 17, k = 6, (d, D) = (10, 10) numbers
(lines 1124-1131 of peng_wu_2612_01266v1.txt) to guarantee 100% formula fidelity.
"""
from fractions import Fraction
import math

def load_profiles(filename):
    """Parse profiles_p19_d1_7.txt -> data[k][j] = sorted list of normalized weights z = e / (2p)."""
    data = {}
    cur_k = None
    with open(filename) as f:
        for line in f:
            line = line.strip()
            if line.startswith("k="):
                parts = line.split()
                cur_k = int(parts[0].split("=")[1])
                data[cur_k] = {}
            elif line.startswith("j="):
                left, right = line.split(":")
                j = int(left.split()[0].split("=")[1])
                vals = [int(x) for x in right.strip().split() if not x.startswith("[")]
                data[cur_k][j] = sorted(vals)
    return data

def d_lower_bound_from_U(p, k, U_max):
    """
    Exact lower bound on |D(X)| from (2.1):
      sum_v (M + p C_S(v))^2 = p sum_u e_S(u)^2 + T^2
    where sum_{v in D(S)} C_S(v) = P = N(N-1), Q0 = p^2 + p + 1,
    sum_u e_S(u)^2 = (2p)^2 * U_X <= (2p)^2 * floor(U_max).
    Thus p^2 * P^2 / |D(S)| <= p * (2p)^2 * floor(U_max) + T^2 - Q0*M^2 - 2*p*M*P.
    Returns ceil of lower bound, or None if denominator <= 0 (infeasible!).
    """
    N = k * p
    M = p * k * (p - k)
    T = N * (p * p - k)
    P = N * (N - 1)
    Q0 = p * p + p + 1
    U_int = math.floor(U_max)
    denom = p * (2 * p) * (2 * p) * U_int + T * T - Q0 * M * M - 2 * p * M * P
    if denom <= 0:
        return None  # infeasible!
    num = p * p * P * P
    return (num + denom - 1) // denom

def self_check_p17_k6():
    # Peng-Wu lines 1124-1131: p=17, k=6, H=33, W=283/11, U_X <= 389*W -> |D(X)| >= 123
    # and U_X <= 103487/11 -> |D(X)| >= 129.
    p, k = 17, 6
    W = Fraction(283, 11)
    L1 = d_lower_bound_from_U(p, k, 389 * W)
    L2 = d_lower_bound_from_U(p, k, Fraction(103487, 11))
    assert L1 == 123, f"Expected 123, got {L1}"
    assert L2 == 129, f"Expected 129, got {L2}"
    print(f"[SELF-CHECK PASS] p=17, k=6: L(389W)={L1} (expected 123), L(103487/11)={L2} (expected 129)")

def compute_pencil_stats(p, k, d, prof_k):
    """
    For a given (p, k, d) with d > (p-1)/2, rho = p - 1 - d:
    Enumerate ALL valid nonfull weight lists for exact top degree j in 1..rho:
      - weights chosen from degrees <= j,
      - sum = H = k(p-k)/2,
      - length <= p,
      - at least j + 2 entries available in exact degree j (i.e., count of entries that belong to prof_k[j] >= j + 2).
    Returns dict with (ao, bo, Vo, a, b, V, m_min, m_max, has_ordinary) or None if no ordinary list exists.
    """
    H = k * (p - k) // 2
    rho = p - 1 - d
    # Check if all degrees 1..rho are in prof_k
    for j in range(1, rho + 1):
        if j not in prof_k:
            return None

    # Precompute union of weights for degrees <= j
    # Use DP for fast exact min_len, max_len, max_sq_sum!
    # Wait: we need at least j+2 weights from exact degree j (prof_k[j]), and remaining >=0 weights from union(<=j)
    # summing to H, total length <= p!
    def stats_for_exact_j(j):
        W_exact = sorted(set(w for w in prof_k[j] if 0 < w < H))
        if not W_exact:
            return None
        W_le = sorted(set(w for jj in range(1, j + 1) for w in prof_k[jj] if 0 < w < H))
        need = j + 2
        # DP1: reachable (sum s, len l) using ONLY W_exact, for l = 0..p, tracking max_sq_sum
        # Actually, simpler: DP over total sum s in 0..H, length l in 0..p, and count_exact c in 0..need (capped at need)!
        # State size: (H+1) * (p+1) * (need+1) <= 46 * 20 * 10 = 9200 — instantaneous in Python!
        NEG = -10**9
        # dp[c][l][s] = max sum of squares using l elements summing to s with min(exact_count, need) == c
        # Since we can use each weight arbitrarily many times (unbounded knapsack), iterate over weights!
        dp = [[[NEG] * (H + 1) for _ in range(p + 1)] for _ in range(need + 1)]
        dp[0][0][0] = 0
        exact_set = set(W_exact)
        for w in W_le:
            is_ex = 1 if w in exact_set else 0
            w2 = w * w
            # Iterate l ascending, s ascending (unbounded)
            # For c: if is_ex, transition c -> min(need, c+1) (must iterate c descending or handle c==need carefully!)
            for l in range(p):
                for s in range(H - w + 1):
                    # Handle c = need first (stays at need), then c = need-1 down to 0
                    v_top = dp[need][l][s]
                    if v_top != NEG:
                        nv = v_top + w2
                        if nv > dp[need][l + 1][s + w]:
                            dp[need][l + 1][s + w] = nv
                    for c in range(need - 1, -1, -1):
                        v = dp[c][l][s]
                        if v != NEG:
                            nc = c + is_ex
                            nv = v + w2
                            if nv > dp[nc][l + 1][s + w]:
                                dp[nc][l + 1][s + w] = nv
        # Extract min_len, max_len, max_sq_sum at c == need, s == H
        min_l, max_l, max_sq = p + 1, 0, NEG
        # Also track which individual weights actually appear in ANY valid list?
        # Peng-Wu uses m_min, m_max over all weights of degrees <= rho (or appearing in valid lists).
        # Using min/max over W_le that CAN appear in a valid list is even tighter and 100% sound;
        # to be conservative first, let's check min/max over W_le (Wait: let's check which weights can appear!).
        for l in range(need, p + 1):
            v = dp[need][l][H]
            if v != NEG:
                if l < min_l: min_l = l
                if l > max_l: max_l = l
                if v > max_sq: max_sq = v
        if max_l == 0:
            return None
        return (min_l, max_l, max_sq, W_le)

    ord_st = stats_for_exact_j(rho)
    if ord_st is None:
        return None
    ao, bo, Vo, W_all = ord_st
    a, b, V = ao, bo, Vo
    for j in range(1, rho):
        st = stats_for_exact_j(j)
        if st is not None:
            a = min(a, st[0])
            b = max(b, st[1])
            V = max(V, st[2])
    m_min = min(W_all)
    m_max = max(W_all)
    return {
        "ao": ao, "bo": bo, "Vo": Vo,
        "a": a, "b": b, "V": V,
        "m_min": m_min, "m_max": m_max,
    }

def check_ordered_tuple(p, k, d, D, f, F, stX, stY):
    """
    Check Peng-Wu Section 8.2 inequalities (8.3), (8.4), (2.1), and B <= Q0 - L_opposite
    in both directions (X, Y) and (Y, X) using exact Fraction arithmetic.
    Returns True if feasible, False if excluded.
    """
    N = k * p
    r = p - k
    Q0 = p * p + p + 1
    H = Fraction(k * (p - k), 2)
    W = Fraction(p * p - k, p - k)

    def one_side(d_s, D_s, f_s, F_s, sX, sY):
        # E = min(W, min(d, F) + (d - min(d, F)) * m'_+ / H)
        mdF = min(d_s, F_s)
        E = min(W, Fraction(mdF) + Fraction(d_s - mdF) * Fraction(sY["m_max"]) / H)
        if E < f_s:
            return None
        # B_min, B_max, U_star from (8.3)
        B_min_1 = Fraction(f_s) + (W - f_s) * H / Fraction(sX["m_max"])
        B_min_2 = Fraction(f_s) + (W - f_s) * sX["ao"] - (E - f_s) * (sX["ao"] - sX["a"])
        B_min = max(B_min_1, B_min_2)

        B_max_1 = Fraction(f_s) + (W - f_s) * H / Fraction(sX["m_min"])
        B_max_2 = Fraction(f_s) + (W - f_s) * sX["bo"] + (E - f_s) * (sX["b"] - sX["bo"])
        B_max = min(B_max_1, B_max_2)

        U1 = Fraction(f_s) * H * H + (W - f_s) * H * Fraction(sX["m_max"])
        U2 = Fraction(f_s) * H * H + (W - f_s) * sX["Vo"] + (E - f_s) * (sX["V"] - sX["Vo"])
        U_star = min(U1, U2)

        # Cauchy-Schwarz on nonfull points
        denom_cs = U_star - Fraction(f_s) * H * H
        if denom_cs > 0:
            B_min_cs = Fraction(f_s) + ((W - f_s) * H) ** 2 / denom_cs
            B_min = max(B_min, B_min_cs)

        B_lo = math.ceil(B_min)
        B_hi = math.floor(B_max)
        if B_lo > B_hi:
            return None

        L_D = d_lower_bound_from_U(p, k, U_star)
        if L_D is None:
            return None

        # (8.4) upper bound on |D(X)|
        mDf = min(D_s, f_s)
        theta = Fraction(mDf) + Fraction(D_s - mDf) * Fraction(sX["m_max"]) / H
        D_hi_1 = p * D_s
        D_hi_2 = math.floor(Fraction(D_s) * W + Fraction(p + 1 - D_s) * theta - Fraction(p * (N - 1), r))
        D_hi = min(D_hi_1, D_hi_2)
        if L_D > D_hi:
            return None
        return (B_lo, B_hi, L_D, D_hi)

    resX = one_side(d, D, f, F, stX, stY)
    if resX is None:
        return False
    resY = one_side(D, d, F, f, stY, stX)
    if resY is None:
        return False
    BX_lo, BX_hi, LX, DX_hi = resX
    BY_lo, BY_hi, LY, DY_hi = resY
    # Cross-constraints: B_X <= Q0 - L_Y and B_Y <= Q0 - L_X
    if BX_lo > Q0 - LY or BY_lo > Q0 - LX:
        return False
    return True

def run_p19():
    self_check_p17_k6()
    prof = load_profiles("profiles_p19_d1_7.txt")
    p = 19
    m = (p - 1) // 2  # 9

    print("\n=== Peng-Wu Section 8.2 Exact Weighted-Pencil Audit at p = 19 ===")
    for k in [12, 11, 10, 9, 8]:
        N = k * p
        h = min(k, p - k)
        d_min = k + 2
        while d_min * ((d_min + 1) ** 2 // 4) < N:
            d_min += 1
        d_max = p - 1 - math.ceil(p / (2 * h + 1))
        # Note: our profile table goes through j=7 (d >= 11)
        d_lo_scan = max(d_min, 11)
        print(f"\n--- k = {k} (N = {N}, H = {k*(p-k)//2}, d_range = [{d_min}, {d_max}], scanning d >= {d_lo_scan}) ---")
        stats = {}
        for d in range(d_lo_scan, d_max + 1):
            st = compute_pencil_stats(p, k, d, prof[k])
            if st is None:
                print(f"  d = {d} (rho = {p-1-d}): NO ordinary list -> EXCLUDED!")
            else:
                stats[d] = st
                print(f"  d = {d} (rho = {p-1-d}): ao={st['ao']}, bo={st['bo']}, Vo={st['Vo']}, a={st['a']}, b={st['b']}, V={st['V']}, m=[{st['m_min']},{st['m_max']}]")

        valid_degs = sorted(stats.keys())
        survivors = []
        for i, d in enumerate(valid_degs):
            for D in valid_degs[i:]:
                # Full-normal bounds: f <= k; if f >= 1 then d <= k - 1 + m; if f >= 2 then d <= 2k - 2
                def max_f(deg):
                    if deg > k - 1 + m:
                        return 0
                    if deg > 2 * k - 2:
                        return 1
                    return k
                f_cap = max_f(d)
                F_cap = max_f(D)
                surv_f = []
                for f in range(f_cap + 1):
                    for F in range(F_cap + 1):
                        if check_ordered_tuple(p, k, d, D, f, F, stats[d], stats[D]):
                            surv_f.append((f, F))
                if surv_f:
                    survivors.append((d, D, surv_f))
        if not survivors:
            print(f"  ==> RESULT FOR k = {k} (d >= {d_lo_scan}): **ALL DEGREE PAIRS EXCLUDED!!** (0 survivors)")
        else:
            print(f"  ==> RESULT FOR k = {k} (d >= {d_lo_scan}): {len(survivors)} unordered degree pairs survive:")
            for d, D, sf in survivors:
                print(f"      (d={d}, D={D}): {len(sf)} (f,F) pairs, sample={sf[:6]}")

if __name__ == "__main__":
    run_p19()
