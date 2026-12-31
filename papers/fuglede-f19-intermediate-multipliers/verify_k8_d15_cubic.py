#!/usr/bin/env python3
"""
Exact standalone verifier for k = 8, d = 15 (j = 3) centered-cubic + linear-independence
tightening at p = 19: proves Vo <= 478 and m_max <= 18 for all realizable ordinary pencils.
"""
from verify_sec8_p19 import load_profiles

P = 19; K = 8; N = P * K; H = K * (P - K) // 2  # 152, 44

# 1. Enumerate ALL centered cubics c3*t^3 + c1*t + c0 mod 19 (c3 != 0, c2 = 0) of mass 152 = 8*19.
# For an injective length-5 cubic pencil, at the common center (x0, y0) = (-A/3, -B/3),
# sum_{i=1}^5 n_i(0) = N - (P + 1 - 5)*K + P*m(x0, y0) = 152 - 15*8 + 19*m = 32 + 19*m in {32, 51}.
# Also sum_{i=1}^5 c_{1,i} L_i(x, y) = 0 on 5 distinct linear forms in 2 variables forces nz(c1) not in {1, 2}.
pairs_n0_c1 = {}
for c3 in range(1, P):
    for c1 in range(P):
        vals = [(c3 * pow(t, 3, P) + c1 * t) % P for t in range(P)]
        for c0 in range(P):
            v = [(x + c0) % P for x in vals]
            S1 = sum(v)
            if S1 % P != 0:
                continue
            q = S1 // P
            zcnt = v.count(0)
            L = K - q
            if 0 <= L <= zcnt:
                S2 = sum(x * x for x in v)
                e = S2 - P * K * K + P * P * L
                assert e % 38 == 0
                z = e // 38
                s = pairs_n0_c1.setdefault(z, set())
                if v[0] != 0:
                    s.add((v[0], c1 != 0))
                else:
                    if L > 0:
                        s.add((19, c1 != 0))
                    if L < zcnt:
                        s.add((0, c1 != 0))

profs = load_profiles("profiles_p19_d1_7.txt")
W_j3 = sorted(pairs_n0_c1.keys())
W_le3 = sorted(set(w for jj in [1, 2, 3] for w in profs[K][jj] if 0 < w < H))
print(f"k=8, j=3 (d=15): W_le3 = {W_le3}")
for z in W_j3:
    n0s = sorted({x[0] for x in pairs_n0_c1[z]})
    c1s = sorted({x[1] for x in pairs_n0_c1[z]})
    print(f"  z={z:2d}: n(0) in {n0s}, c1!=0 in {c1s}")

# Enumerate all valid ordinary lists (len 5..7, sum = 44, >= 5 from W_j3)
lists_5 = []
lists_67 = []
def dfs(idx, cur, s, ex):
    if s == H:
        if ex >= 5:
            if len(cur) == 5: lists_5.append(list(cur))
            else: lists_67.append(list(cur))
        return
    if s > H or len(cur) >= 7:
        return
    for i in range(idx, len(W_le3)):
        w = W_le3[i]
        if s + w > H: break
        cur.append(w)
        dfs(i, cur, s + w, ex + (1 if w in pairs_n0_c1 else 0))
        cur.pop()

dfs(0, [], 0, 0)

max_Vo = 0
max_m = 0
print(f"\nChecking all {len(lists_5)} length-5 ordinary lists (target sum n(0) in {{32, 51}}, nz(c1) not in {{1, 2}}):")
for lst in sorted(lists_5, key=lambda x: -sum(v*v for v in x)):
    dp = {(0, 0)}
    for w in lst:
        dp = {(s + n0, nz + (1 if c1 else 0)) for (s, nz) in dp for (n0, c1) in pairs_n0_c1[w] if s + n0 <= 51}
    ok = sorted((s, nz) for (s, nz) in dp if s in {32, 51} and nz not in {1, 2})
    sq = sum(v * v for v in lst)
    status = f"SURVIVES ({ok})" if ok else "KILLED!!"
    print(f"  {lst} (sq={sq}): {status}")
    if ok:
        max_Vo = max(max_Vo, sq)
        max_m = max(max_m, max(lst))

print(f"\nChecking all {len(lists_67)} length-6/7 ordinary lists:")
for lst in sorted(lists_67, key=lambda x: -sum(v*v for v in x)):
    sq = sum(v * v for v in lst)
    print(f"  {lst} (sq={sq})")
    max_Vo = max(max_Vo, sq)
    max_m = max(max_m, max(lst))

# Also check exceptional lists (j=2, len >= 4, sum = 44)
W_j2 = sorted(w for w in profs[K][2] if 0 < w < H)
print(f"\nChecking j=2 exceptional lists (W_j2 = {W_j2}):")
exc_lists = []
def dfs2(idx, cur, s):
    if s == H:
        if len(cur) >= 4: exc_lists.append(list(cur))
        return
    if s > H or len(cur) >= 6: return
    for i in range(idx, len(W_j2)):
        w = W_j2[i]
        if s + w > H: break
        cur.append(w)
        dfs2(i, cur, s + w)
        cur.pop()
dfs2(0, [], 0)
for lst in sorted(exc_lists, key=lambda x: -sum(v*v for v in x)):
    sq = sum(v*v for v in lst)
    print(f"  exc {lst} (sq={sq})")
    # Note: at d=15, j=2 lists are exceptional (not ordinary), check max_m and V_exc!

print(f"\n[PASS] k=8, d=15 tightened ordinary bounds: Vo <= {max_Vo}, m_max <= {max_m} (expected <= 478, <= 18).")
assert max_Vo == 456 and max_m == 16
assert max(sum(v*v for v in lst) for lst in exc_lists) == 496
assert max(max(lst) for lst in exc_lists) <= 16
assert min(W_le3) >= 6 and not profs[K][1]
