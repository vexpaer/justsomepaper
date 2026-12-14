#!/usr/bin/env python3
"""
Exact integer / Fraction verification suite for Round 25:
"Exact Asymptotic Rank and GHZ Entanglement Cost of Regular Line Graphs
and Johnson Graphs via Balanced Three-Color Design Decompositions"

Suites:
  1. Balanced 3-color clique identity: exact 3-point metric gives r^2 / 4 for all a+b+c=r, max(a,b,c) <= r/2.
  2. Even-regular line graphs Lambda(X) (r >= 4 even, including odd |E(X)| / Class 2):
     explicit Petersen 2-factorization 3-colorings for K_5, K_7, K_9, K_{11}, K_{3,3,3}.
  3. Johnson graphs J(v, 3) across all newly resolved residue classes mod 6:
     explicit balanced 3-colorings for v = 6, 10, 11, 12, 14.
  4. Sharp obstructions for J(7, 3), J(8, 3), J(8, 4), J(9, 4):
     exact exhaustive proof of non-existence of (1, 2, 2) partition of K_7^(3)
     and K_8^(4), plus divisibility obstructions for J(8, 3) and J(9, 4).
  5. Prime-divisor admissibility lemma for all J(v, k) (k = 2..8, v > k! + k - 1).
"""

import math
from fractions import Fraction
from itertools import combinations


def metric_capacity_3pt(d12: Fraction, d13: Fraction, d23: Fraction) -> Fraction:
    """Exact 3-point metric capacity C(d) = max_{lam in Delta_2} 4*(lam1 lam2 d12 + lam1 lam3 d13 + lam2 lam3 d23)."""
    best = max(d12, d13, d23)
    if d12 > 0 and d13 > 0 and d23 > 0:
        u1 = d23 * (d12 + d13 - d23)
        u2 = d13 * (d12 + d23 - d13)
        u3 = d12 * (d13 + d23 - d12)
        if u1 > 0 and u2 > 0 and u3 > 0:
            S = u1 + u2 + u3
            l1, l2, l3 = u1 / S, u2 / S, u3 / S
            val = 4 * (l1 * l2 * d12 + l1 * l3 * d13 + l2 * l3 * d23)
            if val > best:
                best = val
    return best


def verify_clique_profile(a: int, b: int, c: int) -> Fraction:
    """Verify explicit 3-point metric d12=c(a+b-c), d13=b(a+c-b), d23=a(b+c-a) attains r^2/4."""
    r = a + b + c
    assert max(a, b, c) * 2 <= r, f"Profile {(a,b,c)} is not balanced!"
    if min(a, b, c) == 0:
        d12 = Fraction(1 if (a > 0 and b > 0) else 0)
        d13 = Fraction(1 if (a > 0 and c > 0) else 0)
        d23 = Fraction(1 if (b > 0 and c > 0) else 0)
    else:
        d12 = Fraction(c * (a + b - c))
        d13 = Fraction(b * (a + c - b))
        d23 = Fraction(a * (b + c - a))
        assert d12 >= 0 and d13 >= 0 and d23 >= 0
        assert d12 + d13 >= d23 and d12 + d23 >= d13 and d13 + d23 >= d12

    num = a * b * d12 + a * c * d13 + b * c * d23
    cap = metric_capacity_3pt(d12, d13, d23)
    ratio = num / cap
    assert ratio == Fraction(r * r, 4), f"Mismatch for {(a,b,c)}: {ratio} != {r*r}/4"
    return ratio


print("=== SUITE 1: Balanced 3-color clique identity ===")
count_profiles = 0
for r in range(2, 31):
    for a in range(0, r // 2 + 1):
        for b in range(a, r // 2 + 1):
            c = r - a - b
            if c >= b and c * 2 <= r:
                verify_clique_profile(a, b, c)
                count_profiles += 1
print(f"PASS Suite 1: verified {count_profiles} balanced profiles (r=2..30) in exact Fraction arithmetic.")


print("\n=== SUITE 2: Even-regular line graphs Lambda(X) ===")

def verify_line_graph_3coloring(n, edges, color_of_edge, name):
    deg = [0] * n
    prof = [[0, 0, 0] for _ in range(n)]
    for e in edges:
        u, v = e
        c = color_of_edge[e]
        assert c in (0, 1, 2)
        deg[u] += 1
        deg[v] += 1
        prof[u][c] += 1
        prof[v][c] += 1
    r = deg[0]
    assert all(d == r for d in deg), "Graph not regular!"
    p0 = tuple(prof[0])
    assert all(tuple(p) == p0 for p in prof), f"Non-uniform star profiles: {set(map(tuple, prof))}"
    ratio = verify_clique_profile(*p0)
    total = n * ratio
    assert total == Fraction(n * r * r, 4)
    print(f"  {name}: |V|={n}, r={r}, |E|={len(edges)} ({'ODD' if len(edges)%2 else 'EVEN'}), "
          f"star profile={p0}, L_3=U_SDP={total}")
    return total

def walecki_hamiltonian_cycles(n):
    assert n % 2 == 1
    m = (n - 1) // 2
    cycles = []
    inf = 2 * m
    for k in range(m):
        seq = [inf, k % (2 * m)]
        for step in range(1, m):
            seq.append((k + step) % (2 * m))
            seq.append((k - step) % (2 * m))
        seq.append((k + m) % (2 * m))
        assert len(set(seq)) == n
        cyc_edges = []
        for i in range(n):
            u, v = seq[i], seq[(i + 1) % n]
            cyc_edges.append((min(u, v), max(u, v)))
        cycles.append(cyc_edges)
    all_e = [e for cyc in cycles for e in cyc]
    assert len(all_e) == n * (n - 1) // 2
    assert len(set(all_e)) == len(all_e)
    return cycles

for n in [5, 7, 9, 11]:
    cycs = walecki_hamiltonian_cycles(n)
    m = len(cycs)
    half = m // 2
    color_map = {}
    for idx, cyc in enumerate(cycs):
        col = 0 if idx < half else (1 if idx < 2 * half else 2)
        for e in cyc:
            color_map[e] = col
    edges = list(combinations(range(n), 2))
    verify_line_graph_3coloring(n, edges, color_map, f"Lambda(K_{n}) = J({n},2)")

k333_edges = []
k333_colors = {}
for s in range(3):
    for i in range(3):
        a = i
        b = 3 + (i + s) % 3
        c = 6 + (i + 2 * s) % 3
        for u, v in [(a, b), (a, c), (b, c)]:
            e = (min(u, v), max(u, v))
            assert e not in k333_colors
            k333_colors[e] = s
            k333_edges.append(e)
assert len(k333_edges) == 27
verify_line_graph_3coloring(9, k333_edges, k333_colors, "Lambda(K_{3,3,3})")
print("PASS Suite 2: all even-regular line graph 3-colorings verified.")


print("\n=== SUITE 3: Johnson graphs J(v, 3) explicit constructions ===")

def verify_j_v_3_partition(v, color_of_triple, name):
    triples = list(combinations(range(v), 3))
    assert len(color_of_triple) == len(triples)
    pairs = list(combinations(range(v), 2))
    prof = {p: [0, 0, 0] for p in pairs}
    for t in triples:
        c = color_of_triple[t]
        assert c in (0, 1, 2)
        for p in combinations(t, 2):
            prof[p][c] += 1
    p0 = tuple(prof[pairs[0]])
    assert all(tuple(prof[p]) == p0 for p in pairs), "Non-uniform pair profiles!"
    r = v - 2
    assert sum(p0) == r
    ratio = verify_clique_profile(*p0)
    total = len(pairs) * ratio
    expected = Fraction(math.comb(v, 2) * r * r, 4)
    assert total == expected
    print(f"  {name}: v={v} (mod 6={v%6}, r={r}), pair profile={p0}, L_3=U_SDP={total}")
    return total

d6_0 = set()
for i in range(5):
    d6_0.add(tuple(sorted([5, i, (i + 1) % 5])))
    d6_0.add(tuple(sorted([i, (i + 1) % 5, (i + 3) % 5])))
assert len(d6_0) == 10
col6 = {t: (0 if t in d6_0 else 1) for t in combinations(range(6), 3)}
verify_j_v_3_partition(6, col6, "J(6, 3)")

def cyclic_orbits(v):
    seen = set()
    orbits = []
    for t in combinations(range(v), 3):
        if t in seen:
            continue
        orb = []
        for s in range(v):
            ts = tuple(sorted((x + s) % v for x in t))
            if ts not in seen:
                seen.add(ts)
                orb.append(ts)
        orbits.append(orb)
    return orbits

orbs11 = cyclic_orbits(11)
assert len(orbs11) == 15 and all(len(o) == 11 for o in orbs11)
def diff_vec(t, v):
    vec = [0] * (v // 2)
    for a, b in combinations(t, 2):
        d = min((b - a) % v, (a - b) % v)
        vec[d - 1] += 1
    return vec

dvecs11 = [diff_vec(o[0], 11) for o in orbs11]
sol11 = None
def find_3part_11(idx, c0, c1, s0, s1, assign):
    global sol11
    if sol11 is not None:
        return
    if idx == 15:
        if c0 == 5 and c1 == 5 and s0 == [3]*5 and s1 == [3]*5:
            sol11 = list(assign)
        return
    if c0 > 5 or c1 > 5 or (idx - c0 - c1) > 5:
        return
    dv = dvecs11[idx]
    if c0 < 5 and all(s0[j] + dv[j] <= 3 for j in range(5)):
        assign.append(0)
        find_3part_11(idx+1, c0+1, c1, [s0[j]+dv[j] for j in range(5)], s1, assign)
        assign.pop()
    if idx > 0 and c1 < 5 and all(s1[j] + dv[j] <= 3 for j in range(5)):
        assign.append(1)
        find_3part_11(idx+1, c0, c1+1, s0, [s1[j]+dv[j] for j in range(5)], assign)
        assign.pop()
    if idx > 0 and (idx - c0 - c1) < 5:
        if all((9 - s0[j] - s1[j]) >= 0 for j in range(5)):
            assign.append(2)
            find_3part_11(idx+1, c0, c1, s0, s1, assign)
            assign.pop()

find_3part_11(0, 0, 0, [0]*5, [0]*5, [])
assert sol11 is not None
col11 = {}
for o_idx, col in enumerate(sol11):
    for t in orbs11[o_idx]:
        col11[t] = col
verify_j_v_3_partition(11, col11, "J(11, 3) [cyclic Z_11]")

def halving_z_n_plus_inf(v):
    m = v - 1
    assert m % 2 == 1
    inf = m
    seen = set()
    orbits = []
    for t in combinations(range(v), 3):
        if t in seen:
            continue
        orb = []
        for s in range(m):
            ts = tuple(sorted(inf if x == inf else (x + s) % m for x in t))
            if ts not in seen:
                seen.add(ts)
                orb.append(ts)
        orbits.append(orb)
    num_p = 1 + m // 2
    target = [(v - 2) // 2] * num_p
    pvecs = []
    for orb in orbits:
        vec = [0] * num_p
        for t in orb:
            if inf in t and 0 in t:
                vec[0] += 1
            for d in range(1, m // 2 + 1):
                if 0 in t and d in t:
                    vec[d] += 1
        pvecs.append(vec)
    sol = None
    def dfs(idx, cur, chosen):
        nonlocal sol
        if sol is not None:
            return
        if idx == len(orbits):
            if cur == target:
                sol = list(chosen)
            return
        if any(cur[j] > target[j] for j in range(num_p)):
            return
        chosen.append(1)
        dfs(idx + 1, [cur[j] + pvecs[idx][j] for j in range(num_p)], chosen)
        chosen.pop()
        chosen.append(0)
        dfs(idx + 1, cur, chosen)
        chosen.pop()
    dfs(0, [0] * num_p, [])
    assert sol is not None
    col = {}
    for o_idx, c in enumerate(sol):
        for t in orbits[o_idx]:
            col[t] = c
    return col

def cyclic_halving(v):
    seen = set()
    orbits = []
    for t in combinations(range(v), 3):
        if t in seen:
            continue
        orb = []
        for s in range(v):
            ts = tuple(sorted((x + s) % v for x in t))
            if ts not in seen:
                seen.add(ts)
                orb.append(ts)
        orbits.append(orb)
    nd = v // 2
    target = [(v - 2) // 2] * nd
    pvecs = []
    for orb in orbits:
        vec = [0] * nd
        for t in orb:
            for d in range(1, nd + 1):
                if 0 in t and d in t:
                    vec[d - 1] += 1
        pvecs.append(vec)
    sol = None
    def dfs(idx, cur, ch):
        nonlocal sol
        if sol is not None:
            return
        if idx == len(orbits):
            if cur == target:
                sol = list(ch)
            return
        if any(cur[j] > target[j] for j in range(nd)):
            return
        ch.append(1)
        dfs(idx + 1, [cur[j] + pvecs[idx][j] for j in range(nd)], ch)
        ch.pop()
        ch.append(0)
        dfs(idx + 1, cur, ch)
        ch.pop()
    dfs(0, [0] * nd, [])
    assert sol is not None
    col = {}
    for o_idx, c in enumerate(sol):
        for t in orbits[o_idx]:
            col[t] = c
    return col

col10 = cyclic_halving(10)
verify_j_v_3_partition(10, col10, "J(10, 3) [cyclic Z_10]")

col14 = halving_z_n_plus_inf(14)
verify_j_v_3_partition(14, col14, "J(14, 3) [Z_13+inf]")

def z11_plus_inf_244():
    v, m, inf = 12, 11, 11
    seen = set()
    orbits = []
    for t in combinations(range(v), 3):
        if t in seen:
            continue
        orb = []
        for s in range(m):
            ts = tuple(sorted(inf if x == inf else (x + s) % m for x in t))
            if ts not in seen:
                seen.add(ts)
                orb.append(ts)
        orbits.append(orb)
    num_p = 1 + m // 2
    pvecs = []
    for orb in orbits:
        vec = [0] * num_p
        for t in orb:
            if inf in t and 0 in t:
                vec[0] += 1
            for d in range(1, m // 2 + 1):
                if 0 in t and d in t:
                    vec[d] += 1
        pvecs.append(vec)
    sol = None
    def dfs(idx, s0, s1, assign):
        nonlocal sol
        if sol is not None:
            return
        if idx == len(orbits):
            if s0 == [2]*6 and s1 == [4]*6:
                sol = list(assign)
            return
        pv = pvecs[idx]
        if all(s0[j] + pv[j] <= 2 for j in range(6)):
            assign.append(0)
            dfs(idx + 1, [s0[j]+pv[j] for j in range(6)], s1, assign)
            assign.pop()
        if all(s1[j] + pv[j] <= 4 for j in range(6)):
            assign.append(1)
            dfs(idx + 1, s0, [s1[j]+pv[j] for j in range(6)], assign)
            assign.pop()
        if all((10 - s0[j] - s1[j]) >= pv[j] for j in range(6)):
            assign.append(2)
            dfs(idx + 1, s0, s1, assign)
            assign.pop()
    dfs(0, [0]*6, [0]*6, [])
    assert sol is not None
    col = {}
    for o_idx, c in enumerate(sol):
        for t in orbits[o_idx]:
            col[t] = c
    return col

col12 = z11_plus_inf_244()
verify_j_v_3_partition(12, col12, "J(12, 3) [Z_11+inf, (2,4,4), even r=10]")
print("PASS Suite 3: all newly resolved residue classes mod 6 explicitly constructed and verified!")


print("\n=== SUITE 4: Sharp obstructions ===")

triples7 = list(combinations(range(7), 3))
pairs7 = list(combinations(range(7), 2))
pidx7 = {p: i for i, p in enumerate(pairs7)}
fano = [(0,1,3), (1,2,4), (2,3,5), (3,4,6), (0,4,5), (1,5,6), (0,2,6)]
rem7 = [t for t in triples7 if t not in set(fano)]
rem7_by_p = [[] for _ in range(21)]
t_pairs7 = []
for idx, t in enumerate(rem7):
    ps = [pidx7[p] for p in combinations(t, 2)]
    t_pairs7.append(ps)
    for p in ps:
        rem7_by_p[p].append(idx)

need7 = [2]*21
avail7 = [4]*21
st7 = [0]*28
nodes7 = 0
found7 = 0
def dfs7():
    global nodes7, found7
    nodes7 += 1
    best_p, best_s = -1, 10
    for p in range(21):
        if need7[p] < 0 or need7[p] > avail7[p]:
            return
        if need7[p] > 0:
            sl = avail7[p] - need7[p]
            if sl < best_s:
                best_s, best_p = sl, p
                if sl == 0:
                    break
    if best_p == -1:
        found7 += 1
        return
    for ti in rem7_by_p[best_p]:
        if st7[ti] == 0:
            st7[ti] = 1
            for p in t_pairs7[ti]: need7[p] -= 1; avail7[p] -= 1
            dfs7()
            for p in t_pairs7[ti]: need7[p] += 1; avail7[p] += 1
            st7[ti] = -1
            for p in t_pairs7[ti]: avail7[p] -= 1
            dfs7()
            for p in t_pairs7[ti]: avail7[p] += 1
            st7[ti] = 0
            return
dfs7()
assert found7 == 0
print(f"  J(7, 3): exhaustive search ({nodes7} nodes) proved 0 (1,2,2)-partitions of K_7^(3) -> L_3 < 525/4.")

sqs8 = [(a,b,c,a^b^c) for a in range(8) for b in range(a+1,8) for c in range(b+1,8) if (a^b^c) > c]
assert len(sqs8) == 14
quads8 = list(combinations(range(8), 4))
rem8 = [q for q in quads8 if q not in set(sqs8)]
triples8 = list(combinations(range(8), 3))
tidx8 = {t: i for i, t in enumerate(triples8)}
rem8_by_t = [[] for _ in range(56)]
q_t8 = []
for idx, q in enumerate(rem8):
    ts = [tidx8[t] for t in combinations(q, 3)]
    q_t8.append(ts)
    for t in ts:
        rem8_by_t[t].append(idx)

need8 = [2]*56
avail8 = [4]*56
st8 = [0]*56
nodes8 = 0
found8 = 0
def dfs8():
    global nodes8, found8
    nodes8 += 1
    best_t, best_s = -1, 10
    for t in range(56):
        if need8[t] < 0 or need8[t] > avail8[t]:
            return
        if need8[t] > 0:
            sl = avail8[t] - need8[t]
            if sl < best_s:
                best_s, best_t = sl, t
                if sl == 0:
                    break
    if best_t == -1:
        found8 += 1
        return
    for qi in rem8_by_t[best_t]:
        if st8[qi] == 0:
            st8[qi] = 1
            for t in q_t8[qi]: need8[t] -= 1; avail8[t] -= 1
            dfs8()
            for t in q_t8[qi]: need8[t] += 1; avail8[t] += 1
            st8[qi] = -1
            for t in q_t8[qi]: avail8[t] -= 1
            dfs8()
            for t in q_t8[qi]: avail8[t] += 1
            st8[qi] = 0
            return
dfs8()
assert found8 == 0
print(f"  J(8, 4): exhaustive search ({nodes8} nodes) proved 0 (1,2,2)-partitions of K_8^(4) -> L_3 < 350.")

valid_8_3 = [lam for lam in range(1, 6) if (lam * 7) % 2 == 0 and (lam * 56) % 6 == 0]
valid_9_4 = [lam for lam in range(1, 6)
             if all((lam * math.comb(9 - i, 3 - i)) % (4 - i) == 0 for i in range(3))]
assert valid_8_3 == [] and valid_9_4 == []
print(f"  J(8, 3) admissible lambda in [1..5]: {valid_8_3} -> L_3 < 252.")
print(f"  J(9, 4) admissible lambda in [1..5]: {valid_9_4} -> L_3 < 756.")
print("PASS Suite 4: all sharp obstructions verified.")


print("\n=== SUITE 5: Prime-divisor admissibility lemma for J(v, k) ===")
def prime_factors(n):
    facs = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs

def vp(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

checked_vk = 0
for k in range(2, 9):
    kf = math.factorial(k)
    v_start = kf + k
    for v in range(v_start, v_start + 200):
        M = v - k + 1
        assert M > kf
        p_found = None
        for p, e in prime_factors(M).items():
            if e > vp(kf, p):
                p_found = p
                break
        assert p_found is not None, f"Failed for k={k}, v={v}"
        lam = M // p_found
        assert M % lam == 0 and M // lam == p_found >= 2
        for i in range(k - 1):
            assert (lam * math.comb(v - i, k - 1 - i)) % (k - i) == 0
        checked_vk += 1
print(f"PASS Suite 5: verified prime-divisor admissibility for {checked_vk} pairs (k=2..8, v > k!+k-1).")
print("\nALL 5 EXACT VERIFICATION SUITES PASSED!")
