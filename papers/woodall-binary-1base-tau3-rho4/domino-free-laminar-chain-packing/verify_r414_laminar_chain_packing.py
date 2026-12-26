#!/usr/bin/env python3
"""
Standalone pure-Python standard-library verification for R414:
Laminar-Chain Kempe Packing for Induced-H7-Free Bipartite Cluster Blocks:
  - d = 3 (induced-H7-free):                p, q >= 12
  - d = 4 (induced-H7-free):                p, q >= 15
  - d = 5 (induced-H7-free, 5-chain-free):  p, q >= 18

Zero external dependencies. Fixed seed 20261226.
"""

from collections import Counter
from itertools import combinations
import random
import time

SEED = 20261226


def maximal_bicliques(p, q, H):
    adj_s = [set() for _ in range(p)]
    adj_t = [set() for _ in range(q)]
    for i, j in H:
        adj_s[i].add(j)
        adj_t[j].add(i)
    seen = set()
    for i in range(p):
        nb = sorted(adj_s[i])
        for mask in range(1, 1 << len(nb)):
            B = frozenset(nb[k] for k in range(len(nb)) if (mask >> k) & 1)
            A = frozenset(u for u in range(p) if B <= adj_s[u])
            B_cl = frozenset(v for v in range(q) if A <= adj_t[v])
            if A and B_cl:
                seen.add((A, B_cl))
    return sorted(seen, key=lambda c: (len(c[0]), sorted(c[0]), sorted(c[1])))


def height4_bicliques(p,q,H):
    # The constructive uniform polynomial enumeration in the strengthened proof.
    N=[{i for i in range(p) if (i,j) in H} for j in range(q)]
    out=set()
    for r in range(1,5):
        for J in combinations(range(q),r):
            A=frozenset.intersection(*(frozenset(N[j]) for j in J))
            if A:
                B=frozenset(j for j in range(q) if A<=N[j])
                out.add((A,B))
    return out

def has_induced_h7(p, q, H):
    """Exact check whether H contains an induced 7-edge double square H7."""
    adj_s = [set() for _ in range(p)]
    adj_t = [set() for _ in range(q)]
    for i, j in H:
        adj_s[i].add(j)
        adj_t[j].add(i)
    for i_star in range(p):
        nb_t = list(adj_s[i_star])
        if len(nb_t) < 3:
            continue
        for j_star in nb_t:
            nb_s = list(adj_t[j_star])
            if len(nb_s) < 3:
                continue
            other_s = [i for i in nb_s if i != i_star]
            other_t = [j for j in nb_t if j != j_star]
            for i0, i1 in combinations(other_s, 2):
                for j0, j1 in combinations(other_t, 2):
                    # Check either diagonal matching is induced
                    e00 = (i0, j0) in H
                    e01 = (i0, j1) in H
                    e10 = (i1, j0) in H
                    e11 = (i1, j1) in H
                    if (e00 and e11 and not e01 and not e10) or (e01 and e10 and not e00 and not e11):
                        return True
    return False


def max_common_edge_chain_len(p, q, H, M=None):
    """Verify laminar-chain property on every edge (i,j) in H and return max chain length."""
    if M is None:
        M = maximal_bicliques(p, q, H)
    max_len = 0
    is_all_chains = True
    for i, j in H:
        Q = [c for c in M if i in c[0] and j in c[1]]
        # Check if Q is totally ordered by A-inclusion
        for idx1 in range(len(Q)):
            for idx2 in range(idx1 + 1, len(Q)):
                A1, _ = Q[idx1]
                A2, _ = Q[idx2]
                if not (A1 <= A2 or A2 <= A1):
                    is_all_chains = False
        if len(Q) > max_len:
            max_len = len(Q)
    return is_all_chains, max_len


def edge_in_cut(C, e):
    A, B = C
    return e[0] not in A and e[1] not in B


def konig_edge_coloring(n_left, n_right, edges, tau):
    l_deg = [0] * n_left
    r_deg = [0] * n_right
    l_map = {}
    r_map = {}
    split_edges = []
    l_next = 0
    r_next = 0
    for u, v in edges:
        lu_idx = l_deg[u] // tau
        l_deg[u] += 1
        if (u, lu_idx) not in l_map:
            l_map[(u, lu_idx)] = l_next
            l_next += 1
        rv_idx = r_deg[v] // tau
        r_deg[v] += 1
        if (v, rv_idx) not in r_map:
            r_map[(v, rv_idx)] = r_next
            r_next += 1
        split_edges.append((l_map[(u, lu_idx)], r_map[(v, rv_idx)]))

    adj_l = [{} for _ in range(l_next)]
    adj_r = [{} for _ in range(r_next)]
    colors = [-1] * len(split_edges)

    for idx, (u, v) in enumerate(split_edges):
        free_u = next(c for c in range(tau) if c not in adj_l[u])
        free_v = next(c for c in range(tau) if c not in adj_r[v])
        if free_u == free_v:
            c = free_u
            colors[idx] = c
            adj_l[u][c] = (idx, v)
            adj_r[v][c] = (idx, u)
        elif free_u not in adj_r[v]:
            c = free_u
            colors[idx] = c
            adj_l[u][c] = (idx, v)
            adj_r[v][c] = (idx, u)
        elif free_v not in adj_l[u]:
            c = free_v
            colors[idx] = c
            adj_l[u][c] = (idx, v)
            adj_r[v][c] = (idx, u)
        else:
            c1, c2 = free_u, free_v
            path = []
            cur_side = 1
            cur_node = v
            cur_col = c1
            while True:
                if cur_side == 1:
                    if cur_col not in adj_r[cur_node]:
                        break
                    e_id, nxt = adj_r[cur_node][cur_col]
                    path.append((e_id, nxt, cur_node, cur_col))
                    cur_side = 0
                    cur_node = nxt
                    cur_col = c2 if cur_col == c1 else c1
                else:
                    if cur_col not in adj_l[cur_node]:
                        break
                    e_id, nxt = adj_l[cur_node][cur_col]
                    path.append((e_id, cur_node, nxt, cur_col))
                    cur_side = 1
                    cur_node = nxt
                    cur_col = c2 if cur_col == c1 else c1
            for e_id, lu, rv, old_c in path:
                del adj_l[lu][old_c]
                del adj_r[rv][old_c]
            for e_id, lu, rv, old_c in path:
                new_c = c2 if old_c == c1 else c1
                colors[e_id] = new_c
                adj_l[lu][new_c] = (e_id, rv)
                adj_r[rv][new_c] = (e_id, lu)
            colors[idx] = c1
            adj_l[u][c1] = (idx, v)
            adj_r[v][c1] = (idx, u)
    return colors


class UnimodalKempeSolver:
    """Deterministic four-rank tent potential Kempe solver."""

    def __init__(self, p, q, d, s_cl, t_cl, edges, M, tau):
        self.p = p
        self.q = q
        self.d = d
        self.s_cl = s_cl
        self.t_cl = t_cl
        self.n_s = len(s_cl)
        self.n_t = len(t_cl)
        self.edges = edges
        self.M = M
        self.tau = tau
        self.n_e = len(edges)
        # Global longest-chain rank; strictly order-preserving.
        self.rank = [0]*len(M)
        for j in sorted(range(len(M)), key=lambda i:len(M[i][0])):
            self.rank[j]=1+max((self.rank[i] for i in range(len(M)) if M[i][0] < M[j][0]),default=0)
        assert max(self.rank,default=0)<=4
        self.phi=[min(a,5-a) for a in self.rank]
        self.edge_cuts = [[] for _ in range(self.n_e)]
        self.cut_edges = [[] for _ in range(len(M))]
        for e_id, (u, v) in enumerate(edges):
            cu, cv = s_cl[u], t_cl[v]
            for c_id, (A, B) in enumerate(M):
                if cu not in A and cv not in B:
                    self.edge_cuts[e_id].append(c_id)
                    self.cut_edges[c_id].append(e_id)
        self.inc_s = [[] for _ in range(self.n_s)]
        self.inc_t = [[] for _ in range(self.n_t)]
        for e_id, (u, v) in enumerate(edges):
            self.inc_s[u].append(e_id)
            self.inc_t[v].append(e_id)

    def compute_psi(self, colors):
        n_m = len(self.M)
        counts = [[0] * self.tau for _ in range(n_m)]
        for e_id, col in enumerate(colors):
            for c_id in self.edge_cuts[e_id]:
                counts[c_id][col] += 1
        bad = []
        for c_id in range(n_m):
            for col in range(self.tau):
                if counts[c_id][col] == 0:
                    bad.append((c_id, col))
        S1 = len(bad)
        S2 = sum(self.phi[c_id] for c_id, _ in bad)
        return (S1, S2), bad, counts

    def build_swap(self, colors, c_id, red, blue, base_e):
        A0, B0 = self.M[c_id]
        u0, v0 = self.edges[base_e]
        flip = [base_e]

        def deg_s(u, col):
            return sum(1 for eid in self.inc_s[u] if colors[eid] == col)

        def deg_t(v, col):
            return sum(1 for eid in self.inc_t[v] if colors[eid] == col)

        if deg_s(u0, blue) == 1:
            cur_u = u0
            while True:
                red_e = next(
                    eid for eid in self.inc_s[cur_u]
                    if colors[eid] == red and self.t_cl[self.edges[eid][1]] in B0
                )
                flip.append(red_e)
                cur_v = self.edges[red_e][1]
                if deg_t(cur_v, red) >= 2:
                    break
                blue_e = next(
                    eid for eid in self.inc_t[cur_v]
                    if colors[eid] == blue and self.s_cl[self.edges[eid][0]] not in A0
                )
                flip.append(blue_e)
                cur_u = self.edges[blue_e][0]
                if deg_s(cur_u, blue) >= 2:
                    break

        if deg_t(v0, blue) == 1:
            cur_v = v0
            while True:
                red_e = next(
                    eid for eid in self.inc_t[cur_v]
                    if colors[eid] == red and self.s_cl[self.edges[eid][0]] in A0
                )
                flip.append(red_e)
                cur_u = self.edges[red_e][0]
                if deg_s(cur_u, red) >= 2:
                    break
                blue_e = next(
                    eid for eid in self.inc_s[cur_u]
                    if colors[eid] == blue and self.t_cl[self.edges[eid][1]] not in B0
                )
                flip.append(blue_e)
                cur_v = self.edges[blue_e][1]
                if deg_t(cur_v, blue) >= 2:
                    break

        return flip

    def repair(self, colors):
        colors = list(colors)
        steps = 0
        while True:
            cur_psi, bad, counts = self.compute_psi(colors)
            if cur_psi[0] == 0:
                return colors, steps
            c_id, red = bad[0]
            blue = next(col for col in range(self.tau) if col != red and counts[c_id][col] >= 2)
            base_edges = [eid for eid in self.cut_edges[c_id] if colors[eid] == blue]
            improved = False
            for be in base_edges:
                flip = self.build_swap(colors, c_id, red, blue, be)
                for eid in flip:
                    colors[eid] = red if colors[eid] == blue else blue
                new_psi, _, _ = self.compute_psi(colors)
                if new_psi < cur_psi:
                    steps += 1
                    improved = True
                    break
                for eid in flip:
                    colors[eid] = red if colors[eid] == blue else blue
            if not improved:
                raise RuntimeError(f"STALL at Psi={cur_psi}, bad={bad}")

    def verify_packing(self, colors):
        for u in range(self.n_s):
            assert len({colors[eid] for eid in self.inc_s[u]}) == self.tau
        for v in range(self.n_t):
            assert len({colors[eid] for eid in self.inc_t[v]}) == self.tau
        for c_id in range(len(self.M)):
            assert len({colors[eid] for eid in self.cut_edges[c_id]}) == self.tau


def build_chain_block(r, offset_s, offset_t):
    """Build an exact r-member common-edge chain block on r x r vertices (upper-left staircase)."""
    # (i, j) in H iff i + j <= r - 1: gives exact r maximal bicliques of sizes (1,r), (2,r-1), ..., (r,1)
    return {(offset_s + i, offset_t + j) for i in range(r) for j in range(r) if i + j <= r - 1}


def make_induced_h7_free_H(p, q, d, rng, max_chain=4):
    """Build a rich induced-H7-free Delta<=d graph containing max-length chains and complete bicliques."""
    H = set()
    ds = [0] * p
    dt = [0] * q

    def add_block(edges):
        for i, j in edges:
            H.add((i, j))
            ds[i] += 1
            dt[j] += 1

    # Block 1: exact min(d, max_chain)-member staircase chain
    r = min(d, max_chain)
    if d>=6:
        # Widen the four-chain itself, so ranks and raw shore sizes differ.
        G=[0]*(d-r+1)+list(range(1,r))
        add_block({(i,j) for i in range(d) for j in range(d) if G[i]+G[j] <= r-1})
        width=d
    else:
        add_block(build_chain_block(r, 0, 0))
        width=r
    # Block 2: complete biclique K_{d,d}
    add_block({(width+i,width+j) for i in range(d) for j in range(d)})
    off = width+d
    if off + r <= min(p, q):
        add_block(build_chain_block(r, off, off))

    # Add random edges outside embedded blocks while preserving Delta<=d, induced-H7-free, and chain<=max_chain
    used_s = set(range(min(off + r, p)))
    used_t = set(range(min(off + r, q)))
    rem_pairs = [(i, j) for i in range(p) for j in range(q) if i not in used_s and j not in used_t]
    rng.shuffle(rem_pairs)
    for i, j in rem_pairs:
        if ds[i] < d and dt[j] < d and rng.random() < 0.25:
            H.add((i, j))
            ds[i] += 1
            dt[j] += 1
            if has_induced_h7(p, q, H):
                H.remove((i, j))
                ds[i] -= 1
                dt[j] -= 1
            elif d >= 5:
                ok, clen = max_common_edge_chain_len(p, q, H)
                if not ok or clen > max_chain:
                    H.remove((i, j))
                    ds[i] -= 1
                    dt[j] -= 1
    assert not has_induced_h7(p, q, H)
    ok, clen = max_common_edge_chain_len(p, q, H)
    assert ok and clen <= max_chain
    assert height4_bicliques(p,q,H)==set(maximal_bicliques(p,q,H))
    assert max(ds)==max(dt)==d
    return H


def suite_1_unimodal_chain_algebra():
    """Exhaustive algebraic verification of phi_d(a) = min(a, d+1-a) on all 3- and 4-chains for d in {3,4,5}."""
    checked = 0
    for d in (3, 4, 5):
        phi = lambda a: min(a, d + 1 - a)
        # All 3-chains a1 < a2 < a3 in {1..d}: at least one of phi(a1) or phi(a3) < phi(a2)
        for a1, a2, a3 in combinations(range(1, d + 1), 3):
            assert phi(a1) < phi(a2) or phi(a3) < phi(a2)
            checked += 1
        # All 4-chains a1 < a2 < a3 < a4 in {1..d}: BOTH phi(a1) < phi(a2) AND phi(a4) < phi(a3)
        for a1, a2, a3, a4 in combinations(range(1, d + 1), 4):
            assert phi(a1) < phi(a2) and phi(a4) < phi(a3)
            checked += 1
    print(f"[Suite 1 PASS] Unimodal phi_d chain-forcing algebra verified across all {checked} 3- and 4-chains for d in {{3,4,5}}.")


def suite_2_characterization_check():
    """Verify induced-H7-free <=> laminar-chain on structured & random graphs (including H7 negative controls)."""
    rng = random.Random(SEED)
    tested = 0
    for d in (3, 4, 5):
        for _ in range(15):
            p = q = d + 4
            H = set()
            ds = [0] * p
            dt = [0] * q
            pairs = [(i, j) for i in range(p) for j in range(q)]
            rng.shuffle(pairs)
            for i, j in pairs:
                if ds[i] < d and dt[j] < d and rng.random() < 0.35:
                    H.add((i, j))
                    ds[i] += 1
                    dt[j] += 1
            h7 = has_induced_h7(p, q, H)
            all_chains, _ = max_common_edge_chain_len(p, q, H)
            assert (not h7) == all_chains, f"Characterization mismatch for d={d}"
            tested += 1
    print(f"[Suite 2 PASS] Induced-H7-free <=> laminar-chain exact equivalence verified on {tested} graphs (d=3,4,5).")


def suite_3_end_to_end_packings():
    """End-to-end deterministic weighted packings at (d=3, p=12), (d=4, p=15), (d=5, p=18)."""
    rng = random.Random(SEED + 10)
    configs = [(3, 12, 15), (4, 15, 15), (5, 18, 9), (6,21,6), (7,24,6)]
    total_inst = 0
    total_dijoins = 0
    total_steps = 0

    for d, n, trials in configs:
        for trial in range(trials):
            H = make_induced_h7_free_H(n, n, d, rng, max_chain=4)
            M = maximal_bicliques(n, n, H)
            tau = [2, 3, 4][trial % 3]
            blowup = (trial % 2 == 1)
            s_cl = []
            t_cl = []
            for i in range(n):
                s_cl.extend([i] * (2 if (blowup and i < 3) else 1))
            for j in range(n):
                t_cl.extend([j] * (2 if (blowup and j < 3) else 1))

            edges = []
            for u, cu in enumerate(s_cl):
                avail = [v for v, cv in enumerate(t_cl) if (cu, cv) not in H]
                for v in rng.sample(avail, tau):
                    edges.append((u, v))
            t_deg = Counter(v for _, v in edges)
            for v, cv in enumerate(t_cl):
                avail = [u for u, cu in enumerate(s_cl) if (cu, cv) not in H]
                while t_deg[v] < tau:
                    u = rng.choice(avail)
                    edges.append((u, v))
                    t_deg[v] += 1
            for A, B in M:
                cnt = sum(1 for u, v in edges if s_cl[u] not in A and t_cl[v] not in B)
                while cnt < tau:
                    u = rng.choice([u for u, cu in enumerate(s_cl) if cu not in A])
                    v = rng.choice([v for v, cv in enumerate(t_cl) if cv not in B])
                    if (s_cl[u], t_cl[v]) not in H:
                        edges.append((u, v))
                        cnt += 1

            init_colors = konig_edge_coloring(len(s_cl), len(t_cl), edges, tau)
            solver = UnimodalKempeSolver(n, n, d, s_cl, t_cl, edges, M, tau)
            final_colors, steps = solver.repair(init_colors)
            solver.verify_packing(final_colors)
            total_inst += 1
            total_dijoins += tau
            total_steps += steps

    print(f"[Suite 3 PASS] {total_inst} end-to-end packings across (d=3,p=12), (d=4,p=15), (d=5,p=18), (d=6,p=21), (d=7,p=24) "
          f"(unit & blow-ups, tau=2,3,4): {total_dijoins} dijoins verified, {total_steps} repairs, 0 stalls.")


def suite_4_adversarial_forced_bad():
    """Adversarial forced-bad instances targeting middle chain cuts at (d=3,p=12), (d=4,p=15), (d=5,p=18), (d=6,p=21), (d=7,p=24)."""
    rng = random.Random(SEED + 20)
    configs = [(3, 12, 30), (4, 15, 30), (5, 18, 18), (6,21,12), (7,24,12)]
    total_forced = 0
    total_steps = 0

    for d, n, trials in configs:
        for trial in range(trials):
            H = make_induced_h7_free_H(n, n, d, rng, max_chain=4)
            M = maximal_bicliques(n, n, H)
            tau = [2, 3, 4][trial % 3]
            # Target a middle cut of the staircase chain on {0..r-1}x{0..r-1}
            r = min(d, 4)
            target_len = 2 if (trial % 2 == 0) else min(3, r)
            chain=sorted((C for C in M if 0 in C[0] and 0 in C[1]),key=lambda C:len(C[0]))
            assert len(chain)==r
            if d>=6:assert len(chain[0][0])>1 and len(chain[-1][0])==d
            M0=chain[target_len-1]
            A0, B0 = M0

            edges = []
            init_colors = []
            for col in range(tau):
                for i in range(n):
                    if i not in A0:
                        j = rng.choice([j for j in B0 if (i, j) not in H])
                        edges.append((i, j))
                        init_colors.append(col)
                for j in range(n):
                    if j not in B0:
                        i = rng.choice([i for i in A0 if (i, j) not in H])
                        edges.append((i, j))
                        init_colors.append(col)
                s_has = {u for (u, _), c in zip(edges, init_colors) if c == col}
                t_has = {v for (_, v), c in zip(edges, init_colors) if c == col}
                for i in A0:
                    if i not in s_has:
                        j = rng.choice([j for j in range(n) if j not in B0 and (i, j) not in H])
                        edges.append((i, j))
                        init_colors.append(col)
                for j in B0:
                    if j not in t_has:
                        i = rng.choice([i for i in range(n) if i not in A0 and (i, j) not in H])
                        edges.append((i, j))
                        init_colors.append(col)

            out_s = [i for i in range(n) if i not in A0]
            out_t = [j for j in range(n) if j not in B0]
            base_cols = [1, 1] + list(range(2, tau))
            for col in base_cols:
                while True:
                    i = rng.choice(out_s)
                    j = rng.choice(out_t)
                    if (i, j) not in H:
                        edges.append((i, j))
                        init_colors.append(col)
                        break

            for C in M:
                if C == M0:
                    continue
                cnt = sum(1 for e in edges if edge_in_cut(C, e))
                while cnt < tau:
                    cands = [(i, j) for i in range(n) for j in range(n)
                             if (i, j) not in H and edge_in_cut(C, (i, j)) and not edge_in_cut(M0, (i, j))]
                    if cands:
                        edges.append(rng.choice(cands))
                        init_colors.append(rng.randrange(tau))
                        cnt += 1
                    else:
                        edges.append(rng.choice([(i, j) for i in out_s for j in out_t
                                                 if (i, j) not in H and edge_in_cut(C, (i, j))]))
                        init_colors.append(rng.randrange(1, tau))
                        cnt += 1

            solver = UnimodalKempeSolver(n, n, d, list(range(n)), list(range(n)), edges, M, tau)
            psi0, _, _ = solver.compute_psi(init_colors)
            assert psi0[0] >= 1
            final_colors, steps = solver.repair(init_colors)
            solver.verify_packing(final_colors)
            total_forced += 1
            total_steps += steps

    print(f"[Suite 4 PASS] {total_forced} adversarial forced-bad chain-cut instances across (d=3,p=12), "
          f"(d=4,p=15), (d=5,p=18), (d=6,p=21), (d=7,p=24): {total_steps} repairs, 0 stalls.")


if __name__ == "__main__":
    t0 = time.time()
    suite_1_unimodal_chain_algebra()
    suite_2_characterization_check()
    suite_3_end_to_end_packings()
    suite_4_adversarial_forced_bad()
    dt = time.time() - t0
    print(f"\nALL 4 SUITES PASSED in {dt:.2f}s (0 errors, 0 stalls).")
