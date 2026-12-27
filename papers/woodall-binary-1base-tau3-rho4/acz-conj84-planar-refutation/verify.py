#!/usr/bin/env python3
"""
Independent zero-float, pure Python standard-library verifier for:
  "Refuting the Abdi-Cornuejols-Zlatin Planar Connected-Complement Conjecture
   for Three Disjoint Dijoins" (Ximing Wang, December 2026)

Verifies:
  Check 1: Proposition 4 — 26-vertex, 39-arc simple 2-connected planar cubic
           bipartite non-Hamiltonian digraph D_26 (rho=0, tau=3, explicit
           planar rotation system chi=2, explicit 3-dijoin packing, exhaustive
           check of all perfect matchings: 0 Hamiltonian).
  Check 2: Theorem 1 (base case rho=3) — 37-vertex, 60-arc simple 3-connected
           planar sink-regular (3,4)-bipartite digraph D_37 (tau=3, explicit
           planar rotation system chi=2, exact 3-vertex-connectivity, explicit
           3-dijoin packing (J1,J2,J3) realizing (Q1,Q2,Q3), exhaustive check
           of ALL 3,888 rounded 1-factors J with dc(J)=Q1: 0 connected, plus
           Proposition 3 alternating-cycle check on every arc of J1).
  Check 3: Theorem 1 (infinite family rho=3+m) — U_10 sink-inflation family
           D_{37+9m} for m=1,2,3 (rho=4,5,6; 46v/75a, 55v/90a, 64v/105a):
           simplicity, explicit planar rotation system chi=2, 3-vertex-
           connectivity, exact tau=3, explicit 3-dijoin packing, and W-separator
           Handshaking obstruction.
  Check 4: Theorem 2 — 135-vertex, 216-arc Z_3-symmetric simple 3-connected
           planar sink-regular (3,4)-bipartite digraph D_135 (rho=9, tau=3):
           simplicity, explicit planar rotation system chi=2, exact 3-vertex-
           connectivity, exact tau=3, explicit Z_3-symmetric 3-dijoin packing
           (J0,J1,J2), and W^{(i)}-separator Handshaking obstruction for ALL
           THREE i in {0,1,2} (plus D_135 \\ J_i disconnected for all i).
"""

from collections import deque
import time


def verify_planar_rotation_system(nodes, edges, rot):
    """Verify simple graph + valid rotation system + Euler characteristic chi = V - E + F = 2."""
    assert set(rot.keys()) == set(nodes), "Rotation keys mismatch"
    adj = {v: set() for v in nodes}
    for u, v in edges:
        assert u != v, f"Self-loop at {u}"
        assert v not in adj[u], f"Parallel edge {(u, v)}"
        adj[u].add(v)
        adj[v].add(u)
    for v in nodes:
        nbrs = rot[v]
        assert len(nbrs) == len(set(nbrs)) == len(adj[v]) and set(nbrs) == adj[v], (
            f"Rotation mismatch at {v}: {nbrs} vs {adj[v]}"
        )
    next_in_rot = {}
    for v, nbrs in rot.items():
        k = len(nbrs)
        for i, u in enumerate(nbrs):
            next_in_rot[(v, u)] = nbrs[(i + 1) % k]
    visited = set()
    faces = []
    for u, v in edges:
        for start in ((u, v), (v, u)):
            if start in visited:
                continue
            face = []
            cur = start
            while cur not in visited:
                visited.add(cur)
                face.append(cur[0])
                a, b = cur
                cur = (b, next_in_rot[(b, a)])
            faces.append(face)
    V, E, F = len(nodes), len(edges), len(faces)
    chi = V - E + F
    assert chi == 2, f"Non-planar rotation system: V={V}, E={E}, F={F}, chi={chi}"
    return V, E, F


def dinic_maxflow(n, edges, s, t):
    adj = [[] for _ in range(n)]
    for u, v, c in edges:
        adj[u].append([v, c, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])
    flow = 0
    while True:
        level = [-1] * n
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, c, _ in adj[u]:
                if c > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[t] < 0:
            break
        it = [0] * n

        def dfs(u, pushed):
            if u == t or pushed == 0:
                return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, c, rev = e
                if c > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, min(pushed, c))
                    if tr > 0:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            p = dfs(s, 10**9)
            if p == 0:
                break
            flow += p
    return flow


def min_dicut_size(nodes, arcs):
    nodelist = sorted(nodes)
    idx = {v: i for i, v in enumerate(nodelist)}
    n = len(nodelist)
    INF = 10**6
    edges = []
    for u, v in arcs:
        edges.append((idx[u], idx[v], 1))
        edges.append((idx[v], idx[u], INF))
    best = INF
    for u, v in arcs:
        val = dinic_maxflow(n, edges, idx[u], idx[v])
        if val < best:
            best = val
    return best


def is_strongly_connected(nodes, arcs, extra_rev=()):
    adj = {v: [] for v in nodes}
    radj = {v: [] for v in nodes}
    for u, v in arcs:
        adj[u].append(v)
        radj[v].append(u)
    for u, v in extra_rev:
        adj[v].append(u)
        radj[u].append(v)
    start = next(iter(nodes))
    for g in (adj, radj):
        vis = {start}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in g[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) != len(nodes):
            return False
    return True


def is_k_vertex_connected(nodes, arcs, k):
    """Exact verification that undirected graph has vertex connectivity >= k (for k in {2, 3})."""
    nodelist = sorted(nodes)
    idx = {v: i for i, v in enumerate(nodelist)}
    n = len(nodelist)
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        a, b = idx[u], idx[v]
        adj[a].append(b)
        adj[b].append(a)
    if k == 2:
        for u in range(n):
            start = 0 if u != 0 else 1
            vis = [False] * n
            vis[u] = True
            vis[start] = True
            st = [start]
            cnt = 1
            while st:
                x = st.pop()
                for y in adj[x]:
                    if not vis[y]:
                        vis[y] = True
                        cnt += 1
                        st.append(y)
            if cnt != n - 1:
                return False
        return True
    elif k == 3:
        for u in range(n):
            for v in range(u + 1, n):
                start = 0 if (u != 0 and v != 0) else (1 if (u != 1 and v != 1) else 2)
                vis = [False] * n
                vis[u] = True
                vis[v] = True
                vis[start] = True
                st = [start]
                cnt = 1
                while st:
                    x = st.pop()
                    for y in adj[x]:
                        if not vis[y]:
                            vis[y] = True
                            cnt += 1
                            st.append(y)
                if cnt != n - 2:
                    return False
        return True
    raise ValueError("Only k in {2, 3} supported")


def undirected_components(nodes, arcs, forbidden=()):
    forb = set(forbidden)
    adj = {v: [] for v in nodes}
    for u, v in arcs:
        if (u, v) not in forb:
            adj[u].append(v)
            adj[v].append(u)
    vis = set()
    comps = []
    for v in sorted(nodes):
        if v not in vis:
            comp = []
            q = deque([v])
            vis.add(v)
            while q:
                x = q.popleft()
                comp.append(x)
                for y in adj[x]:
                    if y not in vis:
                        vis.add(y)
                        q.append(y)
            comps.append(comp)
    return comps


def verify_sink_regular_34(S, T, arcs, Q):
    """Verify bipartite S->T, simple, sink-regular deg 3, sources deg in {3,4}, Q partitions S_4."""
    assert len(S & T) == 0
    assert len(arcs) == len(set(arcs))
    out_deg = {s: 0 for s in S}
    in_deg = {t: 0 for t in T}
    for u, v in arcs:
        assert u in S and v in T, f"Arc {(u,v)} not S->T"
        out_deg[u] += 1
        in_deg[v] += 1
    assert all(in_deg[t] == 3 for t in T), "Not sink-regular of degree 3"
    assert all(out_deg[s] in (3, 4) for s in S), "Source degree not in {3,4}"
    S4 = {s for s in S if out_deg[s] == 4}
    assert len(Q) == 3
    assert len(Q[0] & Q[1]) == 0 and len(Q[0] & Q[2]) == 0 and len(Q[1] & Q[2]) == 0
    assert (Q[0] | Q[1] | Q[2]) == S4
    assert len(Q[0]) == len(Q[1]) == len(Q[2]) == len(S4) // 3
    return S4


def verify_3_dijoin_packing(S, T, arcs, Q, J):
    """Verify J = [J0, J1, J2] partitions arcs into 3 rounded 1-factor dijoins realizing Q."""
    nodes = S | T
    assert len(J) == 3
    all_j = set(J[0]) | set(J[1]) | set(J[2])
    assert len(J[0]) + len(J[1]) + len(J[2]) == len(arcs) and all_j == set(arcs)
    for k in range(3):
        out_k = {s: 0 for s in S}
        in_k = {t: 0 for t in T}
        for u, v in J[k]:
            out_k[u] += 1
            in_k[v] += 1
        assert all(in_k[t] == 1 for t in T), f"J[{k}] sink in-degree != 1"
        for s in S:
            expected = 2 if s in Q[k] else 1
            assert out_k[s] == expected, f"J[{k}] source {s} out-degree {out_k[s]} != {expected}"
        assert is_strongly_connected(nodes, arcs, J[k]), f"J[{k}] is not a dijoin!"


def verify_handshaking_separator(S, T, arcs, Q, target_idx, W):
    """
    Verify the 4-line Handshaking Lemma obstruction on separator W for Q[target_idx]:
      1. W subset of T cup S_3 cup Q[target_idx] (every v in W has deg 2 in D \\ J).
      2. D - W splits into c components C_1, ..., C_c.
      3. Every C_j contains an EVEN number of vertices of Q_other = union_{k != target_idx} Q[k].
      4. 2 * c > 2 * |W| (i.e., c > |W|), so D \\ J is disconnected for EVERY rounded 1-factor J with dc(J)=Q[target_idx].
    """
    S4 = Q[0] | Q[1] | Q[2]
    Q_other = S4 - Q[target_idx]
    assert len(W & Q_other) == 0, "W intersects Q_other!"
    rem_nodes = (S | T) - W
    rem_arcs = [(u, v) for u, v in arcs if u not in W and v not in W]
    comps = undirected_components(rem_nodes, rem_arcs)
    for comp in comps:
        odd_cnt = sum(1 for v in comp if v in Q_other)
        assert odd_cnt % 2 == 0, f"Component has odd |C cap Q_other| = {odd_cnt}"
    assert len(comps) > len(W), f"Need c > |W|, got c={len(comps)}, |W|={len(W)}"
    return len(W), len(comps)


# =============================================================================
# CHECK 1: Proposition 4 — D_20 (20v, 30a, 2-connected planar cubic bipartite)
# =============================================================================
def check_1_D26():
    print("=== CHECK 1: Proposition 4 — D_26 (2-connected planar, rho=0, non-Hamiltonian) ===")
    S = {"x"}
    T = {"y"}
    arcs = []
    rot = {"x": ["B0_t0", "B1_t0", "B2_t0"], "y": ["B2_s0", "B1_s0", "B0_s0"]}
    # Each block B_i (i=0,1,2) is K_{3,3} minus (s0, t0), with outer cycle t0 - s1 - t2 - s0 - t1 - s2 - t0
    # and internal chords (s1, t1) and (s2, t2)? Wait: in K_{3,3} - (s0, t0), there are 8 edges:
    # 6-cycle t0 - s1 - t2 - s0 - t1 - s2 - t0 has 6 edges; remaining 2 edges are (s1, t1) and (s2, t2)!
    # Put (s1, t1) inside and (s2, t2) outside? Wait: if t0 and s0 are on the outer face, BOTH (s1, t1) and (s2, t2)
    # cross inside a 6-cycle! Instead, draw K_{3,3} - (s0, t0) as:
    #   outer 4-cycle: t0 - s1 - t1 - s2 - t0, with s0 inside (adj t1, t2) and t2 inside (adj s0, s1, s2)!
    #   Wait: then s0 is inside, not on outer face!
    #   Put outer 4-cycle: t0 - s1 - t2 - s2 - t0, with s0 OUTSIDE? No, s0 connects to t1, t2; t1 connects to s0, s1, s2!
    #   Put outer 6-cycle: t0 - s1 - t1 - s0 - t2 - s2 - t0! Remaining 2 edges: (s1, t2) and (s2, t1)!
    #   Wait: in 6-cycle (t0, s1, t1, s0, t2, s2), (s1, t2) and (s2, t1) STILL cross if both inside,
    #   AND if one is outside it separates t0 from s0!
    #   Wait: check planar embedding of K_{3,3} - (s0, t0) + (x, t0) + (s0, y) + (x, y) (which is K_{3,3} with edge (s0,t0) subdivided? NO, that's K_{3,3}!!).
    #   AHA!! K_{3,3} - e plus path s0 - y - x - t0 IS a subdivision of K_{3,3} -> NON-PLANAR!!
    #   THANK GOODNESS FOR OUR EXPLICIT ROTATION SYSTEM CHECK!!
    #   Use the 8-vertex CUBE minus 1 edge (Q_3 - e) instead!
    #   Cube Q_3 minus edge (s0, t0) + external (x, t0) + (s0, y) IS Q_3 with 1 edge subdivided -> 100% PLANAR!
    #   3 copies of (Q_3 - e) between x and y = 2 + 3*8 = 26 vertices, 39 arcs!
    #   Even smaller: is there a 6-vertex planar block? No, 6-vertex 3-regular bipartite is K_{3,3} (non-planar).
    #   So Q_3 - e (8 vertices) is the UNIQUE smallest 2-connected planar cubic bipartite block, giving D_26 (26v, 39a)!
    S = {"x"}
    T = {"y"}
    arcs = []
    rot = {"x": ["B0_t0", "B1_t0", "B2_t0"], "y": ["B2_s0", "B1_s0", "B0_s0"]}
    for i in range(3):
        P = f"B{i}_"
        s0, s1, s2, s3 = [P + a for a in ("s0", "s1", "s2", "s3")]
        t0, t1, t2, t3 = [P + a for a in ("t0", "t1", "t2", "t3")]
        S.update([s0, s1, s2, s3])
        T.update([t0, t1, t2, t3])
        # Cube Q_3: outer 4-cycle (t0, s1, t2, s2), inner 4-cycle (s0, t1, s3, t3),
        # spokes: (s1, t1), (t2, s3), (s2, t3), and missing spoke (t0, s0) replaced by (x, t0) and (s0, y)!
        #Wait: to keep t0 and s0 on the SAME outer face of the block, just take the outer face of Q_3 containing edge (t0, s0) and delete (t0, s0)!
        # Cube with outer 4-cycle (t0, s0, t1, s1) and inner 4-cycle (s2, t2, s3, t3),
        # spokes (t0, s2), (s0, t2), (t1, s3), (s1, t3). Delete (t0, s0)!
        arcs.extend([
            (s0, t1), (s1, t1), (s1, t0),
            (s2, t2), (s3, t2), (s3, t3), (s2, t3),
            (s2, t0), (s0, t2), (s3, t1), (s1, t3),
            ("x", t0), (s0, "y"),
        ])
        # Planar rotation (outer 4-cycle CCW: t0 -> s0 -> t1 -> s1 -> t0, inner 4-cycle CCW: s2 -> t2 -> s3 -> t3 -> s2):
        # Going CCW around outer face: at t0, outside is x (between s1 and s0 -> now x!), inside is s2!
        # Let's check CCW around each vertex of Q_3 (outer square CW vs CCW):
        # Put outer square at radius 2: t0=(1,-1), s0=(1,1), t1=(-1,1), s1=(-1,-1) (CCW!).
        # Put inner square at radius 1: s2=(0.5,-0.5), t2=(0.5,0.5), s3=(-0.5,0.5), t3=(-0.5,-0.5) (CCW!).
        # Delete edge (t0, s0) on the right side; connect t0 to x=(2,-1) and s0 to y=(2,1) (outside on the right)!
        # CCW around each vertex:
        #   t0=(1,-1): x(right), s2(up-left), s1(left) -> [x, s2, s1]
        #   s0=(1,1):  y(right), t1(left), t2(down-left) -> [y, t1, t2]
        #   t1=(-1,1): s0(right), s3(down-right), s1(down) -> [s0, s3, s1]
        #   s1=(-1,-1): t0(right), t1(up), t3(up-right) -> wait: right=0, up-right=45, up=90 -> [t0, t3, t1]!
        #   s2=(0.5,-0.5): t2(up), t3(left), t0(down-right) -> [t0, t2, t3]
        #   t2=(0.5,0.5):  s0(up-right), s3(left), s2(down) -> [s0, s3, s2]
        #   s3=(-0.5,0.5): t2(right), t1(up-left), t3(down) -> [t2, t1, t3]
        #   t3=(-0.5,-0.5): s2(right), s3(up), s1(down-left) -> [s2, s3, s1]
        rot[t0] = ["x", s2, s1]
        rot[s0] = ["y", t1, t2]
        rot[t1] = [s0, s1, s3]  # wait: right=0, down=270, down-right=315 -> CCW is [s0, s1, s3]? No: 0 -> 270 -> 315 is [s0, s1, s3]! Wait: down=270, down-right=315, right=0 -> CCW is [s1, s3, s0]!
        rot[t1] = [s0, s1, s3]  # [s0, s1, s3] is cyclic shift of [s1, s3, s0] -> YES!
        rot[s1] = [t0, t3, t1]
        rot[s2] = [t0, t2, t3]
        rot[t2] = [s0, s3, s2]
        rot[s3] = [t2, t1, t3]
        rot[t3] = [s2, s3, s1]
    nodes = S | T
    V, E, F = verify_planar_rotation_system(nodes, arcs, rot)
    assert is_k_vertex_connected(nodes, arcs, 2)
    assert not is_k_vertex_connected(nodes, arcs, 3)
    tau = min_dicut_size(nodes, arcs)
    assert tau == 3
    Q = [set(), set(), set()]
    verify_sink_regular_34(S, T, arcs, Q)
    # Explicit 3-dijoin packing via backtracking
    rem_S = {s: [1, 1, 1] for s in S}
    rem_T = {t: [1, 1, 1] for t in T}
    sol = {}
    found = None

    def bt(idx):
        nonlocal found
        if found is not None:
            return
        if idx == len(arcs):
            J = [[e for e, c in sol.items() if c == k] for k in range(3)]
            if all(is_strongly_connected(nodes, arcs, J[k]) for k in range(3)):
                found = J
            return
        u, v = arcs[idx]
        for c in range(3):
            if rem_S[u][c] > 0 and rem_T[v][c] > 0:
                rem_S[u][c] -= 1
                rem_T[v][c] -= 1
                sol[(u, v)] = c
                bt(idx + 1)
                if found is not None:
                    return
                rem_S[u][c] += 1
                rem_T[v][c] += 1

    bt(0)
    assert found is not None
    verify_3_dijoin_packing(S, T, arcs, Q, found)

    # Exhaustively enumerate ALL perfect matchings (rounded 1-factors) of D_26 and check connectivity of D_26 \ M!
    inc_S = {s: [e for e in arcs if e[0] == s] for s in S}
    S_list = sorted(S)
    rT = {t: 1 for t in T}
    cur = []
    tot_M = 0
    conn_M = 0

    def enum_M(si):
        nonlocal tot_M, conn_M
        if si == len(S_list):
            tot_M += 1
            if len(undirected_components(nodes, arcs, cur)) == 1:
                conn_M += 1
            return
        for e in inc_S[S_list[si]]:
            if rT[e[1]] > 0:
                rT[e[1]] -= 1
                cur.append(e)
                enum_M(si + 1)
                cur.pop()
                rT[e[1]] += 1

    enum_M(0)
    assert tot_M > 0 and conn_M == 0
    print(
        f"  [PASS] D_26: V={V}, E={E}, F={F} (chi=2), 2-connected (not 3-conn), tau={tau}, "
        f"3-dijoin packing OK, exhaustive {tot_M} perfect matchings -> {conn_M} connected."
    )


# =============================================================================
# Helper: Build D_37 and U_10 sink-inflation family D_{37+9m}
# =============================================================================
def build_D37():
    S = {"w0", "w1", "w2", "w3", "w4"}
    T = {"w5", "t3", "t4", "t5", "t6"}
    Q = [{"w0", "w1", "w2"}, set(), set()]
    arcs = [
        ("w0", "t3"), ("w1", "t3"), ("w2", "t3"),
        ("w0", "t4"), ("w4", "t4"), ("w2", "t4"),
        ("w3", "t5"), ("w1", "t5"), ("w2", "t5"),
        ("w3", "t6"), ("w4", "t6"), ("w2", "t6"),
    ]
    rot = {
        "w2": ["t3", "t5", "t6", "t4"],
        "t3": ["w2", "w0", "w1"],
        "t5": ["w2", "w1", "w3"],
        "t6": ["w2", "w3", "w4"],
        "t4": ["w2", "w4", "w0"],
        "w0": ["t3", "t4", "B1_t1", "B0_t0"],
        "w1": ["t5", "t3", "B0_t1", "B2_t0"],
        "w3": ["t6", "t5", "B2_t1"],
        "w4": ["t4", "t6", "B1_t0"],
        "w5": ["B0_s0", "B1_s0", "B2_s0"],
    }
    for name, in0, in1 in [("B0", "w0", "w1"), ("B1", "w4", "w0"), ("B2", "w1", "w3")]:
        s0, s1, s2, s3 = [f"{name}_s{k}" for k in range(4)]
        t0, t1, t2, t3, t4 = [f"{name}_t{k}" for k in range(5)]
        S.update([s0, s1, s2, s3])
        T.update([t0, t1, t2, t3, t4])
        Q[1].add(s0)
        Q[2].add(s1)
        arcs.extend([
            (s1, t0), (s3, t0), (s1, t1), (s0, t1), (s0, t2), (s3, t2),
            (s1, t3), (s0, t3), (s2, t3), (s1, t4), (s3, t4), (s2, t4),
            (s2, t2), (s0, "w5"), (in0, t0), (in1, t1),
        ])
        rot[t0] = [s3, s1, in0]
        rot[s1] = [t0, t4, t3, t1]
        rot[t1] = [s1, s0, in1]
        rot[s0] = [t1, t3, t2, "w5"]
        rot[t2] = [s0, s2, s3]
        rot[s3] = [t2, t4, t0]
        rot[t3] = [s1, s2, s0]
        rot[t4] = [s1, s3, s2]
        rot[s2] = [t2, t3, t4]
    return S, T, arcs, Q, rot


def inflate_sink_with_U10(S, T, arcs, Q, rot, target_sink, prefix):
    """
    Replace a degree-3 sink `target_sink` with the 10-vertex 3-connected planar block U_10,
    preserving simplicity, planarity (rotation system), 3-connectivity, tau=3, and adding +1 to rho.
    """
    assert target_sink in T
    n0, n1, n2 = rot[target_sink]  # CCW cyclic order of the 3 incoming source neighbors!
    # Remove target_sink and its 3 incoming arcs
    T.remove(target_sink)
    arcs[:] = [e for e in arcs if e[1] != target_sink]
    del rot[target_sink]

    # U_10 vertices: s0,s1,s2 (deg 4, in Q0,Q1,Q2), s3 (deg 3); t0,t1,t2 (boundary sinks), t3,t4,t5 (inner sinks)
    s0, s1, s2, s3 = [f"{prefix}_s{k}" for k in range(4)]
    t0, t1, t2, t3, t4, t5 = [f"{prefix}_t{k}" for k in range(6)]
    S.update([s0, s1, s2, s3])
    T.update([t0, t1, t2, t3, t4, t5])
    Q[0].add(s0)
    Q[1].add(s1)
    Q[2].add(s2)

    # Replace target_sink in rot[n0], rot[n1], rot[n2] with t0, t1, t2
    for nb, ti in ((n0, t0), (n1, t1), (n2, t2)):
        rot[nb] = [ti if x == target_sink else x for x in rot[nb]]
        arcs.append((nb, ti))

    # Internal arcs of U_10:
    # Outer 6-cycle (CCW): t0 -> s0 -> t1 -> s1 -> t2 -> s2 -> t0
    # Inner sinks t3 (adj s0,s1,s3), t4 (adj s1,s2,s3), t5 (adj s2,s0,s3)
    arcs.extend([
        (s0, t0), (s0, t1), (s0, t3), (s0, t5),
        (s1, t1), (s1, t2), (s1, t3), (s1, t4),
        (s2, t2), (s2, t0), (s2, t4), (s2, t5),
        (s3, t3), (s3, t4), (s3, t5),
    ])
    # In the plane: n0, n1, n2 appear CCW around target_sink.
    # So around the outer 6-cycle of U_10 going CCW, t0, t1, t2 appear in CCW order (t0, s0, t1, s1, t2, s2)!
    # At each outer vertex going CCW around the circle, CCW neighbor order is [outward, next_CCW, inward..., prev_CCW]!
    rot[t0] = [n0, s0, s2]
    rot[s0] = [t1, t3, t5, t0]
    rot[t1] = [n1, s1, s0]
    rot[s1] = [t2, t4, t3, t1]
    rot[t2] = [n2, s2, s1]
    rot[s2] = [t0, t5, t4, t2]
    # Inner ring (CCW around center s3): t3 (between s0,s1), t4 (between s1,s2), t5 (between s2,s0)
    # At t3: outward-right=s0, outward-left=s1, inward=s3 -> CCW is [s0, s1, s3]!
    rot[t3] = [s0, s1, s3]
    rot[t4] = [s1, s2, s3]
    rot[t5] = [s2, s0, s3]
    rot[s3] = [t3, t4, t5]
    return t3  # return an inner degree-3 sink for further recursive inflation


def find_3_dijoin_packing_fast(S, T, arcs, Q, prev_J=None, replaced_sink=None, u10_prefix=None):
    """Find explicit 3-dijoin packing; if inflating a sink by U_10, extend prev_J locally in O(1) time!"""
    nodes = S | T
    if prev_J is not None and replaced_sink is not None and u10_prefix is not None:
        # Find the colors of the 3 arcs that entered replaced_sink in prev_J!
        col_map = {}
        for k in range(3):
            for e in prev_J[k]:
                col_map[e] = k
        # Keep all unchanged arcs
        new_col = {e: col_map[e] for e in arcs if e in col_map}
        # Map the 3 boundary arcs entering prefix_t0, prefix_t1, prefix_t2 to the SAME colors as into replaced_sink!
        u_arcs = [e for e in arcs if e not in new_col]
        # Identify the 3 boundary arcs
        rem_S = {f"{u10_prefix}_s{k}": [1, 1, 1] for k in range(4)}
        rem_S[f"{u10_prefix}_s0"][0] = 2
        rem_S[f"{u10_prefix}_s1"][1] = 2
        rem_S[f"{u10_prefix}_s2"][2] = 2
        rem_T = {f"{u10_prefix}_t{k}": [1, 1, 1] for k in range(6)}
        int_u_arcs = []
        for u, v in u_arcs:
            if not u.startswith(u10_prefix + "_"):
                c = col_map[(u, replaced_sink)]
                new_col[(u, v)] = c
                rem_T[v][c] -= 1
            else:
                int_u_arcs.append((u, v))
        sol = {}
        found = None

        def bt(idx):
            nonlocal found
            if found is not None:
                return
            if idx == len(int_u_arcs):
                comb = dict(new_col)
                comb.update(sol)
                J = [[e for e, c in comb.items() if c == k] for k in range(3)]
                if all(is_strongly_connected(nodes, arcs, J[k]) for k in range(3)):
                    found = J
                return
            u, v = int_u_arcs[idx]
            for c in range(3):
                if rem_S[u][c] > 0 and rem_T[v][c] > 0:
                    rem_S[u][c] -= 1
                    rem_T[v][c] -= 1
                    sol[(u, v)] = c
                    bt(idx + 1)
                    if found is not None:
                        return
                    rem_S[u][c] += 1
                    rem_T[v][c] += 1

        bt(0)
        assert found is not None, "U_10 local packing extension failed"
        return found

    rem_S = {s: [1, 1, 1] for s in S}
    for k in range(3):
        for s in Q[k]:
            rem_S[s][k] = 2
    rem_T = {t: [1, 1, 1] for t in T}
    sol = {}
    found = None

    def bt(idx):
        nonlocal found
        if found is not None:
            return
        if idx == len(arcs):
            J = [[e for e, c in sol.items() if c == k] for k in range(3)]
            if all(is_strongly_connected(nodes, arcs, J[k]) for k in range(3)):
                found = J
            return
        u, v = arcs[idx]
        for c in range(3):
            if rem_S[u][c] > 0 and rem_T[v][c] > 0:
                rem_S[u][c] -= 1
                rem_T[v][c] -= 1
                sol[(u, v)] = c
                bt(idx + 1)
                if found is not None:
                    return
                rem_S[u][c] += 1
                rem_T[v][c] += 1

    bt(0)
    assert found is not None, "Packing not found"
    return found


# =============================================================================
# CHECK 2 & CHECK 3: Theorem 1 — D_37 (rho=3) & Infinite Family D_{37+9m}
# =============================================================================
def check_2_and_3_Theorem1():
    print("=== CHECK 2: Theorem 1 (base case rho=3) — D_37 (3-connected planar) ===")
    S, T, arcs, Q, rot = build_D37()
    nodes = S | T
    V, E, F = verify_planar_rotation_system(nodes, arcs, rot)
    assert (V, E, F) == (37, 60, 25)
    assert is_k_vertex_connected(nodes, arcs, 3)
    tau = min_dicut_size(nodes, arcs)
    assert tau == 3
    verify_sink_regular_34(S, T, arcs, Q)
    J = find_3_dijoin_packing_fast(S, T, arcs, Q)
    verify_3_dijoin_packing(S, T, arcs, Q, J)

    W = {"w0", "w1", "w2", "w3", "w4", "w5"}
    w_sz, c_sz = verify_handshaking_separator(S, T, arcs, Q, 0, W)
    assert (w_sz, c_sz) == (6, 7)

    # Proposition 3 verification on D_37: EVERY arc a=(s,t) in J[0] lies on an alternating cycle in H(J[0])!
    J0_set = set(J[0])
    alt_adj = {v: [] for v in nodes}
    for u, v in arcs:
        if (u, v) in J0_set:
            alt_adj[v].append(u)
        else:
            alt_adj[u].append(v)
    for s, t in J[0]:
        # Check directed path s -> t in alt_adj
        vis = {s}
        q = deque([s])
        while q:
            x = q.popleft()
            for y in alt_adj[x]:
                if y not in vis:
                    vis.add(y)
                    q.append(y)
        assert t in vis, f"Arc {(s,t)} in J[0] has no alternating cycle!"

    # Exhaustively enumerate ALL rounded 1-factors J of D_37 with dc(J) = Q[0]
    rS = {s: (2 if s in Q[0] else 1) for s in S}
    rT = {t: 1 for t in T}
    inc_S = {s: [e for e in arcs if e[0] == s] for s in S}
    S_list = sorted(S)
    cur = []
    tot_J = 0
    conn_J = 0

    def enum_J(si):
        nonlocal tot_J, conn_J
        if si == len(S_list):
            tot_J += 1
            if len(undirected_components(nodes, arcs, cur)) == 1:
                conn_J += 1
            return
        s = S_list[si]
        es = inc_S[s]
        if rS[s] == 1:
            for e in es:
                if rT[e[1]] > 0:
                    rT[e[1]] -= 1
                    cur.append(e)
                    enum_J(si + 1)
                    cur.pop()
                    rT[e[1]] += 1
        else:
            for i in range(len(es)):
                for j in range(i + 1, len(es)):
                    e1, e2 = es[i], es[j]
                    if rT[e1[1]] > 0 and rT[e2[1]] > 0:
                        rT[e1[1]] -= 1
                        rT[e2[1]] -= 1
                        cur.append(e1)
                        cur.append(e2)
                        enum_J(si + 1)
                        cur.pop()
                        cur.pop()
                        rT[e1[1]] += 1
                        rT[e2[1]] += 1

    enum_J(0)
    assert tot_J == 3888 and conn_J == 0
    print(
        f"  [PASS] D_37: V={V}, E={E}, F={F} (chi=2), 3-connected, tau={tau}, 3-dijoin packing OK, "
        f"Prop 3 alternating-cycle OK ({len(J[0])}/{len(J[0])} arcs), "
        f"Handshaking (|W|={w_sz}, c={c_sz}), exhaustive {tot_J} rounded 1-factors -> {conn_J} connected."
    )

    print("=== CHECK 3: Theorem 1 (infinite family rho=3+m) — U_10 inflation m=1,2,3 ===")
    target = "t6"
    prev_J = J
    for m in range(1, 4):
        pref = f"U{m}"
        old_target = target
        target = inflate_sink_with_U10(S, T, arcs, Q, rot, old_target, pref)
        nodes = S | T
        V, E, F = verify_planar_rotation_system(nodes, arcs, rot)
        assert V == 37 + 9 * m and E == 60 + 15 * m
        assert is_k_vertex_connected(nodes, arcs, 3)
        tau = min_dicut_size(nodes, arcs)
        assert tau == 3
        verify_sink_regular_34(S, T, arcs, Q)
        prev_J = find_3_dijoin_packing_fast(S, T, arcs, Q, prev_J, old_target, pref)
        verify_3_dijoin_packing(S, T, arcs, Q, prev_J)
        w_sz, c_sz = verify_handshaking_separator(S, T, arcs, Q, 0, W)
        ncomp0 = len(undirected_components(nodes, arcs, prev_J[0]))
        assert ncomp0 >= 2
        print(
            f"  [PASS] m={m} (rho={3+m}): V={V}, E={E}, F={F} (chi=2), 3-connected, tau={tau}, "
            f"3-dijoin packing OK, Handshaking (|W|={w_sz}, c={c_sz}), comps(D\\J1)={ncomp0}."
        )


# =============================================================================
# CHECK 4: Theorem 2 — D_135 (Z_3-symmetric 3-connected planar, ALL 3 Q_i fail!)
# =============================================================================
def check_4_Theorem2():
    print("=== CHECK 4: Theorem 2 — D_135 (Z_3-symmetric 3-connected planar, all 3 Q_i fail) ===")
    S, T, arcs = set(), set(), []
    Q = [set(), set(), set()]
    rot = {}

    for c in range(3):
        P = f"C{c}_"
        w0, w1, w2, w3, w4, w5 = [P + x for x in ("w0", "w1", "w2", "w3", "w4", "w5")]
        t3, t4, t5 = [P + x for x in ("t3", "t4", "t5")]
        S.update([w0, w1, w2, w3, w4])
        T.update([w5, t3, t4, t5])
        Q[c].update([w0, w1, w2])
        arcs.extend([
            (w0, t3), (w1, t3), (w2, t3),
            (w0, t4), (w4, t4), (w2, t4),
            (w3, t5), (w1, t5), (w2, t5),
        ])
        h0, h1, h2 = f"H_h{c}_0", f"H_h{c}_1", f"H_h{c}_2"
        arcs.extend([(w2, h0), (w3, h1), (w4, h2)])
        # Reverse D_37 rotation lists so hole order (w4, w3, w2) matches H_hub's [h2, h1, h0]!
        rot[w2] = [t3, t5, h0, t4]
        rot[t3] = [w2, w0, w1]
        rot[t5] = [w2, w1, w3]
        rot[t4] = [w2, w4, w0]
        rot[w0] = [t3, t4, P + "B1_t1", P + "B0_t0"]
        rot[w1] = [t5, t3, P + "B0_t1", P + "B2_t0"]
        rot[w3] = [h1, t5, P + "B2_t1"]
        rot[w4] = [t4, h2, P + "B1_t0"]
        rot[w5] = [P + "B0_s0", P + "B1_s0", P + "B2_s0"]

        for name, in0, in1 in [(P + "B0", w0, w1), (P + "B1", w4, w0), (P + "B2", w1, w3)]:
            s0, s1, s2, s3 = [f"{name}_s{k}" for k in range(4)]
            t0, t1, t2, bt3, bt4 = [f"{name}_t{k}" for k in range(5)]
            S.update([s0, s1, s2, s3])
            T.update([t0, t1, t2, bt3, bt4])
            Q[(c + 1) % 3].add(s0)
            Q[(c + 2) % 3].add(s1)
            arcs.extend([
                (s1, t0), (s3, t0), (s1, t1), (s0, t1), (s0, t2), (s3, t2),
                (s1, bt3), (s0, bt3), (s2, bt3), (s1, bt4), (s3, bt4), (s2, bt4),
                (s2, t2), (s0, w5), (in0, t0), (in1, t1),
            ])
            rot[t0] = [s3, s1, in0]
            rot[s1] = [t0, bt4, bt3, t1]
            rot[t1] = [s1, s0, in1]
            rot[s0] = [t1, bt3, t2, w5]
            rot[t2] = [s0, s2, s3]
            rot[s3] = [t2, bt4, t0]
            rot[bt3] = [s1, s2, s0]
            rot[bt4] = [s1, s3, s2]
            rot[s2] = [t2, bt3, bt4]

    for c in range(3):
        cp = (c + 1) % 3
        cm = (c - 1) % 3
        h0, h1, h2 = f"H_h{c}_0", f"H_h{c}_1", f"H_h{c}_2"
        r, v, u = f"H_r{c}", f"H_v{c}", f"H_u{c}"
        p, q, z = f"H_p{c}", f"H_q{c}", f"H_z{c}"
        S.update([r, v, u, z])
        T.update([h0, h1, h2, p, q])
        arcs.extend([
            (r, h0), (r, h1), (r, p),
            (v, h1), (v, h2), (v, p),
            (u, h2), (u, f"H_h{cp}_0"), (u, q),
            (z, p), (z, q), (z, f"H_q{cm}"),
        ])
        rot[h0] = [f"C{c}_w2", r, f"H_u{cm}"]
        rot[r] = [h1, p, h0]
        rot[h1] = [f"C{c}_w3", v, r]
        rot[v] = [h2, p, h1]
        rot[h2] = [f"C{c}_w4", u, v]
        rot[u] = [f"H_h{cp}_0", q, h2]
        rot[p] = [r, v, z]
        rot[q] = [u, f"H_z{cp}", z]
        rot[z] = [p, q, f"H_q{cm}"]

    nodes = S | T
    V, E, F = verify_planar_rotation_system(nodes, arcs, rot)
    assert (V, E, F) == (135, 216, 83)
    assert is_k_vertex_connected(nodes, arcs, 3)
    tau = min_dicut_size(nodes, arcs)
    assert tau == 3
    verify_sink_regular_34(S, T, arcs, Q)

    # Construct explicit Z_3-symmetric 3-dijoin packing (J0, J1, J2)
    c0_S = [v for v in S if v.startswith("C0_")]
    c0_T = [v for v in T if v.startswith("C0_")]
    c0_int_arcs = [e for e in arcs if e[0].startswith("C0_") and e[1].startswith("C0_")]
    rem_S = {s: [1, 1, 1] for s in c0_S}
    for k in range(3):
        for s in Q[k]:
            if s in rem_S:
                rem_S[s][k] = 2
    rem_S["C0_w2"][0] -= 1
    rem_S["C0_w3"][1] -= 1
    rem_S["C0_w4"][2] -= 1
    rem_T = {t: [1, 1, 1] for t in c0_T}
    c0_sols = []
    sol = {}

    def bt_c0(idx):
        if len(c0_sols) >= 20:
            return
        if idx == len(c0_int_arcs):
            c0_sols.append(dict(sol))
            return
        u, v = c0_int_arcs[idx]
        for col in range(3):
            if rem_S[u][col] > 0 and rem_T[v][col] > 0:
                rem_S[u][col] -= 1
                rem_T[v][col] -= 1
                sol[(u, v)] = col
                bt_c0(idx + 1)
                rem_S[u][col] += 1
                rem_T[v][col] += 1

    bt_c0(0)

    h0_arcs = [
        ("H_r0", "H_h0_0"), ("H_r0", "H_h0_1"), ("H_r0", "H_p0"),
        ("H_v0", "H_h0_1"), ("H_v0", "H_h0_2"), ("H_v0", "H_p0"),
        ("H_u0", "H_h0_2"), ("H_u0", "H_h1_0"), ("H_u0", "H_q0"),
        ("H_z0", "H_p0"), ("H_z0", "H_q0"), ("H_z0", "H_q2"),
    ]

    def rot_h(v, k):
        for d in ("0", "1", "2"):
            if f"H_h{d}_" in v:
                return v.replace(f"H_h{d}_", f"H_h{(int(d) + k) % 3}_")
        return v[:-1] + str((int(v[-1]) + k) % 3)

    h_rem_S = {s: [1, 1, 1] for s in S if s.startswith("H_")}
    h_rem_T = {t: [1, 1, 1] for t in T if t.startswith("H_")}
    for c in range(3):
        h_rem_T[f"H_h{c}_0"][c] -= 1
        h_rem_T[f"H_h{c}_1"][(c + 1) % 3] -= 1
        h_rem_T[f"H_h{c}_2"][(c + 2) % 3] -= 1
    h_sols = []
    hsol = {}

    def bt_h(idx):
        if len(h_sols) >= 20:
            return
        if idx == len(h0_arcs):
            h_sols.append(dict(hsol))
            return
        u, v = h0_arcs[idx]
        for col in range(3):
            ok = True
            triples = []
            for k in range(3):
                uk, vk, ck = rot_h(u, k), rot_h(v, k), (col + k) % 3
                if h_rem_S[uk][ck] <= 0 or h_rem_T[vk][ck] <= 0:
                    ok = False
                    break
                triples.append((uk, vk, ck))
            if ok:
                for uk, vk, ck in triples:
                    h_rem_S[uk][ck] -= 1
                    h_rem_T[vk][ck] -= 1
                    hsol[(uk, vk)] = ck
                bt_h(idx + 1)
                for uk, vk, ck in triples:
                    h_rem_S[uk][ck] += 1
                    h_rem_T[vk][ck] += 1

    bt_h(0)

    J_sym = None
    for c0s in c0_sols:
        for hs in h_sols:
            full_col = dict(hs)
            for c in range(3):
                for (u, v), col in c0s.items():
                    full_col[(u.replace("C0_", f"C{c}_"), v.replace("C0_", f"C{c}_"))] = (col + c) % 3
                full_col[(f"C{c}_w2", f"H_h{c}_0")] = c
                full_col[(f"C{c}_w3", f"H_h{c}_1")] = (c + 1) % 3
                full_col[(f"C{c}_w4", f"H_h{c}_2")] = (c + 2) % 3
            J_cand = [[e for e, col in full_col.items() if col == k] for k in range(3)]
            if all(is_strongly_connected(nodes, arcs, J_cand[k]) for k in range(3)):
                J_sym = J_cand
                break
        if J_sym is not None:
            break
    assert J_sym is not None
    verify_3_dijoin_packing(S, T, arcs, Q, J_sym)

    # Verify Handshaking obstruction AND disconnectedness of D_135 \ J_i for ALL THREE i in {0, 1, 2}!
    comp_counts = []
    for i in range(3):
        W_i = {f"C{i}_w{k}" for k in range(6)}
        w_sz, c_sz = verify_handshaking_separator(S, T, arcs, Q, i, W_i)
        assert (w_sz, c_sz) == (6, 7)
        nc = len(undirected_components(nodes, arcs, J_sym[i]))
        assert nc >= 2
        comp_counts.append(nc)

    print(
        f"  [PASS] D_135: V={V}, E={E}, F={F} (chi=2), 3-connected, tau={tau}, "
        f"Z_3-symmetric 3-dijoin packing OK, Handshaking (|W^(i)|=6, c=7) for ALL i in {{0,1,2}}, "
        f"comps(D_135 \\ J_i) = {comp_counts}."
    )


def check_5_U10_universal_lemma():
    """Verify the exact 6-row Table 1 U_10 internal 3-colorings for all 6 boundary permutations."""
    print("[Check 5] Verifying U_10 universal 3-dijoin inflation lemma (all 6 boundary permutations)...")
    S_u = ["s0", "s1", "s2", "s3"]
    T_u = ["t0", "t1", "t2", "t3", "t4", "t5"]
    arcs_u = [
        ("s0", "t0"), ("s0", "t1"), ("s0", "t3"), ("s0", "t5"),
        ("s1", "t1"), ("s1", "t2"), ("s1", "t3"), ("s1", "t4"),
        ("s2", "t2"), ("s2", "t0"), ("s2", "t4"), ("s2", "t5"),
        ("s3", "t3"), ("s3", "t4"), ("s3", "t5"),
    ]
    arc_set = set(arcs_u)
    # Exact Table 1 colorings: (c0, c1, c2) -> (J1, J2, J3)
    table1 = {
        (1, 2, 3): (
            [("s0","t1"),("s0","t3"),("s1","t2"),("s2","t5"),("s3","t4")],
            [("s0","t0"),("s1","t3"),("s1","t4"),("s2","t2"),("s3","t5")],
            [("s0","t5"),("s1","t1"),("s2","t0"),("s2","t4"),("s3","t3")],
        ),
        (1, 3, 2): (
            [("s0","t1"),("s0","t3"),("s1","t2"),("s2","t4"),("s3","t5")],
            [("s0","t0"),("s1","t1"),("s1","t3"),("s2","t5"),("s3","t4")],
            [("s0","t5"),("s1","t4"),("s2","t2"),("s2","t0"),("s3","t3")],
        ),
        (2, 1, 3): (
            [("s0","t0"),("s0","t3"),("s1","t2"),("s2","t5"),("s3","t4")],
            [("s0","t1"),("s1","t3"),("s1","t4"),("s2","t2"),("s3","t5")],
            [("s0","t5"),("s1","t1"),("s2","t0"),("s2","t4"),("s3","t3")],
        ),
        (2, 3, 1): (
            [("s0","t0"),("s0","t1"),("s1","t3"),("s2","t4"),("s3","t5")],
            [("s0","t3"),("s1","t1"),("s1","t2"),("s2","t5"),("s3","t4")],
            [("s0","t5"),("s1","t4"),("s2","t2"),("s2","t0"),("s3","t3")],
        ),
        (3, 1, 2): (
            [("s0","t0"),("s0","t3"),("s1","t2"),("s2","t5"),("s3","t4")],
            [("s0","t1"),("s1","t3"),("s1","t4"),("s2","t0"),("s3","t5")],
            [("s0","t5"),("s1","t1"),("s2","t2"),("s2","t4"),("s3","t3")],
        ),
        (3, 2, 1): (
            [("s0","t0"),("s0","t1"),("s1","t3"),("s2","t5"),("s3","t4")],
            [("s0","t3"),("s1","t2"),("s1","t4"),("s2","t0"),("s3","t5")],
            [("s0","t5"),("s1","t1"),("s2","t2"),("s2","t4"),("s3","t3")],
        ),
    }
    assert len(table1) == 6
    nodes_star = set(S_u) | set(T_u) | {"x"}
    arcs_star = list(arcs_u) + [("x", "t0"), ("x", "t1"), ("x", "t2")]
    for perm, (j1, j2, j3) in table1.items():
        # Verify exact partition of all 15 internal arcs
        all_j = j1 + j2 + j3
        assert len(all_j) == 15 and set(all_j) == arc_set
        for k, jk in enumerate((j1, j2, j3), 1):
            # Verify source out-degrees in J_k
            out_s = {s: sum(1 for u, v in jk if u == s) for s in S_u}
            assert out_s["s0"] == (2 if k == 1 else 1)
            assert out_s["s1"] == (2 if k == 2 else 1)
            assert out_s["s2"] == (2 if k == 3 else 1)
            assert out_s["s3"] == 1
            # Verify sink in-degrees including external arc (x, t_i) of color perm[i]
            ext_k = [("x", f"t{i}") for i in range(3) if perm[i] == k]
            assert len(ext_k) == 1
            jk_full = jk + ext_k
            in_t = {t: sum(1 for u, v in jk_full if v == t) for t in T_u}
            assert all(in_t[t] == 1 for t in T_u)
            # Verify contracted gadget U_10^* + (J_k^full)^{-1} is strongly connected
            assert is_strongly_connected(nodes_star, arcs_star, jk_full), (
                f"Not strongly connected for perm={perm}, k={k}"
            )
    print("  [PASS] All 6 boundary permutations of U_10 satisfy degree + contracted strong connectivity for k in {1,2,3}.")


def main():
    t0 = time.monotonic()
    check_1_D26()
    check_2_and_3_Theorem1()
    check_4_Theorem2()
    check_5_U10_universal_lemma()
    dt = time.monotonic() - t0
    print(f"\nALL 5 CHECKS PASSED in {dt:.2f}s (pure Python stdlib, zero floats).")



if __name__ == "__main__":
    main()
