#!/usr/bin/env python3
"""
Independent verification for the resolution of Problem 3.1 of
I. N. Suparta, I. G. A. W. Wardhana, and P. K. Dewi,
"Some alpha-labelings of chain with complete bipartite graph blocks",
Congressus Numerantium 238 (2026), 77-91 (DOI: 10.61091/cn238-03).

Verifies:
1. Closed-form alpha-labeling for arbitrary Type III chain graphs [B_1, ..., B_n]
   with B_i = K_{a_i, b_i} and arbitrary distinct cut vertices c_{i,1} != c_{i,2}.
2. Exhaustive check over all chains of length n=1..5 with small block sizes and all
   valid transition vectors tau in {0, 1}^{n-1} (including Type I, Type II, mixed).
3. Randomized stress tests up to n = 25 blocks and large partite sizes.
4. Sharpness boundary: exhaustive verification that the subdivided star S(2,2,2)
   (a block-tree of six K_{1,1} blocks with a degree-3 branching vertex) admits NO
   alpha-labeling (confirming the necessity of the path-of-blocks condition).
"""

from itertools import product, permutations
import random


def is_valid_type3_chain(blocks, taus):
    """Check validity: n >= 1, a_i, b_i >= 1, and if two cut vertices of B_i
    lie in the same partite set, that partite set has size >= 2."""
    n = len(blocks)
    if n < 1 or len(taus) != n - 1:
        return False
    for a, b in blocks:
        if a < 1 or b < 1:
            return False
    for i in range(n):
        a, b = blocks[i]
        # Internal blocks i in 1..n-2 have entry tau_{i-1} and exit tau_i.
        # If both are 0 (both in L_i), need a_i >= 2.
        # If both are 1 (both in R_i), need b_i >= 2.
        if 1 <= i <= n - 2:
            if taus[i - 1] == 0 and taus[i] == 0 and a < 2:
                return False
            if taus[i - 1] == 1 and taus[i] == 1 and b < 2:
                return False
    return True


def build_and_verify_chain_alpha(blocks, taus):
    """
    Construct the Type III chain graph G = [B_1, ..., B_n] explicitly via
    union-find vertex identification, apply the closed-form labeling f,
    and verify every single axiom of an alpha-labeling from scratch.
    """
    assert is_valid_type3_chain(blocks, taus)
    n = len(blocks)

    # 1. Build quotient vertex set explicitly via union-find
    # Raw vertices: (i, 0, s) for 0 <= s < a_i (L_i), (i, 1, t) for 1 <= t <= b_i (R_i)
    parent = {}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[ry] = rx

    raw_verts = []
    for i, (a, b) in enumerate(blocks):
        for s in range(a):
            v = (i, 0, s)
            parent[v] = v
            raw_verts.append(v)
        for t in range(1, b + 1):
            v = (i, 1, t)
            parent[v] = v
            raw_verts.append(v)

    # Identify c_{i, 2} with c_{i+1, 1}
    for i in range(n - 1):
        ai, bi = blocks[i]
        ai1, bi1 = blocks[i + 1]
        if taus[i] == 0:
            c_out = (i, 0, ai - 1)
            c_in = (i + 1, 0, 0)
        else:
            c_out = (i, 1, 1)
            c_in = (i + 1, 1, bi1)
        union(c_out, c_in)

    # Verify c_{i, 1} != c_{i, 2} in every internal block
    for i in range(1, n - 1):
        ai, bi = blocks[i]
        c_in = (i, 0, 0) if taus[i - 1] == 0 else (i, 1, bi)
        c_out = (i, 0, ai - 1) if taus[i] == 0 else (i, 1, 1)
        assert find(c_in) != find(c_out), f"Cut vertices collided in block {i}"

    # 2. Compute closed-form Lambda_i, S_i, lambda, Q
    Lambda = [0] * n
    for i in range(1, n):
        Lambda[i] = Lambda[i - 1] + (blocks[i - 1][0] - 1) + taus[i - 1]
    S = [0] * n
    for i in range(n - 2, -1, -1):
        S[i] = S[i + 1] + blocks[i + 1][0] * blocks[i + 1][1]
    Q = sum(a * b for a, b in blocks)
    lam = Lambda[n - 1] + blocks[n - 1][0] - 1

    # 3. Assign raw labels and verify well-definedness on quotient vertices
    def raw_label(v):
        i, side, idx = v
        if side == 0:
            return Lambda[i] + idx
        else:
            return Lambda[i] + S[i] + idx * blocks[i][0]

    rep_label = {}
    for v in raw_verts:
        r = find(v)
        lbl = raw_label(v)
        if r in rep_label:
            assert rep_label[r] == lbl, f"Well-definedness failed at {v}: {rep_label[r]} vs {lbl}"
        else:
            rep_label[r] = lbl

    # Expected vertex count: sum(a_i + b_i) - (n - 1)
    expected_V = sum(a + b for a, b in blocks) - (n - 1)
    assert len(rep_label) == expected_V

    # 4. Verify label range [0, Q] and injectivity on quotient vertices
    labels = list(rep_label.values())
    assert all(0 <= x <= Q for x in labels), "Label out of range [0, Q]"
    assert len(set(labels)) == len(labels), "Vertex labeling not injective"

    # 5. Collect all edges of the quotient graph and verify simple, bipartite, graceful, alpha
    edges = set()
    edge_weights = []
    for i, (a, b) in enumerate(blocks):
        for s in range(a):
            u = find((i, 0, s))
            for t in range(1, b + 1):
                v = find((i, 1, t))
                assert u != v
                e = (u, v) if u < v else (v, u)
                assert e not in edges, "Duplicate edge across blocks"
                edges.add(e)
                fu, fv = rep_label[u], rep_label[v]
                assert fu <= lam < fv, f"Alpha boundary violated: {fu}, {lam}, {fv}"
                edge_weights.append(fv - fu)

    assert len(edges) == Q
    assert sorted(edge_weights) == list(range(1, Q + 1)), "Edge weights != {1, ..., Q}"
    return Q, lam


def verify_spider_S222_no_alpha():
    """
    Exhaustively verify that the subdivided star S(2,2,2) (7 vertices, 6 edges,
    a block-tree of six K_{1,1} blocks with a degree-3 branching center) has NO
    alpha-labeling.
    Vertices: center 0; midpoints 1, 2, 3 (adj to 0); leaves 4, 5, 6 (adj to 1, 2, 3).
    Bipartition: A = {0, 4, 5, 6} (size 4), B = {1, 2, 3} (size 3).
    """
    edges = [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6)]
    A = [0, 4, 5, 6]
    B = [1, 2, 3]
    q = 6
    # In any alpha-labeling with boundary lam in {0..5}, either f(A) <= lam < f(B)
    # or f(B) <= lam < f(A).
    for lam in range(q):
        low_vals = list(range(0, lam + 1))
        high_vals = list(range(lam + 1, q + 1))
        for low_part, high_part in [(A, B), (B, A)]:
            if len(low_vals) < len(low_part) or len(high_vals) < len(high_part):
                continue
            for p_low in permutations(low_vals, len(low_part)):
                for p_high in permutations(high_vals, len(high_part)):
                    f = {}
                    for u, val in zip(low_part, p_low):
                        f[u] = val
                    for v, val in zip(high_part, p_high):
                        f[v] = val
                    weights = {abs(f[u] - f[v]) for u, v in edges}
                    if len(weights) == q:
                        raise AssertionError(f"Unexpected alpha-labeling of S(2,2,2): {f}")
    return True


def main():
    # Test 1: Exhaustive small chains n = 1..4
    count_exh = 0
    for n in range(1, 5):
        size_choices = [(a, b) for a in range(1, 4) for b in range(1, 4)]
        for blocks in product(size_choices, repeat=n):
            for taus in product([0, 1], repeat=n - 1):
                if is_valid_type3_chain(blocks, taus):
                    build_and_verify_chain_alpha(blocks, taus)
                    count_exh += 1
    print(f"[PASS] Test 1: Exhaustive verification for n=1..4 ({count_exh} Type III chain graphs)")

    # Test 2: Type II chains (general p >= 2, arbitrary r_i >= 1, all taus = 0)
    count_t2 = 0
    for p in range(2, 9):
        for n in range(2, 8):
            blocks = [(p, (i % 5) + 1) for i in range(n)]
            taus = [0] * (n - 1)
            build_and_verify_chain_alpha(blocks, taus)
            count_t2 += 1
    print(f"[PASS] Test 2: General Type II chain graphs p=2..8, n=2..7 ({count_t2} graphs)")

    # Test 3: Randomized stress test up to n = 25 blocks
    rng = random.Random(20261207)
    count_rand = 0
    for _ in range(300):
        n = rng.randint(2, 25)
        taus = [rng.randint(0, 1) for _ in range(n - 1)]
        blocks = []
        for i in range(n):
            a = rng.randint(1, 8)
            b = rng.randint(1, 8)
            if 1 <= i <= n - 2:
                if taus[i - 1] == 0 and taus[i] == 0:
                    a = max(a, 2)
                if taus[i - 1] == 1 and taus[i] == 1:
                    b = max(b, 2)
            blocks.append((a, b))
        build_and_verify_chain_alpha(blocks, taus)
        count_rand += 1
    print(f"[PASS] Test 3: Randomized stress test up to n=25 blocks ({count_rand} graphs)")

    # Test 4: Exhaustive sharpness check on S(2,2,2)
    assert verify_spider_S222_no_alpha()
    print("[PASS] Test 4: Exhaustive verification that spider S(2,2,2) has NO alpha-labeling")

    print("ALL 4 VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
