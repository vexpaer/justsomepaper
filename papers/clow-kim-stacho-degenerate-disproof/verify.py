#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the universal disproof of
Conjecture 6 of A. Clow, S. Kim, and L. Stacho,
"A Note on Large Degenerate Induced Subgraphs in Sparse Graphs",
The Electronic Journal of Combinatorics 33(2) (2026), #P2.41 (arXiv:2511.13693).

For every integer pair (d, k) with 1 <= d < k <= 2*d, we construct the connected
(2k + 1)-vertex graph
    G(k, d) = I_{d+1} v (K_{k - d} + K_k)
and verify:
  1. G(k, d) is simple and connected (diameter <= 2).
  2. G(k, d) has degeneracy EXACTLY k.
  3. By exhaustive brute-force over all 2^(2k+1) vertex subsets (for all 2 <= k <= 7),
     the maximum induced d-degenerate subgraph order is EXACTLY alpha_d(G(k, d)) = 2d + 1.
  4. (2d + 1) / (2k + 1) < (d + 1) / (k + 1), strictly refuting Conjecture 6 for
     every k >= 3 and every ceil(k/2) <= d <= k - 1.
"""

from collections import deque
import itertools


def build_G(k: int, d: int):
    """Build G(k, d) = I_{d+1} join (K_{k-d} disjoint-union K_k) on 2k + 1 vertices.
    Partition:
      A = {0, ..., k - d - 1}            (clique K_{k - d})
      B = {k - d, ..., k}                (independent set I_{d + 1})
      C = {k + 1, ..., 2k}               (clique K_k)
    """
    a = k - d
    b = d + 1
    n = 2 * k + 1
    assert a + b + k == n
    adj = [set() for _ in range(n)]
    # Clique A
    for i in range(a):
        for j in range(i + 1, a):
            adj[i].add(j)
            adj[j].add(i)
    # Clique C
    for i in range(a + b, n):
        for j in range(i + 1, n):
            adj[i].add(j)
            adj[j].add(i)
    # Complete join B -- A and B -- C
    for i in range(a, a + b):
        for j in range(a):
            adj[i].add(j)
            adj[j].add(i)
        for j in range(a + b, n):
            adj[i].add(j)
            adj[j].add(i)
    return adj, n


def is_connected(adj, n: int) -> bool:
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    return len(seen) == n


def is_d_degenerate_induced(adj, subset, d: int) -> bool:
    """Return True iff the induced subgraph on `subset` is d-degenerate
    (equivalently, can be peeled to empty by repeatedly removing a vertex of degree <= d)."""
    rem = set(subset)
    while rem:
        removed = False
        for v in list(rem):
            deg = sum(1 for u in adj[v] if u in rem)
            if deg <= d:
                rem.remove(v)
                removed = True
                break
        if not removed:
            return False
    return True


def exact_degeneracy(adj, n: int) -> int:
    """Compute exact degeneracy of graph on 0..n-1."""
    for d in range(n):
        if is_d_degenerate_induced(adj, range(n), d):
            return d
    raise AssertionError("unreachable")


def brute_force_alpha_d(adj, n: int, d: int) -> int:
    """Compute exact alpha_d(G) by checking subsets in descending size order."""
    for sz in range(n, 0, -1):
        for comb in itertools.combinations(range(n), sz):
            if is_d_degenerate_induced(adj, comb, d):
                return sz
    return 0


def main():
    print("=== 1. Exhaustive Brute-Force Verification for 2 <= k <= 6 (n <= 13) ===")
    checked_pairs = 0
    for k in range(2, 7):
        for d in range(1, k):
            if k > 2 * d:
                continue
            adj, n = build_G(k, d)
            assert is_connected(adj, n), f"G({k},{d}) not connected"
            deg = exact_degeneracy(adj, n)
            assert deg == k, f"G({k},{d}) degeneracy {deg} != {k}"
            ad = brute_force_alpha_d(adj, n, d)
            assert ad == 2 * d + 1, f"G({k},{d}) alpha_{d} = {ad} != {2*d+1}"
            assert (2 * d + 1) * (k + 1) < (d + 1) * (2 * k + 1)
            print(
                f"  G({k},{d}): n={n:2d}, deg={deg}, alpha_{d}={ad:2d}, "
                f"ratio={ad}/{n}={ad/n:.6f} < {d+1}/{k+1}={(d+1)/(k+1):.6f}  [PASS]"
            )
            checked_pairs += 1

    print(f"All {checked_pairs} pairs for 2 <= k <= 6 passed exhaustive brute-force verification.")

    print("\n=== 2. Direct Verification for k = 7 (n = 15, d in {4, 5, 6}) ===")
    for d in [4, 5, 6]:
        k = 7
        adj, n = build_G(k, d)
        assert is_connected(adj, n)
        assert exact_degeneracy(adj, n) == k
        # Verify witness of size 2d + 1 is d-degenerate
        witness = list(range(k - d, k + 1)) + list(range(k + 1, k + 1 + d))
        assert len(witness) == 2 * d + 1
        assert is_d_degenerate_induced(adj, witness, d)
        # Verify NO subset of size 2d + 2 is d-degenerate
        for comb in itertools.combinations(range(n), 2 * d + 2):
            assert not is_d_degenerate_induced(adj, comb, d), f"Unexpected {d}-deg subset of size {2*d+2}"
        print(
            f"  G(7,{d}): n=15, deg=7, alpha_{d}={2*d+1:2d}, "
            f"ratio={2*d+1}/15={(2*d+1)/15:.6f} < {d+1}/8={(d+1)/8:.6f}  [PASS]"
        )

    print("\n=== 3. Arithmetic Check for All 3 <= k <= 100, ceil(k/2) <= d <= k - 1 ===")
    arith_count = 0
    for k in range(3, 101):
        for d in range((k + 1) // 2, k):
            assert 1 <= d < k <= 2 * d
            assert (2 * d + 1) * (k + 1) < (d + 1) * (2 * k + 1)
            arith_count += 1
    print(f"Verified strict inequality (2d+1)/(2k+1) < (d+1)/(k+1) for {arith_count} pairs (3 <= k <= 100).")

    print("\n=== 4. Sharp Threshold Check: K_{2d+2} at k = 2d + 1 (0 <= d <= 5) ===")
    for d in range(6):
        k = 2 * d + 1
        n = 2 * d + 2
        adj = [set(range(n)) - {i} for i in range(n)]
        assert exact_degeneracy(adj, n) == k
        ad = brute_force_alpha_d(adj, n, d)
        assert ad == d + 1 and 2 * ad == n
        print(f"  K_{n} (d={d}, k={k}): deg={k}, alpha_{d}={ad}, ratio={ad}/{n}=1/2  [PASS]")

    print("\nALL CHECKS PASSED SUCCESSFULLY!")


if __name__ == "__main__":
    main()
