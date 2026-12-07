#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for Shallit (2021) INTEGERS 21 #A124
Section 6 Concluding Remarks Conjecture on Frobenius numbers of Beatty sequences.
"""

import math
from fractions import Fraction


def compute_frobenius(gens):
    """
    Exact Frobenius number of a finite set of positive integers `gens` with gcd = 1,
    computed via dynamic programming (sliding window of length a_0 = min(gens)).
    """
    gens = sorted(set(gens))
    a0 = gens[0]
    assert math.gcd(*gens) == 1, "gcd must be 1 for Frobenius number to exist"
    reachable = [False] * a0
    reachable[0] = True
    run = 1
    m = 0
    last_unrep = -1
    # Maintain residue classes or simple bounded DP up to a_0 * a_max
    # Using Dijkstra/0-1 BFS on residues mod a0 gives exact Frobenius number:
    INF = 10**18
    dist = [INF] * a0
    dist[0] = 0
    import heapq
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > dist[r]:
            continue
        for g in gens[1:]:
            nr = (r + g) % a0
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    return max(dist) - a0


def tail_beatty_frobenius(alpha_fn, n, window=150):
    """Compute G_alpha(n) using tail generators b_n, ..., b_{n+window}."""
    gens = [alpha_fn(k) for k in range(n, n + window)]
    if math.gcd(*gens) != 1:
        return None
    g = compute_frobenius(gens)
    # Verify stability if we add more generators
    gens2 = [alpha_fn(k) for k in range(n, n + window + 100)]
    g2 = compute_frobenius(gens2)
    assert g == g2, f"Unstable Frobenius at n={n}: {g} vs {g2}"
    return g


def test_irrational_beatty():
    print("[1/4] Testing irrational Beatty sequences...")
    phi = (1 + math.sqrt(5)) / 2
    cases = [
        ("phi", phi, 1, 1, 20),
        ("sqrt(2)", math.sqrt(2), 1, 1, 20),
        ("sqrt(3)", math.sqrt(3), 1, 1, 20),
        ("phi^2", phi**2, 2, 1, 20),
        ("pi", math.pi, 3, 1, 20),
        ("e", math.e, 2, 1, 20),
    ]
    for name, alpha, q_exp, n_min, n_max in cases:
        q = math.floor(alpha)
        assert q == q_exp
        diffs = []
        ratios = []
        for n in range(n_min, n_max + 1):
            g = tail_beatty_frobenius(lambda k, a=alpha: math.floor(k * a), n, window=200)
            bn = math.floor(n * alpha)
            diffs.append(g - (q + 1) * bn)
            ratios.append(g / n)
        target = (q + 1) * alpha
        err = abs(ratios[-1] - target)
        print(f"  {name:8s}: diff range = [{min(diffs):3d}, {max(diffs):3d}], "
              f"G({n_max})/{n_max} = {ratios[-1]:.6f} (target {(q+1)*alpha:.6f}, err={err:.4f})")
        assert max(diffs) - min(diffs) < 100, f"Unexpectedly large oscillation for {name}"
        assert err < 2.0, f"Ratio too far from target for {name}"


def test_sumset_contiguity_and_overlap():
    print("[2/4] Testing discrete continuity, sumset contiguity, and overlap M(D)-m(D+1) >= q-1...")
    for name, alpha in [("phi^2", ((1 + math.sqrt(5)) / 2) ** 2), ("pi", math.pi), ("e", math.e)]:
        q = math.floor(alpha)
        theta = alpha - q
        for n in [5, 10, 15]:
            beta = (n * alpha) - math.floor(n * alpha)
            h = lambda d, th=theta, b=beta: math.floor(d * th + b)
            # Check discrete continuity h(d+1) - h(d) in {0, 1}
            for d in range(60):
                diff = h(d + 1) - h(d)
                assert diff in (0, 1), f"Continuity failed at d={d}"
            # Check sumset contiguity and overlap for D = 20..35
            prev_M = None
            for D in range(20, 36):
                # Compute min and max of (q+1)-fold sumset on sum d_i = D
                # Using DP for (q+1)-fold sumset
                dp_min = [10**9] * (D + 1)
                dp_max = [-10**9] * (D + 1)
                dp_min[0] = 0
                dp_max[0] = 0
                for _ in range(q + 1):
                    ndp_min = [10**9] * (D + 1)
                    ndp_max = [-10**9] * (D + 1)
                    for s in range(D + 1):
                        if dp_min[s] < 10**9:
                            for d in range(D - s + 1):
                                hd = h(d)
                                if dp_min[s] + hd < ndp_min[s + d]:
                                    ndp_min[s + d] = dp_min[s] + hd
                                if dp_max[s] + hd > ndp_max[s + d]:
                                    ndp_max[s + d] = dp_max[s] + hd
                    dp_min, dp_max = ndp_min, ndp_max
                mD, MD = dp_min[D], dp_max[D]
                if prev_M is not None:
                    assert prev_M - mD >= q - 1, f"Overlap failed for {name}, n={n}, D={D}: {prev_M} - {mD} < {q-1}"
                prev_M = MD
    print("  All discrete continuity and overlap checks passed!")


def test_rational_counterexamples():
    print("[3/4] Testing rational counterexamples alpha = (2q+1)/2 (q >= 2)...")
    for q in [2, 3, 4]:
        alpha = Fraction(2 * q + 1, 2)
        assert math.floor(alpha) == q
        diffs = []
        for n in range(5, 16):
            g = tail_beatty_frobenius(lambda k, a=alpha: int(k * a), n, window=120)
            bn = int(n * alpha)
            diffs.append(g - (q + 1) * bn)
            # Check our lower bound theorem: g >= 2*q*b_n - (2*q + 1)
            assert g >= 2 * q * bn - (2 * q + 1), f"Bound failed at q={q}, n={n}: g={g}, bn={bn}"
        print(f"  alpha = {2*q+1}/2 (q={q}): G(n) - {q+1}*b_n = {diffs} (grows linearly ~ {q-1}*b_n!)")
        assert diffs[-1] > diffs[0], "Expected linear growth in rational counterexample"


def test_integer_obstruction():
    print("[4/4] Testing integer alpha = q >= 2 divisibility obstruction...")
    for q in [2, 3, 5]:
        for n in range(1, 10):
            gens = [k * q for k in range(n, n + 20)]
            assert math.gcd(*gens) == q > 1
    print("  All integer divisibility obstructions verified!")


if __name__ == "__main__":
    test_irrational_beatty()
    test_sumset_contiguity_and_overlap()
    test_rational_counterexamples()
    test_integer_obstruction()
    print("ALL VERIFICATION CHECKS PASSED (4/4)!")
