#!/usr/bin/env python3
"""
Independent Python 3 verification for Open Quantum Problem A10:
Quantum Search-to-Decision Reductions for QMA.

Verifies:
1. Theorem 1: Universal adaptive prefix-fixing search-to-decision reduction
   (soundness, exact query complexity n, lexicographic minimality, uniqueness)
   exhaustively over all 2^(2^n) Boolean predicates for n = 0, 1, 2, 3 and
   on randomized + concrete n = 4..8 predicates.
2. Theorem 2: Universal dyadic binary-search decision-to-optimization reduction
   exhaustively over all k = 0..8 and all targets E0 in [0, 2^k - 1].
3. Theorem 3: Amplitude-prefix weight tree conservation, linearity, scaling,
   and cleared-denominator telescoping product identity; plus StarCRing unitary
   symmetry invariance and Bell-pair marginal/probability-tree phase blindness.
4. Theorem 4: All concrete machine-checked certificate instances matching
   A10_QMA_Search_To_Decision.lean.
"""

from itertools import product
import random


def has_ext(pred, k, pref):
    if k == 0:
        return bool(pred(pref))
    return has_ext(pred, k - 1, pref + (False,)) or has_ext(pred, k - 1, pref + (True,))


def prefix_search(oracle, k, pref=()):
    queries = 0
    cur = pref
    for rem in range(k - 1, -1, -1):
        queries += 1
        if oracle(rem, cur + (False,)):
            cur = cur + (False,)
        else:
            cur = cur + (True,)
    return cur, queries


def verify_theorem_1():
    for n in range(4):
        all_inputs = list(product([False, True], repeat=n))
        num_inputs = len(all_inputs)
        for mask in range(1 << num_inputs):
            acc = {all_inputs[i] for i in range(num_inputs) if (mask >> i) & 1}
            pred = lambda w, acc=acc: w in acc
            oracle = lambda rem, pref, pred=pred: has_ext(pred, rem, pref)
            w_star, q = prefix_search(oracle, n)
            assert len(w_star) == n, f"Length mismatch for n={n}"
            assert q == n, f"Query count mismatch for n={n}: got {q}"
            if acc:
                assert pred(w_star), f"Soundness failed for n={n}, mask={mask}"
                assert w_star == min(acc), f"Lex min failed: {w_star} vs {min(acc)}"
                if len(acc) == 1:
                    assert w_star == next(iter(acc))

    rng = random.Random(20261204)
    for n in range(4, 9):
        all_inputs = list(product([False, True], repeat=n))
        for _ in range(25):
            k_acc = rng.randint(1, min(10, len(all_inputs)))
            acc = set(rng.sample(all_inputs, k_acc))
            pred = lambda w, acc=acc: w in acc
            oracle = lambda rem, pref, pred=pred: has_ext(pred, rem, pref)
            w_star, q = prefix_search(oracle, n)
            assert len(w_star) == n and q == n
            assert pred(w_star) and w_star == min(acc)

    print("[PASS] Theorem 1: Exhaustive (n=0..3) and randomized (n=4..8) prefix-fixing verified.")


def bin_search(oracle, k, lo=0):
    queries = 0
    cur_lo = lo
    for rem in range(k - 1, -1, -1):
        mid = cur_lo + (1 << rem) - 1
        queries += 1
        if not oracle(mid):
            cur_lo = cur_lo + (1 << rem)
    return cur_lo, queries


def verify_theorem_2():
    for k in range(9):
        for lo in (0, 7, 42):
            for e0 in range(lo, lo + (1 << k)):
                oracle = lambda tau, e0=e0: e0 <= tau
                res, q = bin_search(oracle, k, lo)
                assert res == e0, f"Binary search failed for k={k}, lo={lo}, e0={e0}: got {res}"
                assert q == k, f"Query count mismatch: got {q}, expected {k}"
    print("[PASS] Theorem 2: Exhaustive dyadic binary search verified for k=0..8.")


def tree_weight(w, k, pref=()):
    if k == 0:
        return w(pref)
    return tree_weight(w, k - 1, pref + (False,)) + tree_weight(w, k - 1, pref + (True,))


def path_parent_prod(w, n, bits):
    prod = 1
    for j in range(n):
        prod *= tree_weight(w, n - j, bits[:j])
    return prod


def path_child_prod(w, n, bits):
    prod = 1
    for j in range(n):
        prod *= tree_weight(w, n - j - 1, bits[:j + 1])
    return prod


def mat_mul(A, B):
    d = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]


def mat_vec(A, v):
    d = len(A)
    return [sum(A[i][j] * v[j] for j in range(d)) for i in range(d)]


def inner(u, v):
    return sum(a.conjugate() * b for a, b in zip(u, v))


def dag(A):
    d = len(A)
    return [[A[j][i].conjugate() for j in range(d)] for i in range(d)]


def verify_theorem_3():
    rng = random.Random(41)
    for n in range(5):
        leaves = list(product([False, True], repeat=n))
        w1 = {x: rng.randint(-5, 9) for x in leaves}
        w2 = {x: rng.randint(-5, 9) for x in leaves}
        c = 7
        f1 = lambda x, w1=w1: w1[x]
        f2 = lambda x, w2=w2: w2[x]
        assert tree_weight(f1, n, ()) == sum(w1.values())
        assert tree_weight(lambda x: c * f1(x), n, ()) == c * tree_weight(f1, n, ())
        assert tree_weight(lambda x: f1(x) + f2(x), n, ()) == tree_weight(f1, n, ()) + tree_weight(f2, n, ())
        root_w = tree_weight(f1, n, ())
        for x in leaves:
            lhs = root_w * path_child_prod(f1, n, x)
            rhs = path_parent_prod(f1, n, x) * f1(x)
            assert lhs == rhs, f"Telescoping failed at n={n}, x={x}: {lhs} != {rhs}"

    H = [
        [0, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 0],
    ]
    U = [
        [1, 0, 0, 0],
        [0, -1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, -1],
    ]
    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    assert mat_mul(dag(U), U) == I4
    assert mat_mul(U, H) == mat_mul(H, U)

    phi_plus = [1, 0, 0, 1]
    phi_minus = [1, 0, 0, -1]
    assert mat_vec(H, phi_plus) == [0, 0, 0, 0]
    assert mat_vec(H, phi_minus) == [0, 0, 0, 0]
    assert mat_vec(U, phi_plus) == phi_minus
    assert inner(phi_plus, phi_minus) == 0

    w_plus = lambda x: abs(phi_plus[(2 if x[0] else 0) + (1 if x[1] else 0)]) ** 2
    w_minus = lambda x: abs(phi_minus[(2 if x[0] else 0) + (1 if x[1] else 0)]) ** 2
    for pref in [(), (False,), (True,), (False, False), (False, True), (True, False), (True, True)]:
        rem = 2 - len(pref)
        assert tree_weight(w_plus, rem, pref) == tree_weight(w_minus, rem, pref)

    def rdm_A(v):
        rho = [[0, 0], [0, 0]]
        for a in range(2):
            for ap in range(2):
                rho[a][ap] = sum(v[2 * a + b] * v[2 * ap + b].conjugate() for b in range(2))
        return rho

    assert rdm_A(phi_plus) == [[1, 0], [0, 1]]
    assert rdm_A(phi_minus) == [[1, 0], [0, 1]]
    assert rdm_A(phi_plus) == rdm_A(phi_minus)
    # Global phase i * |Phi+>
    i_phi_plus = [1j * z for z in phi_plus]
    assert rdm_A(i_phi_plus) == [[1, 0], [0, 1]]
    assert [abs(z) ** 2 for z in i_phi_plus] == [1, 0, 0, 1]

    print("[PASS] Theorem 3: Amplitude-tree algebra, unitary symmetry, and Bell phase-blindness verified.")


def verify_theorem_4():
    # Cert 1: n=4 Boolean predicate with accepting set {0110, 1001, 1111}
    acc4 = {
        (False, True, True, False),
        (True, False, False, True),
        (True, True, True, True),
    }
    p4 = lambda w: w in acc4
    w4, q4 = prefix_search(lambda rem, pref: has_ext(p4, rem, pref), 4)
    assert w4 == (False, True, True, False) and q4 == 4 and p4(w4)

    # Cert 2: k=8 binary search for E0 = 173
    e_res, e_q = bin_search(lambda tau: 173 <= tau, 8, 0)
    assert e_res == 173 and e_q == 8

    # Cert 3: Genuinely entangled 2-qubit state a = (1, 2, 3, 4), det = 1*4 - 2*3 = -2 != 0
    assert 1 * 4 - 2 * 3 == -2
    weights = {
        (False, False): 1,
        (False, True): 4,
        (True, False): 9,
        (True, True): 16,
    }
    wf = lambda x: weights[x]
    assert tree_weight(wf, 2, ()) == 30
    assert tree_weight(wf, 1, (False,)) == 5
    assert tree_weight(wf, 1, (True,)) == 25
    for x in weights:
        assert tree_weight(wf, 2, ()) * path_child_prod(wf, 2, x) == path_parent_prod(wf, 2, x) * wf(x)

    print("[PASS] Theorem 4: All concrete certificates verified.")


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    verify_theorem_4()
    print("ALL A10 VERIFICATIONS PASSED.")
