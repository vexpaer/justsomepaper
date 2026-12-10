#!/usr/bin/env python3
"""
Zero-dependency Python 3 verification suite for MathOverflow 347261:
Greene-Kleitman (1986) Lemma 3 on chains in dominance order on integer partitions.

Tests:
  1. Sam Hopkins's counterexample & fixed-point obstruction to local length-2 rewriting
  2. Potential function Phi(lam) = sum_i i * lam_i monotonicity across all covers (n = 2..11)
  3. Constructive H-First Replacement (Plateau-Extension Invariant) on all minimal
     obstructions (V \\ H, (H cap V)*, H \\ V) for n = 4..12
  4. End-to-end constructive Lemma 3 repair algorithm on all saturated chains for n = 2..9
  5. Exhaustive verification of max saturated chain length == max HV-chain length
     across all dominance intervals for n = 2..11
"""

from collections import deque
from functools import lru_cache


def norm(p):
    return tuple(x for x in p if x > 0)


def part_at(p, i):
    return p[i] if i < len(p) else 0


def set_part(p, i, val):
    lst = list(p) + [0] * max(0, i + 1 - len(p))
    lst[i] = val
    return norm(lst)


def move_box(p, i, j):
    lst = list(p) + [0] * max(0, j + 1 - len(p))
    lst[i] -= 1
    lst[j] += 1
    return norm(lst)


def phi(p):
    return sum(i * x for i, x in enumerate(p))


def is_H_step(p, q):
    for i in range(len(p)):
        if part_at(p, i) - part_at(p, i + 1) >= 2:
            if move_box(p, i, i + 1) == q:
                return True, i
    return False, None


def is_V_step(p, q):
    m = len(p)
    for i in range(m):
        for j in range(i + 1, m + 1):
            if part_at(p, i) == part_at(p, j) + 2:
                if all(part_at(p, k) == part_at(p, j) + 1 for k in range(i + 1, j)):
                    if move_box(p, i, j) == q:
                        return True, (i, j)
    return False, None


def classify_cover(p, q):
    h, _ = is_H_step(p, q)
    v, _ = is_V_step(p, q)
    if h and v:
        return "HV"
    if h:
        return "H"
    if v:
        return "V"
    return None


def covers(p):
    """Generate all partitions q covered by p in dominance order."""
    out = {}
    # H-steps
    for i in range(len(p)):
        if part_at(p, i) - part_at(p, i + 1) >= 2:
            q = move_box(p, i, i + 1)
            out[q] = out.get(q, set()) | {"H"}
    # V-steps
    m = len(p)
    for i in range(m):
        for j in range(i + 1, m + 1):
            if part_at(p, i) == part_at(p, j) + 2 and all(
                part_at(p, k) == part_at(p, j) + 1 for k in range(i + 1, j)
            ):
                q = move_box(p, i, j)
                out[q] = out.get(q, set()) | {"V"}
    res = []
    for q, kinds in out.items():
        if kinds == {"H", "V"}:
            res.append((q, "HV"))
        elif kinds == {"H"}:
            res.append((q, "H"))
        else:
            res.append((q, "V"))
    return res


def gen_partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in gen_partitions(n - first, first):
            yield (first,) + rest


def is_HV_chain(chain):
    seen_only_V = False
    for a, b in zip(chain, chain[1:]):
        k = classify_cover(a, b)
        assert k is not None, f"Invalid cover {a} -> {b}"
        if k == "V":
            seen_only_V = True
        elif k == "H" and seen_only_V:
            return False
    return True


def h_first_replace(chain):
    """
    Constructive H-First Replacement matching Lean's PlateauData proof.
    Input: chain = [p0, p1, ..., q_end, q_fin] where
      p0 -> p1 is V \\ H,
      p1 -> ... -> q_end are all H cap V,
      q_end -> q_fin is H \\ V.
    Output: chain from p0 to q_fin of length >= len(chain) - 1 starting with an H-step.
    """
    p0, p1 = chain[0], chain[1]
    okV, idx = is_V_step(p0, p1)
    assert okV and classify_cover(p0, p1) == "V"
    a, b = idx
    L, R = a, b

    # Track plateau [L, R] through the H cap V prefix
    for t in range(1, len(chain) - 2):
        cur, nxt = chain[t], chain[t + 1]
        assert classify_cover(cur, nxt) == "HV"
        okH, x = is_H_step(cur, nxt)
        assert okH
        if x + 1 == L:
            L -= 1
        elif x == R:
            R += 1
        else:
            # Disjoint H-step commutes back to p0
            assert x + 1 < L or R < x
            p1p = move_box(p0, x, x + 1)
            assert is_H_step(p0, p1p)[0]
            built = [p0, p1p]
            cur_b = move_box(p1p, a, b)
            built.append(cur_b)
            for l_idx in range(a - 1, L - 1, -1):
                cur_b = move_box(cur_b, l_idx, l_idx + 1)
                built.append(cur_b)
            for r_idx in range(b, R):
                cur_b = move_box(cur_b, r_idx, r_idx + 1)
                built.append(cur_b)
            assert cur_b == nxt
            built.extend(chain[t + 2 :])
            assert len(built) == len(chain)
            assert is_H_step(built[0], built[1])[0]
            return built

    # Reached q_end -> q_fin (H \\ V)
    q_end, q_fin = chain[-2], chain[-1]
    assert classify_cover(q_end, q_fin) == "H"
    okH, x = is_H_step(q_end, q_fin)
    assert okH

    if x + 1 == L:
        # Left boundary expansion (length + 1)
        p1p = move_box(p0, L - 1, L)
        built = [p0, p1p]
        cur_b = p1p
        for l_idx in range(L, a):
            cur_b = move_box(cur_b, l_idx, l_idx + 1)
            built.append(cur_b)
        cur_b = move_box(cur_b, a, a + 1)
        built.append(cur_b)
        cur_b = move_box(cur_b, a + 1, b)
        built.append(cur_b)
        for r_idx in range(b, R):
            cur_b = move_box(cur_b, r_idx, r_idx + 1)
            built.append(cur_b)
        assert cur_b == q_fin
        assert len(built) == len(chain) + 1
        return built
    elif x == R:
        # Right boundary expansion (length + 1)
        p1p = move_box(p0, R, R + 1)
        built = [p0, p1p]
        cur_b = p1p
        for r_idx in range(R - 1, b - 2, -1):
            cur_b = move_box(cur_b, r_idx, r_idx + 1)
            built.append(cur_b)
        cur_b = move_box(cur_b, a, b - 1)
        built.append(cur_b)
        for l_idx in range(a - 1, L - 1, -1):
            cur_b = move_box(cur_b, l_idx, l_idx + 1)
            built.append(cur_b)
        assert cur_b == q_fin
        assert len(built) == len(chain) + 1
        return built
    else:
        # Disjoint H \ V step commutes to p0
        assert x + 1 < L or R < x
        p1p = move_box(p0, x, x + 1)
        built = [p0, p1p]
        cur_b = move_box(p1p, a, b)
        built.append(cur_b)
        for l_idx in range(a - 1, L - 1, -1):
            cur_b = move_box(cur_b, l_idx, l_idx + 1)
            built.append(cur_b)
        for r_idx in range(b, R):
            cur_b = move_box(cur_b, r_idx, r_idx + 1)
            built.append(cur_b)
        assert cur_b == q_fin
        assert len(built) == len(chain)
        return built


def lemma3_repair(chain):
    """Constructive proof of Greene-Kleitman Lemma 3 matching MainTheorem.lean."""
    if len(chain) <= 1:
        return chain
    p, q = chain[0], chain[1]
    tail = lemma3_repair(chain[1:])
    assert is_HV_chain(tail) and len(tail) >= len(chain[1:])
    k0 = classify_cover(p, q)
    if k0 in ("H", "HV"):
        res = [p] + tail
        assert is_HV_chain(res)
        return res
    # k0 == "V": scan tail for first H \ V step
    first_only_H = None
    for idx in range(len(tail) - 1):
        kt = classify_cover(tail[idx], tail[idx + 1])
        if kt == "H":
            first_only_H = idx
            break
        elif kt == "V":
            break
    if first_only_H is None:
        # All H-steps in tail are in H cap V, so [p] + tail is already an HV-chain!
        res = [p] + tail
        assert is_HV_chain(res)
        return res
    # Minimal obstruction [p] + tail[0 : first_only_H + 2]
    obs = [p] + tail[: first_only_H + 2]
    rep = h_first_replace(obs)
    assert is_H_step(rep[0], rep[1])[0]
    assert phi(tail[-1]) - phi(rep[1]) < phi(tail[-1]) - phi(p)
    repaired_rest = lemma3_repair(rep[1:] + tail[first_only_H + 2 :])
    res = [p] + repaired_rest
    assert is_HV_chain(res) and len(res) >= len(chain)
    return res


def test_1_hopkins_counterexample():
    c = [(5, 4, 3, 2), (4, 4, 4, 2), (4, 4, 3, 3), (4, 4, 3, 2, 1)]
    kinds = [classify_cover(a, b) for a, b in zip(c, c[1:])]
    assert kinds == ["V", "HV", "H"], f"Unexpected kinds: {kinds}"
    assert is_HV_chain(c[:3])
    assert is_HV_chain(c[1:])
    assert not is_HV_chain(c)

    # Verify every length-2 chain from (5,4,3,2) to (4,4,3,3) starts with V \ H
    len2_starts = []
    for mid, k1 in covers(c[0]):
        for end, k2 in covers(mid):
            if end == c[2]:
                len2_starts.append((mid, k1, k2))
    assert len(len2_starts) > 0
    assert all(k1 == "V" for _, k1, _ in len2_starts)

    # Repaired length-4 HV-chain
    rep = lemma3_repair(c)
    assert rep == [(5, 4, 3, 2), (5, 4, 3, 1, 1), (5, 4, 2, 2, 1), (5, 3, 3, 2, 1), (4, 4, 3, 2, 1)]
    assert len(rep) - 1 == 4 and is_HV_chain(rep)
    print("[PASS] Test 1: Sam Hopkins's counterexample & local length-2 fixed-point verified.")


def test_2_potential_function():
    checked_edges = 0
    for n in range(2, 12):
        for p in gen_partitions(n):
            for q, k in covers(p):
                dp = phi(q) - phi(p)
                if k in ("H", "HV"):
                    assert dp == 1
                else:
                    assert dp >= 2
                checked_edges += 1
    print(f"[PASS] Test 2: Potential Phi(lam) verified on {checked_edges} cover edges (n = 2..11).")


def test_3_minimal_obstructions():
    obs_count = 0
    expanded_count = 0
    for n in range(4, 13):
        for p0 in gen_partitions(n):
            for p1, k0 in covers(p0):
                if k0 != "V":
                    continue
                # BFS through HV edges
                q = deque([[p0, p1]])
                while q:
                    ch = q.popleft()
                    last = ch[-1]
                    for nxt, kn in covers(last):
                        if kn == "HV":
                            q.append(ch + [nxt])
                        elif kn == "H":
                            obs = ch + [nxt]
                            rep = h_first_replace(obs)
                            assert rep[0] == obs[0] and rep[-1] == obs[-1]
                            assert len(rep) >= len(obs)
                            assert classify_cover(rep[0], rep[1]) in ("H", "HV")
                            for u, v in zip(rep, rep[1:]):
                                assert classify_cover(u, v) is not None
                            obs_count += 1
                            if len(rep) > len(obs):
                                expanded_count += 1
    print(f"[PASS] Test 3: Constructive H-First Replacement verified on all {obs_count} minimal obstructions for n = 4..12 ({expanded_count} strictly expanded).")


def test_4_end_to_end_repair():
    total_chains = 0
    non_hv_chains = 0
    for n in range(2, 10):
        for p in gen_partitions(n):
            # Enumerate all saturated chains from p
            stack = [[p]]
            while stack:
                ch = stack.pop()
                if len(ch) >= 2:
                    total_chains += 1
                    if not is_HV_chain(ch):
                        non_hv_chains += 1
                        rep = lemma3_repair(ch)
                        assert rep[0] == ch[0] and rep[-1] == ch[-1]
                        assert len(rep) >= len(ch)
                        assert is_HV_chain(rep)
                for nxt, _ in covers(ch[-1]):
                    stack.append(ch + [nxt])
    print(f"[PASS] Test 4: End-to-end constructive Lemma 3 repair verified on {total_chains} saturated chains ({non_hv_chains} non-HV) for n = 2..9.")


def test_5_exhaustive_lemma3():
    intervals = 0
    for n in range(2, 12):
        parts = list(gen_partitions(n))
        adj = {p: covers(p) for p in parts}

        @lru_cache(maxsize=None)
        def max_chain(p, r):
            if p == r:
                return 0
            best = -1
            for q, _ in adj[p]:
                if phi(q) <= phi(r):
                    sub = max_chain(q, r)
                    if sub >= 0 and sub + 1 > best:
                        best = sub + 1
            return best

        @lru_cache(maxsize=None)
        def max_V_chain(p, r):
            if p == r:
                return 0
            best = -1
            for q, k in adj[p]:
                if k in ("V", "HV") and phi(q) <= phi(r):
                    sub = max_V_chain(q, r)
                    if sub >= 0 and sub + 1 > best:
                        best = sub + 1
            return best

        @lru_cache(maxsize=None)
        def max_HV_chain(p, r):
            best = max_V_chain(p, r)
            for q, k in adj[p]:
                if k in ("H", "HV") and phi(q) <= phi(r):
                    sub = max_HV_chain(q, r)
                    if sub >= 0 and sub + 1 > best:
                        best = sub + 1
            return best

        for p in parts:
            for r in parts:
                if phi(p) <= phi(r):
                    mc = max_chain(p, r)
                    if mc >= 0:
                        mhv = max_HV_chain(p, r)
                        assert mc == mhv, f"Mismatch at {p} -> {r}: {mc} != {mhv}"
                        intervals += 1
    print(f"[PASS] Test 5: Exhaustive Lemma 3 (max_chain == max_HV_chain) verified on {intervals} intervals for n = 2..11.")


if __name__ == "__main__":
    test_1_hopkins_counterexample()
    test_2_potential_function()
    test_3_minimal_obstructions()
    test_4_end_to_end_repair()
    test_5_exhaustive_lemma3()
    print("ALL 5/5 VERIFICATION SUITES PASSED.")
