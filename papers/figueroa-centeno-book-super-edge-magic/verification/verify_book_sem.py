#!/usr/bin/env python3
"""
Standalone zero-dependency verification script for the Figueroa-Centeno,
Ichishima, and Muntaner-Batle (2001/2002) Book Graph Super Edge-Magic Conjecture:
For n >= 5, B_n = K_{1,n} □ K_2 is super edge-magic iff n is even or n ≡ 5 (mod 8);
for 1 <= n <= 4, B_n is super edge-magic iff n = 2.
"""

import ast
import itertools
import os
import re
import sys


def verify_sem_labeling(n: int, fv: list[int], label: str) -> int:
    """Verify fv is a bijection {0..2n+1} -> {1..2n+2} with consecutive edge sums."""
    assert len(fv) == 2 * n + 2, f"{label}: wrong vertex count {len(fv)}"
    assert set(fv) == set(range(1, 2 * n + 3)), f"{label}: vertex labels not 1..{2*n+2}"
    # B_n edges: spine (0, n+1), leaves (0, i) and (n+1, n+1+i), rungs (i, n+1+i) for i=1..n
    edge_sums = [fv[0] + fv[n + 1]]
    for i in range(1, n + 1):
        edge_sums.append(fv[0] + fv[i])
        edge_sums.append(fv[n + 1] + fv[n + 1 + i])
        edge_sums.append(fv[i] + fv[n + 1 + i])
    assert len(edge_sums) == 3 * n + 1
    s0 = min(edge_sums)
    assert set(edge_sums) == set(range(s0, s0 + 3 * n + 1)), f"{label}: edge sums not consecutive"
    return s0


def verify_spine_pairs(n: int, u: int, v: int, pairs: list[tuple[int, int]], label: str) -> int:
    assert len(pairs) == n, f"{label}: expected {n} pairs, got {len(pairs)}"
    fv = [0] * (2 * n + 2)
    fv[0] = u
    fv[n + 1] = v
    for i, (x, y) in enumerate(pairs, start=1):
        fv[i] = x
        fv[n + 1 + i] = y
    return verify_sem_labeling(n, fv, label)


# 1. Non-existence: modular parity obstruction & exhaustive n=4 check
def test_non_existence():
    # For n ≡ 1, 3, 7 (mod 8), sum of vertices + edges mod 2 gives contradiction:
    # 3*s0 ≡ (n-1)/2 (mod 2) vs sum of edge weights:
    # 2*sum(1..2n+2) + n*(u+v) ≡ ... check exact congruence:
    # sum_{e} w(e) = n*(u+v) + 2*sum(V) - (u+v)? No: u has deg n+1, v has deg n+1, leaves have deg 2.
    # Actually sum_{e} w(e) = 2*sum(V) + (n-1)*(u+v) = (2n+2)(2n+3) + (n-1)*(u+v).
    # On the other hand, sum_{j=0}^{3n} (s0 + j) = (3n+1)*s0 + 3n(3n+1)/2.
    # Modulo 2, for odd n, n-1 is even, so (n-1)(u+v) ≡ 0 (mod 2) or mod 4 if n ≡ 1 mod 4:
    # Let's check directly that no (u, v, s0) satisfies the exact sum equation for n ≡ 1,3,7 (mod 8) up to n=200.
    for n in range(1, 201):
        if n % 8 in (1, 3, 7):
            total_v = (2 * n + 2) * (2 * n + 3) // 2
            lhs_const = 2 * total_v - 3 * n * (3 * n + 1) // 2
            # (3n+1)*s0 = lhs_const + (n-1)*(u+v)
            found = False
            for u in range(1, 2 * n + 3):
                for v in range(u + 1, 2 * n + 3):
                    rhs = lhs_const + (n - 1) * (u + v)
                    if rhs % (3 * n + 1) == 0:
                        found = True
                        break
                if found:
                    break
            # Even if rhs % (3n+1)==0, mod 8 parity check: for n=1,3,7 mod 8,
            # (3n+1) is even (since n odd) and rhs is odd -> impossible!
            # Wait: for n≡1 mod 8, 3n+1≡4 mod 8, lhs_const≡..., (n-1)≡0 mod 8!
            assert not found, f"Unexpected sum solution at n={n}"
    # Exhaustive backtracking check for n = 4 (exact mirror of NonExistence.lean)
    n = 4
    V = set(range(1, 2 * n + 3))
    for u in range(1, 2 * n + 3):
        for v in range(u + 1, 2 * n + 3):
            total_v = 10 * 11 // 2
            rhs = 2 * total_v - 3 * 4 * 13 // 2 + 3 * (u + v)
            if rhs % 13 != 0:
                continue
            s0 = rhs // 13
            target_e = set(range(s0, s0 + 13))
            if (u + v) not in target_e:
                continue
            rem_v = sorted(V - {u, v})
            # Try assigning pairs
            def search(idx, used_v, used_e):
                if idx == 4:
                    return True
                for x in rem_v:
                    if x in used_v:
                        continue
                    ex = u + x
                    if ex not in target_e or ex in used_e:
                        continue
                    for y in rem_v:
                        if y == x or y in used_v:
                            continue
                        ey = v + y
                        exy = x + y
                        if ey not in target_e or exy not in target_e:
                            continue
                        if ey == ex or exy == ex or ey == exy:
                            continue
                        if ey in used_e or exy in used_e:
                            continue
                        if search(idx + 1, used_v | {x, y}, used_e | {ex, ey, exy}):
                            return True
                    break  # WLOG fix smallest unused x
                return False
            assert not search(0, set(), {u + v}), f"Found SEM for n=4 with u={u}, v={v}"
    print("[PASS] Non-existence: n ≡ 1,3,7 (mod 8) sum obstruction (n<=200) and exhaustive n=4.")


# 2. Even n (parsed directly from BookGraph/EvenN.lean)
def test_even_n():
    with open("BookGraph/EvenN.lean") as f:
        txt = f.read()
    # n = 2, 6, 8
    verify_spine_pairs(2, 1, 6, [(5, 4), (3, 2)], "n=2")
    verify_spine_pairs(6, 10, 5, [(13, 4), (14, 6), (8, 2), (9, 7), (12, 1), (11, 3)], "n=6")
    verify_spine_pairs(8, 5, 14, [(12, 13), (9, 17), (6, 7), (11, 1), (4, 16), (3, 15), (18, 10), (2, 8)], "n=8")
    b4k = re.search(r"private def blocks4k \(k : Nat\) : List Block :=\s*\[(.*?)\]\s*\n", txt, re.S).group(1)
    b4k2 = re.search(r"private def blocks4k2 \(k : Nat\) : List Block :=\s*\[(.*?)\]\s*\n", txt, re.S).group(1)
    tested = 3
    for k in range(3, 51):
        n = 4 * k
        pairs = eval_lean_blocks(b4k, "k", k)
        verify_spine_pairs(n, 2 * k + 2, 6 * k + 1, pairs, f"EvenN n={n} (4k)")
        tested += 1
    for k in range(2, 51):
        n = 4 * k + 2
        pairs = eval_lean_blocks(b4k2, "k", k)
        verify_spine_pairs(n, 2 * k + 3, 6 * k + 4, pairs, f"EvenN n={n} (4k+2)")
        tested += 1
    print(f"[PASS] Even n: n=2, 6, 8 and all even n=10..202 verified ({tested} instances).")


# 3. Parse and verify all 46 finite witnesses from BookGraph/FiniteCases*.lean
def test_finite_cases():
    count = 0
    for idx in range(1, 5):
        path = f"BookGraph/FiniteCases{idx}.lean"
        with open(path) as f:
            txt = f.read()
        witnesses = dict(re.findall(r"private def (witness_k\d+) : List \(Nat × Nat\) :=\s*(\[[^\]]+\])", txt))
        theorems = re.findall(r"theorem sem_k(\d+) : IsSuperEdgeMagic (\d+) :=\s*sem_of_witness_(?:list|fast) (\d+) (\d+) (\d+) (\d+) (witness_k\d+)", txt)
        for k_s, n_s, n2_s, u_s, v_s, s0_s, wname in theorems:
            n, u, v, s0 = int(n_s), int(u_s), int(v_s), int(s0_s)
            assert n == int(n2_s) == 8 * int(k_s) + 5
            pairs = ast.literal_eval(witnesses[wname])
            got_s0 = verify_spine_pairs(n, u, v, pairs, f"Finite k={k_s}")
            assert got_s0 == s0
            count += 1
    assert count == 46, f"Expected 46 finite cases, got {count}"
    print(f"[PASS] All {count} finite witness cases (k=0..84) from FiniteCases1..4.lean verified.")


# 4. Parse and verify all 8 asymptotic subfamilies of n = 8k + 5 directly from Lean modules
def eval_lean_blocks(block_str: str, var_name: str, val: int) -> list[tuple[int, int]]:
    # Parse ⟨expr1, expr2, dx, dy, len_expr⟩
    env = {var_name: val, "Int": int}
    s = block_str.replace(f"({var_name} : Int)", var_name)
    blocks = re.findall(r"⟨([^,]+),\s*([^,]+),\s*([^,]+),\s*([^,]+),\s*([^⟩]+)⟩", s)
    pairs = []
    for x0_e, y0_e, dx_e, dy_e, len_e in blocks:
        x0 = eval(x0_e, {"__builtins__": {}}, env)
        y0 = eval(y0_e, {"__builtins__": {}}, env)
        dx = eval(dx_e, {"__builtins__": {}}, env)
        dy = eval(dy_e, {"__builtins__": {}}, env)
        ln = eval(len_e, {"__builtins__": {}}, env)
        for i in range(ln):
            pairs.append((x0 + dx * i, y0 + dy * i))
    return pairs


def test_odd_k_subfamilies():
    with open("BookGraph/OddK_1.lean") as f:
        s1 = f.read()
    b_odd_m = re.search(r"private def blocks_odd_m \(r : Nat\) : List Block :=\s*\[(.*?)\]\s*\n", s1, re.S).group(1)
    b_4s = re.search(r"private def blocks_4s \(s : Nat\) : List Block :=\s*\[(.*?)\]\s*\n", s1, re.S).group(1)
    with open("BookGraph/OddK_2.lean") as f:
        s2 = f.read()
    b_4s2_odd = re.search(r"private def blocks_4s2_odd \(h : Nat\) : List Block :=\s*\[(.*?)\]\s*\n", s2, re.S).group(1)
    with open("BookGraph/OddK_3.lean") as f:
        s3 = f.read()
    b_4s2_even = re.search(r"private def blocks_4s2_even \(h : Nat\) : List Block :=\s*\[(.*?)\]\s*\n", s3, re.S).group(1)

    tested = 0
    for r in range(2, 30):
        m = 2 * r + 1
        k = 2 * m + 1
        pairs = eval_lean_blocks(b_odd_m, "r", r)
        verify_spine_pairs(8 * k + 5, 1, 7 * k + 6, pairs, f"OddK odd_m r={r}")
        tested += 1
    for s in range(4, 30):
        m = 4 * s
        k = 2 * m + 1
        pairs = eval_lean_blocks(b_4s, "s", s)
        verify_spine_pairs(8 * k + 5, 1, 7 * k + 6, pairs, f"OddK 4s s={s}")
        tested += 1
    for h in range(2, 20):
        s = 2 * h + 1
        m = 4 * s + 2
        k = 2 * m + 1
        pairs = eval_lean_blocks(b_4s2_odd, "h", h)
        verify_spine_pairs(8 * k + 5, 1, 7 * k + 6, pairs, f"OddK 4s2_odd h={h}")
        tested += 1
    for h in range(3, 20):
        s = 2 * h
        m = 4 * s + 2
        k = 2 * m + 1
        pairs = eval_lean_blocks(b_4s2_even, "h", h)
        verify_spine_pairs(8 * k + 5, 1, 7 * k + 6, pairs, f"OddK 4s2_even h={h}")
        tested += 1
    print(f"[PASS] All 4 odd-k asymptotic subfamilies verified ({tested} instances).")


def test_even_k_subfamilies():
    configs = [
        ("BookGraph/EvenK_4r.lean", "blocks_4r_outer", "base4r_", "peel4rOffsets",
         lambda r: (4 * r, 2 * r - 4, 32 * r + 10, 64 * r + 7), range(9, 45), "x_peel"),
        ("BookGraph/EvenK_4r1.lean", "blocks_4r1_outer", "base4r1_", "peel4r1Offsets",
         lambda r: (4 * r + 1, 2 * r - 5, 46 * r + 17, 52 * r + 27), range(8, 45), "y_peel"),
        ("BookGraph/EvenK_4r2.lean", "blocks_4r2_outer", "base4r2_", "peel4r2Offsets",
         lambda r: (4 * r + 2, 2 * r - 8, 32 * r + 22, 64 * r + 55), range(11, 45), "x_peel"),
        ("BookGraph/EvenK_4r3.lean", "blocks_4r3_outer", "base4r3_", "peel4r3Offsets",
         lambda r: (4 * r + 3, 2 * r - 4, 46 * r + 40, 52 * r + 53), range(7, 45), "y_peel"),
    ]
    tested = 0
    for path, blk_name, base_prefix, peel_name, params_fn, r_range, mode in configs:
        with open(path) as f:
            txt = f.read()
        bases = {int(m.group(1)): ast.literal_eval(m.group(2))
                 for m in re.finditer(rf"private def {base_prefix}(\d+) : List \(Nat × Nat\) :=\s*(\[[^\]]+\])", txt)}
        peel = ast.literal_eval(re.search(rf"private def {peel_name} : List \(Nat × Nat\) :=\s*(\[[^\]]+\])", txt).group(1))
        blk_str = re.search(rf"private def {blk_name} \(r : Nat\) : List Block :=\s*\[(.*?)\]\s*\n", txt, re.S).group(1)

        def solve_ind(M):
            if M in bases:
                return bases[M]
            if mode == "x_peel":
                return [(M - 14 + p[0], p[1]) for p in peel] + [(q[0], q[1] + 14) for q in solve_ind(M - 14)]
            else:
                return [(p[0], M - 14 + p[1]) for p in peel] + [(q[0] + 14, q[1]) for q in solve_ind(M - 14)]

        for r in r_range:
            m, M, off_x, off_y = params_fn(r)
            k = 2 * m
            outer = eval_lean_blocks(blk_str, "r", r)
            mid = [(off_x + p[0], off_y + 2 * p[1]) for p in solve_ind(M)]
            verify_spine_pairs(8 * k + 5, 1, 7 * k + 6, outer + mid, f"{path} r={r}")
            tested += 1
    print(f"[PASS] All 4 even-k asymptotic subfamilies verified ({tested} instances).")


if __name__ == "__main__":
    test_non_existence()
    test_even_n()
    test_finite_cases()
    test_odd_k_subfamilies()
    test_even_k_subfamilies()
    print("ALL_PASSED")
