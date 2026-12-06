#!/usr/bin/env python3
"""
Independent Zero-Dependency Python 3 Verification Script
for the Resolution of Problem 5.5 and the Class-2 Dichotomy / Sharp Obstruction
for Problem 5.6 in:

  Mohsen Aliabadi, "Quotient-realizable multisets in finite groups:
  Enumeration and product-one obstructions",
  Utilitas Mathematica 129 (2026), 105-125
  (Published Online 04 December 2026, DOI: 10.61091/um129-06).

Verifies:
  1. Universal Abelian Non-Centralizing Conjugate Lemma and explicit support-<=3
     Problem 5.5 witness A = {y^[n-2], yx, yx^{-1}z^{-1}} across 15 diverse finite
     nonabelian groups of orders 6..125 (including S_3, D_8, Q_8, A_4, F_21, S_4,
     Heis_3, M_27, A_5, Heis_5).
  2. Exhaustive Sym(G) non-realizability check for the witness A on S_3, D_8, Q_8.
  3. Exact Class-2 Dichotomy for Problem 5.6 (DP over all two-valued words vs.
     the algebraic criterion <u > \\cap <[g, u]> != {1}) on D_8, Q_8, M_16,
     C_4 rtimes C_4, Heis_3, M_27, plus Heis_5 algebraic check.
"""

from itertools import permutations
import sys
from typing import Dict, List, Tuple


def inv_table(mul: List[List[int]]) -> List[int]:
    n = len(mul)
    inv = [0] * n
    for i in range(n):
        for j in range(n):
            if mul[i][j] == 0:
                inv[i] = j
                break
    return inv


def ord_elem(mul: List[List[int]], x: int) -> int:
    cur, k = x, 1
    while cur != 0:
        cur = mul[cur][x]
        k += 1
    return k


def comm(mul: List[List[int]], inv: List[int], a: int, b: int) -> int:
    return mul[inv[a]][mul[inv[b]][mul[a][b]]]


def pow_elem(mul: List[List[int]], a: int, k: int) -> int:
    cur = 0
    for _ in range(k):
        cur = mul[cur][a]
    return cur


def make_dihedral(m: int) -> List[List[int]]:
    # D_{2m}: (a, b) in Z/mZ x Z/2Z, (a1, b1)(a2, b2) = ((a1 + (-1)^b1 a2) % m, (b1 + b2) % 2)
    elems = [(a, b) for a in range(m) for b in range(2)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, (a1, b1) in enumerate(elems):
        for j, (a2, b2) in enumerate(elems):
            res = ((a1 + ((-a2) if b1 else a2)) % m, (b1 + b2) % 2)
            mul[i][j] = idx[res]
    return mul


def make_dicyclic(m: int) -> List[List[int]]:
    # Q_{4m}: (a, b) in Z/(2m)Z x Z/2Z, r^{2m}=1, s^2=r^m, s r = r^{-1} s
    elems = [(a, b) for a in range(2 * m) for b in range(2)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, (a1, b1) in enumerate(elems):
        for j, (a2, b2) in enumerate(elems):
            if b1 == 0:
                res = ((a1 + a2) % (2 * m), b2)
            else:
                res = ((a1 - a2 + (m if b2 else 0)) % (2 * m), (1 + b2) % 2)
            mul[i][j] = idx[res]
    return mul


def make_semidirect(m: int, k: int, r: int) -> List[List[int]]:
    # C_m \rtimes_r C_k with (a1, b1)(a2, b2) = ((a1 + r^b1 * a2) % m, (b1 + b2) % k)
    elems = [(a, b) for a in range(m) for b in range(k)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, (a1, b1) in enumerate(elems):
        for j, (a2, b2) in enumerate(elems):
            res = ((a1 + pow(r, b1, m) * a2) % m, (b1 + b2) % k)
            mul[i][j] = idx[res]
    return mul


def make_heis(p: int) -> List[List[int]]:
    elems = [(x, y, z) for x in range(p) for y in range(p) for z in range(p)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, (x1, y1, z1) in enumerate(elems):
        for j, (x2, y2, z2) in enumerate(elems):
            res = ((x1 + x2) % p, (y1 + y2) % p, (z1 + z2 + x1 * y2) % p)
            mul[i][j] = idx[res]
    return mul


def make_perm_group(k: int, even_only: bool = False) -> List[List[int]]:
    def parity(p: Tuple[int, ...]) -> int:
        return sum(1 for i in range(k) for j in range(i + 1, k) if p[i] > p[j]) % 2

    elems = [p for p in permutations(range(k)) if (not even_only or parity(p) == 0)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, p in enumerate(elems):
        for j, q in enumerate(elems):
            res = tuple(p[q[t]] for t in range(k))
            mul[i][j] = idx[res]
    return mul


def verify_problem_5_5_witness(name: str, mul: List[List[int]], exhaustive_sym: bool = False) -> None:
    n = len(mul)
    inv = inv_table(mul)
    # Find (x, y) with z = [x, y] != 0 and x*z = z*x
    found = None
    for x in range(n):
        for y in range(n):
            z = comm(mul, inv, x, y)
            if z != 0 and mul[x][z] == mul[z][x]:
                found = (x, y, z)
                break
        if found:
            break
    assert found is not None, f"Failed to find (x, y) in {name}"
    x, y, z = found
    # Build explicit word w = [y*x, y*x^{-1}*z^{-1}, y, ..., y]
    w0 = mul[y][x]
    w1 = mul[y][mul[inv[x]][inv[z]]]
    w = [w0, w1] + [y] * (n - 2)
    assert len(w) == n
    assert len(set(w)) <= 3

    # 1. Verify product-one orderable
    prod = 0
    for elt in w:
        prod = mul[prod][elt]
    assert prod == 0, f"Word product != 1 in {name}"

    # 2. Verify abelian coset obstruction: y^{-1} A in H = <x, z> (abelian), total product = z^{-1} != 0
    # Generate H = <x, z>
    H = set()
    for i in range(ord_elem(mul, x)):
        xi = pow_elem(mul, x, i)
        for j in range(ord_elem(mul, z)):
            H.add(mul[xi][pow_elem(mul, z, j)])
    # Check H is abelian
    for a in H:
        for b in H:
            assert mul[a][b] == mul[b][a]
    # Check shifted elements in H and product = z^{-1} != 0
    shifted = [mul[inv[y]][u] for u in w]
    assert all(s in H for s in shifted)
    hprod = 0
    for s in shifted:
        hprod = mul[hprod][s]
    assert hprod == inv[z] and hprod != 0

    # 3. Optional exhaustive Sym(G) check for small groups
    if exhaustive_sym:
        target = tuple(sorted(w))
        for phi in permutations(range(n)):
            q = tuple(sorted(mul[phi[u]][inv[u]] for u in range(n)))
            assert q != target, f"Witness unexpectedly realized in {name}!"


def is_class_at_most_2(mul: List[List[int]], inv: List[int]) -> bool:
    n = len(mul)
    for a in range(n):
        for b in range(n):
            c = comm(mul, inv, a, b)
            for d in range(n):
                if mul[c][d] != mul[d][c]:
                    return False
    return True


def class2_algebraic_criterion(mul: List[List[int]], inv: List[int]) -> bool:
    n = len(mul)
    for g in range(n):
        for u in range(n):
            c = comm(mul, inv, g, u)
            if c == 0:
                continue
            d = ord_elem(mul, u)
            r = ord_elem(mul, c)
            c_sub = {pow_elem(mul, c, a) for a in range(r)}
            for s in range(1, d):
                if pow_elem(mul, u, s) in c_sub:
                    return True
    return False


def dp_has_two_valued_witness(mul: List[List[int]], inv: List[int]) -> bool:
    n = len(mul)
    for g in range(n):
        for h in range(n):
            if mul[g][h] == mul[h][g]:
                continue
            d = ord_elem(mul, mul[inv[g]][h])
            dp: Dict[int, int] = {0: 1}
            for _ in range(n):
                ndp: Dict[int, int] = {}
                for m, mask in dp.items():
                    mg = ndp.get(m, 0)
                    mh = ndp.get(m + 1, 0)
                    tmp = mask
                    while tmp:
                        lsb = tmp & -tmp
                        u = lsb.bit_length() - 1
                        tmp ^= lsb
                        mg |= 1 << mul[u][g]
                        mh |= 1 << mul[u][h]
                    ndp[m] = mg
                    ndp[m + 1] = mh
                dp = ndp
            for m, mask in dp.items():
                if (mask & 1) and (m % d != 0):
                    return True
    return False


def main() -> int:
    groups = [
        ("S_3", make_dihedral(3), True),
        ("D_8", make_dihedral(4), True),
        ("Q_8", make_dicyclic(2), True),
        ("D_10", make_dihedral(5), False),
        ("A_4", make_perm_group(4, even_only=True), False),
        ("D_12", make_dihedral(6), False),
        ("Q_12", make_dicyclic(3), False),
        ("M_16", make_semidirect(8, 2, 5), False),
        ("C_4 rtimes C_4", make_semidirect(4, 4, 3), False),
        ("F_21", make_semidirect(7, 3, 2), False),
        ("S_4", make_perm_group(4, even_only=False), False),
        ("Heis_3", make_heis(3), False),
        ("M_27", make_semidirect(9, 3, 4), False),
        ("A_5", make_perm_group(5, even_only=True), False),
        ("Heis_5", make_heis(5), False),
    ]

    for name, mul, exh in groups:
        verify_problem_5_5_witness(name, mul, exhaustive_sym=exh)
    print(f"[PASS] 1. Problem 5.5 support-<=3 witness verified on all {len(groups)} nonabelian groups (orders 6..125; exhaustive Sym(G) on S_3, D_8, Q_8).")

    class2_tests = [
        ("D_8", make_dihedral(4), True),
        ("Q_8", make_dicyclic(2), True),
        ("M_16", make_semidirect(8, 2, 5), True),
        ("C_4 rtimes C_4", make_semidirect(4, 4, 3), True),
        ("Heis_3", make_heis(3), False),
        ("M_27", make_semidirect(9, 3, 4), True),
    ]
    for name, mul, expected in class2_tests:
        inv = inv_table(mul)
        assert is_class_at_most_2(mul, inv), f"{name} should be class 2"
        alg = class2_algebraic_criterion(mul, inv)
        dp = dp_has_two_valued_witness(mul, inv)
        assert alg == expected and dp == expected, f"Mismatch on {name}: alg={alg}, dp={dp}, expected={expected}"
    print("[PASS] 2. Exact Class-2 Dichotomy verified (DP == algebraic criterion) on D_8, Q_8, M_16, C_4 rtimes C_4, Heis_3 (NO), M_27 (YES).")

    # Also verify algebraic criterion on Heis_5 (order 125)
    h5 = make_heis(5)
    h5_inv = inv_table(h5)
    assert is_class_at_most_2(h5, h5_inv)
    assert not class2_algebraic_criterion(h5, h5_inv)
    print("[PASS] 3. Heis_5 (order 125, class 2, exponent 5) verified to fail Problem 5.6.")
    print("ALL INDEPENDENT PYTHON CHECKS PASSED (EXIT 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
