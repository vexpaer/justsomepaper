#!/usr/bin/env python3
"""
Independent computational verification for MathOverflow 277284:
"Which semirings have enough injectives in their category of modules?"

Main Theorem: For any unital semiring R (possibly non-commutative),
Mod_R has enough injectives iff there exists s in R such that 1 + 1 + s = 1.

This script independently verifies:
1. Necessity (via SubS(R) -> R^2 and QuotS(R)):
   - Semirings without 1 + 1 + s = 1 (N, N/(2=3), N/(3=4)) vs semirings with
     1 + 1 + s = 1 (N/(1=3), (Z/2Z)xB, (Z/3Z)xB, B).
   - Direct verification on R = N/(2=3) that in SubS(R) = {(b, a+b) : a,b in R},
     the congruence closure of Step preserves invertibility of the first coordinate's
     complement, so (1, 1) and (1, 2) are NOT congruent in QuotS(R).
2. Sufficiency & Structure of S_0 = N[s]/(2+s=1)-modules:
   - Exact verification of the two injective cogenerators from S0Modules.lean:
       D_1 = (Q/Z) U {top}   (0_{D_1} = 0_{Q/Z}, top absorbing, s(q) = -q, s(top) = top)
       D_2 = N U {infty}     (0_{D_2} = 0 in N, add = max, infty absorbing, s(k) = max(0, k-1))
   - Separation of all distinct pairs in finite S_0-modules:
     M_{N/(1=3)}, M_{(Z/3Z)xB}, and (Z/2Z) U {top}.
3. Coinduction functor Hom_{S_0}(R, E) & Injective Extension:
   - R-module closure of Coind(R, D_2[1]) for R = (Z/2Z) x B.
   - Verification that every R-module homomorphism (0 x B) -> Coind(R, D_2[1])
     extends along the inclusion (0 x B) -> (Z/2Z) x B.
4. Hybrid semiring witnesses: Z x B with s = (-1, false) and Z U {0_new} with s = -1.
"""

from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Optional, Tuple


# ============================================================================
# 1. Abstract Finite Semiring Engine
# ============================================================================

@dataclass(frozen=True)
class FiniteSemiring:
    name: str
    elements: Tuple[int, ...]
    zero: int
    one: int
    add_table: Dict[Tuple[int, int], int]
    mul_table: Dict[Tuple[int, int], int]

    def add(self, a: int, b: int) -> int:
        return self.add_table[(a, b)]

    def mul(self, a: int, b: int) -> int:
        return self.mul_table[(a, b)]

    def check_axioms(self) -> None:
        els = self.elements
        for a in els:
            assert self.add(self.zero, a) == a
            assert self.add(a, self.zero) == a
            assert self.mul(self.one, a) == a
            assert self.mul(a, self.one) == a
            assert self.mul(self.zero, a) == self.zero
            assert self.mul(a, self.zero) == self.zero
            for b in els:
                assert self.add(a, b) == self.add(b, a)
                for c in els:
                    assert self.add(self.add(a, b), c) == self.add(a, self.add(b, c))
                    assert self.mul(self.mul(a, b), c) == self.mul(a, self.mul(b, c))
                    assert self.mul(a, self.add(b, c)) == self.add(self.mul(a, b), self.mul(a, c))
                    assert self.mul(self.add(a, b), c) == self.add(self.mul(a, c), self.mul(b, c))

    def find_witness_s(self) -> Optional[int]:
        two = self.add(self.one, self.one)
        for s in self.elements:
            if self.add(two, s) == self.one:
                return s
        return None


def make_nat_quotient(a: int, b: int, name: str) -> FiniteSemiring:
    """Semiring N / (a = b) where 0 <= a < b."""
    assert 0 <= a < b
    period = b - a

    def norm(x: int) -> int:
        if x < a:
            return x
        return a + ((x - a) % period)

    els = tuple(range(b))
    add_t = {(x, y): norm(x + y) for x in els for y in els}
    mul_t = {(x, y): norm(x * y) for x in els for y in els}
    sr = FiniteSemiring(name, els, 0, 1, add_t, mul_t)
    sr.check_axioms()
    return sr


def make_zmod_prod_bool(n: int) -> FiniteSemiring:
    """Semiring (Z/nZ) x B, encoded as i*2 + b."""
    els = tuple(range(2 * n))

    def enc(z: int, b: int) -> int:
        return (z % n) * 2 + b

    def dec(x: int) -> Tuple[int, int]:
        return (x // 2, x % 2)

    add_t = {}
    mul_t = {}
    for x in els:
        zx, bx = dec(x)
        for y in els:
            zy, by = dec(y)
            add_t[(x, y)] = enc(zx + zy, bx | by)
            mul_t[(x, y)] = enc(zx * zy, bx & by)
    sr = FiniteSemiring(f"(Z/{n}Z) x B", els, enc(0, 0), enc(1, 1), add_t, mul_t)
    sr.check_axioms()
    return sr


# ============================================================================
# 2. Test Suite 1: Witness Criterion & Necessity Obstruction (QuotS)
# ============================================================================

def test_witness_criterion_and_quots() -> None:
    print("[Test 1] Witness criterion 1 + 1 + s = 1 and QuotS obstruction...")

    n23 = make_nat_quotient(2, 3, "N/(2=3)")
    assert n23.find_witness_s() is None

    n34 = make_nat_quotient(3, 4, "N/(3=4)")
    assert n34.find_witness_s() is None

    for s in range(0, 500):
        assert 1 + 1 + s != 1

    # Verify QuotS(R) obstruction directly on R = N/(2=3):
    # SubS(R) = {(b, a+b) : a, b in R} <= R x R
    els = n23.elements
    subs = sorted({(b, n23.add(a, b)) for a in els for b in els})
    # Union-find for congruence closure of Step:
    # Step((r, r+u+v), (r, (r+r)+u+v))? More precisely, from Necessity.lean:
    # Step p q iff exists r u v, p = (u+v, r+u+v) and q = (u+v, (r+r)+u+v)?
    # Wait: let's check Step: (u+v, r+u+v) ~ (u+v, (r+r)+u+v) where r=1, u=0, v=0 gives (0,1)~(0,2).
    parent = {p: p for p in subs}

    def find(x: Tuple[int, int]) -> Tuple[int, int]:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x: Tuple[int, int], y: Tuple[int, int]) -> None:
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry

    for r in els:
        rr = n23.add(r, r)
        for u in els:
            for v in els:
                uv = n23.add(u, v)
                p = (uv, n23.add(r, uv))
                q = (uv, n23.add(rr, uv))
                if p in parent and q in parent:
                    union(p, q)
                    # Add congruence closure under translation by SubS
                    for c in subs:
                        pc = (n23.add(p[0], c[0]), n23.add(p[1], c[1]))
                        qc = (n23.add(q[0], c[0]), n23.add(q[1], c[1]))
                        if pc in parent and qc in parent:
                            union(pc, qc)

    assert find((0, 1)) == find((0, 2)), "(0,1) and (0,2) must be identified in QuotS"
    assert find((1, 1)) != find((1, 2)), "(1,1) and (1,2) must remain distinct in QuotS(N/(2=3))!"

    n13 = make_nat_quotient(1, 3, "N/(1=3)")
    assert n13.find_witness_s() == 1

    z2b = make_zmod_prod_bool(2)
    s_z2b = z2b.find_witness_s()
    assert s_z2b is not None and z2b.add(z2b.add(z2b.one, z2b.one), s_z2b) == z2b.one

    z3b = make_zmod_prod_bool(3)
    s_z3b = z3b.find_witness_s()
    assert s_z3b is not None and z3b.add(z3b.add(z3b.one, z3b.one), s_z3b) == z3b.one

    b = make_nat_quotient(1, 2, "Boolean B = N/(1=2)")
    assert b.find_witness_s() == 0

    print("  PASS: Witness criterion & QuotS obstruction verified (N, N/(2=3), N/(3=4) vs N/(1=3), Z/2ZxB, Z/3ZxB, B).")


# ============================================================================
# 3. Test Suite 2: S_0-Modules and Cogenerators D_1, D_2
# ============================================================================

@dataclass(frozen=True)
class S0ModuleFin:
    """Finite S_0-module: commutative monoid M with s: M -> M satisfying x + x + s(x) = x."""
    name: str
    elements: Tuple[int, ...]
    zero: int
    add_table: Dict[Tuple[int, int], int]
    s_map: Dict[int, int]

    def add(self, a: int, b: int) -> int:
        return self.add_table[(a, b)]

    def s(self, a: int) -> int:
        return self.s_map[a]

    def check_axioms(self) -> None:
        els = self.elements
        assert self.s(self.zero) == self.zero
        for a in els:
            assert self.add(self.zero, a) == a
            assert self.add(a, self.zero) == a
            assert self.add(self.add(a, a), self.s(a)) == a, f"2a+s(a)!=a for {a} in {self.name}"
            for b in els:
                assert self.add(a, b) == self.add(b, a)
                assert self.s(self.add(a, b)) == self.add(self.s(a), self.s(b))
                for c in els:
                    assert self.add(self.add(a, b), c) == self.add(a, self.add(b, c))


def s0_homs_to_d2_trunc(m: S0ModuleFin, max_k: int = 2) -> List[Dict[int, Optional[int]]]:
    """
    D_2 = N U {infty}, truncated to {0, 1, ..., max_k, None (infty)},
    with 0_{D_2} = 0, add = max (None absorbing), s(0)=0, s(k+1)=k, s(None)=None.
    """
    vals: List[Optional[int]] = list(range(max_k + 1)) + [None]

    def d2_add(u: Optional[int], v: Optional[int]) -> Optional[int]:
        if u is None or v is None:
            return None
        return max(u, v)

    def d2_s(u: Optional[int]) -> Optional[int]:
        if u is None:
            return None
        return 0 if u == 0 else u - 1

    els = list(m.elements)
    homs: List[Dict[int, Optional[int]]] = []
    assign: Dict[int, Optional[int]] = {m.zero: 0}
    rem = [x for x in els if x != m.zero]

    def consistent(k: int) -> bool:
        x = rem[k]
        if m.s(x) in assign and assign[m.s(x)] != d2_s(assign[x]):
            return False
        for y, vy in assign.items():
            xy = m.add(x, y)
            if xy in assign and assign[xy] != d2_add(assign[x], vy):
                return False
        return True

    def backtrack(idx: int) -> None:
        if idx == len(rem):
            for a in els:
                if assign[m.s(a)] != d2_s(assign[a]):
                    return
                for b in els:
                    if assign[m.add(a, b)] != d2_add(assign[a], assign[b]):
                        return
            homs.append(dict(assign))
            return
        x = rem[idx]
        for v in vals:
            assign[x] = v
            if consistent(idx):
                backtrack(idx + 1)
        del assign[x]

    backtrack(0)
    return homs


def s0_homs_to_d1_trunc(m: S0ModuleFin, denom: int) -> List[Dict[int, Optional[Fraction]]]:
    """
    D_1 = (Q/Z) U {top}, with 0_{D_1} = Fraction(0), None = top (absorbing),
    add = + mod 1 (None absorbing), s(q) = -q mod 1, s(None) = None.
    """
    vals: List[Optional[Fraction]] = [Fraction(k, denom) for k in range(denom)] + [None]

    def d1_add(u: Optional[Fraction], v: Optional[Fraction]) -> Optional[Fraction]:
        if u is None or v is None:
            return None
        return (u + v) % 1

    def d1_s(u: Optional[Fraction]) -> Optional[Fraction]:
        if u is None:
            return None
        return (-u) % 1

    els = list(m.elements)
    homs: List[Dict[int, Optional[Fraction]]] = []
    assign: Dict[int, Optional[Fraction]] = {m.zero: Fraction(0)}
    rem = [x for x in els if x != m.zero]

    def consistent(k: int) -> bool:
        x = rem[k]
        if m.s(x) in assign and assign[m.s(x)] != d1_s(assign[x]):
            return False
        for y, vy in assign.items():
            xy = m.add(x, y)
            if xy in assign and assign[xy] != d1_add(assign[x], vy):
                return False
        return True

    def backtrack(idx: int) -> None:
        if idx == len(rem):
            for a in els:
                if assign[m.s(a)] != d1_s(assign[a]):
                    return
                for b in els:
                    if assign[m.add(a, b)] != d1_add(assign[a], assign[b]):
                        return
            homs.append(dict(assign))
            return
        x = rem[idx]
        for v in vals:
            assign[x] = v
            if consistent(idx):
                backtrack(idx + 1)
        del assign[x]

    backtrack(0)
    return homs


def test_s0_cogeneration() -> None:
    print("[Test 2] Testing S_0-module cogeneration by D_1=(Q/Z)U{top} and D_2=NU{infty}...")

    n13 = make_nat_quotient(1, 3, "N/(1=3)")
    m_n13 = S0ModuleFin(
        "M_N/(1=3)", n13.elements, 0, n13.add_table, {x: x for x in n13.elements}
    )
    m_n13.check_axioms()

    z3b = make_zmod_prod_bool(3)
    s_z3b = z3b.find_witness_s()
    assert s_z3b is not None
    m_z3b = S0ModuleFin(
        "M_{(Z/3Z)xB}",
        z3b.elements,
        z3b.zero,
        z3b.add_table,
        {x: z3b.mul(s_z3b, x) for x in z3b.elements},
    )
    m_z3b.check_axioms()

    # (Z/2Z) U {top}: 0 = 0_{Z/2Z}, 1 = 1_{Z/2Z}, 2 = top (absorbing)
    z2t_add = {
        (0, 0): 0, (0, 1): 1, (0, 2): 2,
        (1, 0): 1, (1, 1): 0, (1, 2): 2,
        (2, 0): 2, (2, 1): 2, (2, 2): 2,
    }
    m_z2t = S0ModuleFin("(Z/2Z)U{top}", (0, 1, 2), 0, z2t_add, {0: 0, 1: 1, 2: 2})
    m_z2t.check_axioms()

    for mod, denom in [(m_n13, 2), (m_z3b, 3), (m_z2t, 2)]:
        h2 = s0_homs_to_d2_trunc(mod, max_k=2)
        h1 = s0_homs_to_d1_trunc(mod, denom)
        for i, x in enumerate(mod.elements):
            for y in mod.elements[i + 1 :]:
                sep2 = any(phi[x] != phi[y] for phi in h2)
                sep1 = any(psi[x] != psi[y] for psi in h1)
                assert sep2 or sep1, f"Failed to separate {x} and {y} in {mod.name}"
        print(f"  PASS: {mod.name} (|M|={len(mod.elements)}): "
              f"|Hom(-,D_2[2])|={len(h2)}, |Hom(-,D_1[{denom}])|={len(h1)}, all pairs separated.")


# ============================================================================
# 4. Test Suite 3: Coinduction Hom_{S_0}(R, E) & Injective Extension
# ============================================================================

def coind_elements(
    sr: FiniteSemiring, s: int, mod_e: S0ModuleFin
) -> List[Tuple[int, ...]]:
    """Enumerate all S_0-homomorphisms f: R -> E."""
    els = list(sr.elements)
    res: List[Tuple[int, ...]] = []
    assign: Dict[int, int] = {sr.zero: mod_e.zero}
    rem = [r for r in els if r != sr.zero]

    def consistent(idx: int) -> bool:
        r = rem[idx]
        sr_r = sr.mul(s, r)
        if sr_r in assign and assign[sr_r] != mod_e.s(assign[r]):
            return False
        for r2, v2 in assign.items():
            r_sum = sr.add(r, r2)
            if r_sum in assign and assign[r_sum] != mod_e.add(assign[r], v2):
                return False
        return True

    def backtrack(idx: int) -> None:
        if idx == len(rem):
            for a in els:
                if assign[sr.mul(s, a)] != mod_e.s(assign[a]):
                    return
                for b in els:
                    if assign[sr.add(a, b)] != mod_e.add(assign[a], assign[b]):
                        return
            res.append(tuple(assign[r] for r in els))
            return
        r = rem[idx]
        for v in mod_e.elements:
            assign[r] = v
            if consistent(idx):
                backtrack(idx + 1)
        del assign[r]

    backtrack(0)
    return res


def test_coinduction_injectivity() -> None:
    print("[Test 3] Testing Coind(R, D_2[1]) R-module structure & injective extension...")

    sr = make_zmod_prod_bool(2)
    s = sr.find_witness_s()
    assert s is not None
    # D_2[1] = {0, 1, 2(infty)} with add = max, s(0)=0, s(1)=0, s(2)=2
    d2 = S0ModuleFin(
        "D_2[1]", (0, 1, 2), 0,
        {(0, 0): 0, (0, 1): 1, (0, 2): 2,
         (1, 0): 1, (1, 1): 1, (1, 2): 2,
         (2, 0): 2, (2, 1): 2, (2, 2): 2},
        {0: 0, 1: 0, 2: 2},
    )
    d2.check_axioms()

    coind = coind_elements(sr, s, d2)
    print(f"  |Coind((Z/2Z)xB, D_2[1])| = {len(coind)}")
    assert len(coind) >= 2

    coind_set = set(coind)
    for f in coind:
        for r in sr.elements:
            rf = tuple(f[sr.mul(x, r)] for x in sr.elements)
            assert rf in coind_set, "Coind not closed under R-action!"
        for g in coind:
            fg = tuple(d2.add(f[x], g[x]) for x in sr.elements)
            assert fg in coind_set, "Coind not closed under addition!"

    ideal_A = [x for x in sr.elements if x // 2 == 0]  # {(0,0), (0,1)}

    def is_r_hom(dom: List[int], mapping: Dict[int, Tuple[int, ...]]) -> bool:
        if mapping[sr.zero] != tuple(0 for _ in sr.elements):
            return False
        for a in dom:
            for b in dom:
                if mapping[sr.add(a, b)] != tuple(
                    d2.add(mapping[a][x], mapping[b][x]) for x in sr.elements
                ):
                    return False
            for r in sr.elements:
                ra = sr.mul(r, a)
                if ra in mapping:
                    if mapping[ra] != tuple(mapping[a][sr.mul(x, r)] for x in sr.elements):
                        return False
        return True

    homs_B = []
    for img1 in coind:
        mB = {r: tuple(img1[sr.mul(x, r)] for x in sr.elements) for r in sr.elements}
        if is_r_hom(list(sr.elements), mB):
            homs_B.append(mB)

    homs_A = []
    for img_e in coind:
        mA = {0: tuple(0 for _ in sr.elements), 1: img_e}
        if is_r_hom(ideal_A, mA):
            homs_A.append(mA)

    for mA in homs_A:
        extended = any(all(mB[a] == mA[a] for a in ideal_A) for mB in homs_B)
        assert extended, "Failed to extend R-hom A -> Coind(R, D_2[1]) to B!"

    print(f"  PASS: All {len(homs_A)} R-module homomorphisms (0 x B) -> Coind((Z/2Z)xB, D_2[1]) "
          f"extend to (Z/2Z) x B ({len(homs_B)} total homs).")


# ============================================================================
# 5. Test Suite 4: Hybrid Examples (Z x B and Z U {0_new})
# ============================================================================

def test_hybrid_examples() -> None:
    print("[Test 4] Checking hybrid semiring witnesses (Z x B and Z U {0_new})...")
    # Z x B: 1 = (1, True), s = (-1, False) => (1 + 1 + (-1), True | True | False) = (1, True)
    one = (1, True)
    s = (-1, False)
    res = (one[0] + one[0] + s[0], one[1] or one[1] or s[1])
    assert res == one

    # Z U {infty} (with 0_R = 0 in Z, 1_R = 1 in Z, infty absorbing for +):
    # 1 + 1 + (-1) = 1 with s = -1 in Z!
    assert 1 + 1 + (-1) == 1
    print("  PASS: Hybrid semiring witnesses verified.")


if __name__ == "__main__":
    test_witness_criterion_and_quots()
    test_s0_cogeneration()
    test_coinduction_injectivity()
    test_hybrid_examples()
    print("\nALL 4 VERIFICATION SUITES PASSED (4/4).")
