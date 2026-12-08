import MO513798.Basic
import MO513798.GridJordan
import MO513798.RedWord
import MO513798.BubbleCycles
import MO513798.OrbitCount
import MO513798.PairingGraph
import MO513798.BubbleOrbit
import MO513798.PlanarBraid
import MO513798.GeomBridge

namespace MO513798

/--
**Main Cycle-Parity Theorem (MO 513798)**:
For any odd `n` and any reduced word `w` for the reverse permutation `revList n`
(representing the sweep-order sequence of crossings of an `n`-line arrangement),
the number of directed boundary-cycle orbits `orbitCount (pairingPerm n w)` satisfies
`orbitCount (pairingPerm n w) ≡ m * (m + 1) (mod 4)`, where `m = (n - 1) / 2`.
-/
theorem mo_513798_cycle_parity (n : Nat) (hodd : n % 2 = 1) (w : List Nat)
    (hred : IsReducedFor (revList n) w) :
    orbitCount (pairingPerm n w) % 4 = ((n - 1) / 2 * ((n - 1) / 2 + 1)) % 4 := by
  let m := (n - 1) / 2
  have hn : n = 2 * m + 1 := by omega
  have hweq : WordEquiv w (bubbleWord n) :=
    matsumoto (revList n) w (bubbleWord n) hred (bubbleWord_isReducedFor n)
  have hmod4 := wordEquiv_orbitCount_mod4 n hodd hweq hred
  rw [hmod4]
  have hbub : orbitCount (pairingPerm n (bubbleWord n)) = m * (m + 1) := by
    conv => lhs; rw [hn]
    exact bubbleWord_orbitCount m
  rw [hbub]

/--
Helper: if `m ≡ 0 (mod 4)` or `m ≡ 3 (mod 4)`, then `m * (m + 1) ≡ 0 (mod 4)`.
-/
theorem mul_succ_mod4_eq_zero {m : Nat} (hm : m % 4 = 0 ∨ m % 4 = 3) :
    (m * (m + 1)) % 4 = 0 := by
  rw [Nat.mul_mod]
  rcases hm with h0 | h3
  · rw [h0]; simp
  · rw [h3, show (m + 1) % 4 = 0 by omega]

/--
**No Simple `C(n, 2)`-gon Obstruction (MO 513798)**:
Since `pairingPerm n w` acts on the `n * (n - 1)` directed half-edges, each undirected
boundary cycle contributes `2` directed orbits (the two opposite orientations).
For every `n ≥ 7` with `n ≡ 7 (mod 8)` or `n ≡ 1 (mod 8)`, and every reduced word `w`
for `revList n`, `orbitCount (pairingPerm n w)` is divisible by `4`, and hence cannot
equal `2` (or `1`).
-/
theorem mo_513798_no_simple_gon_mod8 (n : Nat) (_hge : 7 ≤ n)
    (hmod : n % 8 = 7 ∨ n % 8 = 1) (w : List Nat)
    (hred : IsReducedFor (revList n) w) :
    orbitCount (pairingPerm n w) ≠ 2 := by
  have hodd : n % 2 = 1 := by omega
  have hpar := mo_513798_cycle_parity n hodd w hred
  have hm : ((n - 1) / 2) % 4 = 0 ∨ ((n - 1) / 2) % 4 = 3 := by omega
  have h0 : ((n - 1) / 2 * ((n - 1) / 2 + 1)) % 4 = 0 := mul_succ_mod4_eq_zero hm
  rw [h0] at hpar
  intro h2
  rw [h2] at hpar
  omega

/--
**Concrete `n = 7` Combinatorial Corollary**:
For any reduced word `w` for `revList 7`, `orbitCount (pairingPerm 7 w) ≠ 2`.
-/
theorem mo_513798_no_21gon_n7 (w : List Nat) (hred : IsReducedFor (revList 7) w) :
    orbitCount (pairingPerm 7 w) ≠ 2 :=
  mo_513798_no_simple_gon_mod8 7 (by omega) (Or.inl (by decide)) w hred

/--
**Main Euclidean-Plane Theorem (MO 513798)**:
For any ordered field `F`, any `n ≥ 7` with `n ≡ 7` or `1 (mod 8)`, and any
Euclidean-plane arrangement `A : EuclideanLineArrangement F n` of `n` non-vertical lines
in general position, there exists NO `SimplePolygon A` on the `C(n, 2)` intersection vertices.
-/
theorem mo_513798_euclidean_no_simple_gon {F : Type} [OrdField F]
    (n : Nat) (hge : 7 ≤ n) (hmod : n % 8 = 7 ∨ n % 8 = 1)
    (A : EuclideanLineArrangement F n) (P : SimplePolygon A) : False := by
  have hodd : n % 2 = 1 := by omega
  have h2 := simplePolygon_orbitCount_eq_two hodd P
  have hne := mo_513798_no_simple_gon_mod8 n hge hmod (sweepWord A) (sweepWord_isReducedFor A)
  exact hne h2

/--
**Concrete `n = 7` Euclidean-Plane Corollary**:
No arrangement of `7` lines in general position in `F²` (for any ordered field `F`)
can induce a simple `21`-gon.
-/
theorem mo_513798_euclidean_no_21gon_n7 {F : Type} [OrdField F]
    (A : EuclideanLineArrangement F 7) (P : SimplePolygon A) : False :=
  mo_513798_euclidean_no_simple_gon 7 (by omega) (Or.inl (by decide)) A P

end MO513798
