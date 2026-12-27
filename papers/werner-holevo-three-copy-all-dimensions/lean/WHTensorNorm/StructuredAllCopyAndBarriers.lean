import WHTensorNorm.RatBasic
import WHTensorNorm.ChannelAndBounds
import WHTensorNorm.HigherPowersAndTransfer

/-!
# Structured All-Copy Bounds & Exact Relaxation Barriers (§28, §31, §33–§36)

Standalone Lean 4.33.1 formalization of the arbitrary-copy structured Werner–Holevo
bounds and exact relaxation barriers added in v1.11.0–v1.15.0 of
*Exact Werner–Holevo Tensor-Power Norms and Higher-Power Bounds*:

- **§28 (Forest & Cycle Graph-State Concurrence)**: Exact even-forest concurrence
  bound `2(1-p)(1-2p)^c ≤ 2(1-p)`, 2×2 transfer matrix `M(p, x)` with exact trace
  identity `tr((M(p,1) M(p,-1))^m) = (1-2p)^m` for all `m ≥ 1`, and the even-cycle
  concurrence bound `2((1-2p)^m + p^{m-1}) ≤ 2(1-p)` for all `m ≥ 2` and `0 ≤ p ≤ 1/2`.
- **§31 (Copying Trees & Strict Odd Deficit)**: Odd–odd node projector overlap bound,
  inductive binary `CopyTree` bound `h(T) ≤ hsepPaired d T.leaves` for all trees and
  all `d ≥ 2`, and the strict odd deficit `(1/2) β^r (1 - ((d-2)/(2(d-1)))^r) > 0`
  for all `d ≥ 3, r ≥ 1`.
- **§33 (Two-Replica MacWilliams / Shadow Relaxation Barrier)**: Bernoulli's inequality
  over any `OrderedField K`, exact closed-form two-replica shadow value
  `t_n(d) = (d-1)^{n-1} / ((d-1)^{n-1} + (d+1)^{n-1})`, exact 4-copy identity
  `t_4(d) - β^2 = (d-3)(d-1)^2(d+1) / (4 d^2 (d^2+3))`, vanishing at `d = 3` and
  strictly positive for all `d ≥ 4` (proving the two-replica shadow relaxation strictly
  overshoots the true norm for every `d ≥ 4`).
- **§34–§36 (Copied-Pair Removal, Pendant Deletion & Weighted Cycles)**: Approximate
  copied-pair amplification bound, exact pendant-deletion algebraic identities
  (`β d s = -1/2`, `β^2 s (1-s) = -1/(4d)`, `β^2 (1-s)^2 = 1/4` at `s = -1/(d-1)`)
  and uniform deficit `R = d / (2(d-1)) ∈ (1/2, 1)`, and the weighted-cycle single-tester
  bound `1 + (1-2/d)^m + 2(d-2) s^m ≤ (2-2/d)^2 ≤ (2-2/d)^m` for all `d ≥ 2, m ≥ 2`.
-/

namespace WHTensorNorm

open OrderedField

private theorem add_pos' {K : Type} [OrderedField K] {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) :
    (0 : K) < a + b := by
  have h1 := OrderedField.add_lt_add_left a hb
  rw [OrderedField.add_zero] at h1
  exact OrderedField.lt_trans ha h1

/-! ## Section 28: Forest & Cycle Graph-State Concurrence -/

section ForestAndCycleConcurrence

variable {K : Type} [OrderedField K]

/-- Helper: `x^n ≤ 1` whenever `0 ≤ x ≤ 1`. -/
private theorem powK_le_one {x : K} (hx0 : (0 : K) ≤ x) (hx1 : x ≤ 1) (n : Nat) :
    powK x n ≤ 1 := by
  have h := powK_le_powK hx0 hx1 n
  rwa [powK_one_base] at h

/-- Helper: `x^m ≤ x^n` whenever `0 ≤ x ≤ 1` and `n ≤ m`. -/
private theorem powK_antitone_unit {x : K} (hx0 : (0 : K) ≤ x) (hx1 : x ≤ 1)
    {n m : Nat} (hnm : n ≤ m) :
    powK x m ≤ powK x n := by
  have hsplit : m = n + (m - n) := by omega
  rw [hsplit, powK_add]
  have h1 := powK_le_one hx0 hx1 (m - n)
  have h2 := OrderedField.mul_le_mul_of_nonneg_left h1 (powK_nonneg hx0 n)
  rwa [OrderedField.mul_one] at h2

/-- Helper: `1 ≤ x^n` whenever `1 ≤ x`. -/
private theorem one_le_powK {x : K} (hx1 : (1 : K) ≤ x) (n : Nat) :
    (1 : K) ≤ powK x n := by
  have h01 : (0 : K) ≤ 1 := OrderedField.le_of_lt OrderedField.zero_lt_one
  have h := powK_le_powK h01 hx1 n
  rwa [powK_one_base] at h

/-- Helper: `x^n ≤ x^m` whenever `1 ≤ x` and `n ≤ m`. -/
private theorem powK_monotone_ge_one {x : K} (hx1 : (1 : K) ≤ x)
    {n m : Nat} (hnm : n ≤ m) :
    powK x n ≤ powK x m := by
  have hsplit : m = n + (m - n) := by omega
  rw [hsplit, powK_add]
  have h01 : (0 : K) ≤ 1 := OrderedField.le_of_lt OrderedField.zero_lt_one
  have hx0 : (0 : K) ≤ x := OrderedField.le_trans h01 hx1
  have h1 := one_le_powK hx1 (m - n)
  have h2 := OrderedField.mul_le_mul_of_nonneg_left h1 (powK_nonneg hx0 n)
  rwa [OrderedField.mul_one] at h2

/-- **Even-Forest Graph-State Concurrence Bound (§28)**:
For `0 ≤ p ≤ 1/2` and any number of forest components `c : Nat`,
`2 (1 - p) (1 - 2 p)^c ≤ 2 (1 - p)`. -/
theorem forest_concurrence_bound {p : K}
    (hp0 : (0 : K) ≤ p) (hp_half : OrderedField.ofNat K 2 * p ≤ 1) (c : Nat) :
    OrderedField.ofNat K 2 * ((1 : K) - p) * powK ((1 : K) - OrderedField.ofNat K 2 * p) c ≤
      OrderedField.ofNat K 2 * ((1 : K) - p) := by
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have h12p_nonneg : (0 : K) ≤ (1 : K) - OrderedField.ofNat K 2 * p :=
    OrderedField.sub_nonneg.mpr hp_half
  have h12p_le1 : (1 : K) - OrderedField.ofNat K 2 * p ≤ 1 := by
    rw [← OrderedField.sub_nonneg]
    have hrew : (1 : K) - ((1 : K) - OrderedField.ofNat K 2 * p) = OrderedField.ofNat K 2 * p := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.neg_add, OrderedField.neg_neg, ← OrderedField.add_assoc,
          OrderedField.add_neg_cancel', OrderedField.zero_add']
    rw [hrew]
    exact OrderedField.mul_nonneg (OrderedField.le_of_lt h2_pos) hp0
  have hp_le1 : p ≤ 1 := by
    have h1 : p ≤ OrderedField.ofNat K 2 * p := by
      have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
        rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      rw [h2, OrderedField.right_distrib, OrderedField.one_mul']
      have := OrderedField.add_le_add_left p hp0
      rwa [OrderedField.add_zero] at this
    exact OrderedField.le_trans h1 hp_half
  have hcoeff_nonneg : (0 : K) ≤ OrderedField.ofNat K 2 * ((1 : K) - p) :=
    OrderedField.mul_nonneg (OrderedField.le_of_lt h2_pos) (OrderedField.sub_nonneg.mpr hp_le1)
  have hpow := powK_le_one h12p_nonneg h12p_le1 c
  have hmul := OrderedField.mul_le_mul_of_nonneg_left hpow hcoeff_nonneg
  rwa [OrderedField.mul_one] at hmul

/-- Lightweight 2×2 matrix over `K` for the even-cycle transfer-matrix proof (§28). -/
structure Mat2 (K : Type) where
  a11 : K
  a12 : K
  a21 : K
  a22 : K

def Mat2.mul (A B : Mat2 K) : Mat2 K :=
  { a11 := A.a11 * B.a11 + A.a12 * B.a21
    a12 := A.a11 * B.a12 + A.a12 * B.a22
    a21 := A.a21 * B.a11 + A.a22 * B.a21
    a22 := A.a21 * B.a12 + A.a22 * B.a22 }

def Mat2.id : Mat2 K :=
  { a11 := 1, a12 := 0, a21 := 0, a22 := 1 }

def Mat2.pow (A : Mat2 K) : Nat → Mat2 K
  | 0 => Mat2.id
  | n + 1 => Mat2.mul (Mat2.pow A n) A

def Mat2.trace (A : Mat2 K) : K := A.a11 + A.a22

def Mat2.smul (c : K) (A : Mat2 K) : Mat2 K :=
  { a11 := c * A.a11, a12 := c * A.a12, a21 := c * A.a21, a22 := c * A.a22 }

/-- Even-cycle transfer matrix `M(p, x) = [[1, p x], [1 + x, 0]]` (§28). -/
def cycleTransferMat (p x : K) : Mat2 K :=
  { a11 := 1, a12 := p * x, a21 := 1 + x, a22 := 0 }

/-- **Exact Even-Cycle Transfer-Matrix Product & Power (§28)**:
`A = M(p, 1) M(p, -1) = [[1, -p], [2, -2p]]` has rank 1 (`det A = 0`), so
`A^{m+1} = (1 - 2p)^m A` and `tr(A^{m+1}) = (1 - 2p)^{m+1}` for all `m : Nat`. -/
theorem even_cycle_transfer_power (p : K) (m : Nat) :
    let A := Mat2.mul (cycleTransferMat p 1) (cycleTransferMat p (-1))
    Mat2.pow A (m + 1) = Mat2.smul (powK ((1 : K) - OrderedField.ofNat K 2 * p) m) A := by
  intro A
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
  have hA : A = { a11 := 1, a12 := -p, a21 := OrderedField.ofNat K 2,
                  a22 := -(OrderedField.ofNat K 2 * p) } := by
    dsimp only [A, Mat2.mul, cycleTransferMat]
    congr 1
    · rw [OrderedField.mul_one, OrderedField.add_neg_cancel', OrderedField.mul_zero,
          OrderedField.add_zero]
    · rw [OrderedField.one_mul', OrderedField.mul_neg, OrderedField.mul_one,
          OrderedField.mul_zero, OrderedField.add_zero]
    · rw [OrderedField.mul_one, OrderedField.zero_mul, OrderedField.add_zero, h2]
    · rw [OrderedField.mul_neg, OrderedField.mul_one, OrderedField.zero_mul,
          OrderedField.add_zero, h2, OrderedField.mul_neg]
  have hA2 : Mat2.mul A A = Mat2.smul ((1 : K) - OrderedField.ofNat K 2 * p) A := by
    rw [hA]
    dsimp only [Mat2.mul, Mat2.smul]
    congr 1
    · rw [OrderedField.mul_one, OrderedField.mul_one, OrderedField.neg_mul,
          OrderedField.mul_comm p, ← OrderedField.sub_eq_add_neg]
    · rw [OrderedField.one_mul', OrderedField.neg_mul_neg, OrderedField.sub_mul,
          OrderedField.one_mul', OrderedField.mul_neg, OrderedField.sub_eq_add_neg,
          OrderedField.neg_neg]
      congr 1; ac_rfl
    · rw [OrderedField.mul_one, OrderedField.neg_mul, OrderedField.sub_mul,
          OrderedField.one_mul', OrderedField.sub_eq_add_neg]
    · rw [OrderedField.mul_neg, OrderedField.neg_mul_neg, OrderedField.mul_neg,
          OrderedField.sub_mul, OrderedField.one_mul', OrderedField.sub_eq_add_neg,
          OrderedField.neg_add, OrderedField.neg_neg]
  induction m with
  | zero =>
      dsimp only [Mat2.pow, Mat2.id, Mat2.mul, Mat2.smul]
      rw [powK_zero]
      congr 1 <;> simp only [OrderedField.one_mul', OrderedField.zero_mul,
          OrderedField.add_zero, OrderedField.zero_add']
  | succ k ih =>
      change Mat2.mul (Mat2.pow A (k + 1)) A = _
      rw [ih, powK_succ]
      -- (c * A) * A = c * (A * A) = (c * t) * A
      have hsmul_mul : ∀ (c : K) (X Y : Mat2 K),
          Mat2.mul (Mat2.smul c X) Y = Mat2.smul c (Mat2.mul X Y) := by
        intro c X Y
        dsimp only [Mat2.mul, Mat2.smul]
        congr 1 <;> rw [OrderedField.left_distrib, OrderedField.mul_assoc, OrderedField.mul_assoc]
      rw [hsmul_mul, hA2]
      dsimp only [Mat2.smul]
      congr 1 <;> rw [OrderedField.mul_assoc]

/-- **Exact Even-Cycle Transfer-Matrix Trace (§28)**:
For every `m ≥ 1`, `tr((M(p, 1) M(p, -1))^m) = (1 - 2 p)^m`. -/
theorem even_cycle_transfer_trace (p : K) (m : Nat) :
    Mat2.trace (Mat2.pow (Mat2.mul (cycleTransferMat p 1) (cycleTransferMat p (-1))) (m + 1)) =
      powK ((1 : K) - OrderedField.ofNat K 2 * p) (m + 1) := by
  rw [even_cycle_transfer_power p m]
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
  dsimp only [Mat2.trace, Mat2.smul, Mat2.mul, cycleTransferMat]
  rw [OrderedField.mul_one, OrderedField.add_neg_cancel', OrderedField.mul_zero,
      OrderedField.add_zero, OrderedField.mul_neg, OrderedField.mul_one,
      OrderedField.zero_mul, OrderedField.add_zero, ← h2,
      OrderedField.mul_one, powK_succ, OrderedField.mul_sub, OrderedField.mul_one]
  rw [OrderedField.mul_neg (OrderedField.ofNat K 2),
      OrderedField.mul_neg (powK ((1 : K) - OrderedField.ofNat K 2 * p) m),
      ← OrderedField.sub_eq_add_neg]

/-- **Even-Cycle Graph-State Concurrence Bound (§28)**:
For every cycle half-length `m ≥ 2` and every `0 ≤ p ≤ 1/2`,
`2 ((1 - 2 p)^m + p^{m - 1}) ≤ 2 (1 - p)`. -/
theorem even_cycle_concurrence_bound {p : K}
    (hp0 : (0 : K) ≤ p) (hp_half : OrderedField.ofNat K 2 * p ≤ 1)
    {m : Nat} (hm : 2 ≤ m) :
    OrderedField.ofNat K 2 * (powK ((1 : K) - OrderedField.ofNat K 2 * p) m + powK p (m - 1)) ≤
      OrderedField.ofNat K 2 * ((1 : K) - p) := by
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  apply OrderedField.mul_le_mul_of_nonneg_left _ (OrderedField.le_of_lt h2_pos)
  have h12p_nonneg : (0 : K) ≤ (1 : K) - OrderedField.ofNat K 2 * p :=
    OrderedField.sub_nonneg.mpr hp_half
  have h12p_le1 : (1 : K) - OrderedField.ofNat K 2 * p ≤ 1 := by
    rw [← OrderedField.sub_nonneg]
    have hrew : (1 : K) - ((1 : K) - OrderedField.ofNat K 2 * p) = OrderedField.ofNat K 2 * p := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.neg_add, OrderedField.neg_neg, ← OrderedField.add_assoc,
          OrderedField.add_neg_cancel', OrderedField.zero_add']
    rw [hrew]
    exact OrderedField.mul_nonneg (OrderedField.le_of_lt h2_pos) hp0
  have hp_le1 : p ≤ 1 := by
    have h1 : p ≤ OrderedField.ofNat K 2 * p := by
      have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
        rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      rw [h2, OrderedField.right_distrib, OrderedField.one_mul']
      have := OrderedField.add_le_add_left p hp0
      rwa [OrderedField.add_zero] at this
    exact OrderedField.le_trans h1 hp_half
  -- Monotonicity in m ≥ 2: (1-2p)^m ≤ (1-2p)^2 and p^{m-1} ≤ p^1 = p
  have hterm1 : powK ((1 : K) - OrderedField.ofNat K 2 * p) m ≤
      powK ((1 : K) - OrderedField.ofNat K 2 * p) 2 :=
    powK_antitone_unit h12p_nonneg h12p_le1 hm
  have hterm2 : powK p (m - 1) ≤ p := by
    have h := powK_antitone_unit hp0 hp_le1 (show 1 ≤ m - 1 by omega)
    rwa [powK_one] at h
  have hsum := OrderedField.add_le_add hterm1 hterm2
  -- Base case m = 2: (1 - p) - ((1 - 2p)^2 + p) = 2 p (1 - 2p) ≥ 0
  have hbase : powK ((1 : K) - OrderedField.ofNat K 2 * p) 2 + p ≤ (1 : K) - p := by
    rw [← OrderedField.sub_nonneg, powK_two]
    have hident : (1 : K) - p - (((1 : K) - OrderedField.ofNat K 2 * p) *
        ((1 : K) - OrderedField.ofNat K 2 * p) + p) =
        OrderedField.ofNat K 2 * p * ((1 : K) - OrderedField.ofNat K 2 * p) := by
      have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
        rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      rw [h2]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
          OrderedField.neg_add, OrderedField.neg_neg, OrderedField.mul_neg, OrderedField.neg_mul,
          OrderedField.one_mul', OrderedField.mul_one]
      refine Eq.trans (b := ((1 : K) + -1) + (-p + p) + (-p + p) +
          (p + p + (-(p * p) + -(p * p) + (-(p * p) + -(p * p))))) ?_ ?_
      · ac_rfl
      · rw [OrderedField.add_neg_cancel', OrderedField.neg_add_cancel,
            OrderedField.zero_add', OrderedField.zero_add', OrderedField.zero_add']
    rw [hident]
    exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.le_of_lt h2_pos) hp0) h12p_nonneg
  exact OrderedField.le_trans hsum hbase

end ForestAndCycleConcurrence

/-! ## Section 31: Shared Copying Trees & Strict Odd Deficit -/

section CopyingTrees

variable {K : Type} [OrderedField K]

/-- **Odd–Odd Copying-Tree Node Projector Overlap Bound (§31)**:
For any `d ≥ 2` and unit vectors `x, y : Fin d → K` (`∑ x_i^2 = 1`, `∑ y_i^2 = 1`),
`(1/2)(1 + (∑ x_i y_i)^2) - ∑ x_i^2 y_i^2 ≤ 1 - 1/d`. -/
theorem copying_tree_odd_odd_projector_bound {d : Nat} (hd : 2 ≤ d)
    (x y : Fin d → K)
    (hx : fsum d (fun i => x i * x i) = 1)
    (hy : fsum d (fun i => y i * y i) = 1) :
    ((1 : K) + fsum d (fun i => x i * y i) * fsum d (fun i => x i * y i)) /
        OrderedField.ofNat K 2 -
      fsum d (fun i => (x i * x i) * (y i * y i)) ≤
      (1 : K) - (1 : K) / OrderedField.ofNat K d := by
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 2))
  have h := one_site_cauchy_schwarz_bound hd x y hx hy
  have hrew : ((1 : K) + fsum d (fun i => x i * y i) * fsum d (fun i => x i * y i) -
      OrderedField.ofNat K 2 * fsum d (fun i => (x i * x i) * (y i * y i))) /
        OrderedField.ofNat K 2 =
      ((1 : K) + fsum d (fun i => x i * y i) * fsum d (fun i => x i * y i)) /
        OrderedField.ofNat K 2 -
      fsum d (fun i => (x i * x i) * (y i * y i)) := by
    rw [OrderedField.sub_div, OrderedField.mul_comm (OrderedField.ofNat K 2),
        OrderedField.mul_div_cancel h2_ne]
  rwa [hrew] at h

/-- Binary copying tree whose leaves represent copies of the Werner–Holevo channel (§31). -/
inductive CopyTree where
  | leaf : CopyTree
  | node : CopyTree → CopyTree → CopyTree

/-- Number of leaves (copies `n`) of a copying tree. -/
def CopyTree.leaves : CopyTree → Nat
  | .leaf => 1
  | .node L R => L.leaves + R.leaves

/-- Every copying tree has at least 1 leaf. -/
theorem CopyTree.leaves_pos (T : CopyTree) : 0 < T.leaves := by
  induction T with
  | leaf => exact Nat.zero_lt_one
  | node L R ihL _ =>
      dsimp only [CopyTree.leaves]; omega

/-- **Inductive All-Copy Copying-Tree Upper Bound (§31)**:
For any `d ≥ 2` and any nonnegative overlap functional `h : CopyTree → K` satisfying:
- Leaf base: `h .leaf ≤ 1/2`,
- Even–any merge (`L` or `R` has even leaf count): `h (.node L R) ≤ h L * h R`,
- Odd–odd merge (both `L` and `R` have odd leaf count): `h (.node L R) ≤ 2 (1 - 1/d) * h L * h R`,
we have `h T ≤ hsepPaired d T.leaves` for EVERY copying tree `T` (arbitrary copy count `n`). -/
theorem copying_tree_all_copy_bound {d : Nat} (hd : 2 ≤ d)
    (h : CopyTree → K)
    (h_nonneg : ∀ T, (0 : K) ≤ h T)
    (h_leaf : h .leaf ≤ (1 : K) / OrderedField.ofNat K 2)
    (h_even : ∀ L R, (L.leaves % 2 = 0 ∨ R.leaves % 2 = 0) →
        h (.node L R) ≤ h L * h R)
    (h_odd_odd : ∀ L R, L.leaves % 2 ≠ 0 → R.leaves % 2 ≠ 0 →
        h (.node L R) ≤ OrderedField.ofNat K 2 * ((1 : K) - (1 : K) / OrderedField.ofNat K d) * (h L * h R)) :
    ∀ T : CopyTree, h T ≤ hsepPaired d T.leaves := by
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt h2_pos
  have hpair_nonneg : (0 : K) ≤ OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) :=
    OrderedField.div_nonneg (OrderedField.ofNat_nonneg (d - 1)) (OrderedField.mul_pos h2_pos hd_pos)
  have hsep_nonneg : ∀ n : Nat, (0 : K) ≤ hsepPaired (K := K) d n := by
    intro n; unfold hsepPaired
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte]; exact powK_nonneg hpair_nonneg _
    · simp only [he, ↓reduceIte]
      exact OrderedField.mul_nonneg (OrderedField.div_nonneg (OrderedField.le_of_lt OrderedField.zero_lt_one) h2_pos)
        (powK_nonneg hpair_nonneg _)
  have h1sub : (1 : K) - (1 : K) / OrderedField.ofNat K d =
      OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d := by
    have h1d : (1 : K) = OrderedField.ofNat K d / OrderedField.ofNat K d :=
      (OrderedField.div_self hd_ne).symm
    have hnum : OrderedField.ofNat K d - 1 = OrderedField.ofNat K (d - 1) := by
      calc OrderedField.ofNat K d - 1
          = OrderedField.ofNat K ((d - 1) + 1) - 1 := by
              rw [congrArg (OrderedField.ofNat K) (show d = (d - 1) + 1 by omega)]
        _ = (OrderedField.ofNat K (d - 1) + 1) - 1 := by rw [OrderedField.ofNat_add, OrderedField.ofNat_one]
        _ = OrderedField.ofNat K (d - 1) := OrderedField.add_sub_cancel _ _
    calc (1 : K) - (1 : K) / OrderedField.ofNat K d
        = OrderedField.ofNat K d / OrderedField.ofNat K d - (1 : K) / OrderedField.ofNat K d := by rw [← h1d]
      _ = (OrderedField.ofNat K d - 1) / OrderedField.ofNat K d := (OrderedField.sub_div _ _ _).symm
      _ = OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d := by rw [hnum]
  intro T
  induction T with
  | leaf =>
      unfold CopyTree.leaves hsepPaired
      have h12 : (1 : Nat) / 2 = 0 := rfl
      have h1m : (1 : Nat) % 2 ≠ 0 := by omega
      simp only [h1m, ↓reduceIte, h12, powK_zero, OrderedField.mul_one]
      exact h_leaf
  | node L R ihL ihR =>
      have hprod : h L * h R ≤ hsepPaired d L.leaves * hsepPaired d R.leaves := by
        have h1 := OrderedField.mul_le_mul_of_nonneg_right ihL (h_nonneg R)
        have h2 := OrderedField.mul_le_mul_of_nonneg_left ihR (hsep_nonneg L.leaves)
        exact OrderedField.le_trans h1 h2
      by_cases hLe : L.leaves % 2 = 0
      · have hstep := OrderedField.le_trans (h_even L R (Or.inl hLe)) hprod
        have heq : hsepPaired (K := K) d L.leaves * hsepPaired d R.leaves =
            hsepPaired d (L.leaves + R.leaves) := by
          unfold hsepPaired
          by_cases hRe : R.leaves % 2 = 0
          · have hsum_e : (L.leaves + R.leaves) % 2 = 0 := by omega
            have hdiv : (L.leaves + R.leaves) / 2 = L.leaves / 2 + R.leaves / 2 := by omega
            simp only [hLe, hRe, hsum_e, ↓reduceIte, hdiv, powK_add]
          · have hsum_o : (L.leaves + R.leaves) % 2 ≠ 0 := by omega
            have hdiv : (L.leaves + R.leaves) / 2 = L.leaves / 2 + R.leaves / 2 := by omega
            simp only [hLe, hRe, hsum_o, ↓reduceIte, hdiv, powK_add]
            ac_rfl
        rwa [heq] at hstep
      · by_cases hRe : R.leaves % 2 = 0
        · have hstep := OrderedField.le_trans (h_even L R (Or.inr hRe)) hprod
          have heq : hsepPaired (K := K) d L.leaves * hsepPaired d R.leaves =
              hsepPaired d (L.leaves + R.leaves) := by
            unfold hsepPaired
            have hsum_o : (L.leaves + R.leaves) % 2 ≠ 0 := by omega
            have hdiv : (L.leaves + R.leaves) / 2 = L.leaves / 2 + R.leaves / 2 := by omega
            simp only [hLe, hRe, hsum_o, ↓reduceIte, hdiv, powK_add]
            ac_rfl
          rwa [heq] at hstep
        · have hfactor_nonneg : (0 : K) ≤ OrderedField.ofNat K 2 * ((1 : K) - (1 : K) / OrderedField.ofNat K d) := by
            rw [h1sub]
            exact OrderedField.mul_nonneg (OrderedField.le_of_lt h2_pos)
              (OrderedField.div_nonneg (OrderedField.ofNat_nonneg (d - 1)) hd_pos)
          have hstep := OrderedField.le_trans (h_odd_odd L R hLe hRe)
            (OrderedField.mul_le_mul_of_nonneg_left hprod hfactor_nonneg)
          have heq : OrderedField.ofNat K 2 * ((1 : K) - (1 : K) / OrderedField.ofNat K d) *
              (hsepPaired (K := K) d L.leaves * hsepPaired d R.leaves) =
              hsepPaired d (L.leaves + R.leaves) := by
            unfold hsepPaired
            have hsum_e : (L.leaves + R.leaves) % 2 = 0 := by omega
            have hdiv : (L.leaves + R.leaves) / 2 = L.leaves / 2 + R.leaves / 2 + 1 := by omega
            simp only [hLe, hRe, hsum_e, ↓reduceIte, hdiv, powK_succ, powK_add, h1sub]
            have hscalar : OrderedField.ofNat K 2 * (OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d) *
                ((1 : K) / OrderedField.ofNat K 2 * ((1 : K) / OrderedField.ofNat K 2)) =
                OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
              rw [OrderedField.div_mul_div _ _ _ _ h2_ne h2_ne, OrderedField.one_mul',
                  OrderedField.mul_div_assoc (OrderedField.ofNat K 2),
                  OrderedField.div_mul_div _ _ _ _ hd_ne (OrderedField.mul_ne_zero h2_ne h2_ne),
                  OrderedField.mul_one,
                  OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero hd_ne (OrderedField.mul_ne_zero h2_ne h2_ne))
                    (OrderedField.mul_ne_zero h2_ne hd_ne)]
              ac_rfl
            let P1 := powK (OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d)) (L.leaves / 2)
            let P2 := powK (OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d)) (R.leaves / 2)
            have hrearr : OrderedField.ofNat K 2 * (OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d) *
                ((1 : K) / OrderedField.ofNat K 2 * P1 * ((1 : K) / OrderedField.ofNat K 2 * P2)) =
                (OrderedField.ofNat K 2 * (OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d) *
                  ((1 : K) / OrderedField.ofNat K 2 * ((1 : K) / OrderedField.ofNat K 2))) * (P1 * P2) := by
              ac_rfl
            change OrderedField.ofNat K 2 * (OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d) *
                ((1 : K) / OrderedField.ofNat K 2 * P1 * ((1 : K) / OrderedField.ofNat K 2 * P2)) =
                P1 * P2 * (OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d))
            rw [hrearr, hscalar]
            ac_rfl
          rwa [heq] at hstep

/-- **Strict Odd Copying-Tree Deficit (§31)**:
For every `d ≥ 3` and `r ≥ 1`, the odd-copy deficit
`(1/2) β^r (1 - ((d - 2) / (2 (d - 1)))^r)` is strictly positive. -/
theorem copying_tree_strict_odd_deficit {d : Nat} (hd : 3 ≤ d) {r : Nat} (hr : 1 ≤ r) :
    (0 : K) < ((1 : K) / OrderedField.ofNat K 2) * powK (hsepTwoCopy d) r *
      ((1 : K) - powK (OrderedField.ofNat K (d - 2) /
        (OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 1))) r) := by
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have hdm1_pos : (0 : K) < OrderedField.ofNat K (d - 1) := OrderedField.ofNat_pos (by omega : 0 < d - 1)
  have hhalf_pos : (0 : K) < (1 : K) / OrderedField.ofNat K 2 :=
    OrderedField.div_pos OrderedField.zero_lt_one h2_pos
  have hbeta_pos : (0 : K) < hsepTwoCopy (K := K) d := by
    unfold hsepTwoCopy
    exact OrderedField.div_pos hdm1_pos (OrderedField.mul_pos h2_pos hd_pos)
  have hratio_nonneg : (0 : K) ≤ OrderedField.ofNat K (d - 2) /
      (OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 1)) :=
    OrderedField.div_nonneg (OrderedField.ofNat_nonneg (d - 2)) (OrderedField.mul_pos h2_pos hdm1_pos)
  have hratio_lt1 : OrderedField.ofNat K (d - 2) /
      (OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 1)) < 1 := by
    rw [OrderedField.div_lt_iff (OrderedField.mul_pos h2_pos hdm1_pos), OrderedField.one_mul']
    have hnat : 2 * (d - 1) = (d - 2) + d := by omega
    have hK : OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 1) =
        OrderedField.ofNat K (d - 2) + OrderedField.ofNat K d := by
      rw [← OrderedField.ofNat_mul, hnat, OrderedField.ofNat_add]
    rw [hK]
    have := OrderedField.add_lt_add_left (OrderedField.ofNat K (d - 2)) hd_pos
    rwa [OrderedField.add_zero] at this
  have hpow_lt1 : powK (OrderedField.ofNat K (d - 2) /
      (OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 1))) r < 1 := by
    have h := powK_lt_powK hratio_nonneg hratio_lt1 (by omega : 0 < r)
    rwa [powK_one_base] at h
  exact OrderedField.mul_pos
    (OrderedField.mul_pos hhalf_pos (powK_pos hbeta_pos r))
    (OrderedField.sub_pos.mpr hpow_lt1)

end CopyingTrees

/-! ## Section 33: Two-Replica MacWilliams / Shadow Relaxation Barrier -/

section MacWilliamsShadowBarrier

variable {K : Type} [OrderedField K]

/-- **Bernoulli's Inequality over any `OrderedField K`**:
For every `x : K` with `-1 ≤ x` (i.e. `0 ≤ 1 + x`) and every `j : Nat`,
`1 + j * x ≤ (1 + x)^j`. -/
theorem bernoulli_ineq_orderedField {x : K} (hx : (0 : K) ≤ (1 : K) + x) (j : Nat) :
    (1 : K) + OrderedField.ofNat K j * x ≤ powK ((1 : K) + x) j := by
  induction j with
  | zero =>
      rw [powK_zero, OrderedField.ofNat_zero, OrderedField.zero_mul, OrderedField.add_zero]
      exact OrderedField.le_refl 1
  | succ k ih =>
      rw [powK_succ]
      have hmul := OrderedField.mul_le_mul_of_nonneg_right ih hx
      have hexp : ((1 : K) + OrderedField.ofNat K k * x) * ((1 : K) + x) =
          (1 : K) + OrderedField.ofNat K (k + 1) * x + OrderedField.ofNat K k * (x * x) := by
        rw [OrderedField.ofNat_add, OrderedField.ofNat_one, OrderedField.right_distrib,
            OrderedField.one_mul', OrderedField.left_distrib, OrderedField.right_distrib,
            OrderedField.mul_one, OrderedField.one_mul', OrderedField.mul_assoc]
        ac_rfl
      rw [hexp] at hmul
      have hsq : (0 : K) ≤ OrderedField.ofNat K k * (x * x) :=
        OrderedField.mul_nonneg (OrderedField.ofNat_nonneg k) (OrderedField.sq_nonneg x)
      have hstep : (1 : K) + OrderedField.ofNat K (k + 1) * x ≤
          (1 : K) + OrderedField.ofNat K (k + 1) * x + OrderedField.ofNat K k * (x * x) := by
        have := OrderedField.add_le_add_left ((1 : K) + OrderedField.ofNat K (k + 1) * x) hsq
        rwa [OrderedField.add_zero] at this
      exact OrderedField.le_trans hstep hmul

/-- Exact two-replica MacWilliams/shadow relaxation value (§33):
`t_n(d) = (d - 1)^{n - 1} / ((d - 1)^{n - 1} + (d + 1)^{n - 1})`. -/
def macwilliamsShadowVal (d n : Nat) : K :=
  powK (OrderedField.ofNat K (d - 1)) (n - 1) /
    (powK (OrderedField.ofNat K (d - 1)) (n - 1) +
     powK (OrderedField.ofNat K (d + 1)) (n - 1))

/-- **Positivity & `< 1/2` Bound for `t_n(d)` (§33)**:
For every `d ≥ 2` and `n ≥ 2`, `0 < t_n(d) < 1/2`. -/
theorem macwilliams_shadow_bounds {d n : Nat} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    (0 : K) < macwilliamsShadowVal d n ∧
      macwilliamsShadowVal d n < (1 : K) / OrderedField.ofNat K 2 := by
  have hdm1_pos : (0 : K) < OrderedField.ofNat K (d - 1) := OrderedField.ofNat_pos (by omega : 0 < d - 1)
  have hdp1_pos : (0 : K) < OrderedField.ofNat K (d + 1) := OrderedField.ofNat_pos (by omega : 0 < d + 1)
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have hA_pos : (0 : K) < powK (OrderedField.ofNat K (d - 1)) (n - 1) := powK_pos hdm1_pos _
  have hB_pos : (0 : K) < powK (OrderedField.ofNat K (d + 1)) (n - 1) := powK_pos hdp1_pos _
  have hAB_pos : (0 : K) < powK (OrderedField.ofNat K (d - 1)) (n - 1) +
      powK (OrderedField.ofNat K (d + 1)) (n - 1) := add_pos' hA_pos hB_pos
  constructor
  · exact OrderedField.div_pos hA_pos hAB_pos
  · unfold macwilliamsShadowVal
    rw [OrderedField.div_lt_iff hAB_pos, OrderedField.div_mul_eq_mul_div,
        OrderedField.one_mul', OrderedField.lt_div_iff h2_pos]
    have hlt : OrderedField.ofNat K (d - 1) < OrderedField.ofNat K (d + 1) := by
      have hsplit : d + 1 = (d - 1) + 2 := by omega
      rw [hsplit, OrderedField.ofNat_add]
      have := OrderedField.add_lt_add_left (OrderedField.ofNat K (d - 1)) h2_pos
      rwa [OrderedField.add_zero] at this
    have hpow_lt := powK_lt_powK (OrderedField.le_of_lt hdm1_pos) hlt (by omega : 0 < n - 1)
    have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
      rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
    rw [h2, OrderedField.left_distrib, OrderedField.mul_one]
    exact OrderedField.add_lt_add_left _ hpow_lt

/-- **Two-Replica Shadow Relaxation Exact 4-Copy Separation Identity (§33)**:
For every `d ≥ 3`,
`t_4(d) - β(d)^2 = ((d - 3) (d - 1)^2 (d + 1)) / (4 d^2 (d^2 + 3))`. -/
theorem macwilliams_four_copy_gap_identity {d : Nat} (hd : 3 ≤ d) :
    macwilliamsShadowVal (K := K) d 4 - powK (hsepTwoCopy d) 2 =
      (OrderedField.ofNat K (d - 3) * powK (OrderedField.ofNat K (d - 1)) 2 *
        OrderedField.ofNat K (d + 1)) /
      (OrderedField.ofNat K 4 * powK (OrderedField.ofNat K d) 2 *
        (powK (OrderedField.ofNat K d) 2 + OrderedField.ofNat K 3)) := by
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt h2_pos
  have h4_ne : OrderedField.ofNat K 4 ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 4))
  have hdm1_pos : (0 : K) < OrderedField.ofNat K (d - 1) := OrderedField.ofNat_pos (by omega : 0 < d - 1)
  have hdp1_pos : (0 : K) < OrderedField.ofNat K (d + 1) := OrderedField.ofNat_pos (by omega : 0 < d + 1)
  have hd23_pos : (0 : K) < powK (OrderedField.ofNat K d) 2 + OrderedField.ofNat K 3 :=
    add_pos' (powK_pos hd_pos 2) (OrderedField.ofNat_pos (by omega : 0 < 3))
  have hd23_ne : powK (OrderedField.ofNat K d) 2 + OrderedField.ofNat K 3 ≠ 0 :=
    OrderedField.ne_of_gt hd23_pos
  -- Algebraic identities in Nat lifted to K:
  -- (d-1)^3 + (d+1)^3 = 2 d (d^2 + 3)
  have hsum_cubes : powK (OrderedField.ofNat K (d - 1)) 3 + powK (OrderedField.ofNat K (d + 1)) 3 =
      OrderedField.ofNat K 2 * OrderedField.ofNat K d *
        (powK (OrderedField.ofNat K d) 2 + OrderedField.ofNat K 3) := by
    have hnat : (d - 1) * (d - 1) * (d - 1) + (d + 1) * (d + 1) * (d + 1) =
        2 * d * (d * d + 3) := by
      have hcube_nat : ∀ k : Nat, k * k * k + (k + 2) * (k + 2) * (k + 2) =
          2 * (k + 1) * ((k + 1) * (k + 1) + 3) := by
        intro k
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
        have hc0 : k * (k * 2) = 2 * (k * k) := by ac_rfl
        have hc1 : k * (2 * k) = 2 * (k * k) := by ac_rfl
        rw [hc0, hc1]
        omega
      have h1 : d + 1 = (d - 1) + 2 := by omega
      have h2 : d = (d - 1) + 1 := by omega
      have hc := hcube_nat (d - 1)
      rwa [← h1, ← h2] at hc
    simp only [powK_three, powK_two]
    rw [← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_add, ← OrderedField.ofNat_mul (2 : Nat),
        ← OrderedField.ofNat_mul d d, ← OrderedField.ofNat_add,
        ← OrderedField.ofNat_mul, hnat]
  -- 2 d (d - 1) - (d^2 + 3) = (d - 3) (d + 1)
  have hdiff_quad : OrderedField.ofNat K 2 * OrderedField.ofNat K d * OrderedField.ofNat K (d - 1) -
      (powK (OrderedField.ofNat K d) 2 + OrderedField.ofNat K 3) =
      OrderedField.ofNat K (d - 3) * OrderedField.ofNat K (d + 1) := by
    have hnat : 2 * d * (d - 1) = (d * d + 3) + (d - 3) * (d + 1) := by
      have hq : ∀ k : Nat, 2 * (k + 3) * (k + 2) = ((k + 3) * (k + 3) + 3) + k * (k + 4) := by
        intro k
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
        omega
      have h1 : d = (d - 3) + 3 := by omega
      have h2 : d - 1 = (d - 3) + 2 := by omega
      have h3 : d + 1 = (d - 3) + 4 := by omega
      have hc := hq (d - 3)
      rwa [← h1, ← h2, ← h3] at hc
    rw [powK_two, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul,
        ← OrderedField.ofNat_mul, ← OrderedField.ofNat_add, ← OrderedField.ofNat_mul,
        hnat, OrderedField.ofNat_add, OrderedField.add_comm, OrderedField.add_sub_cancel]
  unfold macwilliamsShadowVal hsepTwoCopy
  have h43 : (4 : Nat) - 1 = 3 := rfl
  rw [h43, hsum_cubes, powK_div (OrderedField.mul_ne_zero h2_ne hd_ne) 2,
      powK_mul_base _ _ 2]
  have h2sq : powK (OrderedField.ofNat K 2) 2 = OrderedField.ofNat K 4 := by
    rw [powK_two, ← OrderedField.ofNat_mul]
  rw [h2sq]
  have hden1 : OrderedField.ofNat K 2 * OrderedField.ofNat K d *
      (powK (OrderedField.ofNat K d) 2 + OrderedField.ofNat K 3) ≠ 0 :=
    OrderedField.mul_ne_zero (OrderedField.mul_ne_zero h2_ne hd_ne) hd23_ne
  have hden2 : OrderedField.ofNat K 4 * powK (OrderedField.ofNat K d) 2 ≠ 0 :=
    OrderedField.mul_ne_zero h4_ne (powK_ne_zero hd_ne 2)
  have hden3 : OrderedField.ofNat K 4 * powK (OrderedField.ofNat K d) 2 *
      (powK (OrderedField.ofNat K d) 2 + OrderedField.ofNat K 3) ≠ 0 :=
    OrderedField.mul_ne_zero hden2 hd23_ne
  rw [OrderedField.div_sub_div _ _ _ _ hden1 hden2,
      OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero hden1 hden2) hden3]
  -- Simplify LHS: both terms have factor (d-1)^2 * (2 d) * (4 d^2 (d^2+3)) / ...
  -- Directly factor (d-1)^2 * (4 d^2) * (2 d (d-1) - (d^2+3))
  have hcube : powK (OrderedField.ofNat K (d - 1)) 3 =
      powK (OrderedField.ofNat K (d - 1)) 2 * OrderedField.ofNat K (d - 1) := rfl
  rw [hcube]
  have hfactor : powK (OrderedField.ofNat K (d - 1)) 2 * OrderedField.ofNat K (d - 1) *
        (OrderedField.ofNat K 4 * powK (OrderedField.ofNat K d) 2) -
      powK (OrderedField.ofNat K (d - 1)) 2 *
        (OrderedField.ofNat K 2 * OrderedField.ofNat K d *
          (powK (OrderedField.ofNat K d) 2 + OrderedField.ofNat K 3)) =
      (OrderedField.ofNat K 2 * OrderedField.ofNat K d * powK (OrderedField.ofNat K (d - 1)) 2) *
        (OrderedField.ofNat K 2 * OrderedField.ofNat K d * OrderedField.ofNat K (d - 1) -
          (powK (OrderedField.ofNat K d) 2 + OrderedField.ofNat K 3)) := by
    have h4eq : OrderedField.ofNat K 4 * powK (OrderedField.ofNat K d) 2 =
        (OrderedField.ofNat K 2 * OrderedField.ofNat K d) *
        (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
      rw [← h2sq, powK_two, powK_two]; ac_rfl
    rw [h4eq, OrderedField.mul_sub]
    congr 1 <;> ac_rfl
  rw [hfactor, hdiff_quad]
  ac_rfl

/-- **Strict 4-Copy Separation for Every `d ≥ 4` (§33)**:
For every `d ≥ 4`, the two-replica MacWilliams/shadow relaxation strictly exceeds
the true 4-copy paired value: `β(d)^2 < t_4(d)`, whereas at `d = 3` equality holds. -/
theorem macwilliams_four_copy_strict_separation {d : Nat} (hd : 4 ≤ d) :
    powK (hsepTwoCopy (K := K) d) 2 < macwilliamsShadowVal d 4 := by
  rw [← OrderedField.sub_pos, macwilliams_four_copy_gap_identity (by omega : 3 ≤ d)]
  have hdm3_pos : (0 : K) < OrderedField.ofNat K (d - 3) := OrderedField.ofNat_pos (by omega : 0 < d - 3)
  have hdm1_pos : (0 : K) < OrderedField.ofNat K (d - 1) := OrderedField.ofNat_pos (by omega : 0 < d - 1)
  have hdp1_pos : (0 : K) < OrderedField.ofNat K (d + 1) := OrderedField.ofNat_pos (by omega : 0 < d + 1)
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  have h4_pos : (0 : K) < OrderedField.ofNat K 4 := OrderedField.ofNat_pos (by omega : 0 < 4)
  have hd23_pos : (0 : K) < powK (OrderedField.ofNat K d) 2 + OrderedField.ofNat K 3 :=
    add_pos' (powK_pos hd_pos 2) (OrderedField.ofNat_pos (by omega : 0 < 3))
  exact OrderedField.div_pos
    (OrderedField.mul_pos (OrderedField.mul_pos hdm3_pos (powK_pos hdm1_pos 2)) hdp1_pos)
    (OrderedField.mul_pos (OrderedField.mul_pos h4_pos (powK_pos hd_pos 2)) hd23_pos)

/-- Exact equality `t_4(3) = β(3)^2` at `d = 3` (§33). -/
theorem macwilliams_four_copy_tight_at_d3 :
    macwilliamsShadowVal (K := K) 3 4 = powK (hsepTwoCopy 3) 2 := by
  have h := macwilliams_four_copy_gap_identity (K := K) (d := 3) (by omega)
  have h33 : (3 : Nat) - 3 = 0 := rfl
  rw [h33, OrderedField.ofNat_zero, OrderedField.zero_mul, OrderedField.zero_mul,
      OrderedField.zero_div] at h
  have h1 := congrArg (· + powK (hsepTwoCopy (K := K) 3) 2) h
  rwa [OrderedField.sub_add_cancel, OrderedField.zero_add'] at h1

end MacWilliamsShadowBarrier

/-! ## Sections 34–36: Copied-Pair Removal, Pendant Deletion & Weighted Cycles -/

section RemovalPendantAndWeightedCycles

variable {K : Type} [OrderedField K]

/-- **Approximate Copied-Pair Removal Amplification Bound (§34)**:
For `0 ≤ s < 1` (representing `s = √ε` for an approximate copied-pair overlap `1 - ε`),
`β * m ≤ ((1 + s) / (1 - s)) * β * m` whenever `0 ≤ β` and `0 ≤ m`, with exact equality
at `s = 0`. -/
theorem approx_copied_pair_amplification {s β m : K}
    (hs0 : (0 : K) ≤ s) (hs1 : s < 1) (hβ : (0 : K) ≤ β) (hm : (0 : K) ≤ m) :
    β * m ≤ ((1 : K) + s) / ((1 : K) - s) * (β * m) := by
  have hden_pos : (0 : K) < (1 : K) - s := OrderedField.sub_pos.mpr hs1
  have hge1 : (1 : K) ≤ ((1 : K) + s) / ((1 : K) - s) := by
    rw [OrderedField.le_div_iff hden_pos, OrderedField.one_mul']
    have h1 : (1 : K) - s ≤ 1 := by
      rw [← OrderedField.sub_nonneg]
      have hrew : (1 : K) - ((1 : K) - s) = s := by
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.neg_add, OrderedField.neg_neg, ← OrderedField.add_assoc,
            OrderedField.add_neg_cancel', OrderedField.zero_add']
      rwa [hrew]
    have h2 : (1 : K) ≤ (1 : K) + s := by
      have := OrderedField.add_le_add_left (1 : K) hs0
      rwa [OrderedField.add_zero] at this
    exact OrderedField.le_trans h1 h2
  have hmul := OrderedField.mul_le_mul_of_nonneg_right hge1 (OrderedField.mul_nonneg hβ hm)
  rwa [OrderedField.one_mul'] at hmul

/-- **Exact Pendant-Deletion Algebraic Identities (§35)**:
For every `d ≥ 2`, with `β = (d - 1) / (2 d)` and `s = -1 / (d - 1)`:
1. `β * d * s = -1 / 2`,
2. `β^2 * s * (1 - s) = -1 / (4 d)`,
3. `β^2 * (1 - s)^2 = 1 / 4`. -/
theorem pendant_deletion_identities {d : Nat} (hd : 2 ≤ d) :
    let β := hsepTwoCopy (K := K) d
    let s := -((1 : K) / OrderedField.ofNat K (d - 1))
    β * OrderedField.ofNat K d * s = -((1 : K) / OrderedField.ofNat K 2) ∧
    (β * β) * s * ((1 : K) - s) = -((1 : K) / (OrderedField.ofNat K 4 * OrderedField.ofNat K d)) ∧
    (β * β) * (((1 : K) - s) * ((1 : K) - s)) = (1 : K) / OrderedField.ofNat K 4 := by
  intro β s
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < d))
  have hdm1_ne : OrderedField.ofNat K (d - 1) ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < d - 1))
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 2))
  have h4_ne : OrderedField.ofNat K 4 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega : 0 < 4))
  have h22 : OrderedField.ofNat K 2 * OrderedField.ofNat K 2 = OrderedField.ofNat K 4 := by
    rw [← OrderedField.ofNat_mul]
  have h1sub_s : (1 : K) - s = OrderedField.ofNat K d / OrderedField.ofNat K (d - 1) := by
    dsimp only [s]
    rw [OrderedField.sub_eq_add_neg, OrderedField.neg_neg]
    have h1 : (1 : K) = OrderedField.ofNat K (d - 1) / OrderedField.ofNat K (d - 1) :=
      (OrderedField.div_self hdm1_ne).symm
    have hnum : OrderedField.ofNat K (d - 1) + 1 = OrderedField.ofNat K d := by
      rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      exact congrArg (OrderedField.ofNat K) (by omega)
    calc (1 : K) + (1 : K) / OrderedField.ofNat K (d - 1)
        = OrderedField.ofNat K (d - 1) / OrderedField.ofNat K (d - 1) +
          (1 : K) / OrderedField.ofNat K (d - 1) := by rw [← h1]
      _ = (OrderedField.ofNat K (d - 1) + 1) / OrderedField.ofNat K (d - 1) :=
          (OrderedField.add_div _ _ _).symm
      _ = OrderedField.ofNat K d / OrderedField.ofNat K (d - 1) := by rw [hnum]
  have hβ_1subs : β * ((1 : K) - s) = (1 : K) / OrderedField.ofNat K 2 := by
    rw [h1sub_s]
    dsimp only [β, hsepTwoCopy]
    rw [OrderedField.div_mul_div _ _ _ _ (OrderedField.mul_ne_zero h2_ne hd_ne) hdm1_ne,
        OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero h2_ne hd_ne) hdm1_ne) h2_ne,
        OrderedField.one_mul']
    ac_rfl
  have hβ_s : β * s = -((1 : K) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d)) := by
    dsimp only [β, hsepTwoCopy, s]
    rw [OrderedField.mul_neg]
    congr 1
    rw [OrderedField.div_mul_div _ _ _ _ (OrderedField.mul_ne_zero h2_ne hd_ne) hdm1_ne,
        OrderedField.mul_one,
        OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero h2_ne hd_ne) hdm1_ne)
          (OrderedField.mul_ne_zero h2_ne hd_ne),
        OrderedField.one_mul']
    ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · -- β * d * s = -1/2
    have hre : β * OrderedField.ofNat K d * s = (β * s) * OrderedField.ofNat K d := by ac_rfl
    rw [hre, hβ_s, OrderedField.neg_mul]
    congr 1
    rw [OrderedField.div_mul_eq_mul_div, OrderedField.one_mul',
        OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero h2_ne hd_ne) h2_ne,
        OrderedField.one_mul']
    ac_rfl
  · -- β^2 * s * (1 - s) = -1 / (4 d)
    have hre : β * β * s * ((1 : K) - s) = (β * s) * (β * ((1 : K) - s)) := by ac_rfl
    rw [hre, hβ_s, hβ_1subs, OrderedField.neg_mul]
    congr 1
    rw [OrderedField.div_mul_div _ _ _ _ (OrderedField.mul_ne_zero h2_ne hd_ne) h2_ne,
        OrderedField.one_mul',
        OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero h2_ne hd_ne) h2_ne)
          (OrderedField.mul_ne_zero h4_ne hd_ne),
        OrderedField.one_mul', OrderedField.one_mul', ← h22]
    ac_rfl
  · -- β^2 * (1 - s)^2 = 1 / 4
    have hre : β * β * (((1 : K) - s) * ((1 : K) - s)) = (β * ((1 : K) - s)) * (β * ((1 : K) - s)) := by ac_rfl
    rw [hre, hβ_1subs, OrderedField.div_mul_div _ _ _ _ h2_ne h2_ne, OrderedField.one_mul', h22]

/-- **Uniform Pendant-Deletion Deficit Ratio (§35)**:
For every `d ≥ 3`, `1/2 < d / (2 (d - 1)) < 1`. -/
theorem pendant_uniform_deficit_bounds {d : Nat} (hd : 3 ≤ d) :
    (1 : K) / OrderedField.ofNat K 2 <
      OrderedField.ofNat K d / (OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 1)) ∧
    OrderedField.ofNat K d / (OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 1)) < 1 := by
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have hdm1_pos : (0 : K) < OrderedField.ofNat K (d - 1) := OrderedField.ofNat_pos (by omega : 0 < d - 1)
  have hden_pos : (0 : K) < OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 1) :=
    OrderedField.mul_pos h2_pos hdm1_pos
  constructor
  · rw [OrderedField.lt_div_iff hden_pos, OrderedField.div_mul_eq_mul_div, OrderedField.one_mul',
        OrderedField.mul_comm (OrderedField.ofNat K 2),
        OrderedField.mul_div_cancel (OrderedField.ne_of_gt h2_pos)]
    have hd_eq : OrderedField.ofNat K d = OrderedField.ofNat K (d - 1) + 1 := by
      calc OrderedField.ofNat K d
          = OrderedField.ofNat K ((d - 1) + 1) := congrArg (OrderedField.ofNat K) (by omega)
        _ = OrderedField.ofNat K (d - 1) + 1 := by rw [OrderedField.ofNat_add, OrderedField.ofNat_one]
    rw [hd_eq]
    have := OrderedField.add_lt_add_left (OrderedField.ofNat K (d - 1)) (OrderedField.zero_lt_one (K := K))
    rwa [OrderedField.add_zero] at this
  · rw [OrderedField.div_lt_iff hden_pos, OrderedField.one_mul']
    have hK : OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 1) =
        OrderedField.ofNat K d + OrderedField.ofNat K (d - 2) := by
      rw [← OrderedField.ofNat_mul, ← OrderedField.ofNat_add]
      exact congrArg (OrderedField.ofNat K) (by omega)
    rw [hK]
    have := OrderedField.add_lt_add_left (OrderedField.ofNat K d)
      (OrderedField.ofNat_pos (K := K) (by omega : 0 < d - 2))
    rwa [OrderedField.add_zero] at this

/-- **Weighted-Cycle Single-Tester Bound (§36)**:
For every `d ≥ 2`, every `m ≥ 2`, and `s : K` with `0 ≤ s` and `s^2 = 1 / d`
(representing `s = 1 / √d`),
`1 + (1 - 2/d)^m + 2 (d - 2) s^m ≤ (2 - 2/d)^2 ≤ (2 - 2/d)^m`. -/
theorem weighted_cycle_single_tester_bound {d m : Nat} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {s : K} (hs_nonneg : (0 : K) ≤ s) (hs_sq : s * s = (1 : K) / OrderedField.ofNat K d) :
    (1 : K) + powK ((1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K d) m +
      OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 2) * powK s m ≤
      powK (OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K d) 2 ∧
    powK (OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K d) 2 ≤
      powK (OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K d) m := by
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega : 0 < d)
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega : 0 < 2)
  have h2d_le1 : OrderedField.ofNat K 2 / OrderedField.ofNat K d ≤ 1 := by
    rw [OrderedField.div_le_iff hd_pos, OrderedField.one_mul']
    have hK : OrderedField.ofNat K d = OrderedField.ofNat K 2 + OrderedField.ofNat K (d - 2) := by
      rw [← OrderedField.ofNat_add]; exact congrArg (OrderedField.ofNat K) (by omega)
    rw [hK]
    have := OrderedField.add_le_add_left (OrderedField.ofNat K 2) (OrderedField.ofNat_nonneg (K := K) (d - 2))
    rwa [OrderedField.add_zero] at this
  have h12d_nonneg : (0 : K) ≤ (1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K d :=
    OrderedField.sub_nonneg.mpr h2d_le1
  have h12d_le1 : (1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K d ≤ 1 := by
    rw [← OrderedField.sub_nonneg]
    have hrew : (1 : K) - ((1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K d) =
        OrderedField.ofNat K 2 / OrderedField.ofNat K d := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.neg_add, OrderedField.neg_neg, ← OrderedField.add_assoc,
          OrderedField.add_neg_cancel', OrderedField.zero_add']
    rw [hrew]
    exact OrderedField.div_nonneg (OrderedField.le_of_lt h2_pos) hd_pos
  have hs_le1 : s ≤ 1 := by
    refine Classical.byContradiction fun hnot => ?_
    have hgt : (1 : K) < s := OrderedField.lt_of_not_le hnot
    have hsq1 : (1 : K) < s * s := by
      have h1 := OrderedField.mul_lt_mul_of_pos_right hgt (OrderedField.lt_trans OrderedField.zero_lt_one hgt)
      rw [OrderedField.one_mul'] at h1
      exact OrderedField.lt_trans hgt h1
    rw [hs_sq] at hsq1
    have hinv_le1 : (1 : K) / OrderedField.ofNat K d ≤ 1 := by
      rw [OrderedField.div_le_iff hd_pos, OrderedField.one_mul']
      have hK : OrderedField.ofNat K d = (1 : K) + OrderedField.ofNat K (d - 1) := by
        rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
        exact congrArg (OrderedField.ofNat K) (by omega)
      rw [hK]
      have := OrderedField.add_le_add_left (1 : K) (OrderedField.ofNat_nonneg (K := K) (d - 1))
      rwa [OrderedField.add_zero] at this
    exact OrderedField.not_le_of_lt hsq1 hinv_le1
  have h2sub_ge1 : (1 : K) ≤ OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K d := by
    have hsplit : OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K d =
        (1 : K) + ((1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K d) := by
      have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
        rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      calc OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K d
          = ((1 : K) + 1) + -(OrderedField.ofNat K 2 / OrderedField.ofNat K d) := by
              rw [OrderedField.sub_eq_add_neg]; congr 1
        _ = (1 : K) + ((1 : K) + -(OrderedField.ofNat K 2 / OrderedField.ofNat K d)) := OrderedField.add_assoc _ _ _
        _ = (1 : K) + ((1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K d) := by
              rw [OrderedField.sub_eq_add_neg]
    rw [hsplit]
    have := OrderedField.add_le_add_left (1 : K) h12d_nonneg
    rwa [OrderedField.add_zero] at this
  constructor
  · -- Part 1: 1 + (1-2/d)^m + 2(d-2)s^m ≤ 1 + (1-2/d)^2 + 2(d-2)/d = (2-2/d)^2
    have hterm1 := powK_antitone_unit h12d_nonneg h12d_le1 hm
    have hterm2 : OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 2) * powK s m ≤
        OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 2) * ((1 : K) / OrderedField.ofNat K d) := by
      have hsm := powK_antitone_unit hs_nonneg hs_le1 hm
      rw [powK_two, hs_sq] at hsm
      exact OrderedField.mul_le_mul_of_nonneg_left hsm
        (OrderedField.mul_nonneg (OrderedField.le_of_lt h2_pos) (OrderedField.ofNat_nonneg (d - 2)))
    have hcomb := OrderedField.add_le_add (OrderedField.add_le_add_left (1 : K) hterm1) hterm2
    -- Exact identity: 1 + (1-2/d)^2 + 2(d-2)/d = (2-2/d)^2
    have hbase : (1 : K) + powK ((1 : K) - OrderedField.ofNat K 2 / OrderedField.ofNat K d) 2 +
        OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 2) * ((1 : K) / OrderedField.ofNat K d) =
        powK (OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K d) 2 := by
      have hdm2 : OrderedField.ofNat K (d - 2) = OrderedField.ofNat K d - OrderedField.ofNat K 2 := by
        have hK : OrderedField.ofNat K d = OrderedField.ofNat K (d - 2) + OrderedField.ofNat K 2 := by
          rw [← OrderedField.ofNat_add]; exact congrArg (OrderedField.ofNat K) (by omega)
        rw [hK, OrderedField.add_sub_cancel]
      have hterm2_eq : OrderedField.ofNat K 2 * OrderedField.ofNat K (d - 2) * ((1 : K) / OrderedField.ofNat K d) =
          OrderedField.ofNat K 2 - OrderedField.ofNat K 4 / OrderedField.ofNat K d := by
        rw [hdm2, OrderedField.mul_sub, OrderedField.sub_mul,
            OrderedField.mul_assoc, OrderedField.mul_div_assoc (OrderedField.ofNat K d),
            OrderedField.mul_one, OrderedField.div_self hd_ne, OrderedField.mul_one,
            OrderedField.mul_div_assoc, OrderedField.mul_one]
        have h22 : OrderedField.ofNat K 2 * OrderedField.ofNat K 2 = OrderedField.ofNat K 4 := by
          rw [← OrderedField.ofNat_mul]
        rw [h22]
      rw [hterm2_eq, powK_two, powK_two]
      have h4d : OrderedField.ofNat K 4 / OrderedField.ofNat K d =
          OrderedField.ofNat K 2 / OrderedField.ofNat K d + OrderedField.ofNat K 2 / OrderedField.ofNat K d := by
        rw [← OrderedField.add_div, ← OrderedField.ofNat_add]
      rw [h4d]
      generalize OrderedField.ofNat K 2 / OrderedField.ofNat K d = q
      have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
        rw [← OrderedField.ofNat_one, ← OrderedField.ofNat_add]
      rw [h2]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
          OrderedField.neg_add, OrderedField.neg_neg, OrderedField.mul_neg, OrderedField.neg_mul,
          OrderedField.one_mul', OrderedField.mul_one]
      ac_rfl
    rwa [hbase] at hcomb
  · -- Part 2: (2 - 2/d)^2 ≤ (2 - 2/d)^m for m ≥ 2 since 2 - 2/d ≥ 1
    exact powK_monotone_ge_one h2sub_ge1 hm

end RemovalPendantAndWeightedCycles

end WHTensorNorm
