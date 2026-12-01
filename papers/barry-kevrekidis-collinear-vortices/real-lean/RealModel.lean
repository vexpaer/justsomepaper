import Mathlib

/-! Actual real-valued finite point-vortex model. This module deliberately separates
unconditional algebraic statements from the missing global analytic argument. -/
namespace BarryKevrekidis.RealModel

open BigOperators

noncomputable section

/-- The alternating charge product is (-1)^(i+j), equivalent to (-1)^(j-i). -/
def pairTerm {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (-1 : ℝ) ^ (i.val + j.val) / (x j - x i)

/-- The diagonal term vanishes by Lean's convention for division by zero.
On the strict ordered chamber all off-diagonal denominators are nonzero. -/
def force {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, pairTerm x i j

def Equilibrium {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i = force x i

def ReflectionSymmetric {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, x i = -x i.rev

/-- Exact target, not an asserted theorem. -/
def Conjecture45 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x : Fin n → ℝ, Equilibrium x ∧ ReflectionSymmetric x

/-- Stronger target proved in the manuscript. -/
def UniqueEquilibria : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃! x : Fin n → ℝ, Equilibrium x

theorem pairTerm_self {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    pairTerm x i i = 0 := by
  simp [pairTerm]

theorem pairTerm_swap {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    pairTerm x i j = -pairTerm x j i := by
  unfold pairTerm
  rw [Nat.add_comm i.val j.val]
  rw [show x j - x i = -(x i - x j) by ring, div_neg]

/-- Internal forces cancel exactly, for arbitrary finite dimension. -/
theorem sum_force_zero {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, force x i = 0 := by
  have h : (∑ i, force x i) = -(∑ i, force x i) := by
    unfold force
    calc
      (∑ i, ∑ j, pairTerm x i j) = ∑ j, ∑ i, pairTerm x i j :=
        Finset.sum_comm
      _ = -(∑ j, ∑ i, pairTerm x j i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        exact pairTerm_swap x i j
  linarith

theorem equilibrium_centered {n : ℕ} {x : Fin n → ℝ}
    (hx : Equilibrium x) : ∑ i, x i = 0 := by
  calc
    (∑ i, x i) = ∑ i, force x i := Finset.sum_congr rfl (fun i _ => hx.2 i)
    _ = 0 := sum_force_zero x

/-- The actual force monotonicity inequality is the missing analytic bridge.
It is an explicit hypothesis, not an axiom or a claimed result. -/
def ForceAntimonotone (n : ℕ) : Prop :=
  ∀ x y : Fin n → ℝ, StrictMono x → StrictMono y →
    (∑ i, (x i - y i) * (force x i - force y i)) ≤ 0

/-- Once the physical force inequality is proved, uniqueness follows directly. -/
theorem equilibrium_unique_of_antimonotone {n : ℕ}
    (h : ForceAntimonotone n) {x y : Fin n → ℝ}
    (hx : Equilibrium x) (hy : Equilibrium y) : x = y := by
  have hh := h x y hx.1 hy.1
  simp_rw [← hx.2, ← hy.2, ← pow_two] at hh
  funext i
  have hi : (x i - y i)^2 ≤ ∑ j, (x j - y j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)
  have hzero : (x i - y i)^2 ≤ 0 := le_trans hi hh
  nlinarith [sq_nonneg (x i - y i)]

/-- Explicit two-vortex equations in ordered coordinates. -/
def Dipole (x : ℝ × ℝ) : Prop :=
  x.1 < x.2 ∧ x.1 = -1 / (x.2 - x.1) ∧ x.2 = 1 / (x.2 - x.1)

theorem dipole_existsUnique : ∃! x : ℝ × ℝ, Dipole x := by
  let a : ℝ := Real.sqrt (1 / 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have ha2 : a ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hd : a - -a ≠ 0 := by linarith
  refine ⟨(-a, a), ⟨by dsimp; linarith, ?_, ?_⟩, ?_⟩
  · change -a = -1 / (a - -a)
    field_simp [hd] <;> nlinarith
  · change a = 1 / (a - -a)
    field_simp [hd] <;> nlinarith
  · rintro ⟨u, v⟩ ⟨huv, hu, hv⟩
    change u < v at huv
    change u = -1 / (v - u) at hu
    change v = 1 / (v - u) at hv
    have hneg : u = -v := by
      calc
        u = -1 / (v - u) := hu
        _ = -(1 / (v - u)) := by ring
        _ = -v := congrArg Neg.neg hv.symm
    have hpos : 0 < v := by linarith
    have hn : v - u ≠ 0 := by linarith
    have hmul : v * (v - u) = 1 := (eq_div_iff hn).mp hv
    have hv2 : v ^ 2 = 1 / 2 := by rw [hneg] at hmul; nlinarith
    have heq : v = a := by
      have hz : (v - a) * (v + a) = 0 := by nlinarith
      rcases mul_eq_zero.mp hz with h1 | h2
      · linarith
      · linarith
    exact Prod.ext (by linarith) heq

end
end BarryKevrekidis.RealModel
