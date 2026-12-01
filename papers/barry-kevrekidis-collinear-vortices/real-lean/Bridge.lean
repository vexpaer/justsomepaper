import Energy
import Hinge

namespace BarryKevrekidis

open BigOperators

set_option maxHeartbeats 3000000

namespace Cuts

theorem rowScore_ofFn {α : Type*} {n : ℕ} (h : α → α → ℝ) (a : α)
    (x : Fin n → α) :
    rowScore h a (List.ofFn x) = ∑ i, (-1:ℝ)^i.val * h a (x i) := by
  induction n with
  | zero => simp [rowScore]
  | succ n ih =>
    rw [List.ofFn_succ, rowScore, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg_one, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]

def upperKernel {α : Type*} {n : ℕ} (h : α → α → ℝ) (x : Fin n → α)
    (i j : Fin n) : ℝ :=
  if i < j then (-1:ℝ)^(i.val+j.val+1)*h (x i) (x j) else 0

theorem score_ofFn {α : Type*} {n : ℕ} (h : α → α → ℝ) (x : Fin n → α) :
    score h (List.ofFn x) = ∑ i, ∑ j, upperKernel h x i j := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [List.ofFn_succ, score, rowScore_ofFn, ih, Fin.sum_univ_succ]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp only [upperKernel, Fin.lt_irrefl, if_false, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [show (0 : Fin (n+1)) < j.succ by change 0 < j.val+1; omega, if_true, Fin.val_zero, Fin.val_succ, zero_add]
      rw [show j.val+1+1 = j.val+2 by omega, pow_add]
      norm_num
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Fin.sum_univ_succ]
      simp only [upperKernel, Fin.not_lt_zero, if_false, zero_add, Fin.succ_lt_succ_iff,
        Fin.val_succ]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hij : i < j
      · simp only [hij, if_true]
        rw [show i.val+1+(j.val+1)+1 = i.val+j.val+1+2 by omega, pow_add]
        norm_num [pow_add, pow_succ]
      · simp [hij]

end Cuts

namespace Boundary

/-- The row grouping has exactly the opposite sign of the nearest-neighbor-positive score. -/
theorem row_eq_neg_rowScore {α : Type*} (k : ℕ) (h : α → α → ℝ) (a : α)
    (y : ℕ → α) :
    row k (fun t => h a (y t)) =
      -Cuts.rowScore h a (List.ofFn (fun i : Fin k => y i.val)) := by
  induction k using Nat.strong_induction_on generalizing y with
  | ind k ih =>
    cases k with
    | zero => simp [row, Cuts.rowScore]
    | succ k =>
      cases k with
      | zero => simp [row, List.ofFn_succ, Cuts.rowScore]
      | succ k =>
        rw [row, List.ofFn_succ, List.ofFn_succ, Cuts.rowScore, Cuts.rowScore]
        have hh := ih k (by omega) (fun t => y (t+2))
        simp only [Fin.val_zero, Fin.val_succ] at *
        rw [hh]
        have he : (fun i : Fin k => y (i.val+1+1)) = (fun i => y (i.val+2)) := by
          funext i
          congr 1 <;> omega
        rw [he]
        ring

noncomputable def potentialN (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, row (N-1-j) (fun t => Real.log (x (j+1+t)-x j))

theorem potentialN_eq_score (N : ℕ) (x : ℕ → ℝ) :
    potentialN N x = -Cuts.score (fun a b => Real.log (b-a))
      (List.ofFn (fun i : Fin N => x i.val)) := by
  induction N generalizing x with
  | zero => simp [potentialN, Cuts.score]
  | succ N ih =>
    unfold potentialN
    rw [Finset.sum_range_succ', List.ofFn_succ, Cuts.score]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Fin.val_zero, Fin.val_succ, zero_add]
    rw [row_eq_neg_rowScore N (fun a b => Real.log (b-a)) (x 0) (fun t => x (1+t))]
    have htail : (∑ j ∈ Finset.range N,
        row (N-(j+1)) (fun t => Real.log (x (j+1+1+t)-x (j+1)))) =
        potentialN N (fun t => x (t+1)) := by
      unfold potentialN
      apply Finset.sum_congr rfl
      intro j hj
      have he : N-(j+1) = N-1-j := by omega
      rw [he]
      congr 1
      funext t
      have ht : j+1+1+t = j+1+t+1 := by omega
      rw [ht]
    rw [htail, ih]
    have hf : (fun i : Fin N => x (1+i.val)) = (fun i => x (i.val+1)) := by
      funext i
      rw [Nat.add_comm]
    rw [hf]
    ring

theorem logPotential_eq_score (n : ℕ) (x : ℕ → ℝ) :
    logPotential n x = -Cuts.score (fun a b => Real.log (b-a))
      (List.ofFn (fun i : Fin (n+2) => x i.val)) := by
  rw [← potentialN_eq_score]
  unfold logPotential potentialN
  conv_rhs => rw [show n+2 = (n+1)+1 by omega, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, row, add_zero, logRow]

end Boundary

namespace RealModel

theorem pairEnergy_swap {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    pairEnergy x i j = pairEnergy x j i := by
  unfold pairEnergy
  rw [Nat.add_comm i.val j.val, show x j-x i= -(x i-x j) by ring, Real.log_neg_eq_log]

theorem pairEnergy_self {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    pairEnergy x i i = 0 := by simp [pairEnergy]

theorem pairEnergy_double_upper {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, ∑ j, pairEnergy x i j) =
      2 * (∑ i, ∑ j, if i < j then pairEnergy x i j else 0) := by
  have hp (i j : Fin n) :
      pairEnergy x i j = (if i < j then pairEnergy x i j else 0) +
        (if j < i then pairEnergy x j i else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · subst j
      simp [pairEnergy_self]
    · simp [h, not_lt_of_ge h.le, pairEnergy_swap x i j]
  have hsplit : (∑ i, ∑ j, pairEnergy x i j) =
      (∑ i, ∑ j, if i < j then pairEnergy x i j else 0) +
      (∑ i, ∑ j, if j < i then pairEnergy x j i else 0) := by
    calc
      _ = ∑ i, ∑ j, ((if i < j then pairEnergy x i j else 0) +
          (if j < i then pairEnergy x j i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hp i j
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hswap : (∑ i, ∑ j, if j < i then pairEnergy x j i else 0) =
      ∑ i, ∑ j, if i < j then pairEnergy x i j else 0 := Finset.sum_comm
  rw [hsplit, hswap]
  ring

theorem energy_eq_score {n : ℕ} (x : Fin n → ℝ) :
    energy x = -Cuts.score (fun a b => Real.log (b-a)) (List.ofFn x) +
      (1/2:ℝ)*(∑ i, (x i)^2) := by
  unfold energy
  rw [pairEnergy_double_upper, Cuts.score_ofFn]
  have h : (∑ i, ∑ j, if i < j then pairEnergy x i j else 0) =
      -(∑ i, ∑ j, Cuts.upperKernel (fun a b => Real.log (b-a)) x i j) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i < j <;> simp [hij, pairEnergy, Cuts.upperKernel, pow_succ]
  rw [h]
  ring

/-- Extend finite coordinates by zero outside their index range. -/
def extend {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then x ⟨i,hi⟩ else 0

theorem extend_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    extend x i.val = x i := by simp [extend, i.isLt]

theorem energy_eq_row (n : ℕ) (x : Fin (n+2) → ℝ) :
    energy x = Boundary.logPotential n (extend x) + (1/2:ℝ)*(∑ i, (x i)^2) := by
  rw [energy_eq_score, Boundary.logPotential_eq_score]
  have h : (fun i : Fin (n+2) => extend x i.val) = x := funext (extend_apply x)
  rw [h]

/-- The verified boundary estimate now applies to the actual energy. -/
theorem energy_gap_lower (n : ℕ) (x : Fin (n+2) → ℝ) (hx : StrictMono x)
    (B : ℝ) (hB : 0 ≤ B)
    (hD : Real.log (extend x (n+1)-extend x 0) ≤ B)
    (i : ℕ) (hi : i ≤ n) :
    -Boundary.logGap (extend x) i - (n:ℝ)*B + (1/2:ℝ)*(∑ j, (x j)^2) ≤ energy x := by
  rw [energy_eq_row]
  apply add_le_add_left
  apply Boundary.logPotential_gap_lower n (extend x) B hB _ hD i hi
  intro a b hab hb
  have ha' : a < n+2 := by omega
  have hb' : b < n+2 := by omega
  simp only [extend, dif_pos ha', dif_pos hb']
  exact hx (show (⟨a,ha'⟩ : Fin (n+2)) < ⟨b,hb'⟩ from hab)

end RealModel
end BarryKevrekidis
