import Mathlib
import TwoSidedResolventWitness

/-!
# Quantitative Single-Bit Coherence Obstruction at the Four-Copy Rank-Five Bell Endpoint

Unconditional Lean 4 + Mathlib formalization of
`papers/isotropic-zero-error-schmidt/rank-five-single-bit-coherence/paper.tex`
(aligned with `main` commit `46139ada01c5810da30b03f7e041d35f252a3f69`).

Module 1 (`SingleBitCoherenceCore`): definitions and Eq. (1) diagonal rank-5 projector bound
`Ψ(P_I) ≤ 22` from `A₁ ≤ 36`, `A₃ ≥ 4`, `A₄ ≥ 1`.

Note: The unrestricted four-copy rank-five endpoint (`PC-91399` / `#13865`) remains open and is
not claimed here.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SingleBitCoherence

/-! ## Section 0: Definitions -/

/-- Number of `X` or `Y` factors (flip count) in a 4-qubit Pauli word `w : W4`. -/
def flipCount (w : W4) : ℕ :=
  (Finset.univ.filter (fun k : Fin 4 => w k = 1 ∨ w k = 2)).card

/-- Hamming distance between two 4-bit strings `x, y : Q4`. -/
def hammingDist (x y : Q4) : ℕ :=
  (Finset.univ.filter (fun k : Fin 4 => x k ≠ y k)).card

/-- Pauli sector energy restricted to weight `k` and flip count `j`:
`A_{k,j}(L) = ∑_{wt(W)=k, flip(W)=j} |Tr(W L)|²`. -/
def A_sec_flip (k j : ℕ) (L : M4) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = k ∧ flipCount w = j),
    ‖(pauli4 w * L).trace‖ ^ 2

/-- Unordered-pair Hamming-distance-`j` squared coherence:
`E_j(P) = (1/2) ∑_{x, y : d_H(x,y) = j} |P_{x,y}|²`. -/
def E_ham (j : ℕ) (P : M4) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Q4, ∑ y ∈ Finset.univ.filter (fun y : Q4 => hammingDist x y = j),
    ‖P x y‖ ^ 2

/-- Transverse one-body Pauli energy `B(P) = A_{1,1}(P)`. -/
def B_trans (P : M4) : ℝ := A_sec_flip 1 1 P

/-- Signed Pauli profile `Ψ(P) = A₁(P) - A₃(P) - 10 A₄(P)`. -/
def Psi_sbc (P : M4) : ℝ := A_sec 1 P - A_sec 3 P - 10 * A_sec 4 P

/-- Nonnegative remainder `R(P) = A_{3,1} + A_{3,2} + 10(A_{4,1} + A_{4,2}) + 9 A_{4,3} + 320 E₄`. -/
def Rem_sbc (P : M4) : ℝ :=
  A_sec_flip 3 1 P + A_sec_flip 3 2 P +
  10 * (A_sec_flip 4 1 P + A_sec_flip 4 2 P) +
  9 * A_sec_flip 4 3 P + 320 * E_ham 4 P

/-- Bell weight probability `p_k(X) = A_k(X) / 16`. -/
def p_bell (k : ℕ) (X : M4) : ℝ := A_sec k X / 16

/-- Target expectation `g(F) = 80 (4 F³ (1-F) - 4 F (1-F)³ - 10 (1-F)⁴)`. -/
def g_sbc (F : ℝ) : ℝ :=
  80 * (4 * F ^ 3 * (1 - F) - 4 * F * (1 - F) ^ 3 - 10 * (1 - F) ^ 4)

/-- Exact rational endpoint lower bound `L > 26.66138`. -/
def L_sbc : ℝ := 106645540825836065619679 / 4000000000000000000000

/-- Four-copy rank-five Bell-saturation endpoint `f = 5^{1/4} / 2`. -/
def f_end : ℝ := (5 : ℝ) ^ ((1 : ℝ) / 4) / 2

lemma A_sec_flip_nonneg (k j : ℕ) (L : M4) : 0 ≤ A_sec_flip k j L :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma E_ham_nonneg (j : ℕ) (P : M4) : 0 ≤ E_ham j P :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma Rem_sbc_nonneg (P : M4) : 0 ≤ Rem_sbc P := by
  unfold Rem_sbc
  have h1 := A_sec_flip_nonneg 3 1 P
  have h2 := A_sec_flip_nonneg 3 2 P
  have h3 := A_sec_flip_nonneg 4 1 P
  have h4 := A_sec_flip_nonneg 4 2 P
  have h5 := A_sec_flip_nonneg 4 3 P
  have h6 := E_ham_nonneg 4 P
  linarith

lemma flipCount_le_pauliWeight (w : W4) : flipCount w ≤ pauliWeight w := by
  unfold flipCount pauliWeight
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with h | h <;> simp [h]

lemma A_sec_eq_sum_flip (k : ℕ) (L : M4) :
    A_sec k L = ∑ j ∈ Finset.range (k + 1), A_sec_flip k j L := by
  unfold A_sec A_sec_flip
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hk
      exact ⟨flipCount w, Nat.lt_succ_of_le (hk ▸ flipCount_le_pauliWeight w), hk, rfl⟩
    · rintro ⟨_, _, hk, _⟩; exact hk
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    exact hij (hwi.2.symm.trans hwj.2)

/-! ## Section 1: Diagonal Rank-5 Projector Bound (Eq. (1)) -/

/-- Sign character of a diagonal Pauli word (`w k ∈ {0, 3}`) at bit string `x : Q4`. -/
def diagSign (w : W4) (x : Q4) : ℤ :=
  ∏ k : Fin 4, if w k = 3 ∧ x k = true then (-1 : ℤ) else 1

lemma pauli4_diag_eq_diagSign (w : W4) (hw : flipCount w = 0) (x : Q4) :
    pauli4 w x x = (diagSign w x : ℂ) := by
  unfold pauli4 diagSign
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hne : ¬ (w k = 1 ∨ w k = 2) := by
    intro h
    have hmem : k ∈ Finset.univ.filter (fun j : Fin 4 => w j = 1 ∨ w j = 2) := by
      simp [h]
    have hpos : 0 < flipCount w := Finset.card_pos.mpr ⟨k, hmem⟩
    omega
  have h03 : w k = 0 ∨ w k = 3 := by
    generalize hwk : w k = a
    fin_cases a <;> simp_all
  rcases h03 with h | h <;> cases x k <;> simp [h, pauli1]

lemma pauli4_offdiag_eq_zero_of_flipZero (w : W4) (hw : flipCount w = 0)
    (x y : Q4) (hxy : x ≠ y) : pauli4 w x y = 0 := by
  have hex : ∃ k : Fin 4, x k ≠ y k := by
    by_contra hall; push Not at hall; exact hxy (funext hall)
  rcases hex with ⟨k, hk⟩
  unfold pauli4
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have hne : ¬ (w k = 1 ∨ w k = 2) := by
    intro h
    have hmem : k ∈ Finset.univ.filter (fun j : Fin 4 => w j = 1 ∨ w j = 2) := by
      simp [h]
    have hpos : 0 < flipCount w := Finset.card_pos.mpr ⟨k, hmem⟩
    omega
  have h03 : w k = 0 ∨ w k = 3 := by
    generalize hwk : w k = a
    fin_cases a <;> simp_all
  rcases h03 with h | h <;> cases hx : x k <;> cases hy : y k <;> simp_all [pauli1]

lemma diagSign_sq_eq_one (w : W4) (x : Q4) : diagSign w x ^ 2 = 1 := by
  unfold diagSign
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun k _ => ?_
  split_ifs <;> norm_num

private lemma diagSign_odd_sum_sq_ge_one (w : W4) (I : Finset Q4) (hI : I.card = 5) :
    (1 : ℤ) ≤ (∑ x ∈ I, diagSign w x) ^ 2 := by
  have hmod : ∀ x : Q4, diagSign w x % 2 = 1 := fun x => by
    have hsq := diagSign_sq_eq_one w x
    have h1 : diagSign w x = 1 ∨ diagSign w x = -1 := by
      have : (diagSign w x - 1) * (diagSign w x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
    rcases h1 with h | h <;> simp [h]
  have hsum_mod : (∑ x ∈ I, diagSign w x) % 2 = 1 := by
    rw [Finset.sum_int_mod]
    have : ∑ x ∈ I, diagSign w x % 2 = (I.card : ℤ) := by
      simp [hmod]
    rw [this, hI]; norm_num
  have hne : ∑ x ∈ I, diagSign w x ≠ 0 := by
    intro h0; rw [h0] at hsum_mod; norm_num at hsum_mod
  have h1 : 1 ≤ ∑ x ∈ I, diagSign w x ∨ ∑ x ∈ I, diagSign w x ≤ -1 := by omega
  rcases h1 with h | h <;> nlinarith

/-- Single-site diagonal trace `t_k(I) = ∑_{x ∈ I} (if x k then -1 else 1)`. -/
private def siteTrace (I : Finset Q4) (k : Fin 4) : ℤ :=
  ∑ x ∈ I, if x k = true then (-1 : ℤ) else 1

private lemma siteTrace_abs_le_five (I : Finset Q4) (hI : I.card = 5) (k : Fin 4) :
    |siteTrace I k| ≤ 5 := by
  unfold siteTrace
  calc |∑ x ∈ I, if x k = true then (-1 : ℤ) else 1|
      ≤ ∑ x ∈ I, |if x k = true then (-1 : ℤ) else 1| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _x ∈ I, (1 : ℤ) := by refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> norm_num
    _ = 5 := by simp [hI]

private lemma siteTrace_odd (I : Finset Q4) (hI : I.card = 5) (k : Fin 4) :
    siteTrace I k % 2 = 1 := by
  unfold siteTrace
  rw [Finset.sum_int_mod]
  have h1 : ∀ x : Q4, (if x k = true then (-1 : ℤ) else 1) % 2 = 1 := fun x => by
    split_ifs <;> norm_num
  simp [h1, hI]

private lemma siteTrace_eq_five_imp (I : Finset Q4) (hI : I.card = 5) (k : Fin 4)
    (b : Bool) (h : siteTrace I k = if b then -5 else 5) :
    ∀ x ∈ I, x k = b := by
  intro x hx
  by_contra hxb
  have hsum : siteTrace I k =
      ((I.filter (fun y => y k = false)).card : ℤ) - ((I.filter (fun y => y k = true)).card : ℤ) := by
    unfold siteTrace
    have hpart := Finset.sum_filter_add_sum_filter_not I (fun y : Q4 => y k = true)
      (fun y => if y k = true then (-1 : ℤ) else 1)
    rw [← hpart]
    have h1 : ∑ y ∈ I.filter (fun y : Q4 => y k = true), (if y k = true then (-1 : ℤ) else 1) =
        -((I.filter (fun y : Q4 => y k = true)).card : ℤ) := by
      have : ∀ y ∈ I.filter (fun y : Q4 => y k = true), (if y k = true then (-1 : ℤ) else 1) = -1 := by
        intro y hy; simp only [Finset.mem_filter] at hy; simp [hy.2]
      rw [Finset.sum_congr rfl this]; simp
    have h2 : ∑ y ∈ I.filter (fun y : Q4 => ¬ y k = true), (if y k = true then (-1 : ℤ) else 1) =
        ((I.filter (fun y : Q4 => y k = false)).card : ℤ) := by
      have hf : I.filter (fun y : Q4 => ¬ y k = true) = I.filter (fun y : Q4 => y k = false) := by
        ext y; simp
      rw [hf]
      have : ∀ y ∈ I.filter (fun y : Q4 => y k = false), (if y k = true then (-1 : ℤ) else 1) = 1 := by
        intro y hy; simp only [Finset.mem_filter] at hy; simp [hy.2]
      rw [Finset.sum_congr rfl this]; simp
    rw [h1, h2]; ring
  have htot : (I.filter (fun y : Q4 => y k = false)).card + (I.filter (fun y : Q4 => y k = true)).card = 5 := by
    have := Finset.card_filter_add_card_filter_not (s := I) (p := fun y : Q4 => y k = true)
    have hf : I.filter (fun y : Q4 => ¬ y k = true) = I.filter (fun y : Q4 => y k = false) := by
      ext y; simp
    rw [hf, hI] at this; omega
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hxt : x ∈ I.filter (fun y : Q4 => y k = true) := by
      simp only [Finset.mem_filter]; exact ⟨hx, by cases hx' : x k <;> simp_all⟩
    have hpos : 1 ≤ (I.filter (fun y : Q4 => y k = true)).card := Finset.card_pos.mpr ⟨x, hxt⟩
    omega
  | true =>
    simp only [↓reduceIte] at h
    have hxf : x ∈ I.filter (fun y : Q4 => y k = false) := by
      simp only [Finset.mem_filter]; exact ⟨hx, by cases hx' : x k <;> simp_all⟩
    have hpos : 1 ≤ (I.filter (fun y : Q4 => y k = false)).card := Finset.card_pos.mpr ⟨x, hxf⟩
    omega

private lemma card_fixed_two_coords (k j : Fin 4) (hkj : k ≠ j) (b1 b2 : Bool) :
    (Finset.univ.filter (fun x : Q4 => x k = b1 ∧ x j = b2)).card = 4 := by
  fin_cases k <;> fin_cases j <;> cases b1 <;> cases b2 <;> first | contradiction | decide

private lemma card_fixed_three_coords (k j1 j2 : Fin 4) (h1 : k ≠ j1) (h2 : k ≠ j2) (h3 : j1 ≠ j2)
    (b0 b1 b2 : Bool) :
    (Finset.univ.filter (fun x : Q4 => x k = b0 ∧ x j1 = b1 ∧ x j2 = b2)).card = 2 := by
  fin_cases k <;> fin_cases j1 <;> fin_cases j2 <;> cases b0 <;> cases b1 <;> cases b2 <;>
    first | contradiction | decide

private lemma siteTrace_sum_sq_le_36 (I : Finset Q4) (hI : I.card = 5) :
    ∑ k : Fin 4, siteTrace I k ^ 2 ≤ 36 := by
  have hval : ∀ k : Fin 4, siteTrace I k ^ 2 = 1 ∨ siteTrace I k ^ 2 = 9 ∨ siteTrace I k ^ 2 = 25 := by
    intro k
    have habs := siteTrace_abs_le_five I hI k
    have hodd := siteTrace_odd I hI k
    have h1 : siteTrace I k = -5 ∨ siteTrace I k = -3 ∨ siteTrace I k = -1 ∨
        siteTrace I k = 1 ∨ siteTrace I k = 3 ∨ siteTrace I k = 5 := by
      rw [abs_le] at habs; omega
    rcases h1 with h | h | h | h | h | h <;> simp [h]
  by_cases hall : ∀ k : Fin 4, siteTrace I k ^ 2 ≤ 9
  · calc ∑ k : Fin 4, siteTrace I k ^ 2 ≤ ∑ _k : Fin 4, (9 : ℤ) :=
          Finset.sum_le_sum fun k _ => hall k
      _ = 36 := by simp
  · push Not at hall
    rcases hall with ⟨k₀, hk₀⟩
    have hk0_25 : siteTrace I k₀ ^ 2 = 25 := by
      rcases hval k₀ with h | h | h <;> omega
    have hk0_5 : siteTrace I k₀ = 5 ∨ siteTrace I k₀ = -5 := by
      have : (siteTrace I k₀ - 5) * (siteTrace I k₀ + 5) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, ∀ x ∈ I, x k₀ = b₀ := by
      rcases hk0_5 with h | h
      · exact ⟨false, siteTrace_eq_five_imp I hI k₀ false (by simpa using h)⟩
      · exact ⟨true, siteTrace_eq_five_imp I hI k₀ true (by simpa using h)⟩
    have hother_le9 : ∀ j : Fin 4, j ≠ k₀ → siteTrace I j ^ 2 ≤ 9 := by
      intro j hjk
      by_contra hgt
      have hj25 : siteTrace I j ^ 2 = 25 := by rcases hval j with h | h | h <;> omega
      have hj5 : siteTrace I j = 5 ∨ siteTrace I j = -5 := by
        have : (siteTrace I j - 5) * (siteTrace I j + 5) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
      obtain ⟨bj, hbj⟩ : ∃ bj : Bool, ∀ x ∈ I, x j = bj := by
        rcases hj5 with h | h
        · exact ⟨false, siteTrace_eq_five_imp I hI j false (by simpa using h)⟩
        · exact ⟨true, siteTrace_eq_five_imp I hI j true (by simpa using h)⟩
      have hsub : I ⊆ Finset.univ.filter (fun x : Q4 => x k₀ = b₀ ∧ x j = bj) := by
        intro x hx; simp [hb₀ x hx, hbj x hx]
      have hle := Finset.card_le_card hsub
      rw [hI, card_fixed_two_coords k₀ j (Ne.symm hjk) b₀ bj] at hle
      omega
    have hno_two_9 : ∀ j₁ j₂ : Fin 4, j₁ ≠ k₀ → j₂ ≠ k₀ → j₁ ≠ j₂ →
        ¬ (siteTrace I j₁ ^ 2 = 9 ∧ siteTrace I j₂ ^ 2 = 9) := by
      intro j₁ j₂ hj1 hj2 hj12 ⟨hsq1, hsq2⟩
      have hmaj : ∀ j : Fin 4, siteTrace I j ^ 2 = 9 →
          ∃ b : Bool, 4 ≤ (I.filter (fun x : Q4 => x j = b)).card := by
        intro j hsq
        have hsum : siteTrace I j =
            ((I.filter (fun y => y j = false)).card : ℤ) -
            ((I.filter (fun y => y j = true)).card : ℤ) := by
          unfold siteTrace
          have hpart := Finset.sum_filter_add_sum_filter_not I (fun y : Q4 => y j = true)
            (fun y => if y j = true then (-1 : ℤ) else 1)
          rw [← hpart]
          have ha : ∑ y ∈ I.filter (fun y : Q4 => y j = true),
              (if y j = true then (-1 : ℤ) else 1) = -((I.filter (fun y : Q4 => y j = true)).card : ℤ) := by
            have : ∀ y ∈ I.filter (fun y : Q4 => y j = true),
                (if y j = true then (-1 : ℤ) else 1) = -1 := fun y hy => by
              simp only [Finset.mem_filter] at hy; simp [hy.2]
            rw [Finset.sum_congr rfl this]; simp
          have hb : ∑ y ∈ I.filter (fun y : Q4 => ¬ y j = true),
              (if y j = true then (-1 : ℤ) else 1) = ((I.filter (fun y : Q4 => y j = false)).card : ℤ) := by
            have hf : I.filter (fun y : Q4 => ¬ y j = true) = I.filter (fun y : Q4 => y j = false) := by
              ext y; simp
            rw [hf]
            have : ∀ y ∈ I.filter (fun y : Q4 => y j = false),
                (if y j = true then (-1 : ℤ) else 1) = 1 := fun y hy => by
              simp only [Finset.mem_filter] at hy; simp [hy.2]
            rw [Finset.sum_congr rfl this]; simp
          rw [ha, hb]; ring
        have htot : (I.filter (fun y : Q4 => y j = false)).card +
            (I.filter (fun y : Q4 => y j = true)).card = 5 := by
          have := Finset.card_filter_add_card_filter_not (s := I) (p := fun y : Q4 => y j = true)
          have hf : I.filter (fun y : Q4 => ¬ y j = true) = I.filter (fun y : Q4 => y j = false) := by
            ext y; simp
          rw [hf, hI] at this; omega
        have h3 : siteTrace I j = 3 ∨ siteTrace I j = -3 := by
          have : (siteTrace I j - 3) * (siteTrace I j + 3) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
        rcases h3 with h | h
        · exact ⟨false, by omega⟩
        · exact ⟨true, by omega⟩
      obtain ⟨b₁, hb₁⟩ := hmaj j₁ hsq1
      obtain ⟨b₂, hb₂⟩ := hmaj j₂ hsq2
      let S₁ := I.filter (fun x : Q4 => x j₁ = b₁)
      let S₂ := I.filter (fun x : Q4 => x j₂ = b₂)
      have hunion : (S₁ ∪ S₂).card ≤ 5 := by
        rw [← hI]; exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hinter : 3 ≤ (S₁ ∩ S₂).card := by
        have := Finset.card_union_add_card_inter S₁ S₂
        change 4 ≤ S₁.card at hb₁
        change 4 ≤ S₂.card at hb₂
        omega
      have hsub : S₁ ∩ S₂ ⊆ Finset.univ.filter (fun x : Q4 => x k₀ = b₀ ∧ x j₁ = b₁ ∧ x j₂ = b₂) := by
        intro x hx
        simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter] at hx
        simp [hb₀ x hx.1.1, hx.1.2, hx.2.2]
      have hle := Finset.card_le_card hsub
      rw [card_fixed_three_coords k₀ j₁ j₂ (Ne.symm hj1) (Ne.symm hj2) hj12 b₀ b₁ b₂] at hle
      omega
    have hsum_erase : ∑ j ∈ Finset.univ.erase k₀, siteTrace I j ^ 2 ≤ 11 := by
      by_cases hex9 : ∃ j₁ ∈ Finset.univ.erase k₀, siteTrace I j₁ ^ 2 = 9
      · rcases hex9 with ⟨j₁, hj₁_mem, hj₁_eq⟩
        have hj₁_ne : j₁ ≠ k₀ := Finset.ne_of_mem_erase hj₁_mem
        rw [← Finset.add_sum_erase _ _ hj₁_mem, hj₁_eq]
        have hrest : ∑ j ∈ (Finset.univ.erase k₀).erase j₁, siteTrace I j ^ 2 ≤ 2 := by
          calc ∑ j ∈ (Finset.univ.erase k₀).erase j₁, siteTrace I j ^ 2
              ≤ ∑ _j ∈ (Finset.univ.erase k₀).erase j₁, (1 : ℤ) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjk : j ≠ k₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                have hjj1 : j ≠ j₁ := Finset.ne_of_mem_erase hj
                have hle9 := hother_le9 j hjk
                have hne9 : siteTrace I j ^ 2 ≠ 9 := fun h9 => hno_two_9 j₁ j hj₁_ne hjk (Ne.symm hjj1) ⟨hj₁_eq, h9⟩
                rcases hval j with h | h | h <;> omega
            _ = 2 := by
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                have hc1 : (Finset.univ.erase k₀).card = 3 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ k₀)]; simp
                rw [Finset.card_erase_of_mem hj₁_mem, hc1]; norm_num
        omega
      · push Not at hex9
        calc ∑ j ∈ Finset.univ.erase k₀, siteTrace I j ^ 2
            ≤ ∑ _j ∈ Finset.univ.erase k₀, (1 : ℤ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjk : j ≠ k₀ := Finset.ne_of_mem_erase hj
              have hle9 := hother_le9 j hjk
              have hne9 := hex9 j hj
              rcases hval j with h | h | h <;> omega
          _ ≤ 11 := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [Finset.card_erase_of_mem (Finset.mem_univ k₀)]; norm_num
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk0_25]
    omega

/-- **Eq. (1) (Diagonal rank-5 projector bound)**:
For every 5-element subset `I ⊆ {0,1}⁴`, the diagonal rank-5 projector `P_I` satisfies
`A₁(P_I) ≤ 36`, `A₃(P_I) ≥ 4`, `A₄(P_I) ≥ 1`, and `Ψ(P_I) ≤ 22`. -/
theorem diag_rank5_psi_le_22 (I : Finset Q4) (hI : I.card = 5) :
    (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0),
      (∑ x ∈ I, (diagSign w x : ℝ)) ^ 2) -
    (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0),
      (∑ x ∈ I, (diagSign w x : ℝ)) ^ 2) -
    10 * (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0),
      (∑ x ∈ I, (diagSign w x : ℝ)) ^ 2) ≤ 22 := by
  have h1 : (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0),
      (∑ x ∈ I, (diagSign w x : ℝ)) ^ 2) ≤ 36 := by
    let emb : Fin 4 → W4 := fun k => Function.update (fun _ => 0) k 3
    have hfilt : Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0) =
        Finset.univ.image emb := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨hwt, hfl⟩
        have hne : (Finset.univ.filter (fun k : Fin 4 => w k ≠ 0)).Nonempty :=
          Finset.card_pos.mp (by unfold pauliWeight at hwt; omega)
        rcases hne with ⟨k, hk⟩
        have hk_eq : Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) = {k} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, fun j hj => by
            by_contra hjk
            have h2 : 2 ≤ (Finset.univ.filter (fun j : Fin 4 => w j ≠ 0)).card :=
              Finset.one_lt_card.mpr ⟨j, hj, k, hk, hjk⟩
            unfold pauliWeight at hwt; omega⟩
        refine ⟨k, ?_⟩
        funext j
        by_cases hjk : j = k
        · subst hjk
          simp only [emb, Function.update_self]
          have hne0 : w j ≠ 0 := (Finset.mem_filter.mp hk).2
          have hne12 : ¬ (w j = 1 ∨ w j = 2) := by
            intro h
            have hpos : 0 < flipCount w := Finset.card_pos.mpr ⟨j, by simp [h]⟩
            omega
          generalize hwj : w j = a
          fin_cases a <;> simp_all
        · simp only [emb, Function.update_of_ne hjk]
          by_contra hne0
          have hjmem : j ∈ Finset.univ.filter (fun i : Fin 4 => w i ≠ 0) := by simp [Ne.symm hne0]
          rw [hk_eq, Finset.mem_singleton] at hjmem
          exact hjk hjmem
      · rintro ⟨k, rfl⟩
        constructor
        · unfold pauliWeight
          have : Finset.univ.filter (fun j : Fin 4 => emb k j ≠ 0) = {k} := by
            ext j; by_cases hjk : j = k <;> simp [emb, hjk]
          rw [this]; simp
        · unfold flipCount
          have : Finset.univ.filter (fun j : Fin 4 => emb k j = 1 ∨ emb k j = 2) = ∅ := by
            ext j; by_cases hjk : j = k <;> simp [emb, hjk]
          rw [this]; simp
    have hinj : Function.Injective emb := by
      intro k₁ k₂ h
      have h1 := congr_fun h k₁
      by_contra hne
      simp [emb, Function.update_of_ne hne] at h1
    rw [hfilt, Finset.sum_image (fun a _ b _ hab => hinj hab)]
    have heq : ∀ k : Fin 4, (∑ x ∈ I, (diagSign (emb k) x : ℝ)) ^ 2 = ((siteTrace I k ^ 2 : ℤ) : ℝ) := by
      intro k
      have hs : ∑ x ∈ I, diagSign (emb k) x = siteTrace I k := by
        unfold diagSign siteTrace
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        have hrest : ∏ j ∈ Finset.univ.erase k,
            (if emb k j = 3 ∧ x j = true then (-1 : ℤ) else 1) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          simp [emb, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest, mul_one]; simp [emb]
      rw [← hs]; push_cast; rfl
    simp_rw [heq, ← Int.cast_sum]
    exact_mod_cast siteTrace_sum_sq_le_36 I hI
  have h3 : (4 : ℝ) ≤ ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0),
      (∑ x ∈ I, (diagSign w x : ℝ)) ^ 2 := by
    have hcard3 : (Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0)).card = 4 := by
      decide
    calc (4 : ℝ) = ∑ _w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0), (1 : ℝ) := by
          simp [hcard3]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun w _ => ?_
          have hge := diagSign_odd_sum_sq_ge_one w I hI
          have : ((1 : ℤ) : ℝ) ≤ (((∑ x ∈ I, diagSign w x) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hge
          simpa using this
  have h4 : (1 : ℝ) ≤ ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0),
      (∑ x ∈ I, (diagSign w x : ℝ)) ^ 2 := by
    have hcard4 : (Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0)).card = 1 := by
      decide
    calc (1 : ℝ) = ∑ _w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0), (1 : ℝ) := by
          simp [hcard4]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun w _ => ?_
          have hge := diagSign_odd_sum_sq_ge_one w I hI
          have : ((1 : ℤ) : ℝ) ≤ (((∑ x ∈ I, diagSign w x) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hge
          simpa using this
  linarith

end IsotropicZeroErrorSchmidt.SingleBitCoherence
