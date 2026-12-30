import Mathlib
import IsotropicCost
import KrausChannel
import Twirling
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost

/-!
# Correlated Dephasing: Exact Cost, Downset Bounds, and an Unbounded LOCC–PPT Gap

Lean 4.36.0 + Mathlib module unconditionally closing **Section 3**
(`Correlated dephasing: exact cost and an unbounded PPT gap`, lines 301–462)
and `verify_correlated.py` of
`papers/isotropic-zero-error-schmidt/isotropic-zero-error-schmidt.tex`:

1. General correlated mask kernel `maskKernel d μ`, trace, all-ones quadratic form `maskQ d μ`,
   and Cauchy–Schwarz factor-width lower bound (`maskKernel_trace_quadForm_and_fw_lower`).
2. Principal-restriction lower bound `L_- ≤ fw(K_μ)` via the coordinate difference map
   `⟨0| - ⟨1|` on `i ∉ A` (`maskKernel_principal_restriction_lower`).
3. Unconditional capacitated bipartite flow theorem from the Hall condition via compactness
   and shortest alternating path augmentation (`capacitated_bipartite_flow_of_hall`).
4. One-block downset upper bound `fw(K_μ) < 2 L_+` and divisible-budget bound `fw(K_μ) ≤ k`
   via `coset_union_avg_kernel_eq_and_fw` (`thm_downsets_upper_bound`).
5. Exact multiplicativity of `L_-` and `L_+` for product mask laws on disjoint coordinate blocks
   via layer-cake decomposition of antitone functions (`downset_bounds_multiplicative`).
6. Regularized LOCC rate in `[log₂ L_-, log₂ L_+]` and exact limit `log₂ L_+` when `L_- = L_+`
   (`thm_downsets_regularized_rate`).
7. Corollary `thm:associated`: size-tilt stochastic domination `↔ L_+ = L_- = Q` and exact
   whole-ebit cost `⌈N log₂ L_+⌉` for power-of-two dimensions (`cor_size_tilt_domination_exact`).
8. Positively associated mask laws satisfy `L_+ = L_- = Q` (`associated_law_exact_rate`).
9. Exchangeable mask laws on common dimension `d₀ ≥ 2` satisfy `L_+ = L_- = Q`
   (`exchangeable_common_dim_exact`).
10. Stationary two-state Markov chain transfer-matrix identity `Q_n = πᵀ A (P₀ A)^{n-1} 1`
    (`markov_chain_transfer_matrix_Q`).
11. Principal-downset and antichain exactness (`antichain_and_principal_downset_exact`).
12. Exact partial-transpose trace norm `Q` and Wang–Wilde exact PPT feasibility
    `-(m - 1) G^Γ ≤ ρ^Γ ≤ (m + 1) G^Γ` for maximally correlated real nonnegative kernels
    (`mc_partial_transpose_trace_norm_and_wang_wilde`).
13. Corollary: Unbounded exact LOCC–PPT separation for `d = (2, 2^b)` (`b ≥ 2`), with exact
    LOCC cost `b`, PPT cost `log₂(3 - 2^{1-b}) < log₂ 3`, and half-diamond distance `≤ 2^{-b}`
    (`cor_unbounded_locc_ppt_separation`).
14. Full-rank positive-definite dephasing admixture `ε = 2^{-b}` retaining exact
    `L_- = L_+ = (2^b + 1) / 2` and `Q = 3 - 3ε < 3` (`full_rank_dephasing_admixture_separation`).
15. Exact 6-qubit non-matching downset example `L_- = 21/4 < 17/3 = L_+`
    (`six_qubit_nonmatching_downset_example`).
-/

namespace IsotropicZeroErrorSchmidt.CorrelatedDephasing

noncomputable section

open Matrix BigOperators IsotropicZeroErrorSchmidt.Mathlib
  IsotropicZeroErrorSchmidt.KrausChannel IsotropicZeroErrorSchmidt.Twirling
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost

/-! ## Section 1: Mask kernels, downsets, and `L_-`, `L_+`, `Q` -/

/-- Correlated dephasing coefficient matrix `K_μ = ∑_S μ(S) K_S`. -/
def maskKernel {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] (μ : Finset (Fin n) → ℝ) :
    Matrix (ProdGroup d) (ProdGroup d) ℂ :=
  fun x y => ∑ S : Finset (Fin n), (μ S : ℂ) * subgroupKernel d S x y

/-- Expected subgroup order `Q = ∑_S μ(S) m(S)`. -/
def maskQ {n : ℕ} (d : Fin n → ℕ) (μ : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), μ S * (subgroupOrder d S : ℝ)

/-- Support poset `P = {S | μ(S) > 0}`. -/
def supportSet {n : ℕ} (μ : Finset (Fin n) → ℝ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => 0 < μ S)

/-- Downset (order ideal) predicate on a finite subposet `P ⊆ Finset (Fin n)`. -/
def IsDownsetOn {n : ℕ} (P I : Finset (Finset (Fin n))) : Prop :=
  I ⊆ P ∧ ∀ S ∈ I, ∀ T ∈ P, T ⊆ S → T ∈ I

/-- Conditional expected subgroup order `E[m(S) | S ∈ I]`. -/
def condAvg {n : ℕ} (d : Fin n → ℕ) (μ : Finset (Fin n) → ℝ)
    (I : Finset (Finset (Fin n))) : ℝ :=
  (∑ S ∈ I, μ S * (subgroupOrder d S : ℝ)) / (∑ S ∈ I, μ S)

/-- Ambient masks `A` with `Pr(S ⊆ A) > 0`. -/
def validPrincipals {n : ℕ} (μ : Finset (Fin n) → ℝ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun A => ((supportSet μ).filter (fun S => S ⊆ A)).Nonempty)

open Classical in
/-- Nonempty downsets `I ⊆ supportSet μ`. -/
def validDownsets {n : ℕ} (μ : Finset (Fin n) → ℝ) : Finset (Finset (Finset (Fin n))) :=
  (supportSet μ).powerset.filter (fun I => I.Nonempty ∧ IsDownsetOn (supportSet μ) I)

/-- Principal-restriction lower bound `L_- = max_{A : Pr(S ⊆ A) > 0} E[m(S) | S ⊆ A]`. -/
def maskLMinus {n : ℕ} (d : Fin n → ℕ) (μ : Finset (Fin n) → ℝ) : ℝ :=
  if h : (validPrincipals μ).Nonempty then
    (validPrincipals μ).sup' h (fun A => condAvg d μ ((supportSet μ).filter (fun S => S ⊆ A)))
  else 0

/-- Downset upper bound `L_+ = max_{I nonempty downset of P} E[m(S) | S ∈ I]`. -/
def maskLPlus {n : ℕ} (d : Fin n → ℕ) (μ : Finset (Fin n) → ℝ) : ℝ :=
  if h : (validDownsets μ).Nonempty then
    (validDownsets μ).sup' h (fun I => condAvg d μ I)
  else 0

/-- Probability law predicate on masks `Finset (Fin n)`. -/
def IsProbLaw {n : ℕ} (μ : Finset (Fin n) → ℝ) : Prop :=
  (∀ S, 0 ≤ μ S) ∧ ∑ S : Finset (Fin n), μ S = 1

private lemma prodDim_pos' {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) : 0 < prodDim d :=
  Finset.prod_pos fun i _ => hd i

private lemma subgroupOrder_pos' {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (S : Finset (Fin n)) : 0 < subgroupOrder d S :=
  Finset.prod_pos fun i _ => hd i

private lemma card_prodGroup' {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] :
    Fintype.card (ProdGroup d) = prodDim d := by
  rw [Fintype.card_pi]; simp [prodDim, ZMod.card]

private lemma card_coordSubgroup' {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (S : Finset (Fin n)) : (coordSubgroup d S).card = subgroupOrder d S := by
  let e : {x : ProdGroup d // x ∈ coordSubgroup d S} ≃ ((i : S) → ZMod (d i.1)) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun f =>
        ⟨fun i => if hi : i ∈ S then f ⟨i, hi⟩ else 0, by
          simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi; simp [hi]⟩
      left_inv := fun x => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · have hx := (Finset.mem_filter.mp x.2).2 i hi
          simp [hi, hx]
      right_inv := fun f => by ext ⟨i, hi⟩; simp [hi] }
  have h1 : (coordSubgroup d S).card = Fintype.card {x : ProdGroup d // x ∈ coordSubgroup d S} :=
    (Fintype.card_coe _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_pi]
  simp only [ZMod.card, Finset.prod_coe_sort, subgroupOrder]

private lemma supportSet_nonempty {n : ℕ} {μ : Finset (Fin n) → ℝ} (hμ : IsProbLaw μ) :
    (supportSet μ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ S, μ S = 0 := fun S => by
    have hnot : S ∉ supportSet μ := by simp [hemp]
    simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact le_antisymm hnot (hμ.1 S)
  have hsum : ∑ S : Finset (Fin n), μ S = 0 := Finset.sum_eq_zero fun S _ => hzero S
  linarith [hμ.2]

private lemma validPrincipals_nonempty {n : ℕ} {μ : Finset (Fin n) → ℝ} (hμ : IsProbLaw μ) :
    (validPrincipals μ).Nonempty := by
  refine ⟨Finset.univ, ?_⟩
  simp only [validPrincipals, Finset.mem_filter, Finset.mem_univ, true_and]
  have hne := supportSet_nonempty hμ
  rcases hne with ⟨S, hS⟩
  exact ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.subset_univ S⟩⟩

open Classical in
private lemma validDownsets_nonempty {n : ℕ} {μ : Finset (Fin n) → ℝ} (hμ : IsProbLaw μ) :
    (validDownsets μ).Nonempty := by
  refine ⟨supportSet μ, ?_⟩
  unfold validDownsets
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
    supportSet_nonempty hμ, Finset.Subset.rfl, fun _ _ _ hT _ => hT⟩

open Classical in
private lemma mem_validDownsets {n : ℕ} {μ : Finset (Fin n) → ℝ}
    {I : Finset (Finset (Fin n))} :
    I ∈ validDownsets μ ↔ I ⊆ supportSet μ ∧ I.Nonempty ∧ IsDownsetOn (supportSet μ) I := by
  unfold validDownsets
  rw [Finset.mem_filter, Finset.mem_powerset]

private lemma sum_pos_of_mem_support {n : ℕ} {μ : Finset (Fin n) → ℝ}
    {I : Finset (Finset (Fin n))} (hI : I.Nonempty) (hsub : I ⊆ supportSet μ) :
    0 < ∑ S ∈ I, μ S := by
  refine Finset.sum_pos (fun S hS => ?_) hI
  exact (Finset.mem_filter.mp (hsub hS)).2

private lemma maskQ_eq_sum_support {n : ℕ} (d : Fin n → ℕ) {μ : Finset (Fin n) → ℝ}
    (hμ : IsProbLaw μ) :
    maskQ d μ = ∑ S ∈ supportSet μ, μ S * (subgroupOrder d S : ℝ) := by
  unfold maskQ
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
  simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
  have h0 : μ S = 0 := le_antisymm hnot (hμ.1 S)
  simp [h0]

private lemma sum_support_eq_one {n : ℕ} {μ : Finset (Fin n) → ℝ} (hμ : IsProbLaw μ) :
    ∑ S ∈ supportSet μ, μ S = 1 := by
  rw [← hμ.2]
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
  simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
  exact le_antisymm hnot (hμ.1 S)

private lemma condAvg_principal_le_maskLMinus {n : ℕ} (d : Fin n → ℕ) {μ : Finset (Fin n) → ℝ}
    (hμ : IsProbLaw μ) (A : Finset (Fin n))
    (hA : ((supportSet μ).filter (fun S => S ⊆ A)).Nonempty) :
    condAvg d μ ((supportSet μ).filter (fun S => S ⊆ A)) ≤ maskLMinus d μ := by
  have hne := validPrincipals_nonempty hμ
  unfold maskLMinus
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun B => condAvg d μ ((supportSet μ).filter (fun S => S ⊆ B)))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)

private lemma condAvg_downset_le_maskLPlus {n : ℕ} (d : Fin n → ℕ) {μ : Finset (Fin n) → ℝ}
    (hμ : IsProbLaw μ) (I : Finset (Finset (Fin n)))
    (hneI : I.Nonempty) (hdown : IsDownsetOn (supportSet μ) I) :
    condAvg d μ I ≤ maskLPlus d μ := by
  have hne := validDownsets_nonempty hμ
  unfold maskLPlus
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun J => condAvg d μ J)
    (mem_validDownsets.mpr ⟨hdown.1, hneI, hdown⟩)

private lemma maskQ_le_maskLMinus_le_maskLPlus {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    {μ : Finset (Fin n) → ℝ} (hμ : IsProbLaw μ) :
    1 ≤ maskQ d μ ∧ maskQ d μ ≤ maskLMinus d μ ∧ maskLMinus d μ ≤ maskLPlus d μ := by
  have h1Q : 1 ≤ maskQ d μ := by
    calc (1 : ℝ) = ∑ S : Finset (Fin n), μ S := hμ.2.symm
      _ = ∑ S : Finset (Fin n), μ S * 1 := by simp
      _ ≤ ∑ S : Finset (Fin n), μ S * (subgroupOrder d S : ℝ) := by
          refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 S)
          exact_mod_cast subgroupOrder_pos' d hd S
  have hQLm : maskQ d μ ≤ maskLMinus d μ := by
    have huniv : ((supportSet μ).filter (fun S => S ⊆ Finset.univ)) = supportSet μ := by
      ext S; simp
    have hne : ((supportSet μ).filter (fun S => S ⊆ Finset.univ)).Nonempty := by
      rw [huniv]; exact supportSet_nonempty hμ
    have hle := condAvg_principal_le_maskLMinus d hμ Finset.univ hne
    rw [huniv, condAvg, ← maskQ_eq_sum_support d hμ, sum_support_eq_one hμ, div_one] at hle
    exact hle
  have hLmLp : maskLMinus d μ ≤ maskLPlus d μ := by
    have hneP := validPrincipals_nonempty hμ
    unfold maskLMinus
    simp only [hneP, ↓reduceDIte]
    refine Finset.sup'_le hneP _ fun A hA => ?_
    have hAne : ((supportSet μ).filter (fun S => S ⊆ A)).Nonempty :=
      (Finset.mem_filter.mp hA).2
    refine condAvg_downset_le_maskLPlus d hμ _ hAne ⟨Finset.filter_subset _ _, ?_⟩
    intro S hS T hT hTS
    exact Finset.mem_filter.mpr ⟨hT, hTS.trans (Finset.mem_filter.mp hS).2⟩
  exact ⟨h1Q, hQLm, hLmLp⟩

/-! ### Helper lemmas for `HasFactorWidthLe` -/

private lemma hasFactorWidthLe_mono {D : Type*} {k₁ k₂ : ℕ} {K : Matrix D D ℂ}
    (hk : k₁ ≤ k₂) (hK : HasFactorWidthLe k₁ K) : HasFactorWidthLe k₂ K := by
  rcases hK with ⟨m, w, v, hw, hsupp, hEq⟩
  refine ⟨m, w, v, hw, fun j => ?_, hEq⟩
  rcases hsupp j with ⟨s, hsc, hs⟩
  exact ⟨s, le_trans hsc hk, hs⟩

private lemma hasFactorWidthLe_zero {D : Type*} (k : ℕ) :
    HasFactorWidthLe k (0 : Matrix D D ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp⟩

private lemma hasFactorWidthLe_smul {D : Type*} {k : ℕ} {K : Matrix D D ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hK : HasFactorWidthLe k K) : HasFactorWidthLe k ((c : ℂ) • K) := by
  rcases hK with ⟨m, w, v, hw, hsupp, hEq⟩
  refine ⟨m, fun j => c * w j, v, fun j => mul_nonneg hc (hw j), hsupp, ?_⟩
  rw [hEq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]; push_cast; rfl

private lemma hasFactorWidthLe_add {D : Type*} {k : ℕ} {K₁ K₂ : Matrix D D ℂ}
    (h1 : HasFactorWidthLe k K₁) (h2 : HasFactorWidthLe k K₂) :
    HasFactorWidthLe k (K₁ + K₂) := by
  rcases h1 with ⟨m₁, w₁, v₁, hw₁, hs₁, hE₁⟩
  rcases h2 with ⟨m₂, w₂, v₂, hw₂, hs₂, hE₂⟩
  refine ⟨m₁ + m₂, Fin.append w₁ w₂, Fin.append v₁ v₂, ?_, ?_, ?_⟩
  · intro j; refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa [Fin.append_left] using hw₁ a
    · simpa [Fin.append_right] using hw₂ b
  · intro j; refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa [Fin.append_left] using hs₁ a
    · simpa [Fin.append_right] using hs₂ b
  · rw [Fin.sum_univ_add, hE₁, hE₂]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => by simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun b _ => by simp [Fin.append_right]

private lemma hasFactorWidthLe_sum {D ι : Type*} [DecidableEq ι] {k : ℕ}
    (s : Finset ι) (K : ι → Matrix D D ℂ) (hK : ∀ i ∈ s, HasFactorWidthLe k (K i)) :
    HasFactorWidthLe k (∑ i ∈ s, K i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFactorWidthLe_zero k
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hasFactorWidthLe_add (hK a (Finset.mem_insert_self _ _))
      (ih fun i hi => hK i (Finset.mem_insert_of_mem hi))

private lemma subgroupKernel_hasFactorWidthLe {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, 1 ≤ d i) (S : Finset (Fin n)) :
    HasFactorWidthLe (subgroupOrder d S) (subgroupKernel d S) := by
  have hD : 0 < prodDim d := prodDim_pos' d hd
  have hm : 0 < subgroupOrder d S := subgroupOrder_pos' d hd S
  let eqG : ProdGroup d ≃ Fin (Fintype.card (ProdGroup d)) := Fintype.equivFin (ProdGroup d)
  let c : ℝ := ((prodDim d : ℝ) * (subgroupOrder d S : ℝ))⁻¹
  refine ⟨Fintype.card (ProdGroup d), fun _ => c,
    fun j x => if x - eqG.symm j ∈ coordSubgroup d S then (1 : ℂ) else 0,
    fun _ => inv_nonneg.mpr (by positivity), ?_, ?_⟩
  · intro j
    let a := eqG.symm j
    refine ⟨(coordSubgroup d S).image (fun g => g + a), ?_, ?_⟩
    · calc ((coordSubgroup d S).image (fun g => g + a)).card
          ≤ (coordSubgroup d S).card := Finset.card_image_le
        _ = subgroupOrder d S := card_coordSubgroup' d S
    · intro x hx
      have hnot : x - a ∉ coordSubgroup d S := fun hmem =>
        hx (Finset.mem_image.mpr ⟨x - a, hmem, sub_add_cancel x a⟩)
      simp [a, hnot]
  · ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState]
    rw [← Equiv.sum_comp eqG]
    simp only [Equiv.symm_apply_apply]
    have hprod : ∀ a : ProdGroup d,
        (if x - a ∈ coordSubgroup d S then (1 : ℂ) else 0) *
          star (if y - a ∈ coordSubgroup d S then (1 : ℂ) else 0) =
        if x - a ∈ coordSubgroup d S ∧ y - a ∈ coordSubgroup d S then 1 else 0 := by
      intro a; by_cases hx : x - a ∈ coordSubgroup d S <;>
        by_cases hy : y - a ∈ coordSubgroup d S <;> simp [hx, hy]
    simp_rw [hprod, ← Finset.mul_sum]
    have hcount :
        (∑ a : ProdGroup d,
          if x - a ∈ coordSubgroup d S ∧ y - a ∈ coordSubgroup d S then (1 : ℂ) else 0) =
        if x - y ∈ coordSubgroup d S then (subgroupOrder d S : ℂ) else 0 := by
      by_cases hxy : x - y ∈ coordSubgroup d S
      · simp only [hxy, ↓reduceIte]
        have heq : ∀ a : ProdGroup d,
            (x - a ∈ coordSubgroup d S ∧ y - a ∈ coordSubgroup d S) ↔
              x - a ∈ coordSubgroup d S := fun a => by
          constructor
          · exact And.left
          · intro hxa
            refine ⟨hxa, ?_⟩
            simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hxy hxa ⊢
            intro i hi
            have h1 := hxa i hi
            have h2 := hxy i hi
            simp only [Pi.sub_apply] at h1 h2 ⊢
            have h3 : y i = x i := sub_eq_zero.mp h2 |>.symm
            rw [h3]; exact h1
        simp_rw [heq]
        rw [Finset.sum_boole]
        have hbij : (Finset.univ.filter (fun a : ProdGroup d => x - a ∈ coordSubgroup d S)).card =
            (coordSubgroup d S).card := by
          refine Finset.card_bij (fun a _ => x - a) ?_ ?_ ?_
          · intro a ha; exact (Finset.mem_filter.mp ha).2
          · intro a₁ _ a₂ _ h; exact sub_right_inj.mp h
          · intro g hg
            exact ⟨x - g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hg⟩,
              by simp⟩
        rw [hbij, card_coordSubgroup']
      · simp only [hxy, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hnot : ¬ (x - a ∈ coordSubgroup d S ∧ y - a ∈ coordSubgroup d S) := by
          rintro ⟨hxa, hya⟩
          apply hxy
          simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hya ⊢
          intro i hi
          have h1 := hxa i hi
          have h2 := hya i hi
          simp only [Pi.sub_apply] at h1 h2 ⊢
          have hx1 : x i = a i := sub_eq_zero.mp h1
          have hy1 : y i = a i := sub_eq_zero.mp h2
          rw [hx1, hy1, sub_self]
        simp [hnot]
    rw [hcount]
    unfold subgroupKernel
    dsimp only [c]
    have hmC : (subgroupOrder d S : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    by_cases hxy : x - y ∈ coordSubgroup d S
    · simp only [hxy, ↓reduceIte, mul_one]
      push_cast
      field_simp [hmC]
    · simp [hxy]

/-- Cauchy–Schwarz factor-width lower bound for any complex matrix `K`:
if `HasFactorWidthLe k K`, then `(∑ x y, K x y).re ≤ k * (trace K).re`. -/
private lemma hasFactorWidthLe_quad_le_mul_trace {D : Type*} [Fintype D] [DecidableEq D]
    {k : ℕ} {K : Matrix D D ℂ} (hfw : HasFactorWidthLe k K) :
    (∑ x : D, ∑ y : D, K x y).re ≤ (k : ℝ) * (Matrix.trace K).re := by
  rcases hfw with ⟨m, w, v, hw, hsupp, hEq⟩
  rw [hEq]
  have h1 : (∑ x : D, ∑ y : D,
      (∑ j : Fin m, ((w j : ℝ) : ℂ) • pureState (v j)) x y).re =
      ∑ j : Fin m, w j * ‖∑ x : D, v j x‖ ^ 2 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState]
    have hswap :
        ∑ x : D, ∑ y : D, ∑ j : Fin m, ((w j : ℝ) : ℂ) * (v j x * star (v j y)) =
        ∑ j : Fin m, ∑ x : D, ∑ y : D, ((w j : ℝ) : ℂ) * (v j x * star (v j y)) := by
      trans ∑ x : D, ∑ j : Fin m, ∑ y : D, ((w j : ℝ) : ℂ) * (v j x * star (v j y))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfactor :
        ∑ x : D, ∑ y : D, ((w j : ℝ) : ℂ) * (v j x * star (v j y)) =
        ((w j : ℝ) : ℂ) * ((∑ x : D, v j x) * star (∑ y : D, v j y)) := by
      simp_rw [← Finset.mul_sum, star_sum, Finset.sum_mul]
    rw [hfactor, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have h2 : (Matrix.trace (∑ j : Fin m, ((w j : ℝ) : ℂ) • pureState (v j))).re =
      ∑ j : Fin m, w j * ∑ x : D, ‖v j x‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, pureState]
    rw [Finset.sum_comm, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases hsupp j with ⟨s, hsc, hs⟩
  have hsum_eq : ∑ x : D, v j x = ∑ x ∈ s, v j x := by
    symm; exact Finset.sum_subset (Finset.subset_univ s) fun x _ hx => hs x hx
  have hsq_eq : ∑ x : D, ‖v j x‖ ^ 2 = ∑ x ∈ s, ‖v j x‖ ^ 2 := by
    symm; exact Finset.sum_subset (Finset.subset_univ s) fun x _ hx => by simp [hs x hx]
  rw [hsum_eq, hsq_eq]
  have hcs : ‖∑ x ∈ s, v j x‖ ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, ‖v j x‖ ^ 2 := by
    have htri : ‖∑ x ∈ s, v j x‖ ≤ ∑ x ∈ s, ‖v j x‖ := norm_sum_le _ _
    have hsq : ‖∑ x ∈ s, v j x‖ ^ 2 ≤ (∑ x ∈ s, ‖v j x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcsR : (∑ x ∈ s, (1 : ℝ) * ‖v j x‖) ^ 2 ≤
        (∑ _x ∈ s, (1 : ℝ) ^ 2) * (∑ x ∈ s, ‖v j x‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => ‖v j x‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcsR
    exact le_trans hsq hcsR
  have hscR : (s.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsc
  have hnn : 0 ≤ ∑ x ∈ s, ‖v j x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hle : ‖∑ x ∈ s, v j x‖ ^ 2 ≤ (k : ℝ) * ∑ x ∈ s, ‖v j x‖ ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_right hscR hnn)
  nlinarith [hw j]

/-- **Theorem 1 (Correlated mask kernel trace, quadratic form, and Cauchy–Schwarz lower bound)**:
For any probability law `μ` on masks, `Tr(K_μ) = 1`, `∑_{x,y} (K_μ)_{xy} = Q = E[m(S)]`,
and `HasFactorWidthLe k (K_μ) → Q ≤ k`. -/
theorem maskKernel_trace_quadForm_and_fw_lower {n k : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 1 ≤ d i)
    (μ : Finset (Fin n) → ℝ) (hμ : IsProbLaw μ) :
    Matrix.trace (maskKernel d μ) = 1 ∧
    ∑ x : ProdGroup d, ∑ y : ProdGroup d, maskKernel d μ x y = (maskQ d μ : ℂ) ∧
    (HasFactorWidthLe k (maskKernel d μ) → maskQ d μ ≤ (k : ℝ)) := by
  have hD_pos : 0 < prodDim d := prodDim_pos' d hd
  have hD_ne : (prodDim d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD_pos)
  have hsub_tr : ∀ S : Finset (Fin n), Matrix.trace (subgroupKernel d S) = 1 := fun S => by
    simp only [Matrix.trace, Matrix.diag_apply, subgroupKernel, sub_self]
    have h0 : (0 : ProdGroup d) ∈ coordSubgroup d S := by
      simp [coordSubgroup]
    simp only [h0, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, card_prodGroup',
      nsmul_eq_mul]
    exact mul_inv_cancel₀ hD_ne
  have hsub_quad : ∀ S : Finset (Fin n),
      ∑ x : ProdGroup d, ∑ y : ProdGroup d, subgroupKernel d S x y = (subgroupOrder d S : ℂ) := by
    intro S
    have hrow : ∀ x : ProdGroup d,
        ∑ y : ProdGroup d, (if x - y ∈ coordSubgroup d S then (1 : ℂ) else 0) =
          (subgroupOrder d S : ℂ) := fun x => by
      rw [Finset.sum_boole]
      have hbij : (Finset.univ.filter (fun y : ProdGroup d => x - y ∈ coordSubgroup d S)).card =
          (coordSubgroup d S).card := by
        refine Finset.card_bij (fun y _ => x - y) ?_ ?_ ?_
        · intro y hy; exact (Finset.mem_filter.mp hy).2
        · intro y₁ _ y₂ _ h; exact sub_right_inj.mp h
        · intro g hg
          exact ⟨x - g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hg⟩, by simp⟩
      rw [hbij, card_coordSubgroup']
    simp only [subgroupKernel]
    simp_rw [← Finset.mul_sum, hrow]
    simp only [Finset.sum_const, Finset.card_univ, card_prodGroup', nsmul_eq_mul]
    field_simp [hD_ne]; push_cast; rfl
  have htr : Matrix.trace (maskKernel d μ) = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, maskKernel]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ S : Finset (Fin n), ∑ x : ProdGroup d, subgroupKernel d S x x = 1 := hsub_tr
    simp_rw [this, mul_one]
    exact_mod_cast hμ.2
  have hquad : ∑ x : ProdGroup d, ∑ y : ProdGroup d, maskKernel d μ x y = (maskQ d μ : ℂ) := by
    simp only [maskKernel]
    have hswap :
        ∑ x : ProdGroup d, ∑ y : ProdGroup d, ∑ S : Finset (Fin n), (μ S : ℂ) * subgroupKernel d S x y =
        ∑ S : Finset (Fin n), ∑ x : ProdGroup d, ∑ y : ProdGroup d, (μ S : ℂ) * subgroupKernel d S x y := by
      trans ∑ x : ProdGroup d, ∑ S : Finset (Fin n), ∑ y : ProdGroup d, (μ S : ℂ) * subgroupKernel d S x y
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    simp_rw [← Finset.mul_sum, hsub_quad]
    unfold maskQ; push_cast; rfl
  refine ⟨htr, hquad, fun hfw => ?_⟩
  have hcs := hasFactorWidthLe_quad_le_mul_trace hfw
  rw [hquad, htr] at hcs
  simpa using hcs

/-! ## Section 2: Principal-restriction lower bound `L_- ≤ fw(K_μ)` -/

/-- Projection onto coordinates in `A`, zeroing coordinates outside `A`. -/
def projMask {n : ℕ} (d : Fin n → ℕ) (A : Finset (Fin n)) (x : ProdGroup d) : ProdGroup d :=
  fun i => if i ∈ A then x i else 0

/-- Difference-map matrix `M_A` implementing `⟨0| - ⟨1|` on each `i ∉ A` and identity on `i ∈ A`. -/
def diffMapMat {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] (A : Finset (Fin n)) :
    Matrix (ProdGroup d) (ProdGroup d) ℂ :=
  fun y x =>
    if y = projMask d A x then
      ∏ i ∈ Finset.univ \ A, if x i = 0 then (1 : ℂ) else if x i = 1 then -1 else 0
    else 0

/-- **Theorem 2 (Principal-restriction lower bound, Theorem `thm:downsets` lower half)**:
For every `d i ≥ 2` and every probability law `μ`, `HasFactorWidthLe k (K_μ)` implies
`E[m(S) | S ⊆ A] ≤ k` for every `A` with `Pr(S ⊆ A) > 0`, and hence `L_- ≤ k`. -/
theorem maskKernel_principal_restriction_lower {n k : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (μ : Finset (Fin n) → ℝ) (hμ : IsProbLaw μ)
    (hfw : HasFactorWidthLe k (maskKernel d μ)) :
    maskLMinus d μ ≤ (k : ℝ) := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  have hD_pos : 0 < prodDim d := prodDim_pos' d hd1
  have hneP := validPrincipals_nonempty hμ
  unfold maskLMinus
  simp only [hneP, ↓reduceDIte]
  refine Finset.sup'_le hneP _ fun A hA => ?_
  have hAne : ((supportSet μ).filter (fun S => S ⊆ A)).Nonempty := (Finset.mem_filter.mp hA).2
  let M := diffMapMat d A
  -- Step 1: `M * K_μ * Mᴴ` still has factor width ≤ k.
  have hfwM : HasFactorWidthLe k (M * maskKernel d μ * Mᴴ) := by
    rcases hfw with ⟨m, w, v, hw, hsupp, hEq⟩
    refine ⟨m, w, fun j => M.mulVec (v j), hw, ?_, ?_⟩
    · intro j
      rcases hsupp j with ⟨s, hsc, hs⟩
      refine ⟨s.image (projMask d A), le_trans Finset.card_image_le hsc, fun y hy => ?_⟩
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxs : x ∈ s
      · have hne : y ≠ projMask d A x := fun heq => hy (Finset.mem_image.mpr ⟨x, hxs, heq.symm⟩)
        simp [M, diffMapMat, hne]
      · simp [hs x hxs]
    · rw [hEq, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      ext y z
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
        pureState, star_sum, star_mul']
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
  -- Step 2: Evaluate `Tr(M * K_S * Mᴴ)` and `∑_{y,z} (M * K_S * Mᴴ)_{yz}` for each mask `S`.
  have h0ne1 : ∀ i : Fin n, (0 : ZMod (d i)) ≠ 1 := fun i => by
    have : Fact (1 < d i) := ⟨lt_of_lt_of_le (by decide) (hd i)⟩
    exact zero_ne_one
  let c : ℂ := ((2 : ℂ) ^ (Finset.univ \ A).card) * ((prodDim d : ℝ) : ℂ)⁻¹
  have hM_sub : ∀ S : Finset (Fin n), ∀ y z : ProdGroup d,
      (M * subgroupKernel d S * Mᴴ) y z =
        if (∀ i ∉ A, y i = 0) ∧ (∀ i ∉ A, z i = 0) ∧ S ⊆ A ∧ y - z ∈ coordSubgroup d S then c
        else 0 := by
    intro S y z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, diffMapMat, subgroupKernel]
    by_cases hyA : ∀ i ∉ A, y i = 0
    · by_cases hzA : ∀ i ∉ A, z i = 0
      · -- Express `y = projMask d A x` as `∀ i ∈ A, x i = y i`.
        have hproj_eq : ∀ u x : ProdGroup d, (∀ i ∉ A, u i = 0) →
            (u = projMask d A x ↔ ∀ i ∈ A, x i = u i) := fun u x huA => by
          constructor
          · intro h i hi; have := congr_fun h i; simp [projMask, hi] at this; exact this.symm
          · intro h; ext i; by_cases hi : i ∈ A
            · simp [projMask, hi, h i hi]
            · simp [projMask, hi, huA i hi]
        -- Rewrite double sum as product over coordinates `i : Fin n`!
        let fTerm : ∀ i : Fin n, ZMod (d i) → ZMod (d i) → ℂ := fun i a b =>
          if i ∈ A then
            (if a = y i ∧ b = z i then (if i ∈ S ∨ a = b then 1 else 0) else 0)
          else
            (if a = 0 then (1 : ℂ) else if a = 1 then -1 else 0) *
            (if b = 0 then (1 : ℂ) else if b = 1 then -1 else 0) *
            (if i ∈ S ∨ a = b then 1 else 0)
        have hfactor :
            ∑ x₂ : ProdGroup d,
              (∑ x₁ : ProdGroup d,
                (if y = projMask d A x₁ then
                  ∏ i ∈ Finset.univ \ A, if x₁ i = 0 then (1 : ℂ) else if x₁ i = 1 then -1 else 0
                else 0) *
                (((prodDim d : ℝ) : ℂ)⁻¹ * if x₁ - x₂ ∈ coordSubgroup d S then 1 else 0)) *
              star (if z = projMask d A x₂ then
                ∏ i ∈ Finset.univ \ A, if x₂ i = 0 then (1 : ℂ) else if x₂ i = 1 then -1 else 0
              else 0) =
            ((prodDim d : ℝ) : ℂ)⁻¹ *
              ∏ i : Fin n, ∑ a : ZMod (d i), ∑ b : ZMod (d i), fTerm i a b := by
          simp_rw [Finset.sum_mul]
          -- Pull `((prodDim d : ℝ) : ℂ)⁻¹` out and factor the `ProdGroup d × ProdGroup d` sum.
          have hprod_sum :
              (∏ i : Fin n, ∑ a : ZMod (d i), ∑ b : ZMod (d i), fTerm i a b) =
              ∑ x₁ : ProdGroup d, ∑ x₂ : ProdGroup d, ∏ i : Fin n, fTerm i (x₁ i) (x₂ i) := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Fintype.prod_sum]
          rw [hprod_sum, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          have hstar :
              star (if z = projMask d A x₂ then
                ∏ i ∈ Finset.univ \ A, if x₂ i = 0 then (1 : ℂ) else if x₂ i = 1 then -1 else 0
              else 0) =
              if z = projMask d A x₂ then
                ∏ i ∈ Finset.univ \ A, if x₂ i = 0 then (1 : ℂ) else if x₂ i = 1 then -1 else 0
              else 0 := by
            split_ifs
            · rw [star_prod]; refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
            · simp
          rw [hstar]
          -- Split `∏ i : Fin n, fTerm i (x₁ i) (x₂ i)` into `A` and `univ \ A`.
          have hsplit :
              (∏ i : Fin n, fTerm i (x₁ i) (x₂ i)) =
              (∏ i ∈ A, fTerm i (x₁ i) (x₂ i)) * (∏ i ∈ Finset.univ \ A, fTerm i (x₁ i) (x₂ i)) := by
            rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ A)]
          have hsub_ind :
              (if x₁ - x₂ ∈ coordSubgroup d S then (1 : ℂ) else 0) =
              ∏ i : Fin n, if i ∈ S ∨ x₁ i = x₂ i then (1 : ℂ) else 0 := by
            by_cases hmem : x₁ - x₂ ∈ coordSubgroup d S
            · simp only [hmem, ↓reduceIte]
              symm; refine Finset.prod_eq_one fun i _ => ?_
              by_cases hiS : i ∈ S
              · simp [hiS]
              · have h0 := (Finset.mem_filter.mp hmem).2 i hiS
                simp only [Pi.sub_apply] at h0
                simp [sub_eq_zero.mp h0]
            · simp only [hmem, ↓reduceIte]
              simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and,
                not_forall] at hmem
              rcases hmem with ⟨i0, hi0S, hne⟩
              simp only [Pi.sub_apply] at hne
              have hne' : x₁ i0 ≠ x₂ i0 := fun h => hne (sub_eq_zero.mpr h)
              symm
              exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0S, hne'])
          by_cases h1 : y = projMask d A x₁
          · by_cases h2 : z = projMask d A x₂
            · simp only [h1, h2, ↓reduceIte, hsub_ind]
              rw [hsplit]
              have hA1 : ∀ i ∈ A, x₁ i = y i := (hproj_eq y x₁ hyA).mp h1
              have hA2 : ∀ i ∈ A, x₂ i = z i := (hproj_eq z x₂ hzA).mp h2
              have hprodA : ∏ i ∈ A, fTerm i (x₁ i) (x₂ i) =
                  ∏ i ∈ A, if i ∈ S ∨ x₁ i = x₂ i then (1 : ℂ) else 0 := by
                refine Finset.prod_congr rfl fun i hi => ?_
                simp [fTerm, hi, hA1 i hi, hA2 i hi]
              have hprodAc : ∏ i ∈ Finset.univ \ A, fTerm i (x₁ i) (x₂ i) =
                  (∏ i ∈ Finset.univ \ A, if x₁ i = 0 then (1 : ℂ) else if x₁ i = 1 then -1 else 0) *
                  (∏ i ∈ Finset.univ \ A, if x₂ i = 0 then (1 : ℂ) else if x₂ i = 1 then -1 else 0) *
                  (∏ i ∈ Finset.univ \ A, if i ∈ S ∨ x₁ i = x₂ i then (1 : ℂ) else 0) := by
                rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i hi => ?_
                have hnotA : i ∉ A := (Finset.mem_sdiff.mp hi).2
                simp [fTerm, hnotA]
              have hsplit_ind :
                  (∏ i : Fin n, if i ∈ S ∨ x₁ i = x₂ i then (1 : ℂ) else 0) =
                  (∏ i ∈ A, if i ∈ S ∨ x₁ i = x₂ i then (1 : ℂ) else 0) *
                  (∏ i ∈ Finset.univ \ A, if i ∈ S ∨ x₁ i = x₂ i then (1 : ℂ) else 0) := by
                rw [← Finset.prod_union disjoint_sdiff_self_right,
                  Finset.union_sdiff_of_subset (Finset.subset_univ A)]
              rw [hprodA, hprodAc, hsplit_ind]; ring
            · simp only [h1, h2, ↓reduceIte, mul_zero]
              rw [hsplit]
              have hnot : ¬ ∀ i ∈ A, x₂ i = z i := fun h => h2 ((hproj_eq z x₂ hzA).mpr h)
              push Not at hnot
              rcases hnot with ⟨i0, hi0, hne⟩
              have h0 : ∏ i ∈ A, fTerm i (x₁ i) (x₂ i) = 0 :=
                Finset.prod_eq_zero hi0 (by simp [fTerm, hi0, hne])
              rw [h0]; ring
          · simp only [h1, ↓reduceIte, zero_mul]
            rw [hsplit]
            have hnot : ¬ ∀ i ∈ A, x₁ i = y i := fun h => h1 ((hproj_eq y x₁ hyA).mpr h)
            push Not at hnot
            rcases hnot with ⟨i0, hi0, hne⟩
            have h0 : ∏ i ∈ A, fTerm i (x₁ i) (x₂ i) = 0 :=
              Finset.prod_eq_zero hi0 (by simp [fTerm, hi0, hne])
            rw [h0]; ring
        rw [hfactor]
        -- Evaluate each coordinate factor `∑ a, ∑ b, fTerm i a b`.
        have hcoord : ∀ i : Fin n,
            ∑ a : ZMod (d i), ∑ b : ZMod (d i), fTerm i a b =
              if i ∈ A then (if i ∈ S ∨ y i = z i then 1 else 0)
              else (if i ∈ S then 0 else 2) := fun i => by
          by_cases hiA : i ∈ A
          · simp only [fTerm, hiA, ↓reduceIte]
            have h1 : ∀ a : ZMod (d i),
                (∑ b : ZMod (d i), if a = y i ∧ b = z i then if i ∈ S ∨ a = b then (1 : ℂ) else 0 else 0) =
                if a = y i then if i ∈ S ∨ y i = z i then 1 else 0 else 0 := fun a => by
              by_cases ha : a = y i
              · subst ha; simp
              · simp [ha]
            simp_rw [h1]; simp
          · simp only [fTerm, hiA, ↓reduceIte]
            by_cases hiS : i ∈ S
            · simp only [hiS, true_or, ↓reduceIte, mul_one]
              rw [← Finset.sum_mul_sum]
              have hsum0 : ∑ a : ZMod (d i), (if a = 0 then (1 : ℂ) else if a = 1 then -1 else 0) = 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (d i)))]
                have h1in : (1 : ZMod (d i)) ∈ Finset.univ.erase (0 : ZMod (d i)) :=
                  Finset.mem_erase.mpr ⟨(h0ne1 i).symm, Finset.mem_univ _⟩
                rw [← Finset.add_sum_erase _ _ h1in]
                have hrest : ∑ a ∈ (Finset.univ.erase (0 : ZMod (d i))).erase 1,
                    (if a = 0 then (1 : ℂ) else if a = 1 then -1 else 0) = 0 := by
                  refine Finset.sum_eq_zero fun a ha => ?_
                  have h1 : a ≠ 1 := (Finset.mem_erase.mp ha).1
                  have h0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
                  simp [h0, h1]
                simp [hrest, (h0ne1 i).symm]
              simp [hsum0]
            · simp only [hiS, false_or, ↓reduceIte]
              have hdiag : ∀ a : ZMod (d i),
                  ∑ b : ZMod (d i),
                    (if a = 0 then (1 : ℂ) else if a = 1 then -1 else 0) *
                    (if b = 0 then (1 : ℂ) else if b = 1 then -1 else 0) *
                    (if a = b then 1 else 0) =
                  if a = 0 then 1 else if a = 1 then 1 else 0 := fun a => by
                have : ∀ b : ZMod (d i),
                    (if a = 0 then (1 : ℂ) else if a = 1 then -1 else 0) *
                    (if b = 0 then (1 : ℂ) else if b = 1 then -1 else 0) *
                    (if a = b then 1 else 0) =
                    if b = a then
                      (if a = 0 then (1 : ℂ) else if a = 1 then -1 else 0) *
                      (if a = 0 then (1 : ℂ) else if a = 1 then -1 else 0)
                    else 0 := fun b => by
                  by_cases hba : b = a
                  · subst hba; simp
                  · have hab : a ≠ b := Ne.symm hba; simp [hba, hab]
                simp_rw [this]
                rw [Finset.sum_ite_eq']
                simp only [Finset.mem_univ, ↓reduceIte]
                by_cases ha0 : a = 0
                · simp [ha0]
                · by_cases ha1 : a = 1 <;> simp [ha0, ha1, (h0ne1 i).symm]
              simp_rw [hdiag]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (d i)))]
              have h1in : (1 : ZMod (d i)) ∈ Finset.univ.erase (0 : ZMod (d i)) :=
                Finset.mem_erase.mpr ⟨(h0ne1 i).symm, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ h1in]
              have hrest : ∑ a ∈ (Finset.univ.erase (0 : ZMod (d i))).erase 1,
                  (if a = 0 then (1 : ℂ) else if a = 1 then 1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun a ha => ?_
                have h1 : a ≠ 1 := (Finset.mem_erase.mp ha).1
                have h0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
                simp [h0, h1]
              simp only [↓reduceIte, (h0ne1 i).symm, hrest, add_zero]
              norm_num
        simp_rw [hcoord]
        have hsplit_all :
            (∏ x : Fin n, if x ∈ A then (if x ∈ S ∨ y x = z x then (1 : ℂ) else 0) else if x ∈ S then 0 else 2) =
            (∏ x ∈ A, if x ∈ A then (if x ∈ S ∨ y x = z x then (1 : ℂ) else 0) else if x ∈ S then 0 else 2) *
            (∏ x ∈ Finset.univ \ A, if x ∈ A then (if x ∈ S ∨ y x = z x then (1 : ℂ) else 0) else if x ∈ S then 0 else 2) := by
          rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ A)]
        rw [hsplit_all]
        have hpartA : ∏ i ∈ A, (if i ∈ A then (if i ∈ S ∨ y i = z i then (1 : ℂ) else 0)
            else if i ∈ S then 0 else 2) =
            ∏ i ∈ A, if i ∈ S ∨ y i = z i then (1 : ℂ) else 0 :=
          Finset.prod_congr rfl fun i hi => by simp [hi]
        have hpartAc : ∏ i ∈ Finset.univ \ A, (if i ∈ A then (if i ∈ S ∨ y i = z i then (1 : ℂ) else 0)
            else if i ∈ S then 0 else 2) =
            if S ⊆ A then (2 : ℂ) ^ (Finset.univ \ A).card else 0 := by
          by_cases hSA : S ⊆ A
          · simp only [hSA, ↓reduceIte]
            calc ∏ i ∈ Finset.univ \ A, (if i ∈ A then _ else if i ∈ S then (0 : ℂ) else 2)
                = ∏ _i ∈ Finset.univ \ A, (2 : ℂ) := by
                    refine Finset.prod_congr rfl fun i hi => ?_
                    have hnotA : i ∉ A := (Finset.mem_sdiff.mp hi).2
                    have hnotS : i ∉ S := fun h => hnotA (hSA h)
                    simp [hnotA, hnotS]
              _ = (2 : ℂ) ^ (Finset.univ \ A).card := by simp
          · simp only [hSA, ↓reduceIte]
            rw [Finset.not_subset] at hSA
            rcases hSA with ⟨i0, hi0S, hi0A⟩
            exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i0, hi0A⟩)
              (by simp [hi0A, hi0S])
        rw [hpartA, hpartAc]
        by_cases hSA : S ⊆ A
        · by_cases hyz : y - z ∈ coordSubgroup d S
          · have hprod1 : ∏ i ∈ A, (if i ∈ S ∨ y i = z i then (1 : ℂ) else 0) = 1 := by
              refine Finset.prod_eq_one fun i _ => ?_
              by_cases hiS : i ∈ S
              · simp [hiS]
              · have h0 := (Finset.mem_filter.mp hyz).2 i hiS
                simp only [Pi.sub_apply] at h0
                simp [sub_eq_zero.mp h0]
            have hcond : (∀ i ∉ A, y i = 0) ∧ (∀ i ∉ A, z i = 0) ∧ S ⊆ A ∧ y - z ∈ coordSubgroup d S :=
              ⟨hyA, hzA, hSA, hyz⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hSA),
              ite_eq_left_of_eq_true _ _ (eq_true hcond), hprod1, one_mul]
            dsimp only [c]; ring
          · have hprod0 : ∏ i ∈ A, (if i ∈ S ∨ y i = z i then (1 : ℂ) else 0) = 0 := by
              simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and,
                not_forall] at hyz
              rcases hyz with ⟨i0, hi0S, hne⟩
              simp only [Pi.sub_apply] at hne
              have hi0A : i0 ∈ A := by
                by_contra hnotA
                rw [hyA i0 hnotA, hzA i0 hnotA, sub_self] at hne
                exact hne rfl
              have hne' : y i0 ≠ z i0 := fun h => hne (sub_eq_zero.mpr h)
              exact Finset.prod_eq_zero hi0A (by simp [hi0S, hne'])
            simp only [hSA, hyz, and_false, ↓reduceIte, hprod0, mul_zero, zero_mul]
        · simp only [hSA, false_and, and_false, ↓reduceIte, mul_zero]
      · simp only [hzA, false_and, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun x₂ _ => ?_
        have hne : z ≠ projMask d A x₂ := by
          intro h; apply hzA; intro i hi
          have := congr_fun h i; simp [projMask, hi] at this; exact this
        simp [hne]
    · simp only [hyA, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x₂ _ => ?_
      have h0 : ∑ x₁ : ProdGroup d,
          (if y = projMask d A x₁ then
            ∏ i ∈ Finset.univ \ A, if x₁ i = 0 then (1 : ℂ) else if x₁ i = 1 then -1 else 0
          else 0) * (((prodDim d : ℝ) : ℂ)⁻¹ * if x₁ - x₂ ∈ coordSubgroup d S then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x₁ _ => ?_
        have hne : y ≠ projMask d A x₁ := by
          intro h; apply hyA; intro i hi
          have := congr_fun h i; simp [projMask, hi] at this; exact this
        simp [hne]
      rw [h0, zero_mul]
  -- Step 3: Compute trace and all-ones quadratic form of `M * K_μ * Mᴴ`.
  have hM_lin : ∀ y z : ProdGroup d,
      (M * maskKernel d μ * Mᴴ) y z =
        ∑ S : Finset (Fin n), (μ S : ℂ) * (M * subgroupKernel d S * Mᴴ) y z := by
    intro y z
    simp only [Matrix.mul_apply, maskKernel]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    have h1 : ∀ x₂ : ProdGroup d,
        (∑ x₁ : ProdGroup d, ∑ S : Finset (Fin n), M y x₁ * ((μ S : ℂ) * subgroupKernel d S x₁ x₂) * Mᴴ x₂ z) =
        ∑ S : Finset (Fin n), ∑ x₁ : ProdGroup d, (μ S : ℂ) * (M y x₁ * subgroupKernel d S x₁ x₂ * Mᴴ x₂ z) := fun x₂ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x₁ _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => by
      simp_rw [← Finset.mul_sum]
  have hcardA : (coordSubgroup d A).card = subgroupOrder d A := card_coordSubgroup' d A
  have htr_M : (Matrix.trace (M * maskKernel d μ * Mᴴ)).re =
      (((2 : ℝ) ^ (Finset.univ \ A).card / (prodDim d : ℝ)) * (subgroupOrder d A : ℝ)) *
        ∑ S ∈ (supportSet μ).filter (fun S => S ⊆ A), μ S := by
    simp only [Matrix.trace, Matrix.diag_apply, hM_lin]
    rw [Finset.sum_comm]
    have hS : ∀ S : Finset (Fin n),
        ∑ y : ProdGroup d, (μ S : ℂ) * (M * subgroupKernel d S * Mᴴ) y y =
        if S ⊆ A then (μ S : ℂ) * c * (subgroupOrder d A : ℂ) else 0 := fun S => by
      rw [← Finset.mul_sum]
      simp_rw [hM_sub S]
      have h0S : ∀ y : ProdGroup d, y - y ∈ coordSubgroup d S := fun y => by
        simp [coordSubgroup]
      by_cases hSA : S ⊆ A
      · simp only [hSA, h0S, and_true, and_self, ↓reduceIte]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hflt : Finset.univ.filter (fun y : ProdGroup d => ∀ i ∉ A, y i = 0) =
            coordSubgroup d A := rfl
        rw [hflt, hcardA]; ring
      · simp [hSA]
    simp_rw [hS, ← Finset.sum_filter, Complex.re_sum]
    have hsupp_eq :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ A),
          ((μ S : ℂ) * c * (subgroupOrder d A : ℂ)).re =
        ∑ S ∈ (supportSet μ).filter (fun S => S ⊆ A),
          ((μ S : ℂ) * c * (subgroupOrder d A : ℂ)).re := by
      symm
      refine Finset.sum_subset ?_ fun S hS hnot => ?_
      · intro S hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2⟩
      · have hSA : S ⊆ A := (Finset.mem_filter.mp hS).2
        have hnotS : S ∉ supportSet μ := fun h => hnot (Finset.mem_filter.mpr ⟨h, hSA⟩)
        simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotS
        have h0 : μ S = 0 := le_antisymm hnotS (hμ.1 S)
        simp [h0]
    rw [hsupp_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hc_re : c = ((((2 : ℝ) ^ (Finset.univ \ A).card / (prodDim d : ℝ)) : ℝ) : ℂ) := by
      simp [c, div_eq_mul_inv]
    rw [hc_re]; norm_cast; ring
  have hquad_M : (∑ y : ProdGroup d, ∑ z : ProdGroup d, (M * maskKernel d μ * Mᴴ) y z).re =
      (((2 : ℝ) ^ (Finset.univ \ A).card / (prodDim d : ℝ)) * (subgroupOrder d A : ℝ)) *
        ∑ S ∈ (supportSet μ).filter (fun S => S ⊆ A), μ S * (subgroupOrder d S : ℝ) := by
    simp_rw [hM_lin]
    have hswap :
        ∑ y : ProdGroup d, ∑ z : ProdGroup d, ∑ S : Finset (Fin n), (μ S : ℂ) * (M * subgroupKernel d S * Mᴴ) y z =
        ∑ S : Finset (Fin n), ∑ y : ProdGroup d, ∑ z : ProdGroup d, (μ S : ℂ) * (M * subgroupKernel d S * Mᴴ) y z := by
      trans ∑ y : ProdGroup d, ∑ S : Finset (Fin n), ∑ z : ProdGroup d, (μ S : ℂ) * (M * subgroupKernel d S * Mᴴ) y z
      · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    have hS : ∀ S : Finset (Fin n),
        ∑ y : ProdGroup d, ∑ z : ProdGroup d, (μ S : ℂ) * (M * subgroupKernel d S * Mᴴ) y z =
        if S ⊆ A then (μ S : ℂ) * c * (subgroupOrder d A : ℂ) * (subgroupOrder d S : ℂ) else 0 := by
      intro S
      simp_rw [← Finset.mul_sum, hM_sub S]
      by_cases hSA : S ⊆ A
      · simp only [hSA, true_and, ↓reduceIte]
        have hrow : ∀ y : ProdGroup d,
            ∑ z : ProdGroup d,
              (if (∀ i ∉ A, y i = 0) ∧ (∀ i ∉ A, z i = 0) ∧ y - z ∈ coordSubgroup d S then c else 0) =
            if y ∈ coordSubgroup d A then (subgroupOrder d S : ℂ) * c else 0 := fun y => by
          by_cases hyA : y ∈ coordSubgroup d A
          · have hyA' : ∀ i ∉ A, y i = 0 := (Finset.mem_filter.mp hyA).2
            simp only [hyA, ↓reduceIte]
            have hiff : ∀ z : ProdGroup d,
                ((∀ i ∉ A, y i = 0) ∧ (∀ i ∉ A, z i = 0) ∧ y - z ∈ coordSubgroup d S) ↔
                  y - z ∈ coordSubgroup d S := fun z => by
              constructor
              · exact fun h => h.2.2
              · intro hyz
                refine ⟨hyA', fun i hi => ?_, hyz⟩
                have hiS : i ∉ S := fun h => hi (hSA h)
                have h0 := (Finset.mem_filter.mp hyz).2 i hiS
                simp only [Pi.sub_apply] at h0
                rw [hyA' i hi, zero_sub, neg_eq_zero] at h0
                exact h0
            simp_rw [hiff]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hbij : (Finset.univ.filter (fun z : ProdGroup d => y - z ∈ coordSubgroup d S)).card =
                (coordSubgroup d S).card := by
              refine Finset.card_bij (fun z _ => y - z) ?_ ?_ ?_
              · intro z hz; exact (Finset.mem_filter.mp hz).2
              · intro z₁ _ z₂ _ h; exact sub_right_inj.mp h
              · intro g hg
                exact ⟨y - g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hg⟩, by simp⟩
            rw [hbij, card_coordSubgroup']
          · have hyA' : ¬ ∀ i ∉ A, y i = 0 := fun h =>
              hyA (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
            simp [hyA, hyA']
        simp_rw [hrow]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hflt : Finset.univ.filter (fun y : ProdGroup d => y ∈ coordSubgroup d A) =
            coordSubgroup d A := by ext y; simp
        rw [hflt, hcardA]; ring
      · simp [hSA]
    simp_rw [hS, ← Finset.sum_filter, Complex.re_sum]
    have hsupp_eq :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ A),
          ((μ S : ℂ) * c * (subgroupOrder d A : ℂ) * (subgroupOrder d S : ℂ)).re =
        ∑ S ∈ (supportSet μ).filter (fun S => S ⊆ A),
          ((μ S : ℂ) * c * (subgroupOrder d A : ℂ) * (subgroupOrder d S : ℂ)).re := by
      symm
      refine Finset.sum_subset ?_ fun S hS hnot => ?_
      · intro S hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2⟩
      · have hSA : S ⊆ A := (Finset.mem_filter.mp hS).2
        have hnotS : S ∉ supportSet μ := fun h => hnot (Finset.mem_filter.mpr ⟨h, hSA⟩)
        simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotS
        have h0 : μ S = 0 := le_antisymm hnotS (hμ.1 S)
        simp [h0]
    rw [hsupp_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hc_re : c = ((((2 : ℝ) ^ (Finset.univ \ A).card / (prodDim d : ℝ)) : ℝ) : ℂ) := by
      simp [c, div_eq_mul_inv]
    rw [hc_re]; norm_cast; ring
  have hcs := hasFactorWidthLe_quad_le_mul_trace hfwM
  rw [hquad_M, htr_M] at hcs
  have hscale_pos : 0 < ((2 : ℝ) ^ (Finset.univ \ A).card / (prodDim d : ℝ)) * (subgroupOrder d A : ℝ) := by
    have h1 : (0 : ℝ) < (prodDim d : ℝ) := by exact_mod_cast hD_pos
    have h2 : (0 : ℝ) < (subgroupOrder d A : ℝ) := by exact_mod_cast subgroupOrder_pos' d hd1 A
    positivity
  have hmass_pos : 0 < ∑ S ∈ (supportSet μ).filter (fun S => S ⊆ A), μ S :=
    sum_pos_of_mem_support hAne (Finset.filter_subset _ _)
  unfold condAvg
  rw [div_le_iff₀ hmass_pos]
  nlinarith

/-! ## Section 3: Unconditional capacitated bipartite flow theorem from Hall's condition -/

/-- Valid alternating path of `(u_i, v_{i+1})` pairs starting at `v₀` in flow `f`. -/
private def IsAltPath {U V : Type*} (f : U → V → ℝ) (E : U → V → Prop)
    (v₀ : V) : List (U × V) → Prop
  | [] => True
  | (u, v₁) :: rest => E u v₀ ∧ 0 < f u v₁ ∧ IsAltPath f E v₁ rest

private def altPathEnd {U V : Type*} (v₀ : V) : List (U × V) → V
  | [] => v₀
  | (_, v₁) :: rest => altPathEnd v₁ rest

private lemma isAltPath_append {U V : Type*} {f : U → V → ℝ} {E : U → V → Prop}
    {v₀ : V} {L₁ L₂ : List (U × V)} :
    IsAltPath f E v₀ (L₁ ++ L₂) ↔
      IsAltPath f E v₀ L₁ ∧ IsAltPath f E (altPathEnd v₀ L₁) L₂ := by
  induction L₁ generalizing v₀ with
  | nil => simp [IsAltPath, altPathEnd]
  | cons hd tl ih =>
    rcases hd with ⟨u, v₁⟩
    simp only [List.cons_append, IsAltPath, altPathEnd, ih, and_assoc]

private lemma altPathEnd_append {U V : Type*} (v₀ : V) (L₁ L₂ : List (U × V)) :
    altPathEnd v₀ (L₁ ++ L₂) = altPathEnd (altPathEnd v₀ L₁) L₂ := by
  induction L₁ generalizing v₀ with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨u, v₁⟩; exact ih v₁

private lemma isAltPath_get {U V : Type*} {f : U → V → ℝ} {E : U → V → Prop}
    {v₀ : V} {L : List (U × V)} (hL : IsAltPath f E v₀ L) (i : Fin L.length) :
    let vPrev : V := if _h0 : i.1 = 0 then v₀ else (L[i.1 - 1]'(by omega)).2
    E (L[i.1]).1 vPrev ∧ 0 < f (L[i.1]).1 (L[i.1]).2 := by
  induction L generalizing v₀ with
  | nil => exact Fin.elim0 i
  | cons hd tl ih =>
    rcases hd with ⟨u, v₁⟩
    rcases hL with ⟨hE, hf, htl⟩
    rcases i with ⟨i_val, hi_lt⟩
    cases i_val with
    | zero =>
      simp only [↓reduceDIte, List.getElem_cons_zero]
      exact ⟨hE, hf⟩
    | succ m =>
      have hm : m < tl.length := by simp only [List.length_cons] at hi_lt; omega
      have hrec := ih htl ⟨m, hm⟩
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, List.getElem_cons_succ]
      cases m with
      | zero =>
        simp only [↓reduceDIte] at hrec
        simpa using hrec
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hrec
        simpa using hrec

private lemma altPathEnd_eq_take {U V : Type*} (v₀ : V) (L : List (U × V)) (i : ℕ) (hi : i ≤ L.length) :
    altPathEnd v₀ (L.take i) =
      if _h0 : i = 0 then v₀ else (L[i - 1]'(by omega)).2 := by
  induction L generalizing v₀ i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst this; rfl
  | cons hd tl ih =>
    rcases hd with ⟨u, v₁⟩
    cases i with
    | zero => rfl
    | succ m =>
      simp only [List.take_succ_cons, altPathEnd, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      have hm : m ≤ tl.length := by simpa using hi
      rw [ih v₁ m hm]
      cases m with
      | zero => simp
      | succ m' => simp

/-- **Theorem 3 (Unconditional capacitated bipartite flow from Hall's condition)**:
On any finite bipartite graph `(U, V, E)` with nonnegative supplies `a : U → ℝ` and demands `b : V → ℝ`,
if every `H ⊆ V` satisfies `∑_{v ∈ H} b v ≤ ∑_{u ∈ N(H)} a u`, then there exists a feasible flow
`f : U → V → ℝ` supported on `E` satisfying all demands `∑_u f u v = b v` within supplies `∑_v f u v ≤ a u`. -/
theorem capacitated_bipartite_flow_of_hall {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (E : U → V → Prop) [DecidableRel E]
    (a : U → ℝ) (ha : ∀ u, 0 ≤ a u)
    (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (hHall : ∀ H : Finset V,
      ∑ v ∈ H, b v ≤ ∑ u ∈ Finset.univ.filter (fun u : U => ∃ v ∈ H, E u v), a u) :
    ∃ f : U → V → ℝ,
      (∀ u v, 0 ≤ f u v) ∧
      (∀ u v, ¬ E u v → f u v = 0) ∧
      (∀ u, ∑ v : V, f u v ≤ a u) ∧
      (∀ v, ∑ u : U, f u v = b v) := by
  let F : Set (U → V → ℝ) :=
    {f | (∀ u v, 0 ≤ f u v) ∧ (∀ u v, ¬ E u v → f u v = 0) ∧
         (∀ u, ∑ v : V, f u v ≤ a u) ∧ (∀ v, ∑ u : U, f u v ≤ b v)}
  have hF_sub : F ⊆ Set.pi Set.univ (fun _ => Set.pi Set.univ (fun v => Set.Icc (0 : ℝ) (b v))) := by
    intro f hf u _ v _
    refine ⟨hf.1 u v, ?_⟩
    have hle : f u v ≤ ∑ u' : U, f u' v :=
      Finset.single_le_sum (fun u' _ => hf.1 u' v) (Finset.mem_univ u)
    exact le_trans hle (hf.2.2.2 v)
  have hF_closed : IsClosed F := by
    have h1 : IsClosed {f : U → V → ℝ | ∀ u v, 0 ≤ f u v} := by
      have : {f : U → V → ℝ | ∀ u v, 0 ≤ f u v} = ⋂ u : U, ⋂ v : V, {f | 0 ≤ f u v} := by ext f; simp
      rw [this]
      exact isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_le continuous_const ((continuous_apply v).comp (continuous_apply u))
    have h2 : IsClosed {f : U → V → ℝ | ∀ u v, ¬ E u v → f u v = 0} := by
      have : {f : U → V → ℝ | ∀ u v, ¬ E u v → f u v = 0} =
          ⋂ u : U, ⋂ v : V, ⋂ (_ : ¬ E u v), {f | f u v = 0} := by ext f; simp
      rw [this]
      exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply v).comp (continuous_apply u)) continuous_const
    have h3 : IsClosed {f : U → V → ℝ | ∀ u, ∑ v : V, f u v ≤ a u} := by
      have : {f : U → V → ℝ | ∀ u, ∑ v : V, f u v ≤ a u} =
          ⋂ u : U, {f | ∑ v : V, f u v ≤ a u} := by ext f; simp
      rw [this]
      exact isClosed_iInter fun u =>
        isClosed_le (by fun_prop) continuous_const
    have h4 : IsClosed {f : U → V → ℝ | ∀ v, ∑ u : U, f u v ≤ b v} := by
      have : {f : U → V → ℝ | ∀ v, ∑ u : U, f u v ≤ b v} =
          ⋂ v : V, {f | ∑ u : U, f u v ≤ b v} := by ext f; simp
      rw [this]
      exact isClosed_iInter fun v =>
        isClosed_le (by fun_prop) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hbox_compact : IsCompact (Set.pi Set.univ (fun _ : U => Set.pi Set.univ (fun v : V => Set.Icc (0 : ℝ) (b v)))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hF_compact : IsCompact F := hbox_compact.of_isClosed_subset hF_closed hF_sub
  have hF_ne : F.Nonempty := ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl,
    fun u => by simpa using ha u, fun v => by simpa using hb v⟩
  let obj : (U → V → ℝ) → ℝ := fun f => ∑ u : U, ∑ v : V, f u v
  have hcont : ContinuousOn obj F := (by fun_prop : Continuous obj).continuousOn
  obtain ⟨f, hfF, hfMax⟩ := hF_compact.exists_isMaxOn hF_ne hcont
  refine ⟨f, hfF.1, hfF.2.1, hfF.2.2.1, fun v₀ => ?_⟩
  by_contra hne
  have hv₀_lt : ∑ u : U, f u v₀ < b v₀ := lt_of_le_of_ne (hfF.2.2.2 v₀) hne
  -- Case split on whether an unsaturated `u*` is reachable by an alternating path from `v₀`.
  by_cases hreach : ∃ (k : ℕ) (L : List (U × V)) (uStar : U),
      L.length = k ∧ IsAltPath f E v₀ L ∧ E uStar (altPathEnd v₀ L) ∧ ∑ w : V, f uStar w < a uStar
  · -- Take a shortest alternating path to an unsaturated `uStar`.
    classical
    let k := Nat.find hreach
    have hk_spec := Nat.find_spec hreach
    rcases hk_spec with ⟨L, uStar, hlen, hpath, hEuStar, huStar_lt⟩
    have hk_min : ∀ (k' : ℕ), k' < k →
        ¬ ∃ (L' : List (U × V)) (u' : U),
          L'.length = k' ∧ IsAltPath f E v₀ L' ∧ E u' (altPathEnd v₀ L') ∧ ∑ w : V, f u' w < a u' :=
      fun k' hk' => Nat.find_min hreach hk'
    -- Define the `k + 1` vertices `vs 0 = v₀, ..., vs k = altPathEnd v₀ L` and `k` supply vertices `us 0, ..., us (k-1)`.
    let vs : Fin (k + 1) → V := fun i =>
      if h0 : i.1 = 0 then v₀ else (L[i.1 - 1]'(by omega)).2
    let us : Fin k → U := fun i => (L[i.1]'(by omega)).1
    have hvs_take : ∀ i : Fin (k + 1), altPathEnd v₀ (L.take i.1) = vs i := fun i =>
      altPathEnd_eq_take v₀ L i.1 (by omega)
    have hvs_end : vs ⟨k, Nat.lt_succ_self k⟩ = altPathEnd v₀ L := by
      have htk := hvs_take ⟨k, Nat.lt_succ_self k⟩
      have htake : L.take k = L := by
        have hlen_k : L.length = k := hlen
        rw [← hlen_k, List.take_length]
      change altPathEnd v₀ (L.take k) = vs ⟨k, Nat.lt_succ_self k⟩ at htk
      rw [htake] at htk
      exact htk.symm
    have hstep : ∀ i : Fin k, E (us i) (vs ⟨i.1, by omega⟩) ∧ 0 < f (us i) (vs ⟨i.1 + 1, by omega⟩) := by
      intro i
      have hg := isAltPath_get hpath ⟨i.1, by omega⟩
      refine ⟨hg.1, ?_⟩
      have h1 : vs ⟨i.1 + 1, by omega⟩ = (L[i.1]'(by omega)).2 := by simp [vs]
      rw [h1]; exact hg.2
    -- Minimality implies `vs` is injective, `us` is injective, and `uStar ∉ range us`.
    have hvs_inj : Function.Injective vs := by
      intro i j hij
      by_contra hne_ij
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this hij.symm (Ne.symm hne_ij) (by omega)
      -- Splice out `i .. j` from `L`.
      have hL1 : IsAltPath f E v₀ (L.take i.1) ∧ IsAltPath f E (altPathEnd v₀ (L.take i.1)) (L.drop i.1) := by
        rw [← isAltPath_append, List.take_append_drop]; exact hpath
      have hL2 : IsAltPath f E v₀ (L.take j.1) ∧ IsAltPath f E (altPathEnd v₀ (L.take j.1)) (L.drop j.1) := by
        rw [← isAltPath_append, List.take_append_drop]; exact hpath
      have hend_eq : altPathEnd v₀ (L.take i.1) = altPathEnd v₀ (L.take j.1) := by
        rw [hvs_take i, hvs_take j, hij]
      let L' := L.take i.1 ++ L.drop j.1
      have hpath' : IsAltPath f E v₀ L' :=
        isAltPath_append.mpr ⟨hL1.1, by rw [hend_eq]; exact hL2.2⟩
      have hend' : altPathEnd v₀ L' = altPathEnd v₀ L := by
        rw [altPathEnd_append, hend_eq, ← altPathEnd_append, List.take_append_drop]
      have hlen' : L'.length < k := by
        simp only [L', List.length_append, List.length_take, List.length_drop, hlen]; omega
      exact hk_min L'.length hlen' ⟨L', uStar, rfl, hpath', by rw [hend']; exact hEuStar, huStar_lt⟩
    have huStar_ne : ∀ i : Fin k, us i ≠ uStar := by
      intro i heq
      have hL1 : IsAltPath f E v₀ (L.take i.1) :=
        (isAltPath_append.mp (by rw [List.take_append_drop]; exact hpath)).1
      have hEi : E uStar (altPathEnd v₀ (L.take i.1)) := by
        rw [hvs_take ⟨i.1, by omega⟩, ← heq]; exact (hstep i).1
      have hlen' : (L.take i.1).length < k := by
        rw [List.length_take, hlen]; exact lt_of_le_of_lt (Nat.min_le_left _ _) i.2
      exact hk_min _ hlen' ⟨L.take i.1, uStar, rfl, hL1, hEi, huStar_lt⟩
    have hus_inj : Function.Injective us := by
      intro i j hij
      by_contra hne_ij
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this hij.symm (Ne.symm hne_ij) (by omega)
      have hL1 : IsAltPath f E v₀ (L.take i.1) :=
        (isAltPath_append.mp (by rw [List.take_append_drop]; exact hpath)).1
      have hL2 : IsAltPath f E (altPathEnd v₀ (L.take (j.1 + 1))) (L.drop (j.1 + 1)) :=
        (isAltPath_append.mp (by rw [List.take_append_drop]; exact hpath)).2
      let L' := L.take i.1 ++ [(us i, vs ⟨j.1 + 1, by omega⟩)] ++ L.drop (j.1 + 1)
      have hmid : IsAltPath f E (altPathEnd v₀ (L.take i.1)) [(us i, vs ⟨j.1 + 1, by omega⟩)] := by
        rw [hvs_take ⟨i.1, by omega⟩]
        exact ⟨(hstep i).1, by rw [hij]; exact (hstep j).2, trivial⟩
      have hmid_end : altPathEnd v₀ (L.take i.1 ++ [(us i, vs ⟨j.1 + 1, by omega⟩)]) =
          altPathEnd v₀ (L.take (j.1 + 1)) := by
        rw [altPathEnd_append, hvs_take ⟨j.1 + 1, by omega⟩]; rfl
      have hpath' : IsAltPath f E v₀ L' := by
        rw [isAltPath_append]
        exact ⟨isAltPath_append.mpr ⟨hL1, hmid⟩, by rw [hmid_end]; exact hL2⟩
      have hend' : altPathEnd v₀ L' = altPathEnd v₀ L := by
        rw [altPathEnd_append, hmid_end, ← altPathEnd_append, List.take_append_drop]
      have hlen' : L'.length < k := by
        simp only [L', List.length_append, List.length_cons, List.length_nil,
          List.length_take, List.length_drop, hlen]; omega
      exact hk_min L'.length hlen' ⟨L', uStar, rfl, hpath', by rw [hend']; exact hEuStar, huStar_lt⟩
    -- Choose positive augmentation step `ε`.
    let S_eps : Finset ℝ :=
      {b v₀ - ∑ u : U, f u v₀, a uStar - ∑ w : V, f uStar w} ∪
      Finset.univ.image (fun i : Fin k => f (us i) (vs ⟨i.1 + 1, by omega⟩))
    have hS_ne : S_eps.Nonempty := ⟨b v₀ - ∑ u : U, f u v₀, by simp [S_eps]⟩
    let ε : ℝ := S_eps.min' hS_ne
    have hε_pos : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro r hr
      simp only [S_eps, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hr
      rcases hr with (rfl | rfl) | ⟨i, rfl⟩
      · linarith
      · linarith
      · exact (hstep i).2
    have hε_b : ε ≤ b v₀ - ∑ u : U, f u v₀ := Finset.min'_le _ _ (by simp [S_eps])
    have hε_a : ε ≤ a uStar - ∑ w : V, f uStar w := Finset.min'_le _ _ (by simp [S_eps])
    have hε_f : ∀ i : Fin k, ε ≤ f (us i) (vs ⟨i.1 + 1, by omega⟩) := fun i =>
      Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    -- Augmented flow `f'`.
    let f' : U → V → ℝ := fun u v =>
      f u v + (if u = uStar ∧ v = vs ⟨k, Nat.lt_succ_self k⟩ then ε else 0) +
      ∑ i : Fin k, ((if u = us i ∧ v = vs ⟨i.1, by omega⟩ then ε else 0) -
                    (if u = us i ∧ v = vs ⟨i.1 + 1, by omega⟩ then ε else 0))
    have hf'_mem : f' ∈ F := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v
        have hsum_ge : -f u v ≤ ∑ i : Fin k,
            ((if u = us i ∧ v = vs ⟨i.1, by omega⟩ then ε else 0) -
             (if u = us i ∧ v = vs ⟨i.1 + 1, by omega⟩ then ε else 0)) := by
          by_cases hex : ∃ i : Fin k, u = us i ∧ v = vs ⟨i.1 + 1, by omega⟩
          · rcases hex with ⟨i0, rfl, rfl⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have hne_i0 : vs ⟨i0.1 + 1, by omega⟩ ≠ vs ⟨i0.1, by omega⟩ := fun h => by
              have := hvs_inj h; simp at this
            have hrest : ∀ i ∈ Finset.univ.erase i0,
                0 ≤ (if us i0 = us i ∧ vs ⟨i0.1 + 1, by omega⟩ = vs ⟨i.1, by omega⟩ then ε else 0) -
                    (if us i0 = us i ∧ vs ⟨i0.1 + 1, by omega⟩ = vs ⟨i.1 + 1, by omega⟩ then ε else 0) := by
              intro i hi
              have hne_u : us i0 ≠ us i := fun h => (Finset.mem_erase.mp hi).1 (hus_inj h).symm
              simp [hne_u]
            have h0le : 0 ≤ ∑ i ∈ Finset.univ.erase i0,
                ((if us i0 = us i ∧ vs ⟨i0.1 + 1, by omega⟩ = vs ⟨i.1, by omega⟩ then ε else 0) -
                 (if us i0 = us i ∧ vs ⟨i0.1 + 1, by omega⟩ = vs ⟨i.1 + 1, by omega⟩ then ε else 0)) :=
              Finset.sum_nonneg hrest
            have hi0_val :
                (if us i0 = us i0 ∧ vs ⟨i0.1 + 1, by omega⟩ = vs ⟨i0.1, by omega⟩ then ε else 0) -
                (if us i0 = us i0 ∧ vs ⟨i0.1 + 1, by omega⟩ = vs ⟨i0.1 + 1, by omega⟩ then ε else 0) = -ε := by
              simp [hne_i0]
            rw [hi0_val]; linarith [hε_f i0]
          · push Not at hex
            have hnn : 0 ≤ ∑ i : Fin k,
                ((if u = us i ∧ v = vs ⟨i.1, by omega⟩ then ε else 0) -
                 (if u = us i ∧ v = vs ⟨i.1 + 1, by omega⟩ then ε else 0)) := by
              refine Finset.sum_nonneg fun i _ => ?_
              have hnot : ¬ (u = us i ∧ v = vs ⟨i.1 + 1, by omega⟩) := by
                rintro ⟨h1, h2⟩; exact hex i h1 h2
              simp only [hnot, ↓reduceIte, sub_zero]
              split_ifs <;> linarith
            linarith [hfF.1 u v]
        have h1 : 0 ≤ if u = uStar ∧ v = vs ⟨k, Nat.lt_succ_self k⟩ then ε else 0 := by
          split_ifs <;> linarith
        dsimp only [f']; linarith
      · intro u v hnotE
        dsimp only [f']
        have hf0 := hfF.2.1 u v hnotE
        have h1 : ¬ (u = uStar ∧ v = vs ⟨k, Nat.lt_succ_self k⟩) := by
          rintro ⟨rfl, rfl⟩; rw [hvs_end] at hnotE; exact hnotE hEuStar
        have h2 : ∑ i : Fin k,
            ((if u = us i ∧ v = vs ⟨i.1, by omega⟩ then ε else 0) -
             (if u = us i ∧ v = vs ⟨i.1 + 1, by omega⟩ then ε else 0)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have ha1 : ¬ (u = us i ∧ v = vs ⟨i.1, by omega⟩) := by
            rintro ⟨rfl, rfl⟩; exact hnotE (hstep i).1
          have ha2 : ¬ (u = us i ∧ v = vs ⟨i.1 + 1, by omega⟩) := by
            rintro ⟨rfl, rfl⟩
            have hpos := (hstep i).2
            linarith
          simp [ha1, ha2]
        simp [hf0, h1, h2]
      · intro u
        have hsum : ∑ v : V, f' u v =
            (∑ v : V, f u v) + (if u = uStar then ε else 0) := by
          dsimp only [f']
          simp_rw [Finset.sum_add_distrib]
          have h1 : ∑ v : V, (if u = uStar ∧ v = vs ⟨k, Nat.lt_succ_self k⟩ then ε else 0) =
              if u = uStar then ε else 0 := by
            by_cases hu : u = uStar <;> simp [hu]
          have h2 : ∑ v : V, ∑ i : Fin k,
              ((if u = us i ∧ v = vs ⟨i.1, by omega⟩ then ε else 0) -
               (if u = us i ∧ v = vs ⟨i.1 + 1, by omega⟩ then ε else 0)) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [Finset.sum_sub_distrib]
            by_cases hu : u = us i <;> simp [hu]
          rw [h1, h2, add_zero]
        rw [hsum]
        by_cases hu : u = uStar
        · subst hu; simp only [↓reduceIte]; linarith
        · simp only [hu, ↓reduceIte, add_zero]; exact hfF.2.2.1 u
      · intro v
        have hsum : ∑ u : U, f' u v =
            (∑ u : U, f u v) + (if v = v₀ then ε else 0) := by
          dsimp only [f']
          simp_rw [Finset.sum_add_distrib]
          have h1 : ∑ u : U, (if u = uStar ∧ v = vs ⟨k, Nat.lt_succ_self k⟩ then ε else 0) =
              if v = vs ⟨k, Nat.lt_succ_self k⟩ then ε else 0 := by
            by_cases hv : v = vs ⟨k, Nat.lt_succ_self k⟩ <;> simp [hv]
          have h2 : ∑ u : U, ∑ i : Fin k,
              ((if u = us i ∧ v = vs ⟨i.1, by omega⟩ then ε else 0) -
               (if u = us i ∧ v = vs ⟨i.1 + 1, by omega⟩ then ε else 0)) =
              ∑ i : Fin k, ((if v = vs ⟨i.1, by omega⟩ then ε else 0) -
                            (if v = vs ⟨i.1 + 1, by omega⟩ then ε else 0)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_sub_distrib]
            congr 1
            · by_cases hv : v = vs ⟨i.1, by omega⟩ <;> simp [hv]
            · by_cases hv : v = vs ⟨i.1 + 1, by omega⟩ <;> simp [hv]
          -- Telescoping sum over `i : Fin k`!
          have htele :
              (if v = vs ⟨k, Nat.lt_succ_self k⟩ then ε else 0) +
              ∑ i : Fin k, ((if v = vs ⟨i.1, by omega⟩ then ε else 0) -
                            (if v = vs ⟨i.1 + 1, by omega⟩ then ε else 0)) =
              if v = vs ⟨0, Nat.zero_lt_succ k⟩ then ε else 0 := by
            let g : ℕ → ℝ := fun j => if hj : j < k + 1 then (if v = vs ⟨j, hj⟩ then ε else 0) else 0
            have hg : ∀ i : Fin k,
                (if v = vs ⟨i.1, by omega⟩ then ε else 0) -
                (if v = vs ⟨i.1 + 1, by omega⟩ then ε else 0) = -(g (i.1 + 1) - g i.1) := fun i => by
              simp [g, i.2]
            simp_rw [hg, Finset.sum_neg_distrib]
            have hsum_range : ∑ i : Fin k, (g (i.1 + 1) - g i.1) = g k - g 0 := by
              rw [Fin.sum_univ_eq_sum_range (fun j => g (j + 1) - g j) k]
              exact Finset.sum_range_sub g k
            rw [hsum_range]
            simp [g]
          rw [h1, h2, add_assoc, htele]
          simp [vs]
        rw [hsum]
        by_cases hv : v = v₀
        · subst hv; simp only [↓reduceIte]; linarith
        · simp only [hv, ↓reduceIte, add_zero]; exact hfF.2.2.2 v
    have hobj_gt : obj f < obj f' := by
      have heq : obj f' = obj f + ε := by
        dsimp only [obj, f']
        simp_rw [Finset.sum_add_distrib]
        have h1 : ∑ u : U, ∑ v : V, (if u = uStar ∧ v = vs ⟨k, Nat.lt_succ_self k⟩ then ε else 0) = ε := by
          have : ∀ u : U, ∑ v : V, (if u = uStar ∧ v = vs ⟨k, Nat.lt_succ_self k⟩ then ε else 0) =
              if u = uStar then ε else 0 := fun u => by by_cases hu : u = uStar <;> simp [hu]
          simp_rw [this]; simp
        have h2 : ∑ u : U, ∑ v : V, ∑ i : Fin k,
            ((if u = us i ∧ v = vs ⟨i.1, by omega⟩ then ε else 0) -
             (if u = us i ∧ v = vs ⟨i.1 + 1, by omega⟩ then ε else 0)) = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Finset.sum_sub_distrib]
          by_cases hu : u = us i <;> simp [hu]
        rw [h1, h2, add_zero]
      linarith
    have hle : obj f' ≤ obj f := hfMax hf'_mem
    linarith
  · -- No unsaturated `u*` is reachable: reachable set `R_V` violates Hall's condition!
    classical
    let R_V : Finset V := Finset.univ.filter (fun v => ∃ L : List (U × V), IsAltPath f E v₀ L ∧ altPathEnd v₀ L = v)
    let R_U : Finset U := Finset.univ.filter (fun u => ∃ v ∈ R_V, E u v)
    have hv₀_mem : v₀ ∈ R_V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨[], trivial, rfl⟩⟩
    have hRU_sat : ∀ u ∈ R_U, ∑ v : V, f u v = a u := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨v, hvRV, hEuv⟩
      rcases (Finset.mem_filter.mp hvRV).2 with ⟨L, hL, hend⟩
      by_contra hne_u
      have hlt_u : ∑ v' : V, f u v' < a u := lt_of_le_of_ne (hfF.2.2.1 u) hne_u
      exact hreach ⟨L.length, L, u, rfl, hL, by rw [hend]; exact hEuv, hlt_u⟩
    have hRU_zero_out : ∀ u ∈ R_U, ∀ v : V, v ∉ R_V → f u v = 0 := by
      intro u hu v hv_not
      by_contra hne0
      have hpos : 0 < f u v := lt_of_le_of_ne (hfF.1 u v) (Ne.symm hne0)
      rcases (Finset.mem_filter.mp hu).2 with ⟨v₁, hv₁RV, hEuv₁⟩
      rcases (Finset.mem_filter.mp hv₁RV).2 with ⟨L, hL, hend⟩
      apply hv_not
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨L ++ [(u, v)], ?_, ?_⟩⟩
      · exact isAltPath_append.mpr ⟨hL, by rw [hend]; exact ⟨hEuv₁, hpos, trivial⟩⟩
      · rw [altPathEnd_append]; rfl
    have hsum_RU : ∑ u ∈ R_U, a u = ∑ u ∈ R_U, ∑ v ∈ R_V, f u v := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← hRU_sat u hu]
      symm
      exact Finset.sum_subset (Finset.subset_univ R_V) fun v _ hv => hRU_zero_out u hu v hv
    have hsum_le : ∑ u ∈ R_U, ∑ v ∈ R_V, f u v ≤ ∑ v ∈ R_V, ∑ u : U, f u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ =>
        Finset.sum_le_univ_sum_of_nonneg (fun u => hfF.1 u v)
    have hsum_lt : ∑ v ∈ R_V, ∑ u : U, f u v < ∑ v ∈ R_V, b v :=
      Finset.sum_lt_sum (fun v _ => hfF.2.2.2 v) ⟨v₀, hv₀_mem, hv₀_lt⟩
    have hHall_RV := hHall R_V
    linarith

/-! ## Section 4: One-block downset upper bound (Theorem `thm:downsets` upper half) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (One-block downset upper bound, Theorem `thm:downsets` upper half)**:
For any probability law `μ` on masks with `d i ≥ 2`:
1. There exists an integer `k < 2 L_+` with `HasFactorWidthLe k (maskKernel d μ)`.
2. For any integer `k ≥ L_+` divisible by every subgroup order `m(V) < L_+` in `supportSet μ`,
   `HasFactorWidthLe k (maskKernel d μ)`. -/
theorem thm_downsets_upper_bound {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (μ : Finset (Fin n) → ℝ) (hμ : IsProbLaw μ) :
    (∃ k : ℕ, (k : ℝ) < 2 * maskLPlus d μ ∧ HasFactorWidthLe k (maskKernel d μ)) ∧
    (∀ k : ℕ, maskLPlus d μ ≤ (k : ℝ) →
      (∀ V ∈ supportSet μ, (subgroupOrder d V : ℝ) < maskLPlus d μ → subgroupOrder d V ∣ k) →
      HasFactorWidthLe k (maskKernel d μ)) := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  have hQ_ge1 : 1 ≤ maskLPlus d μ := by
    have h := maskQ_le_maskLMinus_le_maskLPlus d hd1 hμ; linarith
  let L := maskLPlus d μ
  let P := supportSet μ
  let U := {V : Finset (Fin n) // V ∈ P ∧ (subgroupOrder d V : ℝ) < L}
  let W_hi := {W : Finset (Fin n) // W ∈ P ∧ L < (subgroupOrder d W : ℝ)}
  let E : U → W_hi → Prop := fun V W => V.1 ⊂ W.1
  let a : U → ℝ := fun V => μ V.1 * (L - (subgroupOrder d V.1 : ℝ))
  let b : W_hi → ℝ := fun W => μ W.1 * ((subgroupOrder d W.1 : ℝ) - L)
  have ha : ∀ V : U, 0 ≤ a V := fun V =>
    mul_nonneg (hμ.1 V.1) (le_of_lt (sub_pos.mpr V.2.2))
  have hb : ∀ W : W_hi, 0 ≤ b W := fun W =>
    mul_nonneg (hμ.1 W.1) (le_of_lt (sub_pos.mpr W.2.2))
  -- Verify Hall's condition from the downset inequality on the downward closure of `H`.
  have hHall : ∀ H : Finset W_hi,
      ∑ W ∈ H, b W ≤ ∑ V ∈ Finset.univ.filter (fun V : U => ∃ W ∈ H, E V W), a V := by
    intro H
    by_cases hH : H.Nonempty
    · let I : Finset (Finset (Fin n)) := P.filter (fun S => ∃ W ∈ H, S ⊆ W.1)
      have hIne : I.Nonempty := by
        rcases hH with ⟨W, hWH⟩
        exact ⟨W.1, Finset.mem_filter.mpr ⟨W.2.1, W, hWH, Finset.Subset.rfl⟩⟩
      have hIdown : IsDownsetOn P I := by
        refine ⟨Finset.filter_subset _ _, fun S hS T hTP hTS => ?_⟩
        rcases (Finset.mem_filter.mp hS).2 with ⟨W, hWH, hSW⟩
        exact Finset.mem_filter.mpr ⟨hTP, W, hWH, hTS.trans hSW⟩
      have hL_ge : condAvg d μ I ≤ L := condAvg_downset_le_maskLPlus d hμ I hIne hIdown
      have hmass_pos : 0 < ∑ S ∈ I, μ S := sum_pos_of_mem_support hIne hIdown.1
      have hdown_ineq : ∑ S ∈ I, μ S * ((subgroupOrder d S : ℝ) - L) ≤ 0 := by
        have h1 : ∑ S ∈ I, μ S * (subgroupOrder d S : ℝ) ≤ L * ∑ S ∈ I, μ S :=
          (div_le_iff₀ hmass_pos).mp hL_ge
        have h2 : ∑ S ∈ I, μ S * ((subgroupOrder d S : ℝ) - L) =
            (∑ S ∈ I, μ S * (subgroupOrder d S : ℝ)) - L * ∑ S ∈ I, μ S := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun S _ => by ring
        linarith
      -- Split `I` into `m(S) < L` (⊂ `N(H)`), `m(S) = L` (zero), and `m(S) > L` (⊇ `H`).
      let I_lo := I.filter (fun S => (subgroupOrder d S : ℝ) < L)
      let I_hi := I.filter (fun S => L < (subgroupOrder d S : ℝ))
      have hsplit : ∑ S ∈ I, μ S * ((subgroupOrder d S : ℝ) - L) =
          (∑ S ∈ I_hi, μ S * ((subgroupOrder d S : ℝ) - L)) -
          (∑ S ∈ I_lo, μ S * (L - (subgroupOrder d S : ℝ))) := by
        have hdisj : Disjoint I_hi I_lo := by
          rw [Finset.disjoint_left]
          intro S h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        have hsub : I_hi ∪ I_lo ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hzero : ∀ S ∈ I, S ∉ I_hi ∪ I_lo → μ S * ((subgroupOrder d S : ℝ) - L) = 0 := by
          intro S hS hnot
          have h1 : ¬ L < (subgroupOrder d S : ℝ) := fun h =>
            hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, h⟩))
          have h2 : ¬ (subgroupOrder d S : ℝ) < L := fun h =>
            hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, h⟩))
          have heq : (subgroupOrder d S : ℝ) = L := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
          simp [heq]
        rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
        have hneg : ∑ S ∈ I_lo, μ S * ((subgroupOrder d S : ℝ) - L) =
            -(∑ S ∈ I_lo, μ S * (L - (subgroupOrder d S : ℝ))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun S _ => by ring
        rw [hneg, sub_eq_add_neg]
      have hH_le_Ihi : ∑ W ∈ H, b W ≤ ∑ S ∈ I_hi, μ S * ((subgroupOrder d S : ℝ) - L) := by
        have hmap : ∑ W ∈ H, b W = ∑ S ∈ H.image Subtype.val, μ S * ((subgroupOrder d S : ℝ) - L) := by
          rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
        rw [hmap]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun S hS _ => ?_)
        · intro S hS
          rcases Finset.mem_image.mp hS with ⟨W, hWH, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨W.2.1, W, hWH, Finset.Subset.rfl⟩, W.2.2⟩
        · exact mul_nonneg (hμ.1 S) (le_of_lt (sub_pos.mpr (Finset.mem_filter.mp hS).2))
      have hIlo_eq_NH :
          ∑ S ∈ I_lo, μ S * (L - (subgroupOrder d S : ℝ)) =
          ∑ V ∈ Finset.univ.filter (fun V : U => ∃ W ∈ H, E V W), a V := by
        symm
        refine Finset.sum_bij (fun V _ => V.1) ?_ ?_ ?_ ?_
        · intro V hV
          rcases (Finset.mem_filter.mp hV).2 with ⟨W, hWH, hVW⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨V.2.1, W, hWH, hVW.subset⟩, V.2.2⟩
        · intro V₁ _ V₂ _ h; exact Subtype.ext h
        · intro S hS
          have hSI := (Finset.mem_filter.mp hS).1
          have hSP := (Finset.mem_filter.mp hSI).1
          have hSlt := (Finset.mem_filter.mp hS).2
          rcases (Finset.mem_filter.mp hSI).2 with ⟨W, hWH, hSW⟩
          have hne : S ≠ W.1 := fun heq => by rw [heq] at hSlt; linarith [W.2.2]
          refine ⟨⟨S, hSP, hSlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, W, hWH,
            ssubset_iff_subset_ne.mpr ⟨hSW, hne⟩⟩, rfl⟩
        · intro _ _; rfl
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hH, Finset.sum_empty]
      exact Finset.sum_nonneg fun V _ => ha V
  -- Apply capacitated bipartite flow theorem!
  obtain ⟨f, hf0, hfE, hfa, hfb⟩ := capacitated_bipartite_flow_of_hall E a ha b hb hHall
  -- Prove a unified sufficient condition for `HasFactorWidthLe k (maskKernel d μ)`.
  have hmain : ∀ k : ℕ, L ≤ (k : ℝ) →
      (∀ V : U, (∀ W : W_hi, 0 < f V W →
        let q : ℝ := L / (subgroupOrder d V.1 : ℝ)
        (if q = (Nat.floor q : ℝ) then Nat.floor q * subgroupOrder d V.1 ≤ k
         else (Nat.floor q + 1) * subgroupOrder d V.1 ≤ k))) →
      HasFactorWidthLe k (maskKernel d μ) := by
    intro k hkL hk_pair
    -- Decompose `maskKernel d μ` into neutral masks + unmatched low masks + matched `(V, W)` pairs.
    let K_neut : Matrix (ProdGroup d) (ProdGroup d) ℂ :=
      ∑ S ∈ P.filter (fun S => (subgroupOrder d S : ℝ) = L),
        (μ S : ℂ) • subgroupKernel d S
    let K_rem : Matrix (ProdGroup d) (ProdGroup d) ℂ :=
      ∑ V : U, (((a V - ∑ W : W_hi, f V W) / (L - (subgroupOrder d V.1 : ℝ)) : ℝ) : ℂ) •
        subgroupKernel d V.1
    let K_pair : U → W_hi → Matrix (ProdGroup d) (ProdGroup d) ℂ := fun V W =>
      ((f V W / (L - (subgroupOrder d V.1 : ℝ)) : ℝ) : ℂ) • subgroupKernel d V.1 +
      ((f V W / ((subgroupOrder d W.1 : ℝ) - L) : ℝ) : ℂ) • subgroupKernel d W.1
    have hdecomp : maskKernel d μ = K_neut + K_rem + ∑ V : U, ∑ W : W_hi, K_pair V W := by
      ext x y
      simp only [maskKernel, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        K_neut, K_rem, K_pair]
      -- Simplify `∑ V, ∑ W, K_pair V W` into V-part and W-part.
      have hpair_split :
          ∑ V : U, ∑ W : W_hi,
            (((f V W / (L - (subgroupOrder d V.1 : ℝ)) : ℝ) : ℂ) * subgroupKernel d V.1 x y +
             ((f V W / ((subgroupOrder d W.1 : ℝ) - L) : ℝ) : ℂ) * subgroupKernel d W.1 x y) =
          (∑ V : U, (((∑ W : W_hi, f V W) / (L - (subgroupOrder d V.1 : ℝ)) : ℝ) : ℂ) *
            subgroupKernel d V.1 x y) +
          (∑ W : W_hi, (((∑ V : U, f V W) / ((subgroupOrder d W.1 : ℝ) - L) : ℝ) : ℂ) *
            subgroupKernel d W.1 x y) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun V _ => ?_
          rw [← Finset.sum_mul, Finset.sum_div]; push_cast; rfl
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [← Finset.sum_mul, Finset.sum_div]; push_cast; rfl
      rw [hpair_split]
      -- Combine `K_rem` with V-part of `K_pair` → `∑ V : U, μ V * K_V`.
      have hV_comb :
          (∑ V : U, (((a V - ∑ W : W_hi, f V W) / (L - (subgroupOrder d V.1 : ℝ)) : ℝ) : ℂ) *
            subgroupKernel d V.1 x y) +
          (∑ V : U, (((∑ W : W_hi, f V W) / (L - (subgroupOrder d V.1 : ℝ)) : ℝ) : ℂ) *
            subgroupKernel d V.1 x y) =
          ∑ V : U, (μ V.1 : ℂ) * subgroupKernel d V.1 x y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun V _ => ?_
        have hden : L - (subgroupOrder d V.1 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr V.2.2)
        have hreal : (a V - ∑ W : W_hi, f V W) / (L - (subgroupOrder d V.1 : ℝ)) +
            (∑ W : W_hi, f V W) / (L - (subgroupOrder d V.1 : ℝ)) = μ V.1 := by
          dsimp only [a]; field_simp [hden]; ring
        rw [← add_mul, ← Complex.ofReal_add, hreal]
      have hW_comb :
          ∑ W : W_hi, (((∑ V : U, f V W) / ((subgroupOrder d W.1 : ℝ) - L) : ℝ) : ℂ) *
            subgroupKernel d W.1 x y =
          ∑ W : W_hi, (μ W.1 : ℂ) * subgroupKernel d W.1 x y := by
        refine Finset.sum_congr rfl fun W _ => ?_
        have hden : (subgroupOrder d W.1 : ℝ) - L ≠ 0 := ne_of_gt (sub_pos.mpr W.2.2)
        have hreal : (∑ V : U, f V W) / ((subgroupOrder d W.1 : ℝ) - L) = μ W.1 := by
          rw [hfb W]; dsimp only [b]; field_simp [hden]
        rw [hreal]
      -- Reassemble `P` from `P_neut`, `U`, `W_hi`.
      have hsum_P : ∑ S : Finset (Fin n), (μ S : ℂ) * subgroupKernel d S x y =
          ∑ S ∈ P, (μ S : ℂ) * subgroupKernel d S x y := by
        symm
        refine Finset.sum_subset (Finset.subset_univ P) fun S _ hnot => ?_
        simp only [P, supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have h0 : μ S = 0 := le_antisymm hnot (hμ.1 S)
        rw [h0, Complex.ofReal_zero, zero_mul]
      have hU_eq : ∑ V : U, (μ V.1 : ℂ) * subgroupKernel d V.1 x y =
          ∑ S ∈ P.filter (fun S => (subgroupOrder d S : ℝ) < L),
            (μ S : ℂ) * subgroupKernel d S x y := by
        refine Finset.sum_bij (fun V _ => V.1) (fun V _ => Finset.mem_filter.mpr V.2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun S hS => ⟨⟨S, Finset.mem_filter.mp hS⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hW_eq : ∑ W : W_hi, (μ W.1 : ℂ) * subgroupKernel d W.1 x y =
          ∑ S ∈ P.filter (fun S => L < (subgroupOrder d S : ℝ)),
            (μ S : ℂ) * subgroupKernel d S x y := by
        refine Finset.sum_bij (fun W _ => W.1) (fun W _ => Finset.mem_filter.mpr W.2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun S hS => ⟨⟨S, Finset.mem_filter.mp hS⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hP_part :
          ∑ S ∈ P, (μ S : ℂ) * subgroupKernel d S x y =
          (∑ S ∈ P.filter (fun S => (subgroupOrder d S : ℝ) = L), (μ S : ℂ) * subgroupKernel d S x y) +
          (∑ S ∈ P.filter (fun S => (subgroupOrder d S : ℝ) < L), (μ S : ℂ) * subgroupKernel d S x y) +
          (∑ S ∈ P.filter (fun S => L < (subgroupOrder d S : ℝ)), (μ S : ℂ) * subgroupKernel d S x y) := by
        rw [← Finset.sum_union, ← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext S
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hS
            rcases lt_trichotomy (subgroupOrder d S : ℝ) L with hlt | heq | hgt
            · left; right; exact ⟨hS, hlt⟩
            · left; left; exact ⟨hS, heq⟩
            · right; exact ⟨hS, hgt⟩
          · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
        · rw [Finset.disjoint_left]; intro S h1 h2
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · linarith [(Finset.mem_filter.mp h1').2, (Finset.mem_filter.mp h2).2]
          · linarith [(Finset.mem_filter.mp h1').2, (Finset.mem_filter.mp h2).2]
        · rw [Finset.disjoint_left]; intro S h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [hsum_P, hP_part, ← hU_eq, ← hW_eq, ← hV_comb, ← hW_comb]; ring
    rw [hdecomp]
    refine hasFactorWidthLe_add (hasFactorWidthLe_add ?_ ?_) ?_
    · -- `K_neut`
      refine hasFactorWidthLe_sum _ _ fun S hS => ?_
      have hm_le : subgroupOrder d S ≤ k := by
        have : (subgroupOrder d S : ℝ) ≤ (k : ℝ) := by
          rw [(Finset.mem_filter.mp hS).2]; exact hkL
        exact_mod_cast this
      exact hasFactorWidthLe_smul (hμ.1 S)
        (hasFactorWidthLe_mono hm_le (subgroupKernel_hasFactorWidthLe d hd1 S))
    · -- `K_rem`
      refine hasFactorWidthLe_sum _ _ fun V _ => ?_
      have hm_le : subgroupOrder d V.1 ≤ k := by
        have : (subgroupOrder d V.1 : ℝ) ≤ (k : ℝ) := le_trans (le_of_lt V.2.2) hkL
        exact_mod_cast this
      have hc_nn : 0 ≤ (a V - ∑ W : W_hi, f V W) / (L - (subgroupOrder d V.1 : ℝ)) :=
        div_nonneg (sub_nonneg.mpr (hfa V)) (le_of_lt (sub_pos.mpr V.2.2))
      exact hasFactorWidthLe_smul hc_nn
        (hasFactorWidthLe_mono hm_le (subgroupKernel_hasFactorWidthLe d hd1 V.1))
    · -- `∑ V, ∑ W, K_pair V W`
      refine hasFactorWidthLe_sum _ _ fun V _ => hasFactorWidthLe_sum _ _ fun W _ => ?_
      by_cases hfpos : 0 < f V W
      · have hVW : V.1 ⊂ W.1 := by
          by_contra hnot; have h0 := hfE V W hnot; linarith
        have hmV_pos : 0 < subgroupOrder d V.1 := subgroupOrder_pos' d hd1 V.1
        have hmV_posR : (0 : ℝ) < (subgroupOrder d V.1 : ℝ) := by exact_mod_cast hmV_pos
        have hN_eq : subgroupOrder d W.1 = subgroupOrder d V.1 * subgroupOrder d (W.1 \ V.1) := by
          unfold subgroupOrder
          rw [← Finset.prod_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hVW.subset]
        let N := subgroupOrder d (W.1 \ V.1)
        let q : ℝ := L / (subgroupOrder d V.1 : ℝ)
        have hq_gt1 : 1 < q := (one_lt_div hmV_posR).mpr V.2.2
        have hq_ltN : q < (N : ℝ) := by
          rw [div_lt_iff₀ hmV_posR]
          have hcast : (N : ℝ) * (subgroupOrder d V.1 : ℝ) = (subgroupOrder d W.1 : ℝ) := by
            rw [hN_eq]; push_cast; ring
          rw [hcast]; exact W.2.2
        let t : ℕ := Nat.floor q
        have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have : q < 1 := by
            have := Nat.lt_floor_add_one q; dsimp only [t] at h0; rw [h0] at this; simpa using this
          linarith)
        have ht_le_q : (t : ℝ) ≤ q := Nat.floor_le (by linarith)
        have hq_lt_t1 : q < (t : ℝ) + 1 := Nat.lt_floor_add_one q
        have hN_gt_t : t < N := by
          have : (t : ℝ) < (N : ℝ) := lt_of_le_of_lt ht_le_q hq_ltN
          exact_mod_cast this
        have htN : t ≤ N := le_of_lt hN_gt_t
        have ht1N : t + 1 ≤ N := hN_gt_t
        -- Exact mass `w_tot = f V W / (L - mV) + f V W / (mW - L)`.
        let wV : ℝ := f V W / (L - (subgroupOrder d V.1 : ℝ))
        let wW : ℝ := f V W / ((subgroupOrder d W.1 : ℝ) - L)
        let w_tot : ℝ := wV + wW
        have hwV_pos : 0 < wV := div_pos hfpos (sub_pos.mpr V.2.2)
        have hwW_pos : 0 < wW := div_pos hfpos (sub_pos.mpr W.2.2)
        have hw_tot_pos : 0 < w_tot := add_pos hwV_pos hwW_pos
        -- Notice `wW / w_tot = (L - mV) / (mW - mV) = (q - 1) / (N - 1)`!
        have hN_sub1 : (N : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < (N : ℝ) := lt_trans hq_gt1 hq_ltN; linarith
        have hratio : wW / w_tot = (q - 1) / ((N : ℝ) - 1) := by
          have h1 : L - (subgroupOrder d V.1 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr V.2.2)
          have h2 : (subgroupOrder d W.1 : ℝ) - L ≠ 0 := ne_of_gt (sub_pos.mpr W.2.2)
          have h3 : (subgroupOrder d W.1 : ℝ) - (subgroupOrder d V.1 : ℝ) ≠ 0 := by linarith [V.2.2, W.2.2]
          have hW_eq : (subgroupOrder d W.1 : ℝ) = (N : ℝ) * (subgroupOrder d V.1 : ℝ) := by
            rw [hN_eq]; push_cast; ring
          have hL_eq : L = q * (subgroupOrder d V.1 : ℝ) := by
            dsimp only [q]; field_simp [ne_of_gt hmV_posR]
          have hf_ne : f V W ≠ 0 := ne_of_gt hfpos
          have hstep1 : wW / w_tot = (L - (subgroupOrder d V.1 : ℝ)) /
              ((subgroupOrder d W.1 : ℝ) - (subgroupOrder d V.1 : ℝ)) := by
            dsimp only [w_tot, wV, wW]
            field_simp [h1, h2, h3, hf_ne]
            ring
          have hnum : L - (subgroupOrder d V.1 : ℝ) = (q - 1) * (subgroupOrder d V.1 : ℝ) := by
            linarith [hL_eq]
          rw [hstep1, hW_eq, hnum]
          field_simp [hN_sub1, ne_of_gt hmV_posR]
        -- Express `K_pair V W` as a convex combination of `cosetAvgKernel d V.1 W.1 t` and `t + 1`.
        have hcoset_t := coset_union_avg_kernel_eq_and_fw d hd hVW ht1 htN
        by_cases hq_int : q = (t : ℝ)
        · -- Exact integer quotient: single `cosetAvgKernel d V.1 W.1 t`!
          have hk_t : t * subgroupOrder d V.1 ≤ k := by
            have hkp := hk_pair V W hfpos
            change (if q = (t : ℝ) then t * subgroupOrder d V.1 ≤ k else (t + 1) * subgroupOrder d V.1 ≤ k) at hkp
            simpa only [hq_int, ↓reduceIte] using hkp
          have hEq_mat : K_pair V W = (w_tot : ℂ) • cosetAvgKernel d V.1 W.1 t := by
            ext x y
            simp only [K_pair, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, subgroupKernel,
              hcoset_t.2 x y]
            have hsubV : x - y ∈ coordSubgroup d V.1 → x - y ∈ coordSubgroup d W.1 := by
              intro hx
              simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              intro i hi; exact hx i (fun h => hi (hVW.subset h))
            by_cases hxV : x - y ∈ coordSubgroup d V.1
            · have hxW := hsubV hxV
              simp only [hxV, hxW, ↓reduceIte, mul_one, w_tot, wV, wW]
              push_cast; ring
            · by_cases hxW : x - y ∈ coordSubgroup d W.1
              · simp only [hxV, hxW, ↓reduceIte, mul_zero, zero_add, mul_one]
                have hcoeff : wW = w_tot * (((t : ℝ) - 1) / ((N : ℝ) - 1)) := by
                  rw [← hq_int, ← hratio]; field_simp [ne_of_gt hw_tot_pos]
                dsimp only [wW] at hcoeff
                rw [hcoeff]; push_cast; ring
              · simp [hxV, hxW]
          rw [hEq_mat]
          exact hasFactorWidthLe_smul (le_of_lt hw_tot_pos)
            (hasFactorWidthLe_mono hk_t hcoset_t.1)
        · -- Fractional quotient: convex combination of `t` and `t + 1`!
          have hk_t1 : (t + 1) * subgroupOrder d V.1 ≤ k := by
            have hkp := hk_pair V W hfpos
            change (if q = (t : ℝ) then t * subgroupOrder d V.1 ≤ k else (t + 1) * subgroupOrder d V.1 ≤ k) at hkp
            simpa only [hq_int, ↓reduceIte] using hkp
          have hk_t : t * subgroupOrder d V.1 ≤ k :=
            le_trans (Nat.mul_le_mul_right _ (Nat.le_succ t)) hk_t1
          have hcoset_t1 := coset_union_avg_kernel_eq_and_fw d hd hVW (by omega) ht1N
          let lam : ℝ := q - (t : ℝ)
          have hlam0 : 0 ≤ lam := sub_nonneg.mpr ht_le_q
          have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith
          have hEq_mat : K_pair V W =
              ((w_tot * (1 - lam) : ℝ) : ℂ) • cosetAvgKernel d V.1 W.1 t +
              ((w_tot * lam : ℝ) : ℂ) • cosetAvgKernel d V.1 W.1 (t + 1) := by
            ext x y
            simp only [K_pair, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, subgroupKernel,
              hcoset_t.2 x y, hcoset_t1.2 x y]
            have hsubV : x - y ∈ coordSubgroup d V.1 → x - y ∈ coordSubgroup d W.1 := by
              intro hx
              simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              intro i hi; exact hx i (fun h => hi (hVW.subset h))
            by_cases hxV : x - y ∈ coordSubgroup d V.1
            · have hxW := hsubV hxV
              simp only [hxV, hxW, ↓reduceIte, mul_one, w_tot, wV, wW]
              push_cast; ring
            · by_cases hxW : x - y ∈ coordSubgroup d W.1
              · simp only [hxV, hxW, ↓reduceIte, mul_zero, zero_add, mul_one]
                have hcoeff : wW =
                    w_tot * (1 - lam) * (((t : ℝ) - 1) / ((N : ℝ) - 1)) +
                    w_tot * lam * ((((t + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1)) := by
                  have h1 : wW = w_tot * ((q - 1) / ((N : ℝ) - 1)) := by
                    rw [← hratio]; field_simp [ne_of_gt hw_tot_pos]
                  rw [h1]; dsimp only [lam]; push_cast; field_simp [hN_sub1]; ring
                dsimp only [wW] at hcoeff
                rw [hcoeff]; push_cast; ring
              · simp [hxV, hxW]
          rw [hEq_mat]
          refine hasFactorWidthLe_add
            (hasFactorWidthLe_smul (mul_nonneg (le_of_lt hw_tot_pos) (by linarith))
              (hasFactorWidthLe_mono hk_t hcoset_t.1))
            (hasFactorWidthLe_smul (mul_nonneg (le_of_lt hw_tot_pos) hlam0)
              (hasFactorWidthLe_mono hk_t1 hcoset_t1.1))
      · have hf0' : f V W = 0 := le_antisymm (not_lt.mp hfpos) (hf0 V W)
        have hK0 : K_pair V W = 0 := by ext x y; simp [K_pair, hf0']
        rw [hK0]; exact hasFactorWidthLe_zero k
  -- Deduce both (1) `k < 2 L_+` and (2) divisible `k ≥ L_+`.
  constructor
  · let k0 : ℕ := Nat.ceil (2 * L) - 1
    have h2L_gt1 : (1 : ℝ) < 2 * L := by linarith
    have hceil_ge2 : 2 ≤ Nat.ceil (2 * L) := by
      have h1 : (1 : ℝ) < (Nat.ceil (2 * L) : ℝ) := lt_of_lt_of_le h2L_gt1 (Nat.le_ceil _)
      have h1' : 1 < Nat.ceil (2 * L) := by exact_mod_cast h1
      omega
    have hk0_lt : (k0 : ℝ) < 2 * L := by
      have hsub : ((Nat.ceil (2 * L) - 1 : ℕ) : ℝ) = (Nat.ceil (2 * L) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      dsimp only [k0]; rw [hsub]
      have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * L)
      linarith
    have hk0_ge_L : L ≤ (k0 : ℝ) := by
      have hsub : ((Nat.ceil (2 * L) - 1 : ℕ) : ℝ) = (Nat.ceil (2 * L) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      dsimp only [k0]; rw [hsub]
      have := Nat.le_ceil (2 * L)
      linarith
    refine ⟨k0, hk0_lt, hmain k0 hk0_ge_L fun V _ _ => ?_⟩
    have hmV_posR : (0 : ℝ) < (subgroupOrder d V.1 : ℝ) := by
      exact_mod_cast subgroupOrder_pos' d hd1 V.1
    have hfl : (Nat.floor (L / (subgroupOrder d V.1 : ℝ)) : ℝ) ≤ L / (subgroupOrder d V.1 : ℝ) :=
      Nat.floor_le (div_nonneg (by linarith) (le_of_lt hmV_posR))
    have hmul_le : (Nat.floor (L / (subgroupOrder d V.1 : ℝ)) : ℝ) * (subgroupOrder d V.1 : ℝ) ≤ L := by
      calc (Nat.floor (L / (subgroupOrder d V.1 : ℝ)) : ℝ) * (subgroupOrder d V.1 : ℝ)
          ≤ (L / (subgroupOrder d V.1 : ℝ)) * (subgroupOrder d V.1 : ℝ) :=
            mul_le_mul_of_nonneg_right hfl (le_of_lt hmV_posR)
        _ = L := div_mul_cancel₀ L (ne_of_gt hmV_posR)
    dsimp only
    split_ifs
    · have : ((Nat.floor (L / (subgroupOrder d V.1 : ℝ)) * subgroupOrder d V.1 : ℕ) : ℝ) ≤ (k0 : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    · have hlt2L : (((Nat.floor (L / (subgroupOrder d V.1 : ℝ)) + 1) * subgroupOrder d V.1 : ℕ) : ℝ) < 2 * L := by
        push_cast; linarith [V.2.2]
      have hlt_ceil : (Nat.floor (L / (subgroupOrder d V.1 : ℝ)) + 1) * subgroupOrder d V.1 < Nat.ceil (2 * L) := by
        have : (((Nat.floor (L / (subgroupOrder d V.1 : ℝ)) + 1) * subgroupOrder d V.1 : ℕ) : ℝ) <
            (Nat.ceil (2 * L) : ℝ) := lt_of_lt_of_le hlt2L (Nat.le_ceil _)
        exact_mod_cast this
      dsimp only [k0]; omega
  · intro k hkL hdiv
    refine hmain k hkL fun V _ _ => ?_
    obtain ⟨c, hc⟩ := hdiv V.1 V.2.1 V.2.2
    have hmV_pos : 0 < subgroupOrder d V.1 := subgroupOrder_pos' d hd1 V.1
    have hmV_posR : (0 : ℝ) < (subgroupOrder d V.1 : ℝ) := by exact_mod_cast hmV_pos
    have hq_le_c : L / (subgroupOrder d V.1 : ℝ) ≤ (c : ℝ) := by
      rw [div_le_iff₀ hmV_posR]
      have hcast : (c : ℝ) * (subgroupOrder d V.1 : ℝ) = (k : ℝ) := by
        rw [hc]; push_cast; ring
      rw [hcast]; exact hkL
    dsimp only
    split_ifs with hq_int
    · have hfl_le : Nat.floor (L / (subgroupOrder d V.1 : ℝ)) ≤ c :=
        Nat.floor_le_of_le hq_le_c
      rw [hc, Nat.mul_comm (subgroupOrder d V.1) c]; exact Nat.mul_le_mul_right _ hfl_le
    · have hfl_lt : (Nat.floor (L / (subgroupOrder d V.1 : ℝ)) : ℝ) < (c : ℝ) := by
        have hfl_le := Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ L) (le_of_lt hmV_posR))
        exact lt_of_lt_of_le (lt_of_le_of_ne hfl_le (Ne.symm hq_int)) hq_le_c
      have hfl_lt' : Nat.floor (L / (subgroupOrder d V.1 : ℝ)) < c := by exact_mod_cast hfl_lt
      rw [hc, Nat.mul_comm (subgroupOrder d V.1) c]; exact Nat.mul_le_mul_right _ hfl_lt'

/-! ## Section 5: Multiplicativity of `L_-` and `L_+` and Regularized Rate -/

/-- Split a mask `S ⊆ Fin (n₁ + n₂)` into its left and right parts. -/
def leftMask {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂))) : Finset (Fin n₁) :=
  Finset.univ.filter (fun i => Fin.castAdd n₂ i ∈ S)

def rightMask {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂))) : Finset (Fin n₂) :=
  Finset.univ.filter (fun j => Fin.natAdd n₁ j ∈ S)

/-- Combine left and right masks into a mask on `Fin (n₁ + n₂)`. -/
def joinMask {n₁ n₂ : ℕ} (S₁ : Finset (Fin n₁)) (S₂ : Finset (Fin n₂)) :
    Finset (Fin (n₁ + n₂)) :=
  S₁.map (Fin.castAddEmb n₂) ∪ S₂.map (Fin.natAddEmb n₁)

/-- Product mask law `μ₁ ⊗ μ₂` on `Fin (n₁ + n₂)`. -/
def prodMaskLaw {n₁ n₂ : ℕ} (μ₁ : Finset (Fin n₁) → ℝ) (μ₂ : Finset (Fin n₂) → ℝ) :
    Finset (Fin (n₁ + n₂)) → ℝ :=
  fun S => μ₁ (leftMask S) * μ₂ (rightMask S)

private def maskPairEquiv {n₁ n₂ : ℕ} :
    (Finset (Fin n₁) × Finset (Fin n₂)) ≃ Finset (Fin (n₁ + n₂)) where
  toFun p := joinMask p.1 p.2
  invFun S := (leftMask S, rightMask S)
  left_inv p := by
    ext i
    · simp only [leftMask, joinMask, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · have : a = i := Fin.castAdd_injective n₁ n₂ h; rwa [← this]
        · exfalso; have := congrArg Fin.val h; simp at this; omega
      · intro hi; left; exact ⟨i, hi, rfl⟩
    · simp only [rightMask, joinMask, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
        · exfalso; have := congrArg Fin.val h; simp at this; omega
        · have : b = i := Fin.natAdd_injective n₂ n₁ h; rwa [← this]
      · intro hi; right; exact ⟨i, hi, rfl⟩
  right_inv S := by
    ext x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp only [joinMask, leftMask, rightMask, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
        · have : a = i := Fin.castAdd_injective n₁ n₂ h; rwa [← this]
        · exfalso; have := congrArg Fin.val h; simp at this; omega
      · intro hi; left; exact ⟨i, hi, rfl⟩
    · simp only [joinMask, leftMask, rightMask, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      constructor
      · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
        · exfalso; have := congrArg Fin.val h; simp at this; omega
        · have : b = j := Fin.natAdd_injective n₂ n₁ h; rwa [← this]
      · intro hj; right; exact ⟨j, hj, rfl⟩

private lemma joinMask_subset_iff {n₁ n₂ : ℕ} (S₁ T₁ : Finset (Fin n₁)) (S₂ T₂ : Finset (Fin n₂)) :
    joinMask S₁ S₂ ⊆ joinMask T₁ T₂ ↔ S₁ ⊆ T₁ ∧ S₂ ⊆ T₂ := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hmem : Fin.castAdd n₂ i ∈ joinMask T₁ T₂ :=
        h (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨a, ha, heq⟩
        have : a = i := Fin.castAdd_injective n₁ n₂ heq; rwa [← this]
      · rcases Finset.mem_map.mp h2 with ⟨b, _, heq⟩
        exfalso; have := congrArg Fin.val heq; simp at this; omega
    · intro j hj
      have hmem : Fin.natAdd n₁ j ∈ joinMask T₁ T₂ :=
        h (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩))
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨a, _, heq⟩
        exfalso; have := congrArg Fin.val heq; simp at this; omega
      · rcases Finset.mem_map.mp h2 with ⟨b, hb, heq⟩
        have : b = j := Fin.natAdd_injective n₂ n₁ heq; rwa [← this]
  · rintro ⟨h1, h2⟩
    exact Finset.union_subset_union (Finset.map_subset_map.mpr h1) (Finset.map_subset_map.mpr h2)

private lemma subgroupOrder_append_join {n₁ n₂ : ℕ} (d₁ : Fin n₁ → ℕ) (d₂ : Fin n₂ → ℕ)
    (S₁ : Finset (Fin n₁)) (S₂ : Finset (Fin n₂)) :
    subgroupOrder (Fin.append d₁ d₂) (joinMask S₁ S₂) =
      subgroupOrder d₁ S₁ * subgroupOrder d₂ S₂ := by
  unfold subgroupOrder joinMask
  have hdisj : Disjoint (S₁.map (Fin.castAddEmb n₂)) (S₂.map (Fin.natAddEmb n₁)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨b, _, h⟩
    have := congrArg Fin.val h; simp at this; omega
  rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => by simp [Fin.append_left]
  · refine Finset.prod_congr rfl fun j _ => by simp [Fin.append_right]

private lemma prodMaskLaw_isProbLaw {n₁ n₂ : ℕ}
    {μ₁ : Finset (Fin n₁) → ℝ} {μ₂ : Finset (Fin n₂) → ℝ}
    (h1 : IsProbLaw μ₁) (h2 : IsProbLaw μ₂) : IsProbLaw (prodMaskLaw μ₁ μ₂) := by
  refine ⟨fun S => mul_nonneg (h1.1 _) (h2.1 _), ?_⟩
  rw [← Equiv.sum_comp maskPairEquiv]
  change ∑ p : Finset (Fin n₁) × Finset (Fin n₂), μ₁ (leftMask (joinMask p.1 p.2)) * μ₂ (rightMask (joinMask p.1 p.2)) = 1
  have hlr : ∀ p : Finset (Fin n₁) × Finset (Fin n₂),
      leftMask (joinMask p.1 p.2) = p.1 ∧ rightMask (joinMask p.1 p.2) = p.2 := fun p =>
    Prod.mk.inj (maskPairEquiv.left_inv p)
  simp_rw [fun p => (hlr p).1, fun p => (hlr p).2]
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, h1.2, h2.2, mul_one]

/-- Layer-cake lemma for antitone functions on a finite poset: if `g : P → ℝ` is nonnegative
and antitone (`T ⊆ S → g S ≤ g T`), and `∑_{S ∈ I} μ(S) m(S) ≤ L * ∑_{S ∈ I} μ(S)` for every
downset `I ⊆ P`, then `∑_{S ∈ P} μ(S) m(S) g(S) ≤ L * ∑_{S ∈ P} μ(S) g(S)`. -/
private lemma antitone_downset_weighted_le {n : ℕ} (d : Fin n → ℕ)
    {μ : Finset (Fin n) → ℝ} (hμ : IsProbLaw μ)
    (g : Finset (Fin n) → ℝ) (hg0 : ∀ S ∈ supportSet μ, 0 ≤ g S)
    (hanti : ∀ S ∈ supportSet μ, ∀ T ∈ supportSet μ, T ⊆ S → g S ≤ g T) :
    ∑ S ∈ supportSet μ, μ S * (subgroupOrder d S : ℝ) * g S ≤
      maskLPlus d μ * ∑ S ∈ supportSet μ, μ S * g S := by
  -- Induction on the number of distinct positive values of `g` on `supportSet μ`.
  let vals := ((supportSet μ).image g).filter (fun r => 0 < r)
  suffices h : ∀ (m : ℕ) (g : Finset (Fin n) → ℝ),
      (((supportSet μ).image g).filter (fun r => 0 < r)).card ≤ m →
      (∀ S ∈ supportSet μ, 0 ≤ g S) →
      (∀ S ∈ supportSet μ, ∀ T ∈ supportSet μ, T ⊆ S → g S ≤ g T) →
      ∑ S ∈ supportSet μ, μ S * (subgroupOrder d S : ℝ) * g S ≤
        maskLPlus d μ * ∑ S ∈ supportSet μ, μ S * g S by
    exact h vals.card g le_rfl hg0 hanti
  intro m
  induction m with
  | zero =>
    intro g hcard hg0 _
    have hemp : ((supportSet μ).image g).filter (fun r => 0 < r) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hg_zero : ∀ S ∈ supportSet μ, g S = 0 := fun S hS => by
      have hnot : g S ∉ ((supportSet μ).image g).filter (fun r => 0 < r) := by simp [hemp]
      simp only [Finset.mem_filter, Finset.mem_image, not_and, not_lt] at hnot
      exact le_antisymm (hnot ⟨S, hS, rfl⟩) (hg0 S hS)
    have hL : ∑ S ∈ supportSet μ, μ S * (subgroupOrder d S : ℝ) * g S = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [hg_zero S hS]
    have hR : ∑ S ∈ supportSet μ, μ S * g S = 0 :=
      Finset.sum_eq_zero fun S hS => by simp [hg_zero S hS]
    rw [hL, hR, mul_zero]
  | succ m ih =>
    intro g hcard hg0 hanti
    by_cases hne : (((supportSet μ).image g).filter (fun r => 0 < r)).Nonempty
    · let c := (((supportSet μ).image g).filter (fun r => 0 < r)).min' hne
      have hc_mem : c ∈ ((supportSet μ).image g).filter (fun r => 0 < r) := Finset.min'_mem _ hne
      have hc_pos : 0 < c := (Finset.mem_filter.mp hc_mem).2
      let I : Finset (Finset (Fin n)) := (supportSet μ).filter (fun S => c ≤ g S)
      have hIne : I.Nonempty := by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hc_mem).1 with ⟨S0, hS0, hval⟩
        exact ⟨S0, Finset.mem_filter.mpr ⟨hS0, by rw [hval]⟩⟩
      have hIdown : IsDownsetOn (supportSet μ) I := by
        refine ⟨Finset.filter_subset _ _, fun S hS T hTP hTS => ?_⟩
        exact Finset.mem_filter.mpr ⟨hTP, le_trans (Finset.mem_filter.mp hS).2
          (hanti S (Finset.mem_filter.mp hS).1 T hTP hTS)⟩
      let g' : Finset (Fin n) → ℝ := fun S => if S ∈ I then g S - c else 0
      have hg'0 : ∀ S ∈ supportSet μ, 0 ≤ g' S := fun S _ => by
        dsimp only [g']; split_ifs with hSI
        · exact sub_nonneg.mpr (Finset.mem_filter.mp hSI).2
        · rfl
      have hg'_anti : ∀ S ∈ supportSet μ, ∀ T ∈ supportSet μ, T ⊆ S → g' S ≤ g' T := by
        intro S hS T hT hTS
        dsimp only [g']
        by_cases hSI : S ∈ I
        · have hTI : T ∈ I := hIdown.2 S hSI T hT hTS
          simp only [hSI, hTI, ↓reduceIte]
          linarith [hanti S hS T hT hTS]
        · simp only [hSI, ↓reduceIte]
          split_ifs with hTI
          · exact sub_nonneg.mpr (Finset.mem_filter.mp hTI).2
          · rfl
      have hg_split : ∀ S ∈ supportSet μ, g S = g' S + if S ∈ I then c else 0 := fun S hS => by
        dsimp only [g']
        by_cases hSI : S ∈ I
        · simp [hSI]
        · simp only [hSI, ↓reduceIte, zero_add]
          have hnot_pos : ¬ 0 < g S := by
            intro hpos
            have hge : c ≤ g S := Finset.min'_le _ _
              (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨S, hS, rfl⟩, hpos⟩)
            exact hSI (Finset.mem_filter.mpr ⟨hS, hge⟩)
          exact le_antisymm (not_lt.mp hnot_pos) (hg0 S hS)
      -- Strictly fewer positive values in `g'`: map `r ↦ r + c` injects `vals(g')` into `vals(g) \ {c}`.
      have hcard' : (((supportSet μ).image g').filter (fun r => 0 < r)).card ≤ m := by
        have hlt : (((supportSet μ).image g').filter (fun r => 0 < r)).card ≤
            ((((supportSet μ).image g).filter (fun r => 0 < r)).erase c).card := by
          refine Finset.card_le_card_of_injOn (fun r => r + c) ?_ ?_
          · intro r hr
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hr).1 with ⟨S, hS, rfl⟩
            have hr_pos : 0 < g' S := (Finset.mem_filter.mp hr).2
            have hSI : S ∈ I := by
              by_contra hnot; simp [g', hnot] at hr_pos
            have heq : g' S + c = g S := by simp [g', hSI]
            dsimp only
            rw [heq]
            refine Finset.mem_erase.mpr ⟨by linarith, Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨S, hS, rfl⟩, by linarith⟩⟩
          · intro r₁ _ r₂ _ h; linarith
        have herase : ((((supportSet μ).image g).filter (fun r => 0 < r)).erase c).card =
            (((supportSet μ).image g).filter (fun r => 0 < r)).card - 1 :=
          Finset.card_erase_of_mem hc_mem
        omega
      have hih := ih g' hcard' hg'0 hg'_anti
      have hI_bound : ∑ S ∈ I, μ S * (subgroupOrder d S : ℝ) ≤ maskLPlus d μ * ∑ S ∈ I, μ S :=
        (div_le_iff₀ (sum_pos_of_mem_support hIne hIdown.1)).mp
          (condAvg_downset_le_maskLPlus d hμ I hIne hIdown)
      have hL_eq : ∑ S ∈ supportSet μ, μ S * (subgroupOrder d S : ℝ) * g S =
          (∑ S ∈ supportSet μ, μ S * (subgroupOrder d S : ℝ) * g' S) +
          c * ∑ S ∈ I, μ S * (subgroupOrder d S : ℝ) := by
        have h1 : ∑ S ∈ supportSet μ, μ S * (subgroupOrder d S : ℝ) * g S =
            ∑ S ∈ supportSet μ, (μ S * (subgroupOrder d S : ℝ) * g' S +
              if S ∈ I then c * (μ S * (subgroupOrder d S : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [hg_split S hS]; split_ifs <;> ring
        rw [h1, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_filter]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hIdown.1 h
      have hR_eq : ∑ S ∈ supportSet μ, μ S * g S =
          (∑ S ∈ supportSet μ, μ S * g' S) + c * ∑ S ∈ I, μ S := by
        have h1 : ∑ S ∈ supportSet μ, μ S * g S =
            ∑ S ∈ supportSet μ, (μ S * g' S + if S ∈ I then c * μ S else 0) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [hg_split S hS]; split_ifs <;> ring
        rw [h1, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_filter]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hIdown.1 h
      rw [hL_eq, hR_eq, mul_add]
      nlinarith
    · exact ih g (by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp) hg0 hanti

/-- **Theorem 5 (Exact multiplicativity of `L_-` and `L_+`, Theorem `thm:downsets` last part)**:
For product mask laws on disjoint coordinate blocks `Fin n₁` and `Fin n₂`,
`L_-(μ₁ ⊗ μ₂) = L_-(μ₁) * L_-(μ₂)` and `L_+(μ₁ ⊗ μ₂) = L_+(μ₁) * L_+(μ₂)`. -/
theorem downset_bounds_multiplicative {n₁ n₂ : ℕ}
    (d₁ : Fin n₁ → ℕ) (hd₁ : ∀ i, 1 ≤ d₁ i)
    (d₂ : Fin n₂ → ℕ) (hd₂ : ∀ j, 1 ≤ d₂ j)
    (μ₁ : Finset (Fin n₁) → ℝ) (hμ₁ : IsProbLaw μ₁)
    (μ₂ : Finset (Fin n₂) → ℝ) (hμ₂ : IsProbLaw μ₂) :
    maskLMinus (Fin.append d₁ d₂) (prodMaskLaw μ₁ μ₂) = maskLMinus d₁ μ₁ * maskLMinus d₂ μ₂ ∧
    maskLPlus (Fin.append d₁ d₂) (prodMaskLaw μ₁ μ₂) = maskLPlus d₁ μ₁ * maskLPlus d₂ μ₂ := by
  have hμ12 := prodMaskLaw_isProbLaw hμ₁ hμ₂
  have h1_nn : 0 ≤ maskLMinus d₁ μ₁ := by linarith [(maskQ_le_maskLMinus_le_maskLPlus d₁ hd₁ hμ₁).1, (maskQ_le_maskLMinus_le_maskLPlus d₁ hd₁ hμ₁).2.1]
  have h2_nn : 0 ≤ maskLMinus d₂ μ₂ := by linarith [(maskQ_le_maskLMinus_le_maskLPlus d₂ hd₂ hμ₂).1, (maskQ_le_maskLMinus_le_maskLPlus d₂ hd₂ hμ₂).2.1]
  have h1p_nn : 0 ≤ maskLPlus d₁ μ₁ := by linarith [(maskQ_le_maskLMinus_le_maskLPlus d₁ hd₁ hμ₁).1, (maskQ_le_maskLMinus_le_maskLPlus d₁ hd₁ hμ₁).2.1, (maskQ_le_maskLMinus_le_maskLPlus d₁ hd₁ hμ₁).2.2]
  have h2p_nn : 0 ≤ maskLPlus d₂ μ₂ := by linarith [(maskQ_le_maskLMinus_le_maskLPlus d₂ hd₂ hμ₂).1, (maskQ_le_maskLMinus_le_maskLPlus d₂ hd₂ hμ₂).2.1, (maskQ_le_maskLMinus_le_maskLPlus d₂ hd₂ hμ₂).2.2]
  have hsupp_prod : ∀ S₁ S₂,
      joinMask S₁ S₂ ∈ supportSet (prodMaskLaw μ₁ μ₂) ↔
        S₁ ∈ supportSet μ₁ ∧ S₂ ∈ supportSet μ₂ := fun S₁ S₂ => by
    have hlr : leftMask (joinMask S₁ S₂) = S₁ ∧ rightMask (joinMask S₁ S₂) = S₂ :=
      Prod.mk.inj (maskPairEquiv.left_inv (S₁, S₂))
    rw [supportSet, supportSet, supportSet, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [prodMaskLaw, hlr.1, hlr.2]
    constructor
    · intro hpos
      refine ⟨?_, ?_⟩
      · by_contra h; have h0 : μ₁ S₁ = 0 := le_antisymm (not_lt.mp h) (hμ₁.1 S₁); simp [h0] at hpos
      · by_contra h; have h0 : μ₂ S₂ = 0 := le_antisymm (not_lt.mp h) (hμ₂.1 S₂); simp [h0] at hpos
    · rintro ⟨h1, h2⟩; exact mul_pos h1 h2
  -- Helper: `condAvg` of a product set `I₁ × I₂`.
  have hcond_prod : ∀ (I₁ : Finset (Finset (Fin n₁))) (I₂ : Finset (Finset (Fin n₂))),
      condAvg (Fin.append d₁ d₂) (prodMaskLaw μ₁ μ₂) ((I₁ ×ˢ I₂).image (fun p => joinMask p.1 p.2)) =
        condAvg d₁ μ₁ I₁ * condAvg d₂ μ₂ I₂ := by
    intro I₁ I₂
    have hinj : Set.InjOn (fun p : Finset (Fin n₁) × Finset (Fin n₂) => joinMask p.1 p.2) ↑(I₁ ×ˢ I₂) :=
      fun p _ q _ h => maskPairEquiv.injective h
    unfold condAvg
    rw [Finset.sum_image hinj, Finset.sum_image hinj, Finset.sum_product, Finset.sum_product]
    have hnum :
        ∑ S₁ ∈ I₁, ∑ S₂ ∈ I₂, prodMaskLaw μ₁ μ₂ (joinMask S₁ S₂) *
          (subgroupOrder (Fin.append d₁ d₂) (joinMask S₁ S₂) : ℝ) =
        (∑ S₁ ∈ I₁, μ₁ S₁ * (subgroupOrder d₁ S₁ : ℝ)) *
        (∑ S₂ ∈ I₂, μ₂ S₂ * (subgroupOrder d₂ S₂ : ℝ)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
      have hlr : leftMask (joinMask S₁ S₂) = S₁ ∧ rightMask (joinMask S₁ S₂) = S₂ :=
        Prod.mk.inj (maskPairEquiv.left_inv (S₁, S₂))
      rw [prodMaskLaw, hlr.1, hlr.2, subgroupOrder_append_join]; push_cast; ring
    have hden :
        ∑ S₁ ∈ I₁, ∑ S₂ ∈ I₂, prodMaskLaw μ₁ μ₂ (joinMask S₁ S₂) =
        (∑ S₁ ∈ I₁, μ₁ S₁) * (∑ S₂ ∈ I₂, μ₂ S₂) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
      have hlr : leftMask (joinMask S₁ S₂) = S₁ ∧ rightMask (joinMask S₁ S₂) = S₂ :=
        Prod.mk.inj (maskPairEquiv.left_inv (S₁, S₂))
      rw [prodMaskLaw, hlr.1, hlr.2]
    rw [hnum, hden, mul_div_mul_comm]
  constructor
  · -- `L_-` multiplicativity
    apply le_antisymm
    · have hneP := validPrincipals_nonempty hμ12
      unfold maskLMinus; simp only [hneP, ↓reduceDIte]
      refine Finset.sup'_le hneP _ fun A hA => ?_
      let A₁ := leftMask A; let A₂ := rightMask A
      have hA_eq : A = joinMask A₁ A₂ := (maskPairEquiv.right_inv A).symm
      have hflt_eq : (supportSet (prodMaskLaw μ₁ μ₂)).filter (fun S => S ⊆ A) =
          (((supportSet μ₁).filter (fun S₁ => S₁ ⊆ A₁)) ×ˢ
           ((supportSet μ₂).filter (fun S₂ => S₂ ⊆ A₂))).image (fun p => joinMask p.1 p.2) := by
        ext S
        have hS_eq : S = joinMask (leftMask S) (rightMask S) := (maskPairEquiv.right_inv S).symm
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨hSsupp, hSA⟩
          rw [hS_eq, hA_eq, joinMask_subset_iff] at hSA
          rw [hS_eq, hsupp_prod] at hSsupp
          exact ⟨(leftMask S, rightMask S), ⟨⟨hSsupp.1, hSA.1⟩, ⟨hSsupp.2, hSA.2⟩⟩, hS_eq.symm⟩
        · rintro ⟨⟨S₁, S₂⟩, ⟨⟨h1, h1A⟩, ⟨h2, h2A⟩⟩, rfl⟩
          exact ⟨(hsupp_prod S₁ S₂).mpr ⟨h1, h2⟩, by rw [hA_eq, joinMask_subset_iff]; exact ⟨h1A, h2A⟩⟩
      rw [hflt_eq, hcond_prod]
      have hAne := (Finset.mem_filter.mp hA).2
      rw [hflt_eq] at hAne
      rcases hAne with ⟨S, hS⟩
      rcases Finset.mem_image.mp hS with ⟨⟨S₁, S₂⟩, hprod, _⟩
      have h1ne : ((supportSet μ₁).filter (fun S => S ⊆ A₁)).Nonempty :=
        ⟨S₁, (Finset.mem_product.mp hprod).1⟩
      have h2ne : ((supportSet μ₂).filter (fun S => S ⊆ A₂)).Nonempty :=
        ⟨S₂, (Finset.mem_product.mp hprod).2⟩
      have h1_le := condAvg_principal_le_maskLMinus d₁ hμ₁ A₁ h1ne
      have h2_le := condAvg_principal_le_maskLMinus d₂ hμ₂ A₂ h2ne
      have h1c_nn : 0 ≤ condAvg d₁ μ₁ ((supportSet μ₁).filter (fun S => S ⊆ A₁)) :=
        div_nonneg (Finset.sum_nonneg fun S _ => mul_nonneg (hμ₁.1 S) (Nat.cast_nonneg _))
          (le_of_lt (sum_pos_of_mem_support h1ne (Finset.filter_subset _ _)))
      exact mul_le_mul h1_le h2_le
        (div_nonneg (Finset.sum_nonneg fun S _ => mul_nonneg (hμ₂.1 S) (Nat.cast_nonneg _))
          (le_of_lt (sum_pos_of_mem_support h2ne (Finset.filter_subset _ _))))
        h1_nn
    · -- Lower bound: product of attaining principals
      have hne1 := validPrincipals_nonempty hμ₁
      have hne2 := validPrincipals_nonempty hμ₂
      obtain ⟨A₁, hA₁, hEq1⟩ := Finset.exists_mem_eq_sup' hne1
        (fun A => condAvg d₁ μ₁ ((supportSet μ₁).filter (fun S => S ⊆ A)))
      obtain ⟨A₂, hA₂, hEq2⟩ := Finset.exists_mem_eq_sup' hne2
        (fun A => condAvg d₂ μ₂ ((supportSet μ₂).filter (fun S => S ⊆ A)))
      have hL1 : maskLMinus d₁ μ₁ = condAvg d₁ μ₁ ((supportSet μ₁).filter (fun S => S ⊆ A₁)) := by
        unfold maskLMinus; simp only [hne1, ↓reduceDIte]; exact hEq1
      have hL2 : maskLMinus d₂ μ₂ = condAvg d₂ μ₂ ((supportSet μ₂).filter (fun S => S ⊆ A₂)) := by
        unfold maskLMinus; simp only [hne2, ↓reduceDIte]; exact hEq2
      have hflt_eq : (supportSet (prodMaskLaw μ₁ μ₂)).filter (fun S => S ⊆ joinMask A₁ A₂) =
          (((supportSet μ₁).filter (fun S₁ => S₁ ⊆ A₁)) ×ˢ
           ((supportSet μ₂).filter (fun S₂ => S₂ ⊆ A₂))).image (fun p => joinMask p.1 p.2) := by
        ext S
        have hS_eq : S = joinMask (leftMask S) (rightMask S) := (maskPairEquiv.right_inv S).symm
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨hSsupp, hSA⟩
          rw [hS_eq, joinMask_subset_iff] at hSA
          rw [hS_eq, hsupp_prod] at hSsupp
          exact ⟨(leftMask S, rightMask S), ⟨⟨hSsupp.1, hSA.1⟩, ⟨hSsupp.2, hSA.2⟩⟩, hS_eq.symm⟩
        · rintro ⟨⟨S₁, S₂⟩, ⟨⟨h1, h1A⟩, ⟨h2, h2A⟩⟩, rfl⟩
          exact ⟨(hsupp_prod S₁ S₂).mpr ⟨h1, h2⟩, (joinMask_subset_iff _ _ _ _).mpr ⟨h1A, h2A⟩⟩
      rcases (Finset.mem_filter.mp hA₁).2 with ⟨S₁, hS₁⟩
      rcases (Finset.mem_filter.mp hA₂).2 with ⟨S₂, hS₂⟩
      have hne12 : ((supportSet (prodMaskLaw μ₁ μ₂)).filter (fun S => S ⊆ joinMask A₁ A₂)).Nonempty := by
        rw [hflt_eq]
        exact ⟨joinMask S₁ S₂, Finset.mem_image.mpr ⟨(S₁, S₂), Finset.mem_product.mpr ⟨hS₁, hS₂⟩, rfl⟩⟩
      have hle := condAvg_principal_le_maskLMinus (Fin.append d₁ d₂) hμ12 (joinMask A₁ A₂) hne12
      rw [hflt_eq, hcond_prod, ← hL1, ← hL2] at hle
      exact hle
  · -- `L_+` multiplicativity
    apply le_antisymm
    · have hneD := validDownsets_nonempty hμ12
      unfold maskLPlus; simp only [hneD, ↓reduceDIte]
      refine Finset.sup'_le hneD _ fun I hI => ?_
      rcases mem_validDownsets.mp hI with ⟨_, hIne, hIdown⟩
      have hmass_pos : 0 < ∑ S ∈ I, prodMaskLaw μ₁ μ₂ S := sum_pos_of_mem_support hIne hIdown.1
      unfold condAvg
      rw [div_le_iff₀ hmass_pos]
      -- Slice `I` along the first coordinate: `I_sec S₁ = {S₂ ∈ P₂ | joinMask S₁ S₂ ∈ I}`.
      let I_sec : Finset (Fin n₁) → Finset (Finset (Fin n₂)) :=
        fun S₁ => (supportSet μ₂).filter (fun S₂ => joinMask S₁ S₂ ∈ I)
      let g : Finset (Fin n₁) → ℝ := fun S₁ => ∑ S₂ ∈ I_sec S₁, μ₂ S₂
      have hg0 : ∀ S₁ ∈ supportSet μ₁, 0 ≤ g S₁ := fun S₁ _ =>
        Finset.sum_nonneg fun S₂ _ => hμ₂.1 S₂
      have hg_anti : ∀ S₁ ∈ supportSet μ₁, ∀ T₁ ∈ supportSet μ₁, T₁ ⊆ S₁ → g S₁ ≤ g T₁ := by
        intro S₁ _ T₁ hT₁ hTS
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun S₂ _ _ => hμ₂.1 S₂)
        intro S₂ hS₂
        have hS₂P := (Finset.mem_filter.mp hS₂).1
        have hS₁S₂I := (Finset.mem_filter.mp hS₂).2
        refine Finset.mem_filter.mpr ⟨hS₂P, hIdown.2 (joinMask S₁ S₂) hS₁S₂I (joinMask T₁ S₂)
          ((hsupp_prod T₁ S₂).mpr ⟨hT₁, hS₂P⟩) ((joinMask_subset_iff _ _ _ _).mpr ⟨hTS, Finset.Subset.rfl⟩)⟩
      -- Rewrite LHS and RHS via the section decomposition.
      have hLHS :
          ∑ S ∈ I, prodMaskLaw μ₁ μ₂ S * (subgroupOrder (Fin.append d₁ d₂) S : ℝ) =
          ∑ S₁ ∈ supportSet μ₁, μ₁ S₁ * (subgroupOrder d₁ S₁ : ℝ) *
            (∑ S₂ ∈ I_sec S₁, μ₂ S₂ * (subgroupOrder d₂ S₂ : ℝ)) := by
        have h1 : ∑ S ∈ I, prodMaskLaw μ₁ μ₂ S * (subgroupOrder (Fin.append d₁ d₂) S : ℝ) =
            ∑ S : Finset (Fin (n₁ + n₂)),
              if S ∈ I then prodMaskLaw μ₁ μ₂ S * (subgroupOrder (Fin.append d₁ d₂) S : ℝ) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1, ← Equiv.sum_comp maskPairEquiv, Fintype.sum_prod_type]
        have houter :
            ∑ S₁ : Finset (Fin n₁), ∑ S₂ : Finset (Fin n₂),
              (if joinMask S₁ S₂ ∈ I then
                prodMaskLaw μ₁ μ₂ (joinMask S₁ S₂) *
                  (subgroupOrder (Fin.append d₁ d₂) (joinMask S₁ S₂) : ℝ)
              else 0) =
            ∑ S₁ ∈ supportSet μ₁, ∑ S₂ ∈ I_sec S₁,
              prodMaskLaw μ₁ μ₂ (joinMask S₁ S₂) *
                (subgroupOrder (Fin.append d₁ d₂) (joinMask S₁ S₂) : ℝ) := by
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (supportSet μ₁))]
          · refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ (I_sec S₁))]
            · refine Finset.sum_congr rfl fun S₂ hS₂ => by
                simp [(Finset.mem_filter.mp hS₂).2]
            · intro S₂ _ hnot
              by_cases hmem : joinMask S₁ S₂ ∈ I
              · exfalso
                have hS₂P := ((hsupp_prod S₁ S₂).mp (hIdown.1 hmem)).2
                exact hnot (Finset.mem_filter.mpr ⟨hS₂P, hmem⟩)
              · simp [hmem]
          · intro S₁ _ hS₁
            refine Finset.sum_eq_zero fun S₂ _ => ?_
            by_cases hmem : joinMask S₁ S₂ ∈ I
            · exfalso; exact hS₁ ((hsupp_prod S₁ S₂).mp (hIdown.1 hmem)).1
            · simp [hmem]
        have hbody : ∀ S₁ S₂,
            (if maskPairEquiv (S₁, S₂) ∈ I then
              prodMaskLaw μ₁ μ₂ (maskPairEquiv (S₁, S₂)) *
                (subgroupOrder (Fin.append d₁ d₂) (maskPairEquiv (S₁, S₂)) : ℝ)
            else 0) =
            (if joinMask S₁ S₂ ∈ I then
              prodMaskLaw μ₁ μ₂ (joinMask S₁ S₂) *
                (subgroupOrder (Fin.append d₁ d₂) (joinMask S₁ S₂) : ℝ)
            else 0) := fun _ _ => rfl
        simp_rw [hbody]
        rw [houter]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S₂ _ => ?_
        have hlr : leftMask (joinMask S₁ S₂) = S₁ ∧ rightMask (joinMask S₁ S₂) = S₂ :=
          Prod.mk.inj (maskPairEquiv.left_inv (S₁, S₂))
        rw [prodMaskLaw, hlr.1, hlr.2, subgroupOrder_append_join]; push_cast; ring
      have hRHS : ∑ S ∈ I, prodMaskLaw μ₁ μ₂ S = ∑ S₁ ∈ supportSet μ₁, μ₁ S₁ * g S₁ := by
        have h1 : ∑ S ∈ I, prodMaskLaw μ₁ μ₂ S =
            ∑ S : Finset (Fin (n₁ + n₂)), if S ∈ I then prodMaskLaw μ₁ μ₂ S else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1, ← Equiv.sum_comp maskPairEquiv, Fintype.sum_prod_type]
        have houter :
            ∑ S₁ : Finset (Fin n₁), ∑ S₂ : Finset (Fin n₂),
              (if joinMask S₁ S₂ ∈ I then prodMaskLaw μ₁ μ₂ (joinMask S₁ S₂) else 0) =
            ∑ S₁ ∈ supportSet μ₁, ∑ S₂ ∈ I_sec S₁, prodMaskLaw μ₁ μ₂ (joinMask S₁ S₂) := by
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (supportSet μ₁))]
          · refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ (I_sec S₁))]
            · refine Finset.sum_congr rfl fun S₂ hS₂ => by simp [(Finset.mem_filter.mp hS₂).2]
            · intro S₂ _ hnot
              by_cases hmem : joinMask S₁ S₂ ∈ I
              · exfalso
                have hS₂P := ((hsupp_prod S₁ S₂).mp (hIdown.1 hmem)).2
                exact hnot (Finset.mem_filter.mpr ⟨hS₂P, hmem⟩)
              · simp [hmem]
          · intro S₁ _ hS₁
            refine Finset.sum_eq_zero fun S₂ _ => ?_
            by_cases hmem : joinMask S₁ S₂ ∈ I
            · exfalso; exact hS₁ ((hsupp_prod S₁ S₂).mp (hIdown.1 hmem)).1
            · simp [hmem]
        have hbody : ∀ S₁ S₂,
            (if maskPairEquiv (S₁, S₂) ∈ I then prodMaskLaw μ₁ μ₂ (maskPairEquiv (S₁, S₂)) else 0) =
            (if joinMask S₁ S₂ ∈ I then prodMaskLaw μ₁ μ₂ (joinMask S₁ S₂) else 0) := fun _ _ => rfl
        simp_rw [hbody]
        rw [houter]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        dsimp only [g]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S₂ _ => ?_
        have hlr : leftMask (joinMask S₁ S₂) = S₁ ∧ rightMask (joinMask S₁ S₂) = S₂ :=
          Prod.mk.inj (maskPairEquiv.left_inv (S₁, S₂))
        rw [prodMaskLaw, hlr.1, hlr.2]
      -- Bound each inner section by `maskLPlus d₂ μ₂ * g S₁`.
      have hsec_le : ∀ S₁ ∈ supportSet μ₁,
          ∑ S₂ ∈ I_sec S₁, μ₂ S₂ * (subgroupOrder d₂ S₂ : ℝ) ≤ maskLPlus d₂ μ₂ * g S₁ := by
        intro S₁ hS₁
        by_cases hne2 : (I_sec S₁).Nonempty
        · have hdown2 : IsDownsetOn (supportSet μ₂) (I_sec S₁) := by
            refine ⟨Finset.filter_subset _ _, fun S₂ hS₂ T₂ hT₂ hTS => ?_⟩
            refine Finset.mem_filter.mpr ⟨hT₂, hIdown.2 (joinMask S₁ S₂)
              (Finset.mem_filter.mp hS₂).2 (joinMask S₁ T₂) ((hsupp_prod S₁ T₂).mpr ⟨hS₁, hT₂⟩)
              ((joinMask_subset_iff _ _ _ _).mpr ⟨Finset.Subset.rfl, hTS⟩)⟩
          exact (div_le_iff₀ (sum_pos_of_mem_support hne2 hdown2.1)).mp
            (condAvg_downset_le_maskLPlus d₂ hμ₂ (I_sec S₁) hne2 hdown2)
        · dsimp only [g]; rw [Finset.not_nonempty_iff_eq_empty.mp hne2]; simp
      have hstep1 :
          ∑ S₁ ∈ supportSet μ₁, μ₁ S₁ * (subgroupOrder d₁ S₁ : ℝ) *
            (∑ S₂ ∈ I_sec S₁, μ₂ S₂ * (subgroupOrder d₂ S₂ : ℝ)) ≤
          maskLPlus d₂ μ₂ * ∑ S₁ ∈ supportSet μ₁, μ₁ S₁ * (subgroupOrder d₁ S₁ : ℝ) * g S₁ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S₁ hS₁ => ?_
        have hnn : 0 ≤ μ₁ S₁ * (subgroupOrder d₁ S₁ : ℝ) :=
          mul_nonneg (hμ₁.1 S₁) (Nat.cast_nonneg _)
        calc μ₁ S₁ * (subgroupOrder d₁ S₁ : ℝ) * (∑ S₂ ∈ I_sec S₁, μ₂ S₂ * (subgroupOrder d₂ S₂ : ℝ))
            ≤ μ₁ S₁ * (subgroupOrder d₁ S₁ : ℝ) * (maskLPlus d₂ μ₂ * g S₁) :=
              mul_le_mul_of_nonneg_left (hsec_le S₁ hS₁) hnn
          _ = maskLPlus d₂ μ₂ * (μ₁ S₁ * (subgroupOrder d₁ S₁ : ℝ) * g S₁) := by ring
      have hstep2 := antitone_downset_weighted_le d₁ hμ₁ g hg0 hg_anti
      rw [hLHS, hRHS]
      calc ∑ S₁ ∈ supportSet μ₁, μ₁ S₁ * (subgroupOrder d₁ S₁ : ℝ) *
            (∑ S₂ ∈ I_sec S₁, μ₂ S₂ * (subgroupOrder d₂ S₂ : ℝ))
          ≤ maskLPlus d₂ μ₂ * ∑ S₁ ∈ supportSet μ₁, μ₁ S₁ * (subgroupOrder d₁ S₁ : ℝ) * g S₁ := hstep1
        _ ≤ maskLPlus d₂ μ₂ * (maskLPlus d₁ μ₁ * ∑ S₁ ∈ supportSet μ₁, μ₁ S₁ * g S₁) :=
            mul_le_mul_of_nonneg_left hstep2 h2p_nn
        _ = maskLPlus d₁ μ₁ * maskLPlus d₂ μ₂ * ∑ S₁ ∈ supportSet μ₁, μ₁ S₁ * g S₁ := by ring
    · -- Lower bound: product of attaining downsets
      have hne1 := validDownsets_nonempty hμ₁
      have hne2 := validDownsets_nonempty hμ₂
      obtain ⟨I₁, hI₁, hEq1⟩ := Finset.exists_mem_eq_sup' hne1 (fun I => condAvg d₁ μ₁ I)
      obtain ⟨I₂, hI₂, hEq2⟩ := Finset.exists_mem_eq_sup' hne2 (fun I => condAvg d₂ μ₂ I)
      have hL1 : maskLPlus d₁ μ₁ = condAvg d₁ μ₁ I₁ := by unfold maskLPlus; simp only [hne1, ↓reduceDIte]; exact hEq1
      have hL2 : maskLPlus d₂ μ₂ = condAvg d₂ μ₂ I₂ := by unfold maskLPlus; simp only [hne2, ↓reduceDIte]; exact hEq2
      rcases mem_validDownsets.mp hI₁ with ⟨_, hneI₁, hdown₁⟩
      rcases mem_validDownsets.mp hI₂ with ⟨_, hneI₂, hdown₂⟩
      let I₁₂ := (I₁ ×ˢ I₂).image (fun p => joinMask p.1 p.2)
      have hneI₁₂ : I₁₂.Nonempty := by
        rcases hneI₁ with ⟨S₁, hS₁⟩; rcases hneI₂ with ⟨S₂, hS₂⟩
        exact ⟨joinMask S₁ S₂, Finset.mem_image.mpr ⟨(S₁, S₂), Finset.mem_product.mpr ⟨hS₁, hS₂⟩, rfl⟩⟩
      have hdown₁₂ : IsDownsetOn (supportSet (prodMaskLaw μ₁ μ₂)) I₁₂ := by
        refine ⟨?_, ?_⟩
        · intro S hS
          rcases Finset.mem_image.mp hS with ⟨⟨S₁, S₂⟩, hprod, rfl⟩
          exact (hsupp_prod S₁ S₂).mpr ⟨hdown₁.1 (Finset.mem_product.mp hprod).1,
            hdown₂.1 (Finset.mem_product.mp hprod).2⟩
        · intro S hS T hTP hTS
          rcases Finset.mem_image.mp hS with ⟨⟨S₁, S₂⟩, hprod, rfl⟩
          have hT_eq : T = joinMask (leftMask T) (rightMask T) := (maskPairEquiv.right_inv T).symm
          rw [hT_eq] at hTP hTS ⊢
          have hT12 := (hsupp_prod _ _).mp hTP
          have hsub12 := (joinMask_subset_iff _ _ _ _).mp hTS
          refine Finset.mem_image.mpr ⟨(leftMask T, rightMask T), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
          · exact hdown₁.2 S₁ (Finset.mem_product.mp hprod).1 (leftMask T) hT12.1 hsub12.1
          · exact hdown₂.2 S₂ (Finset.mem_product.mp hprod).2 (rightMask T) hT12.2 hsub12.2
      have hle := condAvg_downset_le_maskLPlus (Fin.append d₁ d₂) hμ12 I₁₂ hneI₁₂ hdown₁₂
      rw [hcond_prod, ← hL1, ← hL2] at hle
      exact hle

/-- Iterated `N`-fold product dimension vector on `Fin (N * n)`. -/
def iterDim {n : ℕ} (d : Fin n → ℕ) : (N : ℕ) → Fin (N * n) → ℕ
  | 0 => fun i => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
  | N + 1 =>
    fun i => (Fin.append (iterDim d N) d) (Fin.cast (Nat.succ_mul N n) i)

/-- Iterated `N`-fold product mask law `μ^{⊗ N}` on `Fin (N * n)`. -/
def iterMaskLaw {n : ℕ} (μ : Finset (Fin n) → ℝ) : (N : ℕ) → Finset (Fin (N * n)) → ℝ
  | 0 => fun _ => 1
  | N + 1 =>
    fun S => prodMaskLaw (iterMaskLaw μ N) μ (S.map (Fin.castOrderIso (Nat.succ_mul N n)).toEmbedding)

private instance instNeZeroIterDim {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] (N : ℕ)
    (i : Fin (N * n)) : NeZero (iterDim d N i) := by
  induction N with
  | zero => exact Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
  | succ M ih =>
    dsimp only [iterDim]
    exact Fin.addCases (fun a => by simpa [Fin.append_left] using ih a)
      (fun b => by simpa [Fin.append_right] using (inferInstance : NeZero (d b)))
      (Fin.cast (Nat.succ_mul M n) i)

private lemma iterDim_ge2 {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 2 ≤ d i) (N : ℕ) :
    ∀ i : Fin (N * n), 2 ≤ iterDim d N i := by
  induction N with
  | zero => intro i; exact Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
  | succ N ih =>
    intro i
    dsimp only [iterDim]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) (Fin.cast (Nat.succ_mul N n) i)
    · simpa [Fin.append_left] using ih a
    · simpa [Fin.append_right] using hd b

private lemma iterMaskLaw_props {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i)
    (μ : Finset (Fin n) → ℝ) (hμ : IsProbLaw μ) (N : ℕ) :
    IsProbLaw (iterMaskLaw μ N) ∧
    maskLMinus (iterDim d N) (iterMaskLaw μ N) = (maskLMinus d μ) ^ N ∧
    maskLPlus (iterDim d N) (iterMaskLaw μ N) = (maskLPlus d μ) ^ N := by
  induction N with
  | zero =>
    have hemp : ∀ S : Finset (Fin (0 * n)), S = ∅ := fun S =>
      Finset.eq_empty_iff_forall_notMem.mpr fun i _ => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
    have hprob0 : IsProbLaw (iterMaskLaw μ 0) := by
      refine ⟨fun _ => by simp [iterMaskLaw], ?_⟩
      have huniv : (Finset.univ : Finset (Finset (Fin (0 * n)))) = {∅} := by
        ext S; simp [hemp S]
      rw [huniv]; simp [iterMaskLaw]
    have hsupp : supportSet (iterMaskLaw μ 0) = {∅} := by
      ext S; simp [supportSet, iterMaskLaw, hemp S]
    have hLm0 : maskLMinus (iterDim d 0) (iterMaskLaw μ 0) = 1 := by
      have hne := validPrincipals_nonempty hprob0
      unfold maskLMinus; simp only [hne, ↓reduceDIte]
      have hflt0 : (supportSet (iterMaskLaw μ 0)).filter (fun S => S ⊆ ∅) = {∅} := by
        rw [hsupp]; ext S; simp
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun A _ => ?_
        rw [hemp A, hflt0]
        simp [condAvg, iterMaskLaw, subgroupOrder]
      · have h0mem : (∅ : Finset (Fin (0 * n))) ∈ validPrincipals (iterMaskLaw μ 0) := by
          simp only [validPrincipals, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hflt0]; exact Finset.singleton_nonempty _
        have hle := Finset.le_sup' (f := fun A => condAvg (iterDim d 0) (iterMaskLaw μ 0)
          ((supportSet (iterMaskLaw μ 0)).filter (fun S => S ⊆ A))) h0mem
        rw [hflt0] at hle
        simpa [condAvg, iterMaskLaw, subgroupOrder] using hle
    have hLp0 : maskLPlus (iterDim d 0) (iterMaskLaw μ 0) = 1 := by
      have hne := validDownsets_nonempty hprob0
      unfold maskLPlus; simp only [hne, ↓reduceDIte]
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun I hI => ?_
        rcases mem_validDownsets.mp hI with ⟨hsub, hneI, _⟩
        rw [hsupp] at hsub
        have hIeq : I = {∅} := (Finset.subset_singleton_iff.mp hsub).resolve_left hneI.ne_empty
        rw [hIeq]; simp [condAvg, iterMaskLaw, subgroupOrder]
      · have h0mem : ({∅} : Finset (Finset (Fin (0 * n)))) ∈ validDownsets (iterMaskLaw μ 0) := by
          refine mem_validDownsets.mpr ⟨by rw [hsupp], Finset.singleton_nonempty _, ?_⟩
          rw [hsupp]
          exact ⟨Finset.Subset.rfl, fun _ _ _ h _ => h⟩
        have hle := Finset.le_sup' (f := fun I => condAvg (iterDim d 0) (iterMaskLaw μ 0) I) h0mem
        simpa [condAvg, iterMaskLaw, subgroupOrder] using hle
    exact ⟨hprob0, by simpa using hLm0, by simpa using hLp0⟩
  | succ N ih =>
    rcases ih with ⟨hprobN, hLmN, hLpN⟩
    have hdN : ∀ i, 1 ≤ iterDim d N i := by
      clear hprobN hLmN hLpN
      induction N with
      | zero => intro i; exact Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
      | succ M ihM =>
        intro i; dsimp only [iterDim]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) (Fin.cast (Nat.succ_mul M n) i)
        · simpa [Fin.append_left] using ihM a
        · simpa [Fin.append_right] using hd b
    let eFin : Fin ((N + 1) * n) ≃o Fin (N * n + n) := Fin.castOrderIso (Nat.succ_mul N n)
    let eMask : Finset (Fin ((N + 1) * n)) ≃ Finset (Fin (N * n + n)) :=
      { toFun := fun S => S.map eFin.toEmbedding
        invFun := fun T => T.map eFin.symm.toEmbedding
        left_inv := fun S => by ext x; simp
        right_inv := fun T => by ext x; simp }
    have hmult := downset_bounds_multiplicative (iterDim d N) hdN d hd (iterMaskLaw μ N) hprobN μ hμ
    have hprob1 := prodMaskLaw_isProbLaw hprobN hμ
    have hprobS : IsProbLaw (iterMaskLaw μ (N + 1)) := by
      refine ⟨fun S => hprob1.1 (eMask S), ?_⟩
      change ∑ S : Finset (Fin ((N + 1) * n)), prodMaskLaw (iterMaskLaw μ N) μ (eMask S) = 1
      rw [Equiv.sum_comp eMask, hprob1.2]
    have hord_eq : ∀ S : Finset (Fin ((N + 1) * n)),
        subgroupOrder (iterDim d (N + 1)) S = subgroupOrder (Fin.append (iterDim d N) d) (eMask S) := by
      intro S; unfold subgroupOrder
      exact (Finset.prod_map S eFin.toEmbedding (Fin.append (iterDim d N) d)).symm
    have hsub_iff : ∀ S T : Finset (Fin ((N + 1) * n)), S ⊆ T ↔ eMask S ⊆ eMask T := fun S T =>
      (Finset.map_subset_map (f := eFin.toEmbedding)).symm
    have hsupp_eq : ∀ S, S ∈ supportSet (iterMaskLaw μ (N + 1)) ↔ eMask S ∈ supportSet (prodMaskLaw (iterMaskLaw μ N) μ) := fun S => by
      rw [supportSet, supportSet, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rfl
    have hlaw_symm : ∀ T, iterMaskLaw μ (N + 1) (eMask.symm T) = prodMaskLaw (iterMaskLaw μ N) μ T := fun T => by
      change prodMaskLaw (iterMaskLaw μ N) μ (eMask (eMask.symm T)) = _
      rw [eMask.apply_symm_apply]
    have hLmS : maskLMinus (iterDim d (N + 1)) (iterMaskLaw μ (N + 1)) =
        maskLMinus (Fin.append (iterDim d N) d) (prodMaskLaw (iterMaskLaw μ N) μ) := by
      have hneA := validPrincipals_nonempty hprobS
      have hneB := validPrincipals_nonempty hprob1
      unfold maskLMinus; simp only [hneA, hneB, ↓reduceDIte]
      apply le_antisymm
      · refine Finset.sup'_le hneA _ fun A hA => ?_
        have hcond_eq : condAvg (iterDim d (N + 1)) (iterMaskLaw μ (N + 1))
            ((supportSet (iterMaskLaw μ (N + 1))).filter (fun S => S ⊆ A)) =
            condAvg (Fin.append (iterDim d N) d) (prodMaskLaw (iterMaskLaw μ N) μ)
              ((supportSet (prodMaskLaw (iterMaskLaw μ N) μ)).filter (fun T => T ⊆ eMask A)) := by
          unfold condAvg
          congr 1
          · refine Finset.sum_bij (fun S _ => eMask S) ?_ (fun _ _ _ _ h => eMask.injective h) ?_ ?_
            · intro S hS
              exact Finset.mem_filter.mpr ⟨(hsupp_eq S).mp (Finset.mem_filter.mp hS).1,
                (hsub_iff S A).mp (Finset.mem_filter.mp hS).2⟩
            · intro T hT
              refine ⟨eMask.symm T, Finset.mem_filter.mpr ⟨(hsupp_eq _).mpr (by simpa using (Finset.mem_filter.mp hT).1),
                (hsub_iff _ A).mpr (by simpa using (Finset.mem_filter.mp hT).2)⟩, by simp⟩
            · intro S _; rw [hord_eq S]; rfl
          · refine Finset.sum_bij (fun S _ => eMask S) ?_ (fun _ _ _ _ h => eMask.injective h) ?_ (fun _ _ => rfl)
            · intro S hS
              exact Finset.mem_filter.mpr ⟨(hsupp_eq S).mp (Finset.mem_filter.mp hS).1,
                (hsub_iff S A).mp (Finset.mem_filter.mp hS).2⟩
            · intro T hT
              refine ⟨eMask.symm T, Finset.mem_filter.mpr ⟨(hsupp_eq _).mpr (by simpa using (Finset.mem_filter.mp hT).1),
                (hsub_iff _ A).mpr (by simpa using (Finset.mem_filter.mp hT).2)⟩, by simp⟩
        rw [hcond_eq]
        rcases (Finset.mem_filter.mp hA).2 with ⟨S, hS⟩
        refine Finset.le_sup' (f := fun B => condAvg _ _ ((supportSet _).filter (fun T => T ⊆ B)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eMask S,
            Finset.mem_filter.mpr ⟨(hsupp_eq S).mp (Finset.mem_filter.mp hS).1,
              (hsub_iff S A).mp (Finset.mem_filter.mp hS).2⟩⟩)
      · refine Finset.sup'_le hneB _ fun B hB => ?_
        let A := eMask.symm B
        have hcond_eq : condAvg (Fin.append (iterDim d N) d) (prodMaskLaw (iterMaskLaw μ N) μ)
            ((supportSet (prodMaskLaw (iterMaskLaw μ N) μ)).filter (fun T => T ⊆ B)) =
            condAvg (iterDim d (N + 1)) (iterMaskLaw μ (N + 1))
              ((supportSet (iterMaskLaw μ (N + 1))).filter (fun S => S ⊆ A)) := by
          unfold condAvg
          congr 1
          · refine Finset.sum_bij (fun T _ => eMask.symm T) ?_ (fun _ _ _ _ h => eMask.symm.injective h) ?_ ?_
            · intro T hT
              exact Finset.mem_filter.mpr ⟨(hsupp_eq _).mpr (by simpa using (Finset.mem_filter.mp hT).1),
                (hsub_iff _ A).mpr (by simpa [A] using (Finset.mem_filter.mp hT).2)⟩
            · intro S hS
              refine ⟨eMask S, Finset.mem_filter.mpr ⟨(hsupp_eq S).mp (Finset.mem_filter.mp hS).1,
                by have := (hsub_iff S A).mp (Finset.mem_filter.mp hS).2; simpa [A] using this⟩, by simp⟩
            · intro T _; rw [hord_eq (eMask.symm T), hlaw_symm T, eMask.apply_symm_apply]
          · refine Finset.sum_bij (fun T _ => eMask.symm T) ?_ (fun _ _ _ _ h => eMask.symm.injective h) ?_ ?_
            · intro T hT
              exact Finset.mem_filter.mpr ⟨(hsupp_eq _).mpr (by simpa using (Finset.mem_filter.mp hT).1),
                (hsub_iff _ A).mpr (by simpa [A] using (Finset.mem_filter.mp hT).2)⟩
            · intro S hS
              refine ⟨eMask S, Finset.mem_filter.mpr ⟨(hsupp_eq S).mp (Finset.mem_filter.mp hS).1,
                by have := (hsub_iff S A).mp (Finset.mem_filter.mp hS).2; simpa [A] using this⟩, by simp⟩
            · intro T _; exact (hlaw_symm T).symm
        rw [hcond_eq]
        rcases (Finset.mem_filter.mp hB).2 with ⟨T, hT⟩
        refine Finset.le_sup' (f := fun A' => condAvg _ _ ((supportSet _).filter (fun S => S ⊆ A')))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eMask.symm T,
            Finset.mem_filter.mpr ⟨(hsupp_eq _).mpr (by simpa using (Finset.mem_filter.mp hT).1),
              (hsub_iff _ A).mpr (by simpa [A] using (Finset.mem_filter.mp hT).2)⟩⟩)
    have hLpS : maskLPlus (iterDim d (N + 1)) (iterMaskLaw μ (N + 1)) =
        maskLPlus (Fin.append (iterDim d N) d) (prodMaskLaw (iterMaskLaw μ N) μ) := by
      have hneA := validDownsets_nonempty hprobS
      have hneB := validDownsets_nonempty hprob1
      unfold maskLPlus; simp only [hneA, hneB, ↓reduceDIte]
      apply le_antisymm
      · refine Finset.sup'_le hneA _ fun I hI => ?_
        rw [mem_validDownsets] at hI
        rcases hI with ⟨_, hIne, hIdown⟩
        let J := I.image eMask
        have hcond_eq : condAvg (iterDim d (N + 1)) (iterMaskLaw μ (N + 1)) I =
            condAvg (Fin.append (iterDim d N) d) (prodMaskLaw (iterMaskLaw μ N) μ) J := by
          unfold condAvg
          congr 1
          · rw [Finset.sum_image (fun _ _ _ _ h => eMask.injective h)]
            refine Finset.sum_congr rfl fun S _ => by rw [hord_eq S]; rfl
          · rw [Finset.sum_image (fun _ _ _ _ h => eMask.injective h)]; rfl
        rw [hcond_eq]
        refine Finset.le_sup' (f := fun J' => condAvg _ _ J') ?_
        refine mem_validDownsets.mpr ⟨?_, hIne.image _, ?_, ?_⟩
        · intro T hT; rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
          exact (hsupp_eq S).mp (hIdown.1 hS)
        · intro T hT; rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
          exact (hsupp_eq S).mp (hIdown.1 hS)
        · intro T hT U hUP hUT
          rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
          refine Finset.mem_image.mpr ⟨eMask.symm U, hIdown.2 S hS (eMask.symm U)
            ((hsupp_eq _).mpr (by simpa using hUP)) ((hsub_iff _ S).mpr (by simpa using hUT)), by simp⟩
      · refine Finset.sup'_le hneB _ fun J hJ => ?_
        rw [mem_validDownsets] at hJ
        rcases hJ with ⟨_, hJne, hJdown⟩
        let I := J.image eMask.symm
        have hcond_eq : condAvg (Fin.append (iterDim d N) d) (prodMaskLaw (iterMaskLaw μ N) μ) J =
            condAvg (iterDim d (N + 1)) (iterMaskLaw μ (N + 1)) I := by
          unfold condAvg
          congr 1
          · rw [Finset.sum_image (fun _ _ _ _ h => eMask.symm.injective h)]
            refine Finset.sum_congr rfl fun T _ => by rw [hord_eq (eMask.symm T), hlaw_symm T, eMask.apply_symm_apply]
          · rw [Finset.sum_image (fun _ _ _ _ h => eMask.symm.injective h)]
            refine Finset.sum_congr rfl fun T _ => (hlaw_symm T).symm
        rw [hcond_eq]
        refine Finset.le_sup' (f := fun I' => condAvg _ _ I') ?_
        refine mem_validDownsets.mpr ⟨?_, hJne.image _, ?_, ?_⟩
        · intro S hS; rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
          exact (hsupp_eq _).mpr (by simpa using hJdown.1 hT)
        · intro S hS; rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
          exact (hsupp_eq _).mpr (by simpa using hJdown.1 hT)
        · intro S hS U hUP hUS
          rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
          refine Finset.mem_image.mpr ⟨eMask U, hJdown.2 T hT (eMask U)
            ((hsupp_eq U).mp hUP) (by have := (hsub_iff U (eMask.symm T)).mp hUS; simpa using this), by simp⟩
    rw [hLmS, hLpS, hmult.1, hmult.2, hLmN, hLpN, pow_succ, pow_succ]
    exact ⟨hprobS, rfl, rfl⟩

/-- **Theorem 6 (Regularized LOCC rate in `[log₂ L_-, log₂ L_+]`, Theorem `thm:downsets` asymptotic part)**:
For every `N ≥ 1`, any feasible `k_N` for `μ^{⊗ N}` satisfies `log₂ L_- ≤ (log₂ k_N) / N`,
and there exists an achievable sequence `k_N` with `(log₂ k_N) / N < log₂ L_+ + 1 / N`.
In particular, when `L_- = L_+`, the regularized cost converges to `log₂ L_+`. -/
theorem thm_downsets_regularized_rate {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (μ : Finset (Fin n) → ℝ) (hμ : IsProbLaw μ) :
    (∀ N : ℕ, 1 ≤ N →
      (∀ k : ℕ, HasFactorWidthLe k (maskKernel (iterDim d N) (iterMaskLaw μ N)) →
        Real.logb 2 (maskLMinus d μ) ≤ Real.logb 2 (k : ℝ) / (N : ℝ)) ∧
      (∃ k : ℕ, 1 ≤ k ∧ HasFactorWidthLe k (maskKernel (iterDim d N) (iterMaskLaw μ N)) ∧
        Real.logb 2 (k : ℝ) / (N : ℝ) < Real.logb 2 (maskLPlus d μ) + 1 / (N : ℝ))) ∧
    (maskLMinus d μ = maskLPlus d μ →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ k : ℕ, 1 ≤ k ∧ HasFactorWidthLe k (maskKernel (iterDim d N) (iterMaskLaw μ N)) ∧
          |Real.logb 2 (k : ℝ) / (N : ℝ) - Real.logb 2 (maskLPlus d μ)| < ε) := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  have hord := maskQ_le_maskLMinus_le_maskLPlus d hd1 hμ
  have hLm_pos : 0 < maskLMinus d μ := by linarith
  have hLp_pos : 0 < maskLPlus d μ := by linarith
  have hN_part : ∀ N : ℕ, 1 ≤ N →
      (∀ k : ℕ, HasFactorWidthLe k (maskKernel (iterDim d N) (iterMaskLaw μ N)) →
        Real.logb 2 (maskLMinus d μ) ≤ Real.logb 2 (k : ℝ) / (N : ℝ)) ∧
      (∃ k : ℕ, 1 ≤ k ∧ HasFactorWidthLe k (maskKernel (iterDim d N) (iterMaskLaw μ N)) ∧
        Real.logb 2 (k : ℝ) / (N : ℝ) < Real.logb 2 (maskLPlus d μ) + 1 / (N : ℝ)) := by
    intro N hN
    have hprops := iterMaskLaw_props d hd1 μ hμ N
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    constructor
    · intro k hfw
      have hlo := maskKernel_principal_restriction_lower (iterDim d N) (iterDim_ge2 d hd N)
        (iterMaskLaw μ N) hprops.1 hfw
      rw [hprops.2.1] at hlo
      have hpow_pos : 0 < (maskLMinus d μ) ^ N := pow_pos hLm_pos N
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hpow_pos hlo
      rw [le_div_iff₀ hN_pos, mul_comm, ← Real.logb_pow]
      exact Real.logb_le_logb_of_le (by norm_num) hpow_pos hlo
    · obtain ⟨k, hk_lt, hfw⟩ := (thm_downsets_upper_bound (iterDim d N) (iterDim_ge2 d hd N)
        (iterMaskLaw μ N) hprops.1).1
      rw [hprops.2.2] at hk_lt
      have hlo := maskKernel_principal_restriction_lower (iterDim d N) (iterDim_ge2 d hd N)
        (iterMaskLaw μ N) hprops.1 hfw
      rw [hprops.2.1] at hlo
      have hpow_ge1 : (1 : ℝ) ≤ (maskLMinus d μ) ^ N := one_le_pow₀ (by linarith)
      have hk1 : 1 ≤ k := by
        have : (1 : ℝ) ≤ (k : ℝ) := le_trans hpow_ge1 hlo
        exact_mod_cast this
      refine ⟨k, hk1, hfw, ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hlog_lt : Real.logb 2 (k : ℝ) < Real.logb 2 (2 * (maskLPlus d μ) ^ N) :=
        Real.logb_lt_logb (by norm_num) hk_pos hk_lt
      rw [Real.logb_mul (by norm_num) (ne_of_gt (pow_pos hLp_pos N)),
        Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog_lt
      rw [div_lt_iff₀ hN_pos]
      have hcancel : (Real.logb 2 (maskLPlus d μ) + 1 / (N : ℝ)) * (N : ℝ) =
          (N : ℝ) * Real.logb 2 (maskLPlus d μ) + 1 := by
        field_simp [ne_of_gt hN_pos]
      linarith
  refine ⟨hN_part, fun heq ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h1N_lt : 1 / (N : ℝ) < ε := by
    have hNgt : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hNgt
    linarith
  obtain ⟨k, hk1, hfw, hup⟩ := (hN_part N hN1).2
  have hlo := (hN_part N hN1).1 k hfw
  rw [heq] at hlo
  refine ⟨k, hk1, hfw, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-! ## Section 6: Corollary `thm:associated` (Size-tilt, Association, Exchangeability, Markov, Antichains) -/

/-- **Theorem 7 (Corollary `thm:associated` Part 1 — Size-tilt domination and exact whole-ebit cost)**:
Size-tilt stochastic domination on downsets (`∀ I downset, ∑_{S ∈ I} m(S) μ(S) ≤ Q * ∑_{S ∈ I} μ(S)`)
holds iff `L_+ = Q` (and then `L_- = L_+ = Q`). Moreover, if every `d i` is a power of `2` and
`L_- = L_+`, then for every `N ≥ 1` and `B : ℕ`, `HasFactorWidthLe (2^B) K_{μ^{⊗N}} ↔ L_+^N ≤ 2^B`. -/
theorem cor_size_tilt_domination_exact {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (μ : Finset (Fin n) → ℝ) (hμ : IsProbLaw μ) :
    ((∀ I : Finset (Finset (Fin n)), IsDownsetOn (supportSet μ) I →
        ∑ S ∈ I, μ S * (subgroupOrder d S : ℝ) ≤ maskQ d μ * ∑ S ∈ I, μ S) ↔
      maskLPlus d μ = maskQ d μ) ∧
    (maskLPlus d μ = maskQ d μ → maskLMinus d μ = maskQ d μ) ∧
    ((∀ i : Fin n, ∃ e : ℕ, d i = 2 ^ e) → maskLMinus d μ = maskLPlus d μ →
      ∀ (N : ℕ), 1 ≤ N → ∀ B : ℕ,
        HasFactorWidthLe (2 ^ B) (maskKernel (iterDim d N) (iterMaskLaw μ N)) ↔
          (maskLPlus d μ) ^ N ≤ ((2 ^ B : ℕ) : ℝ)) := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  have hord := maskQ_le_maskLMinus_le_maskLPlus d hd1 hμ
  refine ⟨?_, fun hEq => by linarith, ?_⟩
  · constructor
    · intro hdom
      apply le_antisymm _ (by linarith)
      have hne := validDownsets_nonempty hμ
      unfold maskLPlus; simp only [hne, ↓reduceDIte]
      refine Finset.sup'_le hne _ fun I hI => ?_
      rcases mem_validDownsets.mp hI with ⟨_, hIne, hIdown⟩
      exact (div_le_iff₀ (sum_pos_of_mem_support hIne hIdown.1)).mpr (hdom I hIdown)
    · intro hEq I hIdown
      by_cases hIne : I.Nonempty
      · have hle := condAvg_downset_le_maskLPlus d hμ I hIne hIdown
        rw [hEq] at hle
        exact (div_le_iff₀ (sum_pos_of_mem_support hIne hIdown.1)).mp hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hIne]; simp
  · intro hpow2 hEq N hN B
    have hprops := iterMaskLaw_props d hd1 μ hμ N
    constructor
    · intro hfw
      have hlo := maskKernel_principal_restriction_lower (iterDim d N) (iterDim_ge2 d hd N)
        (iterMaskLaw μ N) hprops.1 hfw
      rw [hprops.2.1, hEq] at hlo
      exact hlo
    · intro hle
      refine (thm_downsets_upper_bound (iterDim d N) (iterDim_ge2 d hd N)
        (iterMaskLaw μ N) hprops.1).2 (2 ^ B) (by rw [hprops.2.2]; exact hle) ?_
      intro V hV_supp hVlt
      rw [hprops.2.2] at hVlt
      -- Every coordinate of `iterDim d N` is a power of 2, so `subgroupOrder (iterDim d N) V = 2^e`.
      have hiter_pow2 : ∀ i : Fin (N * n), ∃ e : ℕ, iterDim d N i = 2 ^ e := by
        clear hprops hle hVlt hV_supp hN V
        induction N with
        | zero => intro i; exact Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
        | succ M ihM =>
          intro i; dsimp only [iterDim]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) (Fin.cast (Nat.succ_mul M n) i)
          · simpa [Fin.append_left] using ihM a
          · simpa [Fin.append_right] using hpow2 b
      have hprod_pow2 : ∀ s : Finset (Fin (N * n)), ∃ e : ℕ, ∏ i ∈ s, iterDim d N i = 2 ^ e := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert a t ha ih =>
          rcases hiter_pow2 a with ⟨ea, hea⟩
          rcases ih with ⟨et, het⟩
          exact ⟨ea + et, by rw [Finset.prod_insert ha, hea, het, pow_add]⟩
      obtain ⟨e, he⟩ := hprod_pow2 V
      rw [subgroupOrder, he] at hVlt ⊢
      have he_le_B : e ≤ B := by
        have hlt2 : ((2 ^ e : ℕ) : ℝ) < ((2 ^ B : ℕ) : ℝ) := lt_of_lt_of_le hVlt hle
        have hlt2' : 2 ^ e < 2 ^ B := by exact_mod_cast hlt2
        exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2')
      exact Nat.pow_dvd_pow 2 he_le_B

/-- Positive association (FKG) predicate on a mask law `μ`. -/
def IsPositivelyAssociated {n : ℕ} (μ : Finset (Fin n) → ℝ) : Prop :=
  ∀ f g : Finset (Fin n) → ℝ,
    (∀ S T, S ⊆ T → f S ≤ f T) →
    (∀ S T, S ⊆ T → g S ≤ g T) →
    (∑ S, μ S * f S) * (∑ S, μ S * g S) ≤ ∑ S, μ S * (f S * g S)

/-- **Theorem 8 (Corollary `thm:associated` Part 2 — Positively associated mask laws)**:
Any positively associated mask law satisfies `L_+ = L_- = Q`. -/
theorem associated_law_exact_rate {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 2 ≤ d i)
    (μ : Finset (Fin n) → ℝ) (hμ : IsProbLaw μ)
    (hassoc : IsPositivelyAssociated μ) :
    maskLPlus d μ = maskQ d μ ∧ maskLMinus d μ = maskQ d μ := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => le_trans (by decide) (hd i)
  have hcor := cor_size_tilt_domination_exact d hd μ hμ
  have hEq : maskLPlus d μ = maskQ d μ := hcor.1.mp fun I hIdown => by
    let f : Finset (Fin n) → ℝ := fun S => (subgroupOrder d S : ℝ)
    -- `g(S) = 1` if `∃ T ∈ I, ¬ S ⊆ T`? Even cleaner: `g(S) = 0` if `∃ T ∈ I, S ⊆ T` else `1`.
    let g : Finset (Fin n) → ℝ := fun S => if ∃ T ∈ I, S ⊆ T then 0 else 1
    have hf_mono : ∀ S T, S ⊆ T → f S ≤ f T := fun S T hST => by
      dsimp only [f, subgroupOrder]
      have hdiv : ∏ i ∈ S, d i ≤ ∏ i ∈ T, d i := by
        have h1 : ∏ i ∈ T, d i = (∏ i ∈ S, d i) * ∏ i ∈ T \ S, d i := by
          rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hST]
        rw [h1]
        exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => hd1 i)
      exact_mod_cast hdiv
    have hg_mono : ∀ S T, S ⊆ T → g S ≤ g T := fun S T hST => by
      dsimp only [g]
      by_cases h1 : ∃ U ∈ I, S ⊆ U <;> by_cases h2 : ∃ U ∈ I, T ⊆ U
      · simp [h1, h2]
      · simp [h1, h2]
      · exfalso; rcases h2 with ⟨U, hUI, hTU⟩; exact h1 ⟨U, hUI, hST.trans hTU⟩
      · simp [h1, h2]
    have hfk := hassoc f g hf_mono hg_mono
    have hg_on_P : ∀ S ∈ supportSet μ, g S = if S ∈ I then 0 else 1 := fun S hSP => by
      dsimp only [g]
      by_cases hSI : S ∈ I
      · have hex : ∃ T ∈ I, S ⊆ T := ⟨S, hSI, Finset.Subset.rfl⟩
        simp [hSI, hex]
      · have hnot : ¬ ∃ T ∈ I, S ⊆ T := by
          rintro ⟨T, hTI, hST⟩; exact hSI (hIdown.2 T hTI S hSP hST)
        simp [hSI, hnot]
    have hsum_g : ∑ S : Finset (Fin n), μ S * g S = 1 - ∑ S ∈ I, μ S := by
      have h1 : ∑ S : Finset (Fin n), μ S * g S = ∑ S ∈ supportSet μ, μ S * g S := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
        simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have h0 : μ S = 0 := le_antisymm hnot (hμ.1 S); simp [h0]
      rw [h1]
      have h2 : ∑ S ∈ supportSet μ, μ S * g S =
          ∑ S ∈ supportSet μ, (μ S - if S ∈ I then μ S else 0) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hg_on_P S hS]; split_ifs <;> ring
      rw [h2, Finset.sum_sub_distrib, sum_support_eq_one hμ, ← Finset.sum_filter]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hIdown.1 h
    have hsum_fg : ∑ S : Finset (Fin n), μ S * (f S * g S) =
        maskQ d μ - ∑ S ∈ I, μ S * (subgroupOrder d S : ℝ) := by
      have h1 : ∑ S : Finset (Fin n), μ S * (f S * g S) = ∑ S ∈ supportSet μ, μ S * (f S * g S) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
        simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have h0 : μ S = 0 := le_antisymm hnot (hμ.1 S); simp [h0]
      rw [h1]
      have h2 : ∑ S ∈ supportSet μ, μ S * (f S * g S) =
          ∑ S ∈ supportSet μ, (μ S * f S - if S ∈ I then μ S * f S else 0) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hg_on_P S hS]; split_ifs <;> ring
      rw [h2, Finset.sum_sub_distrib, ← maskQ_eq_sum_support d hμ, ← Finset.sum_filter]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hIdown.1 h
    have hsum_f : ∑ S : Finset (Fin n), μ S * f S = maskQ d μ := rfl
    rw [hsum_f, hsum_g, hsum_fg] at hfk
    linarith
  exact ⟨hEq, hcor.2.1 hEq⟩

/-- **Theorem 9 (Corollary `thm:associated` Part 3 — Exchangeable mask laws on common dimension)**:
If all coordinates have common dimension `d₀ ≥ 2` and `μ` is permutation-invariant, then `L_+ = L_- = Q`. -/
theorem exchangeable_common_dim_exact {n d₀ : ℕ} [NeZero d₀] (hd₀ : 2 ≤ d₀)
    (μ : Finset (Fin n) → ℝ) (hμ : IsProbLaw μ)
    (hexch : ∀ σ : Equiv.Perm (Fin n), ∀ S : Finset (Fin n), μ (S.map σ.toEmbedding) = μ S) :
    maskLPlus (fun _ => d₀) μ = maskQ (fun _ => d₀) μ ∧
    maskLMinus (fun _ => d₀) μ = maskQ (fun _ => d₀) μ := by
  let d : Fin n → ℕ := fun _ => d₀
  have hd : ∀ i, 2 ≤ d i := fun _ => hd₀
  have hcor := cor_size_tilt_domination_exact d hd μ hμ
  have hEq : maskLPlus d μ = maskQ d μ := hcor.1.mp fun I hIdown => by
    -- Symmetrize `1_I` over all permutations `σ ∈ S_n` to obtain a decreasing function of `|S|`.
    let q : Fin (n + 1) → ℝ := fun k =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1), μ S
    let c : Fin (n + 1) → ℝ := fun k => ((n.choose k.1 : ℕ) : ℝ)
    have hc_pos : ∀ k : Fin (n + 1), 0 < c k := fun k => by
      dsimp only [c]; exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.2)
    -- Every subset of size `k` has the same `μ`-mass `q k / C(n, k)`!
    have hμ_const : ∀ (k : Fin (n + 1)) (S : Finset (Fin n)), S.card = k.1 →
        μ S * c k = q k := by
      intro k S hSk
      have hcard_flt : (Finset.univ.filter (fun T : Finset (Fin n) => T.card = k.1)).card = n.choose k.1 := by
        have : Finset.univ.filter (fun T : Finset (Fin n) => T.card = k.1) =
            (Finset.univ : Finset (Fin n)).powersetCard k.1 := by
          ext T; simp [Finset.mem_powersetCard]
        rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      dsimp only [q, c]
      rw [← hcard_flt, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      have hsame : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = k.1), μ S = μ T := by
        intro T hT
        have hTk : T.card = k.1 := (Finset.mem_filter.mp hT).2
        have hcard_eq : S.card = T.card := by omega
        -- Any two Finsets of the same cardinality in `Fin n` are related by a permutation `σ`!
        have heq1 : Fintype.card S = Fintype.card T := by simp [hcard_eq]
        have heq2 : Fintype.card (Sᶜ : Finset (Fin n)) = Fintype.card (Tᶜ : Finset (Fin n)) := by
          simp [hcard_eq]
        let e1 : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq heq1
        let e2 : {x // x ∉ S} ≃ {x // x ∉ T} := Fintype.equivOfCardEq (by
          simpa only [Finset.mem_compl] using heq2)
        let σ : Equiv.Perm (Fin n) :=
          (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
        have hmap : S.map σ.toEmbedding = T := by
          ext y
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hx, rfl⟩
            change (Equiv.sumCompl (· ∈ T)) ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (· ∈ S)).symm x)) ∈ T
            have h1 : (Equiv.sumCompl (· ∈ S)).symm x = Sum.inl ⟨x, hx⟩ := by
              apply (Equiv.sumCompl (· ∈ S)).injective; simp [Equiv.sumCompl_apply_inl]
            rw [h1]; simp [Equiv.sumCompl_apply_inl]
          · intro hy
            let x := e1.symm ⟨y, hy⟩
            refine ⟨x.1, x.2, ?_⟩
            change (Equiv.sumCompl (· ∈ T)) ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (· ∈ S)).symm x.1)) = y
            have h1 : (Equiv.sumCompl (· ∈ S)).symm x.1 = Sum.inl x := by
              apply (Equiv.sumCompl (· ∈ S)).injective; simp [Equiv.sumCompl_apply_inl]
            rw [h1]; simp [Equiv.sumCompl_apply_inl, x]
        rw [← hmap, hexch σ S]
      exact Finset.sum_congr rfl fun T hT => hsame T hT
    let I_cl : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => ∃ T ∈ I, S ⊆ T)
    have hI_on_P : ∀ S ∈ supportSet μ, S ∈ I_cl ↔ S ∈ I := fun S hSP => by
      simp only [I_cl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨T, hTI, hST⟩ => hIdown.2 T hTI S hSP hST, fun hSI => ⟨S, hSI, Finset.Subset.rfl⟩⟩
    let f_cl : Fin (n + 1) → ℝ := fun k =>
      ((Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1 ∧ S ∈ I_cl)).card : ℝ)
    let rho : Fin (n + 1) → ℝ := fun k => f_cl k / c k
    -- Double-counting: for every `k < n`, `rho (k + 1) ≤ rho k`!
    have hrho_anti : ∀ j k : Fin (n + 1), j.1 ≤ k.1 → rho k ≤ rho j := by
      have hstep : ∀ (j : ℕ) (hj : j + 1 < n + 1),
          rho ⟨j + 1, hj⟩ ≤ rho ⟨j, Nat.lt_of_succ_lt hj⟩ := by
        intro j hj
        -- Count pairs `(T, S)` with `T ⊂ S`, `|T| = j`, `|S| = j + 1`, `S ∈ I_cl`.
        -- Each `S ∈ I_cl` of size `j + 1` has `j + 1` subsets `T` of size `j` (all in `I_cl`!).
        -- Each `T ∈ I_cl` of size `j` has at most `n - j` supersets `S ∈ I_cl` of size `j + 1`.
        let A_j := Finset.univ.filter (fun T : Finset (Fin n) => T.card = j ∧ T ∈ I_cl)
        let A_j1 := Finset.univ.filter (fun S : Finset (Fin n) => S.card = j + 1 ∧ S ∈ I_cl)
        let Pairs := (A_j ×ˢ A_j1).filter (fun p => p.1 ⊆ p.2)
        have hcount1 : Pairs.card = (j + 1) * A_j1.card := by
          have hfib : ∀ S ∈ A_j1, (A_j.filter (fun T => T ⊆ S)).card = j + 1 := by
            intro S hS
            have hScard : S.card = j + 1 := (Finset.mem_filter.mp hS).2.1
            have hSI : S ∈ I_cl := (Finset.mem_filter.mp hS).2.2
            have heq : A_j.filter (fun T => T ⊆ S) = S.powersetCard j := by
              ext T
              simp only [A_j, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
              constructor
              · rintro ⟨⟨hTc, _⟩, hTS⟩; exact ⟨hTS, hTc⟩
              · rintro ⟨hTS, hTc⟩
                rcases (Finset.mem_filter.mp hSI).2 with ⟨U, hUI, hSU⟩
                exact ⟨⟨hTc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, U, hUI, hTS.trans hSU⟩⟩, hTS⟩
            rw [heq, Finset.card_powersetCard, hScard, Nat.choose_succ_self_right]
          have hsum : Pairs.card = ∑ S ∈ A_j1, (A_j.filter (fun T => T ⊆ S)).card := by
            simp only [Pairs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
          rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
        have hcount2 : Pairs.card ≤ (n - j) * A_j.card := by
          have hfib : ∀ T ∈ A_j, (A_j1.filter (fun S => T ⊆ S)).card ≤ n - j := by
            intro T hT
            have hTcard : T.card = j := (Finset.mem_filter.mp hT).2.1
            have hsub : A_j1.filter (fun S => T ⊆ S) ⊆
                (Finset.univ \ T).image (fun x => insert x T) := by
              intro S hS
              have hScard : S.card = j + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
              have hTS : T ⊆ S := (Finset.mem_filter.mp hS).2
              have hne : (S \ T).Nonempty := by
                rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, hScard, hTcard]; omega
              rcases hne with ⟨x, hx⟩
              have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
              have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
              refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxT⟩, ?_⟩
              refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hxS, hTS⟩) ?_
              rw [Finset.card_insert_of_notMem hxT, hTcard, hScard]
            calc (A_j1.filter (fun S => T ⊆ S)).card
                ≤ ((Finset.univ \ T).image (fun x => insert x T)).card := Finset.card_le_card hsub
              _ ≤ (Finset.univ \ T).card := Finset.card_image_le
              _ = n - j := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
                    Finset.card_univ, Fintype.card_fin, hTcard]
          have hsum : Pairs.card = ∑ T ∈ A_j, (A_j1.filter (fun S => T ⊆ S)).card := by
            simp only [Pairs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
          rw [hsum]
          calc ∑ T ∈ A_j, (A_j1.filter (fun S => T ⊆ S)).card
              ≤ ∑ _T ∈ A_j, (n - j) := Finset.sum_le_sum hfib
            _ = (n - j) * A_j.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hineqN : (j + 1) * A_j1.card ≤ (n - j) * A_j.card := by omega
        have hbinom : (j + 1) * n.choose (j + 1) = (n - j) * n.choose j := by
          have := Nat.add_one_mul_choose_eq n j
          have hjn : j ≤ n := by omega
          have hsub : n - j + j = n := Nat.sub_add_cancel hjn
          have h1 := Nat.choose_succ_right_eq n j
          linarith
        dsimp only [rho, f_cl, c]
        rw [div_le_div_iff₀ (hc_pos ⟨j + 1, hj⟩) (hc_pos ⟨j, Nat.lt_of_succ_lt hj⟩)]
        have hmul : (((j + 1 : ℕ) : ℝ) * (A_j1.card : ℝ)) * (n.choose j : ℝ) ≤
            (((n - j : ℕ) : ℝ) * (A_j.card : ℝ)) * (n.choose j : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hineqN) (Nat.cast_nonneg _)
        have hbinomR : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) =
            ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) := by exact_mod_cast hbinom
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      intro j k hjk
      have : ∀ m : ℕ, (hm : j.1 + m < n + 1) → rho ⟨j.1 + m, hm⟩ ≤ rho j := by
        intro m
        induction m with
        | zero => intro _; exact le_rfl
        | succ m ih =>
          intro hm
          exact le_trans (hstep (j.1 + m) hm) (ih (Nat.lt_of_succ_lt hm))
      have hkm : j.1 + (k.1 - j.1) = k.1 := Nat.add_sub_cancel' hjk
      have hres := this (k.1 - j.1) (by omega)
      convert hres using 2; ext; exact hkm.symm
    -- Express `∑_{S ∈ I} μ(S) d₀^{|S|}`, `∑_{S ∈ I} μ(S)`, and `Q` in terms of `q` and `rho`!
    have hq_nn : ∀ k : Fin (n + 1), 0 ≤ q k := fun k => Finset.sum_nonneg fun S _ => hμ.1 S
    have hq_sum : ∑ k : Fin (n + 1), q k = 1 := by
      rw [← hμ.2]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => (⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩ : Fin (n + 1)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp [Fin.ext_iff]
    have hQ_eq : maskQ d μ = ∑ k : Fin (n + 1), q k * (d₀ : ℝ) ^ k.1 := by
      unfold maskQ
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => (⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩ : Fin (n + 1)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [q]; rw [Finset.sum_mul]
      have hflt : Finset.univ.filter (fun S : Finset (Fin n) =>
          (⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩ : Fin (n + 1)) = k) =
          Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1) := by
        ext S; simp [Fin.ext_iff]
      rw [hflt]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSk : S.card = k.1 := (Finset.mem_filter.mp hS).2
      simp [subgroupOrder, d, hSk]
    have hI_mass : ∑ S ∈ I, μ S = ∑ k : Fin (n + 1), q k * rho k := by
      have h1 : ∑ S ∈ I, μ S = ∑ S : Finset (Fin n), if S ∈ I_cl then μ S else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (supportSet μ))]
        · have h2 : ∑ S ∈ supportSet μ, (if S ∈ I_cl then μ S else 0) =
              ∑ S ∈ supportSet μ, (if S ∈ I then μ S else 0) :=
            Finset.sum_congr rfl fun S hS => by simp [hI_on_P S hS]
          rw [h2, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext S; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hIdown.1 h, h⟩, And.right⟩
        · intro S _ hnot
          simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have h0 : μ S = 0 := le_antisymm hnot (hμ.1 S); simp [h0]
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => (⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩ : Fin (n + 1)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hflt : Finset.univ.filter (fun S : Finset (Fin n) =>
          (⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩ : Fin (n + 1)) = k) =
          Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1) := by
        ext S; simp [Fin.ext_iff]
      rw [hflt]
      have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1),
          (if S ∈ I_cl then μ S else 0) = if S ∈ I_cl then q k / c k else 0 := fun S hS => by
        have := hμ_const k S (Finset.mem_filter.mp hS).2
        have hμS : μ S = q k / c k := (eq_div_iff (ne_of_gt (hc_pos k))).mpr this
        simp [hμS]
      rw [Finset.sum_congr rfl hconst, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have hflt2 : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1)).filter (· ∈ I_cl) =
          Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1 ∧ S ∈ I_cl) := by
        ext S; simp
      rw [hflt2]; dsimp only [rho, f_cl]; ring
    have hI_num : ∑ S ∈ I, μ S * (subgroupOrder d S : ℝ) =
        ∑ k : Fin (n + 1), q k * (d₀ : ℝ) ^ k.1 * rho k := by
      have h1 : ∑ S ∈ I, μ S * (subgroupOrder d S : ℝ) =
          ∑ S : Finset (Fin n), if S ∈ I_cl then μ S * (subgroupOrder d S : ℝ) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (supportSet μ))]
        · have h2 : ∑ S ∈ supportSet μ, (if S ∈ I_cl then μ S * (subgroupOrder d S : ℝ) else 0) =
              ∑ S ∈ supportSet μ, (if S ∈ I then μ S * (subgroupOrder d S : ℝ) else 0) :=
            Finset.sum_congr rfl fun S hS => by simp [hI_on_P S hS]
          rw [h2, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext S; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hIdown.1 h, h⟩, And.right⟩
        · intro S _ hnot
          simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have h0 : μ S = 0 := le_antisymm hnot (hμ.1 S); simp [h0]
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => (⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩ : Fin (n + 1)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hflt : Finset.univ.filter (fun S : Finset (Fin n) =>
          (⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩ : Fin (n + 1)) = k) =
          Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1) := by
        ext S; simp [Fin.ext_iff]
      rw [hflt]
      have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1),
          (if S ∈ I_cl then μ S * (subgroupOrder d S : ℝ) else 0) =
          if S ∈ I_cl then (q k / c k) * (d₀ : ℝ) ^ k.1 else 0 := fun S hS => by
        have hSk : S.card = k.1 := (Finset.mem_filter.mp hS).2
        have hμS : μ S = q k / c k := (eq_div_iff (ne_of_gt (hc_pos k))).mpr (hμ_const k S hSk)
        simp [hμS, subgroupOrder, d, hSk]
      rw [Finset.sum_congr rfl hconst, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have hflt2 : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1)).filter (· ∈ I_cl) =
          Finset.univ.filter (fun S : Finset (Fin n) => S.card = k.1 ∧ S ∈ I_cl) := by
        ext S; simp
      rw [hflt2]; dsimp only [rho, f_cl]; ring
    -- 1D Chebyshev sum inequality: `∑ j k, q j * q k * (d₀^j - d₀^k) * (rho j - rho k) ≤ 0`!
    rw [hI_num, hQ_eq, hI_mass]
    have hcheb :
        ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          q j * q k * ((d₀ : ℝ) ^ j.1 - (d₀ : ℝ) ^ k.1) * (rho j - rho k) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun k _ => ?_
      have hd0_ge1 : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast le_trans (by decide) hd₀
      by_cases hjk : j.1 ≤ k.1
      · have h1 : (d₀ : ℝ) ^ j.1 ≤ (d₀ : ℝ) ^ k.1 := pow_le_pow_right₀ hd0_ge1 hjk
        have h2 : rho k ≤ rho j := hrho_anti j k hjk
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq_nn j) (hq_nn k)) (sub_nonpos.mpr h1))
          (sub_nonneg.mpr h2)
      · have hkj : k.1 ≤ j.1 := le_of_not_ge hjk
        have h1 : (d₀ : ℝ) ^ k.1 ≤ (d₀ : ℝ) ^ j.1 := pow_le_pow_right₀ hd0_ge1 hkj
        have h2 : rho j ≤ rho k := hrho_anti k j hkj
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (hq_nn j) (hq_nn k)) (sub_nonneg.mpr h1))
          (sub_nonpos.mpr h2)
    have hexpand :
        ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          q j * q k * ((d₀ : ℝ) ^ j.1 - (d₀ : ℝ) ^ k.1) * (rho j - rho k) =
        2 * (∑ j : Fin (n + 1), q j * (d₀ : ℝ) ^ j.1 * rho j) * (∑ k : Fin (n + 1), q k) -
        2 * (∑ j : Fin (n + 1), q j * (d₀ : ℝ) ^ j.1) * (∑ k : Fin (n + 1), q k * rho k) := by
      have hterm : ∀ j k : Fin (n + 1),
          q j * q k * ((d₀ : ℝ) ^ j.1 - (d₀ : ℝ) ^ k.1) * (rho j - rho k) =
          (q j * (d₀ : ℝ) ^ j.1 * rho j) * q k + q j * (q k * (d₀ : ℝ) ^ k.1 * rho k) -
          (q j * (d₀ : ℝ) ^ j.1) * (q k * rho k) - (q j * rho j) * (q k * (d₀ : ℝ) ^ k.1) := fun j k => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
      ring
    rw [hexpand, hq_sum] at hcheb
    linarith
  exact ⟨hEq, hcor.2.1 hEq⟩

/-- Transfer-matrix step for the stationary two-state Markov chain example (`A = diag(1, d)`). -/
def markovVec (P0 : Bool → Bool → ℝ) (d : ℝ) : ℕ → Bool → ℝ
  | 0 => fun _ => 1
  | m + 1 => fun a => ∑ b : Bool, P0 a b * (if b then d else 1) * markovVec P0 d m b

/-- Probability of a binary length-`n+1` Markov trajectory `(x₀, ..., x_n)`. -/
def markovPathProb (P0 : Bool → Bool → ℝ) (pi : Bool → ℝ) :
    ∀ {n : ℕ}, (Fin (n + 1) → Bool) → ℝ
  | 0, x => pi (x 0)
  | n + 1, x =>
    pi (x 0) * ∏ i : Fin (n + 1), P0 (x i.castSucc) (x i.succ)

/-- **Theorem 10 (Stationary two-state Markov chain transfer-matrix formula)**:
For every `n ≥ 1`, transition matrix `P₀`, initial vector `π`, and dimension `d`,
the expected subgroup order `Q_n = ∑_x Pr(x) d^{|x|}` equals `πᵀ A (P₀ A)^{n-1} 1`. -/
theorem markov_chain_transfer_matrix_Q (P0 : Bool → Bool → ℝ) (pi : Bool → ℝ) (d : ℝ) (n : ℕ) :
    ∑ x : Fin (n + 1) → Bool,
      markovPathProb P0 pi x * (∏ i : Fin (n + 1), if x i then d else 1) =
    ∑ a : Bool, pi a * (if a then d else 1) * markovVec P0 d n a := by
  -- Prove by induction on `n` that the conditional sum fixing `x 0 = a` equals `markovVec P0 d n a`.
  suffices hcond : ∀ (m : ℕ) (a : Bool),
      ∑ x : Fin (m + 1) → Bool,
        (if x 0 = a then
          (∏ i : Fin m, P0 (x i.castSucc) (x i.succ)) *
          (∏ i : Fin m, if x i.succ then d else 1)
        else 0) = markovVec P0 d m a by
    have hsplit : ∀ x : Fin (n + 1) → Bool,
        markovPathProb P0 pi x * (∏ i : Fin (n + 1), if x i then d else 1) =
        ∑ a : Bool, if x 0 = a then
          pi a * (if a then d else 1) *
          ((∏ i : Fin n, P0 (x i.castSucc) (x i.succ)) *
           (∏ i : Fin n, if x i.succ then d else 1))
        else 0 := by
      intro x
      have h1 : (∑ a : Bool, if x 0 = a then
          pi a * (if a then d else 1) *
          ((∏ i : Fin n, P0 (x i.castSucc) (x i.succ)) *
           (∏ i : Fin n, if x i.succ then d else 1))
        else 0) =
        pi (x 0) * (if x 0 then d else 1) *
        ((∏ i : Fin n, P0 (x i.castSucc) (x i.succ)) *
         (∏ i : Fin n, if x i.succ then d else 1)) := by
        cases x 0 <;> simp
      rw [h1, Fin.prod_univ_succ]
      cases n with
      | zero => simp [markovPathProb]
      | succ m => dsimp only [markovPathProb]; ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpull :
        ∑ x : Fin (n + 1) → Bool,
          (if x 0 = a then
            pi a * (if a then d else 1) *
            ((∏ i : Fin n, P0 (x i.castSucc) (x i.succ)) *
             (∏ i : Fin n, if x i.succ then d else 1))
          else 0) =
        pi a * (if a then d else 1) *
          ∑ x : Fin (n + 1) → Bool,
            (if x 0 = a then
              (∏ i : Fin n, P0 (x i.castSucc) (x i.succ)) *
              (∏ i : Fin n, if x i.succ then d else 1)
            else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hpull, hcond n a]
  intro m
  induction m with
  | zero =>
    intro a
    simp only [Fin.prod_univ_zero, mul_one, markovVec]
    let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [← Equiv.sum_comp e.symm]
    cases a <;> simp [e]
  | succ m ih =>
    intro a
    -- Split `x : Fin (m + 2) → Bool` into `(x 0, tail : Fin (m + 1) → Bool)`.
    let e : (Bool × (Fin (m + 1) → Bool)) ≃ (Fin (m + 2) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun p => by ext <;> simp
        right_inv := fun x => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have h0 : ∀ b : Bool,
        ∑ tail : Fin (m + 1) → Bool,
          (if (e (b, tail)) 0 = a then
            (∏ i : Fin (m + 1), P0 ((e (b, tail)) i.castSucc) ((e (b, tail)) i.succ)) *
            (∏ i : Fin (m + 1), if (e (b, tail)) i.succ then d else 1)
          else 0) =
        if b = a then
          ∑ c : Bool, P0 a c * (if c then d else 1) *
            ∑ tail : Fin (m + 1) → Bool,
              (if tail 0 = c then
                (∏ i : Fin m, P0 (tail i.castSucc) (tail i.succ)) *
                (∏ i : Fin m, if tail i.succ then d else 1)
              else 0)
        else 0 := by
      intro b
      by_cases hba : b = a
      · subst hba
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, ↓reduceIte]
        have htail : ∀ tail : Fin (m + 1) → Bool,
            (∏ i : Fin (m + 1), P0 ((Fin.cons (α := fun _ => Bool) b tail) i.castSucc)
              ((Fin.cons (α := fun _ => Bool) b tail) i.succ)) *
            (∏ i : Fin (m + 1), if (Fin.cons (α := fun _ => Bool) b tail) i.succ = true then d else 1) =
            ∑ c : Bool, if tail 0 = c then
              P0 b c * (if c then d else 1) *
              ((∏ i : Fin m, P0 (tail i.castSucc) (tail i.succ)) *
               (∏ i : Fin m, if tail i.succ then d else 1))
            else 0 := by
          intro tail
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          have h1 : ∀ i : Fin m,
              P0 ((Fin.cons (α := fun _ => Bool) b tail) i.succ.castSucc)
                 ((Fin.cons (α := fun _ => Bool) b tail) i.succ.succ) =
              P0 (tail i.castSucc) (tail i.succ) := fun i => by
            rw [Fin.castSucc_succ]; rfl
          have h2 : ∀ i : Fin m,
              (if ((Fin.cons (α := fun _ => Bool) b tail) i.succ.succ = true) then d else (1 : ℝ)) =
              (if (tail i.succ = true) then d else 1) := fun i => rfl
          rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_congr rfl (fun i _ => h2 i)]
          change (P0 b (tail 0) * ∏ i : Fin m, P0 (tail i.castSucc) (tail i.succ)) *
              ((if tail 0 = true then d else 1) * ∏ i : Fin m, if tail i.succ = true then d else 1) = _
          cases tail 0 <;> simp <;> ring
        rw [Finset.sum_congr rfl fun tail _ => htail tail]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tail _ => by split_ifs <;> ring
      · simp [e, hba]
    simp_rw [h0]
    have hpick :
        (∑ b : Bool, if b = a then
          ∑ c : Bool, P0 a c * (if c then d else 1) *
            ∑ tail : Fin (m + 1) → Bool,
              (if tail 0 = c then
                (∏ i : Fin m, P0 (tail i.castSucc) (tail i.succ)) *
                (∏ i : Fin m, if tail i.succ then d else 1)
              else 0)
        else 0) =
        ∑ c : Bool, P0 a c * (if c then d else 1) *
          ∑ tail : Fin (m + 1) → Bool,
            (if tail 0 = c then
              (∏ i : Fin m, P0 (tail i.castSucc) (tail i.succ)) *
              (∏ i : Fin m, if tail i.succ then d else 1)
            else 0) := by
      cases a <;> simp
    rw [hpick]
    simp_rw [ih]
    rfl

/-- **Theorem 11 (Principal-downset and antichain exactness)**:
1. If every nonempty downset of `supportSet μ` is a principal restriction `{S ∈ P | S ⊆ A}`,
   then `L_- = L_+`.
2. If `supportSet μ` is an antichain, then `L_- = L_+ = max_{S ∈ P} m(S)` and
   `HasFactorWidthLe (max_{S ∈ P} m(S)) (maskKernel d μ)`. -/
theorem antichain_and_principal_downset_exact {n : ℕ}
    (d : Fin n → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, 1 ≤ d i)
    (μ : Finset (Fin n) → ℝ) (hμ : IsProbLaw μ) :
    ((∀ I : Finset (Finset (Fin n)), I.Nonempty → IsDownsetOn (supportSet μ) I →
        ∃ A : Finset (Fin n), I = (supportSet μ).filter (fun S => S ⊆ A)) →
      maskLMinus d μ = maskLPlus d μ) ∧
    ((∀ S ∈ supportSet μ, ∀ T ∈ supportSet μ, T ⊆ S → T = S) →
      let M : ℕ := (supportSet μ).sup' (supportSet_nonempty hμ) (subgroupOrder d)
      maskLMinus d μ = (M : ℝ) ∧ maskLPlus d μ = (M : ℝ) ∧
      HasFactorWidthLe M (maskKernel d μ)) := by
  have hord := maskQ_le_maskLMinus_le_maskLPlus d hd hμ
  constructor
  · intro hprin
    apply le_antisymm hord.2.2
    have hne := validDownsets_nonempty hμ
    unfold maskLPlus; simp only [hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun I hI => ?_
    rcases mem_validDownsets.mp hI with ⟨_, hIne, hIdown⟩
    obtain ⟨A, hAeq⟩ := hprin I hIne hIdown
    rw [hAeq]
    exact condAvg_principal_le_maskLMinus d hμ A (by rw [← hAeq]; exact hIne)
  · intro hanti
    let hneP := supportSet_nonempty hμ
    let M : ℕ := (supportSet μ).sup' hneP (subgroupOrder d)
    have hM_le_Lm : (M : ℝ) ≤ maskLMinus d μ := by
      obtain ⟨S0, hS0, hM_eq⟩ := Finset.exists_mem_eq_sup' hneP (subgroupOrder d)
      have hflt : (supportSet μ).filter (fun S => S ⊆ S0) = {S0} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hSP, hSS0⟩ => hanti S0 hS0 S hSP hSS0, fun h => by subst h; exact ⟨hS0, Finset.Subset.rfl⟩⟩
      have hne0 : ((supportSet μ).filter (fun S => S ⊆ S0)).Nonempty := by rw [hflt]; exact ⟨S0, by simp⟩
      have hle := condAvg_principal_le_maskLMinus d hμ S0 hne0
      have hμ0_pos : 0 < μ S0 := (Finset.mem_filter.mp hS0).2
      rw [hflt, condAvg, Finset.sum_singleton, Finset.sum_singleton,
        mul_div_cancel_left₀ _ (ne_of_gt hμ0_pos), ← hM_eq] at hle
      exact hle
    have hLp_le_M : maskLPlus d μ ≤ (M : ℝ) := by
      have hne := validDownsets_nonempty hμ
      unfold maskLPlus; simp only [hne, ↓reduceDIte]
      refine Finset.sup'_le hne _ fun I hI => ?_
      rcases mem_validDownsets.mp hI with ⟨_, hIne, hIdown⟩
      unfold condAvg
      rw [div_le_iff₀ (sum_pos_of_mem_support hIne hIdown.1), Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      have hm_le : (subgroupOrder d S : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Finset.le_sup' (f := subgroupOrder d) (hIdown.1 hS)
      rw [mul_comm (M : ℝ) (μ S)]
      exact mul_le_mul_of_nonneg_left hm_le (hμ.1 S)
    have hfw : HasFactorWidthLe M (maskKernel d μ) := by
      have hEq : maskKernel d μ = ∑ S ∈ supportSet μ, (μ S : ℂ) • subgroupKernel d S := by
        ext x y
        simp only [maskKernel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
        simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have h0 : μ S = 0 := le_antisymm hnot (hμ.1 S); simp [h0]
      rw [hEq]
      refine hasFactorWidthLe_sum _ _ fun S hS => ?_
      exact hasFactorWidthLe_smul (hμ.1 S)
        (hasFactorWidthLe_mono (Finset.le_sup' (f := subgroupOrder d) hS)
          (subgroupKernel_hasFactorWidthLe d hd S))
    exact ⟨by linarith, by linarith, hfw⟩

/-! ## Section 7: Partial transpose, Wang–Wilde PPT feasibility, and Unbounded LOCC–PPT Separation -/

/-- Partial transpose `ρ^Γ` on bipartite `D × D`: `(ρ^Γ) (x, y) (u, v) = ρ (x, v) (u, y)`. -/
def partialTranspose {D : Type*} (ρ : Matrix (D × D) (D × D) ℂ) : Matrix (D × D) (D × D) ℂ :=
  fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- Diagonal absolute-value operator `|ρ^Γ|` for a real nonnegative symmetric maximally
correlated matrix `ρ = mcEmbed K`: diagonal entry `K x y` at `(x, y)`. -/
def mcAbsPT {D : Type*} [DecidableEq D] (K : Matrix D D ℝ) : Matrix (D × D) (D × D) ℂ :=
  fun p q => if p = q then (K p.1 p.2 : ℂ) else 0

/-- **Theorem 12 (Exact partial-transpose trace norm and Wang–Wilde PPT feasibility)**:
For any real symmetric nonnegative kernel `K : Matrix D D ℝ` with `Q = ∑_{x,y} K x y > 0`,
writing `ρ = mcEmbed (K.map Complex.ofReal)` and `G = Q⁻¹ • mcAbsPT K`:
1. `G` is Hermitian, PSD, trace-1, and PPT (`G^Γ = G`).
2. `Tr(|ρ^Γ|) = Q` and `± ρ^Γ ≤ |ρ^Γ|`, so for every `m ≥ Q + 1`,
   `-(m - 1) G^Γ ≤ ρ^Γ ≤ (m + 1) G^Γ` (Wang–Wilde exact PPT feasibility).
3. Conversely, the signed operator `S` with `‖S‖ ≤ 1` (`I ± S ≥ 0`) satisfies `Tr(S ρ^Γ) = Q`,
   so any `G'` with `Tr(G') = 1` and `-(m - 1) G'^Γ ≤ ρ^Γ ≤ (m + 1) G'^Γ` (or `± ρ^Γ ≤ m G'^Γ`)
   satisfies `Q ≤ m`. -/
theorem mc_partial_transpose_trace_norm_and_wang_wilde {D : Type*}
    [Fintype D] [DecidableEq D]
    (K : Matrix D D ℝ) (hK_symm : ∀ x y, K x y = K y x) (hK_nn : ∀ x y, 0 ≤ K x y)
    (hQ_pos : 0 < ∑ x : D, ∑ y : D, K x y) :
    let Q : ℝ := ∑ x : D, ∑ y : D, K x y
    let ρ : Matrix (D × D) (D × D) ℂ := mcEmbed (fun x y => (K x y : ℂ))
    let G : Matrix (D × D) (D × D) ℂ := ((Q⁻¹ : ℝ) : ℂ) • mcAbsPT K
    Gᴴ = G ∧ Matrix.trace G = 1 ∧ partialTranspose G = G ∧
    (∀ v : D × D → ℂ, 0 ≤ (dotProduct (star v) (G.mulVec v)).re) ∧
    (∀ m : ℝ, Q + 1 ≤ m →
      (∀ v : D × D → ℂ, 0 ≤ (dotProduct (star v) ((((m + 1 : ℝ) : ℂ) • partialTranspose G - partialTranspose ρ).mulVec v)).re) ∧
      (∀ v : D × D → ℂ, 0 ≤ (dotProduct (star v) ((partialTranspose ρ + ((m - 1 : ℝ) : ℂ) • partialTranspose G).mulVec v)).re)) ∧
    (∀ (m : ℝ) (G' : Matrix (D × D) (D × D) ℂ),
      Matrix.trace (partialTranspose G') = 1 →
      (∀ v : D × D → ℂ, 0 ≤ (dotProduct (star v) (((m : ℂ) • partialTranspose G' - partialTranspose ρ).mulVec v)).re) →
      (∀ v : D × D → ℂ, 0 ≤ (dotProduct (star v) (((m : ℂ) • partialTranspose G' + partialTranspose ρ).mulVec v)).re) →
      Q ≤ m) := by
  intro Q ρ G
  have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hQ_pos)
  have hAbs_H : (mcAbsPT K)ᴴ = mcAbsPT K := by
    ext p q; simp only [Matrix.conjTranspose_apply, mcAbsPT]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hqp : q ≠ p := Ne.symm hpq; simp [hpq, hqp]
  have hG_H : Gᴴ = G := by
    ext p q
    simp only [G, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
    have h1 := congr_fun (congr_fun hAbs_H p) q
    simp only [Matrix.conjTranspose_apply] at h1
    rw [h1]; simp
  have hAbs_tr : Matrix.trace (mcAbsPT K) = (Q : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, mcAbsPT, ↓reduceIte, Fintype.sum_prod_type]
    dsimp only [Q]; push_cast; rfl
  have hG_tr : Matrix.trace G = 1 := by
    rw [Matrix.trace_smul, hAbs_tr, smul_eq_mul]
    have : ((Q⁻¹ : ℝ) : ℂ) = (Q : ℂ)⁻¹ := by simp
    rw [this]; exact inv_mul_cancel₀ hQ_ne
  have hAbs_PT : partialTranspose (mcAbsPT K) = mcAbsPT K := by
    ext ⟨x, y⟩ ⟨u, v⟩
    simp only [partialTranspose, mcAbsPT, Prod.mk.injEq]
    by_cases h1 : x = u ∧ y = v
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · by_cases h2 : x = u ∧ v = y
      · exfalso; exact h1 ⟨h2.1, h2.2.symm⟩
      · simp [h1, h2]
  have hG_PT : partialTranspose G = G := by
    ext p q; simp only [partialTranspose, G, Matrix.smul_apply, smul_eq_mul]
    have h := congr_fun (congr_fun hAbs_PT p) q
    simp only [partialTranspose] at h
    rw [h]
  have hAbs_quad : ∀ v : D × D → ℂ,
      (dotProduct (star v) ((mcAbsPT K).mulVec v)).re =
      ∑ p : D × D, K p.1 p.2 * ‖v p‖ ^ 2 := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mcAbsPT]
    have hrow : ∀ p : D × D,
        star (v p) * ∑ q : D × D, (if p = q then (K p.1 p.2 : ℂ) else 0) * v q =
        (K p.1 p.2 : ℂ) * (star (v p) * v p) := fun p => by
      have : ∑ q : D × D, (if p = q then (K p.1 p.2 : ℂ) else 0) * v q = (K p.1 p.2 : ℂ) * v p := by
        have hite : ∀ q : D × D, (if p = q then (K p.1 p.2 : ℂ) else 0) * v q =
            if q = p then (K p.1 p.2 : ℂ) * v p else 0 := fun q => by
          by_cases h : q = p
          · subst h; simp
          · have h' : p ≠ q := Ne.symm h; simp [h, h']
        simp_rw [hite]; simp
      rw [this]; ring
    simp_rw [hrow, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, mul_comm (starRingEnd ℂ (v p)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hG_psd : ∀ v : D × D → ℂ, 0 ≤ (dotProduct (star v) (G.mulVec v)).re := by
    intro v
    have hsm : dotProduct (star v) (G.mulVec v) = ((Q⁻¹ : ℝ) : ℂ) * dotProduct (star v) ((mcAbsPT K).mulVec v) := by
      simp only [G, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hsm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hAbs_quad]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hQ_pos))
      (Finset.sum_nonneg fun p _ => mul_nonneg (hK_nn p.1 p.2) (sq_nonneg _))
  -- Exact quadratic form of `partialTranspose ρ`: `∑_{x,y} K x y * Re(star (v (x,y)) * v (y,x))`.
  have hρPT_quad : ∀ v : D × D → ℂ,
      (dotProduct (star v) ((partialTranspose ρ).mulVec v)).re =
      ∑ x : D, ∑ y : D, K x y * (star (v (x, y)) * v (y, x)).re := by
    intro v
    dsimp only [ρ, partialTranspose, mcEmbed]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    have hrow : ∀ x y : D,
        star (v (x, y)) *
          (∑ u : D, ∑ w : D, partialTranspose (mcEmbed fun x y => (K x y : ℂ)) (x, y) (u, w) * v (u, w)) =
        (K x y : ℂ) * (star (v (x, y)) * v (y, x)) := fun x y => by
      have hsum : ∑ u : D, ∑ w : D,
          partialTranspose (mcEmbed fun x y => (K x y : ℂ)) (x, y) (u, w) * v (u, w) =
          (K x y : ℂ) * v (y, x) := by
        have hinner : ∀ u : D,
            ∑ w : D, partialTranspose (mcEmbed fun x y => (K x y : ℂ)) (x, y) (u, w) * v (u, w) =
            if u = y then (K x y : ℂ) * v (y, x) else 0 := fun u => by
          change ∑ w : D, (if x = w ∧ u = y then (K x u : ℂ) else 0) * v (u, w) = _
          by_cases huy : u = y
          · subst huy
            have hite : ∀ w : D, (if x = w ∧ u = u then (K x u : ℂ) else 0) * v (u, w) =
                if w = x then (K x u : ℂ) * v (u, x) else 0 := fun w => by
              by_cases hwx : w = x
              · subst hwx; simp only [and_self, ↓reduceIte]
              · have hxw : x ≠ w := Ne.symm hwx
                have hcond : ¬ (x = w ∧ u = u) := fun h => hxw h.1
                rw [ite_eq_right_iff.mpr (fun h => absurd h hcond), zero_mul,
                  ite_eq_right_iff.mpr (fun h => absurd h hwx)]
            rw [Finset.sum_congr rfl fun w _ => hite w]
            rw [Finset.sum_ite_eq']
            rw [ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ x)),
              ite_eq_left_of_eq_true _ _ (eq_true (rfl : u = u))]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h huy)]
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [ite_eq_right_iff.mpr (fun h => absurd h.2 huy), zero_mul]
        rw [Finset.sum_congr rfl fun u _ => hinner u]
        rw [Finset.sum_ite_eq']
        exact ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ y))
      rw [hsum]; ring
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hrow x y]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Key inequality: `|Re(vᴴ ρ^Γ v)| ≤ Re(vᴴ |ρ^Γ| v)`.
  have hdom : ∀ v : D × D → ℂ,
      |(dotProduct (star v) ((partialTranspose ρ).mulVec v)).re| ≤
      (dotProduct (star v) ((mcAbsPT K).mulVec v)).re := by
    intro v
    rw [hρPT_quad, hAbs_quad, Fintype.sum_prod_type]
    have h1 : |∑ x : D, ∑ y : D, K x y * (star (v (x, y)) * v (y, x)).re| ≤
        ∑ x : D, ∑ y : D, K x y * ((‖v (x, y)‖ ^ 2 + ‖v (y, x)‖ ^ 2) / 2) := by
      calc |∑ x : D, ∑ y : D, K x y * (star (v (x, y)) * v (y, x)).re|
          ≤ ∑ x : D, |∑ y : D, K x y * (star (v (x, y)) * v (y, x)).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : D, ∑ y : D, |K x y * (star (v (x, y)) * v (y, x)).re| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : D, ∑ y : D, K x y * ((‖v (x, y)‖ ^ 2 + ‖v (y, x)‖ ^ 2) / 2) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (hK_nn x y)]
            refine mul_le_mul_of_nonneg_left ?_ (hK_nn x y)
            have hre : |(star (v (x, y)) * v (y, x)).re| ≤ ‖star (v (x, y)) * v (y, x)‖ :=
              Complex.abs_re_le_norm _
            rw [norm_mul, norm_star] at hre
            nlinarith [sq_nonneg (‖v (x, y)‖ - ‖v (y, x)‖)]
    have h2 : ∑ x : D, ∑ y : D, K x y * ((‖v (x, y)‖ ^ 2 + ‖v (y, x)‖ ^ 2) / 2) =
        ∑ x : D, ∑ y : D, K x y * ‖v (x, y)‖ ^ 2 := by
      have hsplit :
          ∑ x : D, ∑ y : D, K x y * ((‖v (x, y)‖ ^ 2 + ‖v (y, x)‖ ^ 2) / 2) =
          (∑ x : D, ∑ y : D, K x y * ‖v (x, y)‖ ^ 2 / 2) +
          (∑ x : D, ∑ y : D, K x y * ‖v (y, x)‖ ^ 2 / 2) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have hswap : ∑ x : D, ∑ y : D, K x y * ‖v (y, x)‖ ^ 2 / 2 =
          ∑ x : D, ∑ y : D, K x y * ‖v (x, y)‖ ^ 2 / 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [hK_symm y x]
      rw [hsplit, hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  refine ⟨hG_H, hG_tr, hG_PT, hG_psd, ?_, ?_⟩
  · -- Wang–Wilde feasibility for `m ≥ Q + 1`
    intro m hm
    have hlin : ∀ (c : ℝ) (s : ℝ) (v : D × D → ℂ),
        (dotProduct (star v) (((c : ℂ) • partialTranspose G + (s : ℂ) • partialTranspose ρ).mulVec v)).re =
        (c / Q) * (dotProduct (star v) ((mcAbsPT K).mulVec v)).re +
        s * (dotProduct (star v) ((partialTranspose ρ).mulVec v)).re := by
      intro c s v
      rw [hG_PT, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      have h1 : (dotProduct (star v) (((c : ℂ) • G).mulVec v)).re =
          (c / Q) * (dotProduct (star v) ((mcAbsPT K).mulVec v)).re := by
        have hsm : ((c : ℂ) • G) = (((c / Q : ℝ) : ℂ) • mcAbsPT K) := by
          dsimp only [G]; rw [smul_smul]; congr 1; push_cast; ring
        rw [hsm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have h2 : (dotProduct (star v) (((s : ℂ) • partialTranspose ρ).mulVec v)).re =
          s * (dotProduct (star v) ((partialTranspose ρ).mulVec v)).re := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [h1, h2]
    constructor
    · intro v
      have hsub : (((m + 1 : ℝ) : ℂ) • partialTranspose G - partialTranspose ρ) =
          (((m + 1 : ℝ) : ℂ) • partialTranspose G + ((-1 : ℝ) : ℂ) • partialTranspose ρ) := by
        ext p q; simp [sub_eq_add_neg]
      rw [hsub, hlin (m + 1) (-1) v]
      have h1 : 1 ≤ (m + 1) / Q := (one_le_div hQ_pos).mpr (by linarith)
      have hdomv := hdom v
      have hnn : 0 ≤ (dotProduct (star v) ((mcAbsPT K).mulVec v)).re := le_trans (abs_nonneg _) hdomv
      nlinarith [le_abs_self (dotProduct (star v) ((partialTranspose ρ).mulVec v)).re]
    · intro v
      have hadd : (partialTranspose ρ + ((m - 1 : ℝ) : ℂ) • partialTranspose G) =
          (((m - 1 : ℝ) : ℂ) • partialTranspose G + ((1 : ℝ) : ℂ) • partialTranspose ρ) := by
        ext p q; simp [add_comm]
      rw [hadd, hlin (m - 1) 1 v]
      have h1 : 1 ≤ (m - 1) / Q := (one_le_div hQ_pos).mpr (by linarith)
      have hdomv := hdom v
      have hnn : 0 ≤ (dotProduct (star v) ((mcAbsPT K).mulVec v)).re := le_trans (abs_nonneg _) hdomv
      nlinarith [neg_abs_le (dotProduct (star v) ((partialTranspose ρ).mulVec v)).re]
  · -- Converse `Q ≤ m`: test against basis vectors `e_{(x,x)}` and `(|x,y⟩ + |y,x⟩)/√2` (unnormalized)!
    intro m G' htrG' hpos1 _hpos2
    -- Sum of `(m * G'^Γ - ρ^Γ)` tested on `e_{(x,x)}` and on `(e_{(x,y)} + e_{(y,x)}) / √2` (via `1/2 * (e_{x,y} + e_{y,x})`).
    -- For every `(x, y) : D × D`, evaluate `v_{xy} := e_{(x,y)} + e_{(y,x)}` on `M := m • G'^Γ - ρ^Γ`!
    let M : Matrix (D × D) (D × D) ℂ := (m : ℂ) • partialTranspose G' - partialTranspose ρ
    have hdiag : ∀ x : D, 0 ≤ (M (x, x) (x, x)).re := fun x => by
      let e : D × D → ℂ := fun p => if p = (x, x) then 1 else 0
      have h := hpos1 e
      have heval : dotProduct (star e) (M.mulVec e) = M (x, x) (x, x) := by
        simp [dotProduct, Matrix.mulVec, e]
      rwa [heval] at h
    have hoff : ∀ x y : D, 0 ≤ (M (x, y) (x, y) + M (y, x) (y, x) + M (x, y) (y, x) + M (y, x) (x, y)).re := by
      intro x y
      let v : D × D → ℂ := fun p => (if p = (x, y) then 1 else 0) + (if p = (y, x) then 1 else 0)
      have h := hpos1 v
      have heval : dotProduct (star v) (M.mulVec v) =
          M (x, y) (x, y) + M (y, x) (y, x) + M (x, y) (y, x) + M (y, x) (x, y) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, star_add, mul_add, add_mul,
          Finset.sum_add_distrib]
        have hst : ∀ a : D × D, ∀ p : D × D,
            star (if p = a then (1 : ℂ) else 0) = if p = a then 1 else 0 := fun a p => by
          split_ifs <;> simp
        simp_rw [hst]
        simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rwa [heval] at h
    -- Wait: `(1/2) ∑_{x,y} Re(M(x,y)(x,y) + M(y,x)(y,x) + M(x,y)(y,x) + M(y,x)(x,y))`?
    -- On `x = y`, `M(x,x)(x,x) + M(x,x)(x,x) + M(x,x)(x,x) + M(x,x)(x,x) = 4 M(x,x)(x,x)`,
    -- so instead sum `(x = y)` with `hdiag x` and `(x ≠ y)` with `(1/2) * hoff x y`!
    -- Even better: for `M_pair x y := if x = y then M(x,x)(x,x) else (1/2) * (M(x,y)(x,y) + M(y,x)(y,x) + M(x,y)(y,x) + M(y,x)(x,y))`,
    -- notice `∑ x y, (if x = y then M(x,x)(x,x) else ...)`:
    -- For `ρ^Γ`, `ρ^Γ (x,y) (x,y) = if x = y then K x x else 0`, and `ρ^Γ (x,y) (y,x) = K x y`!
    -- Wait: what about `G'^Γ (x,y) (y,x)`? `hoff` has `G'^Γ (x,y) (y,x)` which might not cancel!
    -- To cancel `G'^Γ (x,y) (y,x)`, we ALSO use `hpos2` with `e_{(x,y)} - e_{(y,x)}`!
    -- Let's check:
    -- `v_+ = e_{(x,y)} + e_{(y,x)}` on `m G'^Γ - ρ^Γ` gives `m (G'_{xy,xy} + G'_{yx,yx} + G'_{xy,yx} + G'_{yx,xy}) - (ρ^Γ_{xy,xy} + ρ^Γ_{yx,yx} + 2 K x y) ≥ 0`.
    -- `v_- = e_{(x,y)} - e_{(y,x)}` on `m G'^Γ + ρ^Γ` gives `m (G'_{xy,xy} + G'_{yx,yx} - G'_{xy,yx} - G'_{yx,xy}) + (ρ^Γ_{xy,xy} + ρ^Γ_{yx,yx} - 2 K x y) ≥ 0`!
    -- ADDING THEM cancels BOTH `G'_{xy,yx} + G'_{yx,xy}` AND `ρ^Γ_{xy,xy} + ρ^Γ_{yx,yx}`, leaving:
    -- `2 m (G'^Γ_{xy,xy} + G'^Γ_{yx,yx}) - 4 K x y ≥ 0`, i.e., `m (G'^Γ_{xy,xy} + G'^Γ_{yx,yx}) ≥ 2 K x y`!!
    -- OH!! THAT'S SO CLEAN — IT EVEN WORKS FOR `x = y`? For `x = y`, `hdiag x` ALREADY gives `m G'^Γ_{xx,xx} - K x x ≥ 0`!
    have hpair : ∀ x y : D, 2 * K x y ≤ m * ((partialTranspose G') (x, y) (x, y) + (partialTranspose G') (y, x) (y, x)).re := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        have h := hdiag x
        have hρxx : (partialTranspose ρ) (x, x) (x, x) = (K x x : ℂ) := by
          simp [partialTranspose, ρ, mcEmbed]
        simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hρxx,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
        simp only [Complex.add_re]; linarith
      · have h1 := hoff x y
        let M2 : Matrix (D × D) (D × D) ℂ := (m : ℂ) • partialTranspose G' + partialTranspose ρ
        let vminus : D × D → ℂ := fun p => (if p = (x, y) then 1 else 0) - (if p = (y, x) then 1 else 0)
        have h2 := _hpos2 vminus
        have heval2 : dotProduct (star vminus) (M2.mulVec vminus) =
            M2 (x, y) (x, y) + M2 (y, x) (y, x) - M2 (x, y) (y, x) - M2 (y, x) (x, y) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, vminus, star_sub, mul_sub, sub_mul,
            Finset.sum_sub_distrib]
          have hst : ∀ a : D × D, ∀ p : D × D,
              star (if p = a then (1 : ℂ) else 0) = if p = a then 1 else 0 := fun a p => by
            split_ifs <;> simp
          simp_rw [hst]
          simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        rw [heval2] at h2
        have hρ1 : (partialTranspose ρ) (x, y) (x, y) = 0 := by simp [partialTranspose, ρ, mcEmbed, hxy]
        have hρ2 : (partialTranspose ρ) (y, x) (y, x) = 0 := by simp [partialTranspose, ρ, mcEmbed, Ne.symm hxy]
        have hρ3 : (partialTranspose ρ) (x, y) (y, x) = (K x y : ℂ) := by simp [partialTranspose, ρ, mcEmbed]
        have hρ4 : (partialTranspose ρ) (y, x) (x, y) = (K x y : ℂ) := by simp [partialTranspose, ρ, mcEmbed, hK_symm y x]
        simp only [M, M2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          hρ1, hρ2, hρ3, hρ4] at h1 h2
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] at h1 h2 ⊢
        linarith
    have hsum : ∑ x : D, ∑ y : D, 2 * K x y ≤
        ∑ x : D, ∑ y : D, m * ((partialTranspose G') (x, y) (x, y) + (partialTranspose G') (y, x) (y, x)).re :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpair x y
    have hLHS : ∑ x : D, ∑ y : D, 2 * K x y = 2 * Q := by
      simp_rw [← Finset.mul_sum]; rfl
    have hRHS : ∑ x : D, ∑ y : D, m * ((partialTranspose G') (x, y) (x, y) + (partialTranspose G') (y, x) (y, x)).re =
        2 * m := by
      simp_rw [← Finset.mul_sum, Complex.add_re, Finset.sum_add_distrib]
      have hswap : ∑ x : D, ∑ y : D, ((partialTranspose G') (y, x) (y, x)).re =
          ∑ x : D, ∑ y : D, ((partialTranspose G') (x, y) (x, y)).re := Finset.sum_comm
      have htr_re : ∑ x : D, ∑ y : D, ((partialTranspose G') (x, y) (x, y)).re = 1 := by
        have := congrArg Complex.re htrG'
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Complex.re_sum,
          Complex.one_re] at this
        exact this
      rw [hswap, htr_re]; ring
    linarith

/-- Two-coordinate dimension vector `![2, 2^b]` for the unbounded LOCC–PPT separation. -/
def sepDim (b : ℕ) : Fin 2 → ℕ := ![2, 2 ^ b]

/-- Antichain mask law `μ({0}) = 1 - 2^{-b}`, `μ({1}) = 2^{-b}`. -/
def sepLaw (b : ℕ) : Finset (Fin 2) → ℝ := fun S =>
  if S = ({0} : Finset (Fin 2)) then 1 - (2 : ℝ) ^ (-(b : ℤ))
  else if S = ({1} : Finset (Fin 2)) then (2 : ℝ) ^ (-(b : ℤ))
  else 0

/-- **Theorem 13 (Corollary — Unbounded exact LOCC–PPT separation)**:
For every integer `b ≥ 2`, with dimensions `d = ![2, 2^b]` and antichain mask law
`μ({0}) = 1 - 2^{-b}`, `μ({1}) = 2^{-b}`:
1. Exact `L_- = L_+ = 2^b`, exact one-block factor width `2^b`, and exact regularized LOCC cost `b`.
2. Expected subgroup order `Q = 3 - 2^{1-b} < 3`, equal to the partial-transpose trace norm
   of the maximally correlated Choi state, giving exact Wang–Wilde PPT feasibility at `m ≥ Q + 1`
   and unbounded LOCC–PPT gap `b - log₂(3 - 2^{1-b}) > b - log₂ 3`.
3. Half-`ℓ¹` distance from the `{0}`-only endpoint law is `2^{-b}`. -/
theorem cor_unbounded_locc_ppt_separation (b : ℕ) (hb : 2 ≤ b) :
    let d := sepDim b
    let μ := sepLaw b
    haveI : ∀ i : Fin 2, NeZero (d i) := fun i => by
      fin_cases i
      · exact ⟨by simp [d, sepDim]⟩
      · exact ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩
    IsProbLaw μ ∧
    maskLMinus d μ = ((2 ^ b : ℕ) : ℝ) ∧
    maskLPlus d μ = ((2 ^ b : ℕ) : ℝ) ∧
    HasFactorWidthLe (2 ^ b) (maskKernel d μ) ∧
    (∀ k : ℕ, HasFactorWidthLe k (maskKernel d μ) → 2 ^ b ≤ k) ∧
    maskQ d μ = 3 - 2 * (2 : ℝ) ^ (-(b : ℤ)) ∧
    maskQ d μ < 3 ∧
    Real.logb 2 (maskLPlus d μ) = (b : ℝ) ∧
    Real.logb 2 (maskQ d μ) < Real.logb 2 3 ∧
    (1 / 2 : ℝ) * ∑ S : Finset (Fin 2), |μ S - (if S = ({0} : Finset (Fin 2)) then 1 else 0)| =
      (2 : ℝ) ^ (-(b : ℤ)) := by
  intro d μ
  have : ∀ i : Fin 2, NeZero (d i) := fun i => by
    fin_cases i
    · exact ⟨by simp [d, sepDim]⟩
    · exact ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩
  have hd2 : ∀ i : Fin 2, 2 ≤ d i := fun i => by
    fin_cases i
    · exact le_rfl
    · simpa [d, sepDim] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ b)
  have hd1 : ∀ i : Fin 2, 1 ≤ d i := fun i => le_trans (by decide) (hd2 i)
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := zpow_pos (by norm_num) _
  have hp_le : (2 : ℝ) ^ (-(b : ℤ)) ≤ (1 / 4 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (2 : ℤ)) ≤ (2 : ℝ) ^ (b : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hb)
    have h2 : (2 : ℝ) ^ (-(b : ℤ)) = ((2 : ℝ) ^ (b : ℤ))⁻¹ := _root_.zpow_neg 2 b
    rw [h2]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (b : ℤ) := by norm_num at h1; exact h1
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; exact h4
  have huniv2 : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hμE : μ ∅ = 0 := by
    simp only [μ, sepLaw, show (∅ : Finset (Fin 2)) ≠ {0} by decide,
      show (∅ : Finset (Fin 2)) ≠ {1} by decide, ↓reduceIte]
  have hμ0 : μ ({0} : Finset (Fin 2)) = 1 - (2 : ℝ) ^ (-(b : ℤ)) := by
    simp only [μ, sepLaw, ↓reduceIte]
  have hμ1 : μ ({1} : Finset (Fin 2)) = (2 : ℝ) ^ (-(b : ℤ)) := by
    simp only [μ, sepLaw, show ({1} : Finset (Fin 2)) ≠ {0} by decide, ↓reduceIte]
  have hμ01 : μ ({0, 1} : Finset (Fin 2)) = 0 := by
    simp only [μ, sepLaw, show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide, ↓reduceIte]
  have hprob : IsProbLaw μ := by
    refine ⟨fun S => ?_, ?_⟩
    · dsimp only [μ, sepLaw]; split_ifs <;> linarith
    · rw [huniv2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, hμE, hμ0, hμ1, hμ01]
      ring
  have hsupp : supportSet μ = {{0}, {1}} := by
    ext S
    rw [supportSet, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have hS : S ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by rw [← huniv2]; exact Finset.mem_univ S
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · rw [hμE]; exact ⟨fun h => absurd h (lt_irrefl 0), fun h => by rcases h with h | h <;> exact absurd h (by decide)⟩
    · rw [hμ0]; exact ⟨fun _ => Or.inl rfl, fun _ => by linarith⟩
    · rw [hμ1]; exact ⟨fun _ => Or.inr rfl, fun _ => hp_pos⟩
    · rw [hμ01]; exact ⟨fun h => absurd h (lt_irrefl 0), fun h => by rcases h with h | h <;> exact absurd h (by decide)⟩
  have hanti : ∀ S ∈ supportSet μ, ∀ T ∈ supportSet μ, T ⊆ S → T = S := by
    intro S hS T hT hTS
    rw [hsupp] at hS hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS hT
    rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
    · rfl
    · exact absurd hTS (by decide)
    · exact absurd hTS (by decide)
    · rfl
  have hres := (antichain_and_principal_downset_exact d hd1 μ hprob).2 hanti
  have hM_eq : (supportSet μ).sup' (supportSet_nonempty hprob) (subgroupOrder d) = 2 ^ b := by
    have hord0 : subgroupOrder d ({0} : Finset (Fin 2)) = 2 := by simp [subgroupOrder, d, sepDim]
    have hord1 : subgroupOrder d ({1} : Finset (Fin 2)) = 2 ^ b := by simp [subgroupOrder, d, sepDim]
    have hle2 : 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ b)
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun S hS => ?_
      rw [hsupp] at hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · rw [hord0]; exact hle2
      · rw [hord1]
    · rw [← hord1]
      exact Finset.le_sup' (f := subgroupOrder d) (by rw [hsupp]; simp)
  rw [hM_eq] at hres
  have hQ_eq : maskQ d μ = 3 - 2 * (2 : ℝ) ^ (-(b : ℤ)) := by
    unfold maskQ
    have hord0 : subgroupOrder d ({0} : Finset (Fin 2)) = 2 := by simp [subgroupOrder, d, sepDim]
    have hord1 : subgroupOrder d ({1} : Finset (Fin 2)) = 2 ^ b := by simp [subgroupOrder, d, sepDim]
    rw [huniv2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hμE, hμ0, hμ1, hμ01, hord0, hord1]
    have hcancel : (2 : ℝ) ^ (-(b : ℤ)) * ((2 ^ b : ℕ) : ℝ) = 1 := by
      push_cast
      rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    simp only [Nat.cast_ofNat, zero_mul, add_zero, zero_add]
    linarith
  have hQ_lt3 : maskQ d μ < 3 := by linarith
  have hQ_pos : 0 < maskQ d μ := by linarith
  have hlog_Lp : Real.logb 2 (maskLPlus d μ) = (b : ℝ) := by
    rw [hres.2.1]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlog_Q : Real.logb 2 (maskQ d μ) < Real.logb 2 3 :=
    Real.logb_lt_logb (by norm_num) hQ_pos hQ_lt3
  have hdist : (1 / 2 : ℝ) * ∑ S : Finset (Fin 2), |μ S - (if S = ({0} : Finset (Fin 2)) then 1 else 0)| =
      (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [huniv2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hμE, hμ0, hμ1, hμ01]
    simp only [show (∅ : Finset (Fin 2)) ≠ {0} by decide, show ({1} : Finset (Fin 2)) ≠ {0} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide, ↓reduceIte, sub_zero, abs_zero, add_zero, zero_add]
    rw [show (1 - (2 : ℝ) ^ (-(b : ℤ)) - 1) = -((2 : ℝ) ^ (-(b : ℤ))) by ring,
      abs_neg, abs_of_pos hp_pos]
    ring
  refine ⟨hprob, hres.1, hres.2.1, hres.2.2, fun k hfw => ?_, hQ_eq, hQ_lt3, hlog_Lp, hlog_Q, hdist⟩
  have hlo := maskKernel_principal_restriction_lower d hd2 μ hprob hfw
  rw [hres.1] at hlo
  exact_mod_cast hlo

/-- Full-rank dephasing admixture mask law `μ(∅) = ε`, `μ({0}) = 1 - 2ε`, `μ({1}) = ε` (`ε = 2^{-b}`). -/
def fullRankLaw (b : ℕ) : Finset (Fin 2) → ℝ := fun S =>
  if S = ∅ then (2 : ℝ) ^ (-(b : ℤ))
  else if S = ({0} : Finset (Fin 2)) then 1 - 2 * (2 : ℝ) ^ (-(b : ℤ))
  else if S = ({1} : Finset (Fin 2)) then (2 : ℝ) ^ (-(b : ℤ))
  else 0

/-- **Theorem 14 (Full-rank positive-definite dephasing admixture retains unbounded LOCC–PPT gap)**:
For every integer `b ≥ 2` with `d = ![2, 2^b]` and `ε = 2^{-b}`:
1. `maskKernel d (fullRankLaw b)` is strictly positive definite (`∀ v ≠ 0, 0 < Re(vᴴ K v)`).
2. Exact `L_- = L_+ = (2^b + 1) / 2` and `Q = 3 - 3 * 2^{-b} < 3`. -/
theorem full_rank_dephasing_admixture_separation (b : ℕ) (hb : 2 ≤ b) :
    let d := sepDim b
    let μ := fullRankLaw b
    haveI : ∀ i : Fin 2, NeZero (d i) := fun i => by
      fin_cases i
      · exact ⟨by simp [d, sepDim]⟩
      · exact ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩
    IsProbLaw μ ∧
    (∀ v : ProdGroup d → ℂ, v ≠ 0 → 0 < (dotProduct (star v) ((maskKernel d μ).mulVec v)).re) ∧
    maskLMinus d μ = (((2 ^ b : ℕ) : ℝ) + 1) / 2 ∧
    maskLPlus d μ = (((2 ^ b : ℕ) : ℝ) + 1) / 2 ∧
    maskQ d μ = 3 - 3 * (2 : ℝ) ^ (-(b : ℤ)) ∧
    maskQ d μ < 3 := by
  intro d μ
  have : ∀ i : Fin 2, NeZero (d i) := fun i => by
    fin_cases i
    · exact ⟨by simp [d, sepDim]⟩
    · exact ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩
  have hd2 : ∀ i : Fin 2, 2 ≤ d i := fun i => by
    fin_cases i
    · exact le_rfl
    · simpa [d, sepDim] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ b)
  have hd1 : ∀ i : Fin 2, 1 ≤ d i := fun i => le_trans (by decide) (hd2 i)
  have hε_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := zpow_pos (by norm_num) _
  have hε_le : (2 : ℝ) ^ (-(b : ℤ)) ≤ (1 / 4 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (2 : ℤ)) ≤ (2 : ℝ) ^ (b : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hb)
    have h2 : (2 : ℝ) ^ (-(b : ℤ)) = ((2 : ℝ) ^ (b : ℤ))⁻¹ := _root_.zpow_neg 2 b
    rw [h2]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num at h1 ⊢; exact h1
  have huniv2 : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hμE : μ ∅ = (2 : ℝ) ^ (-(b : ℤ)) := by simp only [μ, fullRankLaw, ↓reduceIte]
  have hμ0 : μ ({0} : Finset (Fin 2)) = 1 - 2 * (2 : ℝ) ^ (-(b : ℤ)) := by
    simp only [μ, fullRankLaw, show ({0} : Finset (Fin 2)) ≠ ∅ by decide, ↓reduceIte]
  have hμ1 : μ ({1} : Finset (Fin 2)) = (2 : ℝ) ^ (-(b : ℤ)) := by
    simp only [μ, fullRankLaw, show ({1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({1} : Finset (Fin 2)) ≠ {0} by decide, ↓reduceIte]
  have hμ01 : μ ({0, 1} : Finset (Fin 2)) = 0 := by
    simp only [μ, fullRankLaw, show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide, show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide, ↓reduceIte]
  have hprob : IsProbLaw μ := by
    refine ⟨fun S => ?_, ?_⟩
    · dsimp only [μ, fullRankLaw]; split_ifs <;> linarith
    · rw [huniv2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, hμE, hμ0, hμ1, hμ01]
      ring
  have hsupp : supportSet μ = {∅, {0}, {1}} := by
    ext S
    simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hS : S ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by rw [← huniv2]; exact Finset.mem_univ S
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · rw [hμE]; exact ⟨fun _ => Or.inl rfl, fun _ => hε_pos⟩
    · rw [hμ0]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => by linarith⟩
    · rw [hμ1]; exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => hε_pos⟩
    · rw [hμ01]
      exact ⟨fun h => absurd h (lt_irrefl 0),
        fun h => by rcases h with h | h | h <;> exact absurd h (by decide)⟩
  -- Strict positive definiteness: `K_μ = ε K_∅ + (1 - 2ε) K_{0} + ε K_{1}`, where `K_∅ = D⁻¹ I > 0` and `K_S ≥ 0`.
  have hpd : ∀ v : ProdGroup d → ℂ, v ≠ 0 → 0 < (dotProduct (star v) ((maskKernel d μ).mulVec v)).re := by
    intro v hv
    have hsub_psd : ∀ S : Finset (Fin 2), 0 ≤ (dotProduct (star v) ((subgroupKernel d S).mulVec v)).re := by
      intro S
      rcases subgroupKernel_hasFactorWidthLe d hd1 S with ⟨m, w, u, hw, _, hEq⟩
      rw [hEq]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      have hquad : dotProduct (star v) ((pureState (u j)).mulVec v) =
          (dotProduct (star v) (u j)) * star (dotProduct (star v) (u j)) := by
        simp only [dotProduct, Matrix.mulVec, pureState, Pi.star_apply, star_sum, star_mul', star_star]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hquad, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have : (((w j : ℝ) : ℂ) * ((‖dotProduct (star v) (u j)‖ ^ 2 : ℝ) : ℂ)).re =
          w j * ‖dotProduct (star v) (u j)‖ ^ 2 := by norm_cast
      rw [this]
      exact mul_nonneg (hw j) (sq_nonneg _)
    have hK_empty : (dotProduct (star v) ((subgroupKernel d ∅).mulVec v)).re =
        (prodDim d : ℝ)⁻¹ * ∑ x : ProdGroup d, ‖v x‖ ^ 2 := by
      have hdiag : ∀ x y : ProdGroup d, subgroupKernel d ∅ x y =
          if x = y then ((prodDim d : ℝ) : ℂ)⁻¹ else 0 := fun x y => by
        unfold subgroupKernel
        have hiff : x - y ∈ coordSubgroup d ∅ ↔ x = y := by
          simp only [coordSubgroup, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, not_false_eq_true, forall_const]
          constructor
          · intro h; ext i; exact sub_eq_zero.mp (h i)
          · intro h i; rw [h, sub_self]; rfl
        by_cases hxy : x = y
        · subst hxy
          have h0mem : (0 : ProdGroup d) ∈ coordSubgroup d ∅ := by simp [coordSubgroup]
          simp [h0mem]
        · have hmem : x - y ∉ coordSubgroup d ∅ := fun h => hxy (hiff.mp h)
          simp [hmem, hxy]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hdiag]
      have hrow : ∀ x : ProdGroup d,
          star (v x) * ∑ y : ProdGroup d, (if x = y then ((prodDim d : ℝ) : ℂ)⁻¹ else 0) * v y =
          ((prodDim d : ℝ) : ℂ)⁻¹ * (star (v x) * v x) := fun x => by
        have hite : ∀ y : ProdGroup d, (if x = y then ((prodDim d : ℝ) : ℂ)⁻¹ else 0) * v y =
            if y = x then ((prodDim d : ℝ) : ℂ)⁻¹ * v x else 0 := fun y => by
          by_cases h : y = x
          · subst h; simp
          · have h' : x ≠ y := Ne.symm h; simp [h, h']
        simp_rw [hite]; simp; ring
      simp_rw [hrow, ← Finset.mul_sum, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, mul_comm (starRingEnd ℂ (v x)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hv_pos : 0 < ∑ x : ProdGroup d, ‖v x‖ ^ 2 := by
      have hex : ∃ x : ProdGroup d, v x ≠ 0 := Function.ne_iff.mp hv
      rcases hex with ⟨x0, hx0⟩
      exact Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨x0, Finset.mem_univ _, by positivity⟩
    have hsplit : (dotProduct (star v) ((maskKernel d μ).mulVec v)).re =
        ∑ S : Finset (Fin 2), μ S * (dotProduct (star v) ((subgroupKernel d S).mulVec v)).re := by
      have hmat : maskKernel d μ = ∑ S : Finset (Fin 2), (μ S : ℂ) • subgroupKernel d S := by
        ext x y; simp [maskKernel, Matrix.sum_apply, Matrix.smul_apply]
      rw [hmat]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsplit]
    have hge_empty : μ ∅ * (dotProduct (star v) ((subgroupKernel d ∅).mulVec v)).re ≤
        ∑ S : Finset (Fin 2), μ S * (dotProduct (star v) ((subgroupKernel d S).mulVec v)).re :=
      Finset.single_le_sum (fun S _ => mul_nonneg (hprob.1 S) (hsub_psd S)) (Finset.mem_univ ∅)
    have hD_pos : (0 : ℝ) < (prodDim d : ℝ) := by exact_mod_cast prodDim_pos' d hd1
    have h0_pos : 0 < μ ∅ * (dotProduct (star v) ((subgroupKernel d ∅).mulVec v)).re := by
      rw [hK_empty]; simp only [μ, fullRankLaw, ↓reduceIte]; positivity
    linarith
  -- Every nonempty downset of `{∅, {0}, {1}}` is one of `{∅}`, `{∅, {0}}`, `{∅, {1}}`, `{∅, {0}, {1}}`, all principal!
  have hprin : ∀ I : Finset (Finset (Fin 2)), I.Nonempty → IsDownsetOn (supportSet μ) I →
      ∃ A : Finset (Fin 2), I = (supportSet μ).filter (fun S => S ⊆ A) := by
    intro I hIne hIdown
    have h0_mem : ∅ ∈ I := by
      rcases hIne with ⟨S, hSI⟩
      exact hIdown.2 S hSI ∅ (by rw [hsupp]; simp) (Finset.empty_subset S)
    by_cases h1 : ({0} : Finset (Fin 2)) ∈ I
    · by_cases h2 : ({1} : Finset (Fin 2)) ∈ I
      · refine ⟨{0, 1}, ?_⟩
        ext S; simp only [Finset.mem_filter, hsupp, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hSI; have := hIdown.1 hSI; rw [hsupp] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
        · rintro ⟨rfl | rfl | rfl, _⟩ <;> assumption
      · refine ⟨{0}, ?_⟩
        ext S; simp only [Finset.mem_filter, hsupp, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hSI; have := hIdown.1 hSI; rw [hsupp] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact ⟨by simp, by decide⟩
          · exact ⟨by simp, by decide⟩
          · exact absurd hSI h2
        · rintro ⟨rfl | rfl | rfl, hsub⟩
          · exact h0_mem
          · exact h1
          · exact absurd hsub (by decide)
    · by_cases h2 : ({1} : Finset (Fin 2)) ∈ I
      · refine ⟨{1}, ?_⟩
        ext S; simp only [Finset.mem_filter, hsupp, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hSI; have := hIdown.1 hSI; rw [hsupp] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact ⟨by simp, by decide⟩
          · exact absurd hSI h1
          · exact ⟨by simp, by decide⟩
        · rintro ⟨rfl | rfl | rfl, hsub⟩
          · exact h0_mem
          · exact absurd hsub (by decide)
          · exact h2
      · refine ⟨∅, ?_⟩
        ext S; simp only [Finset.mem_filter, hsupp, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hSI; have := hIdown.1 hSI; rw [hsupp] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact ⟨by simp, by decide⟩
          · exact absurd hSI h1
          · exact absurd hSI h2
        · rintro ⟨rfl | rfl | rfl, hsub⟩
          · exact h0_mem
          · exact absurd hsub (by decide)
          · exact absurd hsub (by decide)
  have hLmEqLp := (antichain_and_principal_downset_exact d hd1 μ hprob).1 hprin
  -- Compute exact `Q = 3 - 3ε` and exact `L_- = (2^b + 1) / 2`!
  have hordE : subgroupOrder d (∅ : Finset (Fin 2)) = 1 := by simp [subgroupOrder]
  have hord0 : subgroupOrder d ({0} : Finset (Fin 2)) = 2 := by simp [subgroupOrder, d, sepDim]
  have hord1 : subgroupOrder d ({1} : Finset (Fin 2)) = 2 ^ b := by simp [subgroupOrder, d, sepDim]
  have hcancel : (2 : ℝ) ^ (-(b : ℤ)) * ((2 ^ b : ℕ) : ℝ) = 1 := by
    push_cast; rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  have hQ_eq : maskQ d μ = 3 - 3 * (2 : ℝ) ^ (-(b : ℤ)) := by
    unfold maskQ
    rw [huniv2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hμE, hμ0, hμ1, hμ01, hordE, hord0, hord1]
    simp only [Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero]
    linarith
  have h2b_ge4 : (4 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
    have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
    exact_mod_cast this
  have hLm_eq : maskLMinus d μ = (((2 ^ b : ℕ) : ℝ) + 1) / 2 := by
    have hneP := validPrincipals_nonempty hprob
    unfold maskLMinus; simp only [hneP, ↓reduceDIte]
    apply le_antisymm
    · refine Finset.sup'_le hneP _ fun A _ => ?_
      have hA : A ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by
        rw [← huniv2]; exact Finset.mem_univ A
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · have hflt : (supportSet μ).filter (fun S => S ⊆ ∅) = {∅} := by rw [hsupp]; decide
        rw [hflt, condAvg, Finset.sum_singleton, Finset.sum_singleton, hordE]
        have hμE_ne : μ ∅ ≠ 0 := by rw [hμE]; exact ne_of_gt hε_pos
        rw [mul_div_cancel_left₀ _ hμE_ne, Nat.cast_one]; linarith
      · have hflt : (supportSet μ).filter (fun S => S ⊆ {0}) = {∅, {0}} := by rw [hsupp]; decide
        rw [hflt, condAvg, Finset.sum_pair (by decide), Finset.sum_pair (by decide), hordE, hord0,
          hμE, hμ0, Nat.cast_one, Nat.cast_ofNat]
        rw [div_le_iff₀ (by linarith)]; nlinarith
      · have hflt : (supportSet μ).filter (fun S => S ⊆ {1}) = {∅, {1}} := by rw [hsupp]; decide
        rw [hflt, condAvg, Finset.sum_pair (by decide), Finset.sum_pair (by decide), hordE, hord1,
          hμE, hμ1, Nat.cast_one]
        rw [div_le_iff₀ (by linarith)]; linarith
      · have hflt : (supportSet μ).filter (fun S => S ⊆ {0, 1}) = {∅, {0}, {1}} := by rw [hsupp]; decide
        rw [hflt, condAvg, ← hsupp, ← maskQ_eq_sum_support d hprob, sum_support_eq_one hprob,
          div_one, hQ_eq]
        rcases eq_or_lt_of_le hb with rfl | hb3
        · norm_num
        · have h8 : 2 ^ 3 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb3
          have h2b_ge8 : (8 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast h8
          linarith
    · have hflt : (supportSet μ).filter (fun S => S ⊆ {1}) = {∅, {1}} := by rw [hsupp]; decide
      have hne1 : ((supportSet μ).filter (fun S => S ⊆ {1})).Nonempty := by rw [hflt]; exact ⟨∅, by simp⟩
      have hmem1 : ({1} : Finset (Fin 2)) ∈ validPrincipals μ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩
      have hle := Finset.le_sup' (f := fun A => condAvg d μ ((supportSet μ).filter (fun S => S ⊆ A))) hmem1
      rw [hflt, condAvg, Finset.sum_pair (by decide), Finset.sum_pair (by decide), hordE, hord1,
        hμE, hμ1] at hle
      have hval : ((2 : ℝ) ^ (-(b : ℤ)) * (1 : ℕ) + (2 : ℝ) ^ (-(b : ℤ)) * ((2 ^ b : ℕ) : ℝ)) /
          ((2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ))) = (((2 ^ b : ℕ) : ℝ) + 1) / 2 := by
        have h2e : (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ)) = 2 * (2 : ℝ) ^ (-(b : ℤ)) := by ring
        rw [h2e, Nat.cast_one]
        field_simp [ne_of_gt hε_pos]; ring
      linarith
  exact ⟨hprob, hpd, hLm_eq, by linarith, hQ_eq, by linarith⟩

/-! ## Section 8: Exact 6-qubit non-matching downset example (`L_- = 21/4 < 17/3 = L_+`) -/

/-- The four support masks `{∅, {0,1,2}, {3,4,5}, {0,3}}` on 6 qubits. -/
def ex6M0 : Finset (Fin 6) := ∅
def ex6M1 : Finset (Fin 6) := {0, 1, 2}
def ex6M2 : Finset (Fin 6) := {3, 4, 5}
def ex6M3 : Finset (Fin 6) := {0, 3}

/-- Uniform mask law `1/4` on `{∅, {0,1,2}, {3,4,5}, {0,3}}`. -/
def ex6Law : Finset (Fin 6) → ℝ := fun S =>
  if S = ex6M0 ∨ S = ex6M1 ∨ S = ex6M2 ∨ S = ex6M3 then 1 / 4 else 0

/-- **Theorem 15 (Exact 6-qubit non-matching downset bounds `L_- = 21/4 < 17/3 = L_+`)**:
On 6 qubits with uniform weight `1/4` on `{∅, {0,1,2}, {3,4,5}, {0,3}}`,
`maskLMinus = 21/4` and `maskLPlus = 17/3`, proving `L_- < L_+`. -/
theorem six_qubit_nonmatching_downset_example :
    let d : Fin 6 → ℕ := fun _ => 2
    IsProbLaw ex6Law ∧
    maskLMinus d ex6Law = 21 / 4 ∧
    maskLPlus d ex6Law = 17 / 3 ∧
    maskLMinus d ex6Law < maskLPlus d ex6Law := by
  intro d
  have hsupp : supportSet ex6Law = {ex6M0, ex6M1, ex6M2, ex6M3} := by
    ext S
    rw [supportSet, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    by_cases h : S = ex6M0 ∨ S = ex6M1 ∨ S = ex6M2 ∨ S = ex6M3
    · have hval : ex6Law S = 1 / 4 := by simp only [ex6Law, h, ↓reduceIte]
      rw [hval]; exact ⟨fun _ => h, fun _ => by norm_num⟩
    · have hval : ex6Law S = 0 := by simp only [ex6Law, h, ↓reduceIte]
      rw [hval]; exact ⟨fun h0 => by norm_num at h0, fun h' => absurd h' h⟩
  have hprob : IsProbLaw ex6Law := by
    refine ⟨fun S => by dsimp only [ex6Law]; split_ifs <;> norm_num, ?_⟩
    have h1 : ∑ S : Finset (Fin 6), ex6Law S = ∑ S ∈ supportSet ex6Law, ex6Law S := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
      rw [hsupp] at hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [ex6Law, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
    rw [h1, hsupp]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show ex6M0 ≠ ex6M1 by decide, show ex6M0 ≠ ex6M2 by decide, show ex6M0 ≠ ex6M3 by decide,
      show ex6M1 ≠ ex6M2 by decide, show ex6M1 ≠ ex6M3 by decide, show ex6M2 ≠ ex6M3 by decide,
      or_self, not_false_eq_true, ex6Law, ↓reduceIte, true_or, or_true]
    norm_num
  have hord0 : subgroupOrder d ex6M0 = 1 := by decide
  have hord1 : subgroupOrder d ex6M1 = 8 := by decide
  have hord2 : subgroupOrder d ex6M2 = 8 := by decide
  have hord3 : subgroupOrder d ex6M3 = 4 := by decide
  -- Every principal restriction `{S ∈ P | S ⊆ A}` has `condAvg ≤ 21/4`, attained at `A = Finset.univ`.
  have hLm : maskLMinus d ex6Law = 21 / 4 := by
    have hneP := validPrincipals_nonempty hprob
    unfold maskLMinus; simp only [hneP, ↓reduceDIte]
    apply le_antisymm
    · refine Finset.sup'_le hneP _ fun A _ => ?_
      -- Key structural observation: if `ex6M1 ⊆ A` and `ex6M2 ⊆ A`, then `ex6M3 ⊆ ex6M1 ∪ ex6M2 ⊆ A`!
      have h0A : ex6M0 ⊆ A := Finset.empty_subset A
      by_cases h1A : ex6M1 ⊆ A
      · by_cases h2A : ex6M2 ⊆ A
        · have hsub12 : ex6M3 ⊆ ex6M1 ∪ ex6M2 := by decide
          have h3A : ex6M3 ⊆ A := fun x hx => by
            rcases Finset.mem_union.mp (hsub12 hx) with h | h
            · exact h1A h
            · exact h2A h
          have hflt : (supportSet ex6Law).filter (fun S => S ⊆ A) = {ex6M0, ex6M1, ex6M2, ex6M3} := by
            ext S; rw [hsupp]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨And.left, fun h => ⟨h, by rcases h with rfl | rfl | rfl | rfl <;> assumption⟩⟩
          rw [hflt, condAvg]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
            show ex6M0 ≠ ex6M1 by decide, show ex6M0 ≠ ex6M2 by decide, show ex6M0 ≠ ex6M3 by decide,
            show ex6M1 ≠ ex6M2 by decide, show ex6M1 ≠ ex6M3 by decide, show ex6M2 ≠ ex6M3 by decide,
            or_self, not_false_eq_true, ex6Law, hord0, hord1, hord2, hord3, ↓reduceIte, true_or, or_true]
          norm_num
        · by_cases h3A : ex6M3 ⊆ A
          · have hflt : (supportSet ex6Law).filter (fun S => S ⊆ A) = {ex6M0, ex6M1, ex6M3} := by
              ext S; rw [hsupp]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hS⟩
                · left; rfl
                · right; left; rfl
                · exact absurd hS h2A
                · right; right; rfl
              · rintro (rfl | rfl | rfl) <;> exact ⟨by simp, by assumption⟩
            rw [hflt, condAvg]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              show ex6M0 ≠ ex6M1 by decide, show ex6M0 ≠ ex6M3 by decide, show ex6M1 ≠ ex6M3 by decide,
              or_self, not_false_eq_true, ex6Law, hord0, hord1, hord3, ↓reduceIte, true_or, or_true]
            norm_num
          · have hflt : (supportSet ex6Law).filter (fun S => S ⊆ A) = {ex6M0, ex6M1} := by
              ext S; rw [hsupp]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hS⟩
                · left; rfl
                · right; rfl
                · exact absurd hS h2A
                · exact absurd hS h3A
              · rintro (rfl | rfl) <;> exact ⟨by simp, by assumption⟩
            rw [hflt, condAvg]
            simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
              show ex6M0 ≠ ex6M1 by decide, not_false_eq_true, ex6Law, hord0, hord1, ↓reduceIte, true_or, or_true]
            norm_num
      · by_cases h2A : ex6M2 ⊆ A
        · by_cases h3A : ex6M3 ⊆ A
          · have hflt : (supportSet ex6Law).filter (fun S => S ⊆ A) = {ex6M0, ex6M2, ex6M3} := by
              ext S; rw [hsupp]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hS⟩
                · left; rfl
                · exact absurd hS h1A
                · right; left; rfl
                · right; right; rfl
              · rintro (rfl | rfl | rfl) <;> exact ⟨by simp, by assumption⟩
            rw [hflt, condAvg]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              show ex6M0 ≠ ex6M2 by decide, show ex6M0 ≠ ex6M3 by decide, show ex6M2 ≠ ex6M3 by decide,
              or_self, not_false_eq_true, ex6Law, hord0, hord2, hord3, ↓reduceIte, true_or, or_true]
            norm_num
          · have hflt : (supportSet ex6Law).filter (fun S => S ⊆ A) = {ex6M0, ex6M2} := by
              ext S; rw [hsupp]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hS⟩
                · left; rfl
                · exact absurd hS h1A
                · right; rfl
                · exact absurd hS h3A
              · rintro (rfl | rfl) <;> exact ⟨by simp, by assumption⟩
            rw [hflt, condAvg]
            simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
              show ex6M0 ≠ ex6M2 by decide, not_false_eq_true, ex6Law, hord0, hord2, ↓reduceIte, true_or, or_true]
            norm_num
        · by_cases h3A : ex6M3 ⊆ A
          · have hflt : (supportSet ex6Law).filter (fun S => S ⊆ A) = {ex6M0, ex6M3} := by
              ext S; rw [hsupp]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hS⟩
                · left; rfl
                · exact absurd hS h1A
                · exact absurd hS h2A
                · right; rfl
              · rintro (rfl | rfl) <;> exact ⟨by simp, by assumption⟩
            rw [hflt, condAvg]
            simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
              show ex6M0 ≠ ex6M3 by decide, not_false_eq_true, ex6Law, hord0, hord3, ↓reduceIte, true_or, or_true]
            norm_num
          · have hflt : (supportSet ex6Law).filter (fun S => S ⊆ A) = {ex6M0} := by
              ext S; rw [hsupp]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hS⟩
                · rfl
                · exact absurd hS h1A
                · exact absurd hS h2A
                · exact absurd hS h3A
              · rintro rfl; exact ⟨by simp, h0A⟩
            rw [hflt, condAvg]
            simp only [Finset.sum_singleton, ex6Law, hord0, ↓reduceIte, true_or]
            norm_num
    · have hflt : (supportSet ex6Law).filter (fun S => S ⊆ Finset.univ) = {ex6M0, ex6M1, ex6M2, ex6M3} := by
        rw [hsupp]; ext S; simp
      have hneU : ((supportSet ex6Law).filter (fun S => S ⊆ Finset.univ)).Nonempty := by
        rw [hflt]; exact ⟨ex6M0, by simp⟩
      have hmemU : (Finset.univ : Finset (Fin 6)) ∈ validPrincipals ex6Law :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneU⟩
      have hle := Finset.le_sup' (f := fun A => condAvg d ex6Law ((supportSet ex6Law).filter (fun S => S ⊆ A))) hmemU
      have hval : condAvg d ex6Law ((supportSet ex6Law).filter (fun S => S ⊆ Finset.univ)) = 21 / 4 := by
        rw [hflt, condAvg]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show ex6M0 ≠ ex6M1 by decide, show ex6M0 ≠ ex6M2 by decide, show ex6M0 ≠ ex6M3 by decide,
          show ex6M1 ≠ ex6M2 by decide, show ex6M1 ≠ ex6M3 by decide, show ex6M2 ≠ ex6M3 by decide,
          or_self, not_false_eq_true, ex6Law, hord0, hord1, hord2, hord3, ↓reduceIte, true_or, or_true]
        norm_num
      linarith
  -- Every nonempty downset of `{ex6M0, ex6M1, ex6M2, ex6M3}` contains `ex6M0` and has `condAvg ≤ 17/3`,
  -- attained by the non-principal downset `I = {ex6M0, ex6M1, ex6M2}`!
  have hLp : maskLPlus d ex6Law = 17 / 3 := by
    have hneD := validDownsets_nonempty hprob
    unfold maskLPlus; simp only [hneD, ↓reduceDIte]
    apply le_antisymm
    · refine Finset.sup'_le hneD _ fun I hI => ?_
      rcases mem_validDownsets.mp hI with ⟨_, hIne, hIdown⟩
      have h0I : ex6M0 ∈ I := by
        rcases hIne with ⟨S, hSI⟩
        exact hIdown.2 S hSI ex6M0 (by rw [hsupp]; simp) (Finset.empty_subset S)
      have hsub := hIdown.1
      rw [hsupp] at hsub
      by_cases h1I : ex6M1 ∈ I <;> by_cases h2I : ex6M2 ∈ I <;> by_cases h3I : ex6M3 ∈ I
      · have hIeq : I = {ex6M0, ex6M1, ex6M2, ex6M3} := by
          ext S; constructor
          · exact fun h => hsub h
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl | rfl) <;> assumption
        rw [hIeq, condAvg]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show ex6M0 ≠ ex6M1 by decide, show ex6M0 ≠ ex6M2 by decide, show ex6M0 ≠ ex6M3 by decide,
          show ex6M1 ≠ ex6M2 by decide, show ex6M1 ≠ ex6M3 by decide, show ex6M2 ≠ ex6M3 by decide,
          or_self, not_false_eq_true, ex6Law, hord0, hord1, hord2, hord3, ↓reduceIte, true_or, or_true]
        norm_num
      · have hIeq : I = {ex6M0, ex6M1, ex6M2} := by
          ext S; constructor
          · intro h; have := hsub h; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · left; rfl
            · right; left; rfl
            · right; right; rfl
            · exact absurd h h3I
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl) <;> assumption
        rw [hIeq, condAvg]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show ex6M0 ≠ ex6M1 by decide, show ex6M0 ≠ ex6M2 by decide, show ex6M1 ≠ ex6M2 by decide,
          or_self, not_false_eq_true, ex6Law, hord0, hord1, hord2, ↓reduceIte, true_or, or_true]
        norm_num
      · have hIeq : I = {ex6M0, ex6M1, ex6M3} := by
          ext S; constructor
          · intro h; have := hsub h; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · left; rfl
            · right; left; rfl
            · exact absurd h h2I
            · right; right; rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl) <;> assumption
        rw [hIeq, condAvg]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show ex6M0 ≠ ex6M1 by decide, show ex6M0 ≠ ex6M3 by decide, show ex6M1 ≠ ex6M3 by decide,
          or_self, not_false_eq_true, ex6Law, hord0, hord1, hord3, ↓reduceIte, true_or, or_true]
        norm_num
      · have hIeq : I = {ex6M0, ex6M1} := by
          ext S; constructor
          · intro h; have := hsub h; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · left; rfl
            · right; rfl
            · exact absurd h h2I
            · exact absurd h h3I
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl) <;> assumption
        rw [hIeq, condAvg]
        simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
          show ex6M0 ≠ ex6M1 by decide, not_false_eq_true, ex6Law, hord0, hord1, ↓reduceIte, true_or, or_true]
        norm_num
      · have hIeq : I = {ex6M0, ex6M2, ex6M3} := by
          ext S; constructor
          · intro h; have := hsub h; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · left; rfl
            · exact absurd h h1I
            · right; left; rfl
            · right; right; rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl) <;> assumption
        rw [hIeq, condAvg]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show ex6M0 ≠ ex6M2 by decide, show ex6M0 ≠ ex6M3 by decide, show ex6M2 ≠ ex6M3 by decide,
          or_self, not_false_eq_true, ex6Law, hord0, hord2, hord3, ↓reduceIte, true_or, or_true]
        norm_num
      · have hIeq : I = {ex6M0, ex6M2} := by
          ext S; constructor
          · intro h; have := hsub h; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · left; rfl
            · exact absurd h h1I
            · right; rfl
            · exact absurd h h3I
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl) <;> assumption
        rw [hIeq, condAvg]
        simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
          show ex6M0 ≠ ex6M2 by decide, not_false_eq_true, ex6Law, hord0, hord2, ↓reduceIte, true_or, or_true]
        norm_num
      · have hIeq : I = {ex6M0, ex6M3} := by
          ext S; constructor
          · intro h; have := hsub h; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · left; rfl
            · exact absurd h h1I
            · exact absurd h h2I
            · right; rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl) <;> assumption
        rw [hIeq, condAvg]
        simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
          show ex6M0 ≠ ex6M3 by decide, not_false_eq_true, ex6Law, hord0, hord3, ↓reduceIte, true_or, or_true]
        norm_num
      · have hIeq : I = {ex6M0} := by
          ext S; constructor
          · intro h; have := hsub h; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · rfl
            · exact absurd h h1I
            · exact absurd h h2I
            · exact absurd h h3I
          · simp only [Finset.mem_singleton]; rintro rfl; exact h0I
        rw [hIeq, condAvg]
        simp only [Finset.sum_singleton, ex6Law, hord0, ↓reduceIte, true_or]
        norm_num
    · let I0 : Finset (Finset (Fin 6)) := {ex6M0, ex6M1, ex6M2}
      have hI0_mem : I0 ∈ validDownsets ex6Law := by
        rw [mem_validDownsets]
        refine ⟨?_, ⟨ex6M0, by simp [I0]⟩, ?_, ?_⟩
        · rw [hsupp]; intro S hS; simp [I0] at hS; rcases hS with rfl | rfl | rfl <;> simp
        · rw [hsupp]; intro S hS; simp [I0] at hS; rcases hS with rfl | rfl | rfl <;> simp
        · intro S hS T hTP hTS
          rw [hsupp] at hTP
          simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hS ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hTP
          rcases hS with rfl | rfl | rfl <;> rcases hTP with rfl | rfl | rfl | rfl
          · left; rfl
          · exfalso; exact absurd hTS (by decide)
          · exfalso; exact absurd hTS (by decide)
          · exfalso; exact absurd hTS (by decide)
          · left; rfl
          · right; left; rfl
          · exfalso; exact absurd hTS (by decide)
          · exfalso; exact absurd hTS (by decide)
          · left; rfl
          · exfalso; exact absurd hTS (by decide)
          · right; right; rfl
          · exfalso; exact absurd hTS (by decide)
      have hle := Finset.le_sup' (f := fun I => condAvg d ex6Law I) hI0_mem
      have hval : condAvg d ex6Law I0 = 17 / 3 := by
        dsimp only [I0, condAvg]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show ex6M0 ≠ ex6M1 by decide, show ex6M0 ≠ ex6M2 by decide, show ex6M1 ≠ ex6M2 by decide,
          or_self, not_false_eq_true, ex6Law, hord0, hord1, hord2, ↓reduceIte, true_or, or_true]
        norm_num
      linarith
  exact ⟨hprob, hLm, hLp, by linarith⟩

end

end IsotropicZeroErrorSchmidt.CorrelatedDephasing
