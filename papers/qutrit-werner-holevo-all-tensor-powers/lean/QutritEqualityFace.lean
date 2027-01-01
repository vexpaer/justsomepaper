import QutritEntropyMatrix
import QutritRigidityGap

/-!
# All maximizing inputs, exact Bell-pair channel output, and separable face minimizers

Unconditional Lean 4 formalization of the core identities and theorems of
`papers/qutrit-werner-holevo-all-tensor-powers/all-input-equality-separable-face`:
1. Exact two-site Bell-pair output formula:
   `(Φ ⊗ Φ)(|Ω⟩⟨Ω|) = (1/12) I_9 + (1/4) |Ω⟩⟨Ω|ᵀ`, with exact top eigenvalue `1/3`
   on `bellPair` and eigenvalue `1/12` on its orthogonal complement.
2. Exact even Bell-product spectrum normalization (trace = 1 and purity = `6^{-m}`).
3. Exact odd factor identity `Φ(σ) = (1/2) (I_3 - σᵀ)` and top eigenspace `ker σᵀ`
   at eigenvalue `1/2`.
4. Relative-entropy minimizer condition (`Theorem face`): any separable state `ω`
   satisfying `ω * P_n n = ((maxProdOverlap n / 3^n : ℝ) : ℂ) • P_n n` lies in the
   exposed face `Tr(P_n n * ω) = maxProdOverlap n` and achieves exact minimal
   relative entropy `ENNReal.ofReal (-Real.logb 2 (maxProdOverlap n))`.
-/

open scoped BigOperators Matrix
namespace QutritWernerHolevo.EqualityFace

open QutritWernerHolevo
open QutritWernerHolevo.Rigidity
open QutritWernerHolevo.Entropy
open QutritWernerHolevo.Entropy.Tensor
open QutritWernerHolevo.Entropy.Equiv
open QutritWernerHolevo.Entropy.MatrixBridge

/-! ### 1. Exact two-site Bell-pair output formula `(Φ ⊗ Φ)(Q) = I_9/12 + Qᵀ/4` -/

private lemma two_copy_kernel_bell_sum (x0 x1 y0 y1 : Fin 3) :
    ∑ i : Fin 3, ∑ j : Fin 3,
      (oneCopyKernel x0 i y0 j : ℂ) * (oneCopyKernel x1 i y1 j : ℂ) =
      (if x0 = y0 ∧ x1 = y1 then (1 : ℂ) else 0) +
      (if y0 = y1 ∧ x0 = x1 then (1 : ℂ) else 0) := by
  have h1 :
      ∑ i : Fin 3, ∑ j : Fin 3,
        (if x0 = y0 ∧ i = j then (1 : ℂ) else 0) * (if x1 = y1 ∧ i = j then (1 : ℂ) else 0) =
      if x0 = y0 ∧ x1 = y1 then (3 : ℂ) else 0 := by
    by_cases h : x0 = y0 ∧ x1 = y1
    · rcases h with ⟨h0, h1⟩
      subst h0; subst h1
      simp [Fin.sum_univ_three]
    · rw [if_neg h]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      by_cases h0 : x0 = y0
      · have h1' : x1 ≠ y1 := fun h1 => h ⟨h0, h1⟩
        simp [h1']
      · simp [h0]
  have h2 :
      ∑ i : Fin 3, ∑ j : Fin 3,
        (if x0 = y0 ∧ i = j then (1 : ℂ) else 0) * (if y1 = i ∧ j = x1 then (1 : ℂ) else 0) =
      if x0 = y0 ∧ x1 = y1 then (1 : ℂ) else 0 := by
    calc
      _ = ∑ i : Fin 3,
          (if x0 = y0 ∧ i = x1 then (1 : ℂ) else 0) * (if y1 = i then (1 : ℂ) else 0) := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single x1]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ x1) h
      _ = (if x0 = y0 ∧ y1 = x1 then (1 : ℂ) else 0) := by
        rw [Finset.sum_eq_single y1]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ y1) h
      _ = if x0 = y0 ∧ x1 = y1 then (1 : ℂ) else 0 := by
        by_cases h : x0 = y0 ∧ x1 = y1
        · rcases h with ⟨h0, h1⟩; simp [h0, h1]
        · rw [if_neg h, if_neg]; intro ⟨h0, h1⟩; exact h ⟨h0, h1.symm⟩
  have h3 :
      ∑ i : Fin 3, ∑ j : Fin 3,
        (if y0 = i ∧ j = x0 then (1 : ℂ) else 0) * (if x1 = y1 ∧ i = j then (1 : ℂ) else 0) =
      if x0 = y0 ∧ x1 = y1 then (1 : ℂ) else 0 := by
    calc
      _ = ∑ i : Fin 3,
          (if y0 = i then (1 : ℂ) else 0) * (if x1 = y1 ∧ i = x0 then (1 : ℂ) else 0) := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single x0]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ x0) h
      _ = if x1 = y1 ∧ y0 = x0 then (1 : ℂ) else 0 := by
        rw [Finset.sum_eq_single y0]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ y0) h
      _ = if x0 = y0 ∧ x1 = y1 then (1 : ℂ) else 0 := by
        by_cases h : x0 = y0 ∧ x1 = y1
        · rcases h with ⟨h0, h1⟩; simp [h0, h1]
        · rw [if_neg h, if_neg]; intro ⟨h1, h0⟩; exact h ⟨h0.symm, h1⟩
  have h4 :
      ∑ i : Fin 3, ∑ j : Fin 3,
        (if y0 = i ∧ j = x0 then (1 : ℂ) else 0) * (if y1 = i ∧ j = x1 then (1 : ℂ) else 0) =
      if y0 = y1 ∧ x0 = x1 then (1 : ℂ) else 0 := by
    calc
      _ = ∑ i : Fin 3,
          (if y0 = i then (1 : ℂ) else 0) * (if y1 = i ∧ x0 = x1 then (1 : ℂ) else 0) := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single x0]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ x0) h
      _ = if y1 = y0 ∧ x0 = x1 then (1 : ℂ) else 0 := by
        rw [Finset.sum_eq_single y0]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ y0) h
      _ = if y0 = y1 ∧ x0 = x1 then (1 : ℂ) else 0 := by
        by_cases h : y0 = y1 ∧ x0 = x1
        · rcases h with ⟨h0, h1⟩; simp [h0, h1]
        · rw [if_neg h, if_neg]; intro ⟨h0, h1⟩; exact h ⟨h0.symm, h1⟩
  have hexpand :
      ∑ i : Fin 3, ∑ j : Fin 3,
        (oneCopyKernel x0 i y0 j : ℂ) * (oneCopyKernel x1 i y1 j : ℂ) =
      (∑ i : Fin 3, ∑ j : Fin 3,
        (if x0 = y0 ∧ i = j then (1 : ℂ) else 0) * (if x1 = y1 ∧ i = j then (1 : ℂ) else 0)) -
      (∑ i : Fin 3, ∑ j : Fin 3,
        (if x0 = y0 ∧ i = j then (1 : ℂ) else 0) * (if y1 = i ∧ j = x1 then (1 : ℂ) else 0)) -
      (∑ i : Fin 3, ∑ j : Fin 3,
        (if y0 = i ∧ j = x0 then (1 : ℂ) else 0) * (if x1 = y1 ∧ i = j then (1 : ℂ) else 0)) +
      (∑ i : Fin 3, ∑ j : Fin 3,
        (if y0 = i ∧ j = x0 then (1 : ℂ) else 0) * (if y1 = i ∧ j = x1 then (1 : ℂ) else 0)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp only [oneCopyKernel, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
    ring
  rw [hexpand, h1, h2, h3, h4]
  by_cases h : x0 = y0 ∧ x1 = y1
  · simp only [h, ite_true]; ring
  · simp only [h, ite_false]; ring

/-- Exact matrix identity `(Φ ⊗ Φ)(|Ω⟩⟨Ω|) = (1/12) I_9 + (1/4) |Ω⟩⟨Ω|ᵀ`. -/
theorem whChannel_two_bellPair :
    whChannel 2 (pureInput bellPair) =
      (1 / 12 : ℂ) • (1 : Matrix (QWord 2) (QWord 2) ℂ) +
      (1 / 4 : ℂ) • (pureInput bellPair)ᵀ := by
  ext a c
  rw [whChannel_entries]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.transpose_apply, pureInput, bellPair, Fin.prod_univ_two]
  let e : QWord 2 ≃ Fin 3 × Fin 3 :=
    { toFun := fun w => (w 0, w 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun w => by funext i; fin_cases i <;> simp
      right_inv := fun ⟨i, j⟩ => by simp }
  have hsq : ((Real.sqrt 3)⁻¹ : ℂ) * star ((Real.sqrt 3)⁻¹ : ℂ) = (1 / 3 : ℂ) := by
    have hr : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
      rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [show ((Real.sqrt 3)⁻¹ : ℂ) = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hr]
    push_cast; rfl
  have hsum :
      ∑ b : QWord 2, ∑ d : QWord 2,
        ((oneCopyKernel (a 0) (b 0) (c 0) (d 0) : ℂ) / 2) *
        ((oneCopyKernel (a 1) (b 1) (c 1) (d 1) : ℂ) / 2) *
        ((if b 0 = b 1 then ((Real.sqrt 3)⁻¹ : ℂ) else 0) *
          star (if d 0 = d 1 then ((Real.sqrt 3)⁻¹ : ℂ) else 0)) =
      (1 / 12 : ℂ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (oneCopyKernel (a 0) i (c 0) j : ℂ) * (oneCopyKernel (a 1) i (c 1) j : ℂ) := by
    calc
      _ = ∑ b : Fin 3 × Fin 3, ∑ d : Fin 3 × Fin 3,
          ((oneCopyKernel (a 0) b.1 (c 0) d.1 : ℂ) / 2) *
          ((oneCopyKernel (a 1) b.2 (c 1) d.2 : ℂ) / 2) *
          ((if b.1 = b.2 then ((Real.sqrt 3)⁻¹ : ℂ) else 0) *
            star (if d.1 = d.2 then ((Real.sqrt 3)⁻¹ : ℂ) else 0)) := by
        refine Fintype.sum_equiv e _ _ fun b => ?_
        refine Fintype.sum_equiv e _ _ fun d => ?_
        simp [e]
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
          ((oneCopyKernel (a 0) i (c 0) j : ℂ) / 2) *
          ((oneCopyKernel (a 1) i (c 1) j : ℂ) / 2) *
          (((Real.sqrt 3)⁻¹ : ℂ) * star ((Real.sqrt 3)⁻¹ : ℂ)) := by
        simp only [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single i]
        · apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [Ne.symm hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro i' _ hi'; apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro j' _
          simp [Ne.symm hi']
        · intro h; exact absurd (Finset.mem_univ i) h
      _ = _ := by
        simp only [hsq, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        ring
  rw [hsum, two_copy_kernel_bell_sum]
  have hprod : (a = c) ↔ (a 0 = c 0 ∧ a 1 = c 1) := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · intro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
  have hstar_ite :
      star (if a 0 = a 1 then ((Real.sqrt 3)⁻¹ : ℂ) else 0) =
      if a 0 = a 1 then star ((Real.sqrt 3)⁻¹ : ℂ) else 0 := by
    by_cases h : a 0 = a 1 <;> simp [h]
  simp only [hprod, hstar_ite]
  by_cases hac : a 0 = c 0 ∧ a 1 = c 1 <;>
    by_cases hc : c 0 = c 1 <;>
    by_cases ha : a 0 = a 1 <;>
    simp [hac, hc, ha, hsq] <;> ring

/-- `bellPair` is an eigenvector of `whChannel 2 (pureInput bellPair)` with exact
    top eigenvalue `1/3` (matching `whOperatorMax 2 = 1/3`). -/
theorem whChannel_two_bellPair_top_eigenvector :
    whChannel 2 (pureInput bellPair) *ᵥ bellPair = (1 / 3 : ℂ) • bellPair := by
  rw [whChannel_two_bellPair]
  have hreal : star bellPair = bellPair := by
    funext a
    unfold bellPair
    by_cases h : a 0 = a 1 <;> simp [h]
  have hTp : (pureInput bellPair)ᵀ *ᵥ bellPair = bellPair := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pureInput]
    calc
      ∑ b : QWord 2, (bellPair b * star (bellPair a)) * bellPair b
          = (∑ b : QWord 2, bellPair b * star (bellPair b)) * bellPair a := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro b _
            have hba : star (bellPair b) = bellPair b := congrFun hreal b
            have haa : star (bellPair a) = bellPair a := congrFun hreal a
            rw [hba, haa]; ring
      _ = (vecSq bellPair : ℂ) * bellPair a := by
            congr 1
            rw [← vecSq_dot_complex]
            simp [dotProduct, Pi.star_apply, mul_comm]
      _ = bellPair a := by rw [bellPair_vecSq]; simp
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hTp]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Any vector orthogonal to `bellPair` is an eigenvector of `whChannel 2 (pureInput bellPair)`
    with exact eigenvalue `1/12`. -/
theorem whChannel_two_bellPair_orth_eigenvector (v : QWord 2 → ℂ)
    (horth : bellPair ⬝ᵥ v = 0) :
    whChannel 2 (pureInput bellPair) *ᵥ v = (1 / 12 : ℂ) • v := by
  rw [whChannel_two_bellPair]
  have hTv : (pureInput bellPair)ᵀ *ᵥ v = 0 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pureInput, Pi.zero_apply]
    calc
      ∑ b : QWord 2, bellPair b * star (bellPair a) * v b
          = star (bellPair a) * (bellPair ⬝ᵥ v) := by
            rw [dotProduct, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _; ring
      _ = 0 := by rw [horth, mul_zero]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hTv,
    smul_zero, add_zero]

/-! ### 2. Exact even Bell-product spectrum normalization -/

/-- Normalization of the even Bell-product output spectrum:
    `∑_{j=0}^m C(m, j) · 8^j · 3^{-m} · 4^{-j} = 1`. -/
theorem even_spectrum_trace_eq_one (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * (8 : ℝ) ^ j * ((3 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ j) = 1 := by
  have hfac :
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (8 : ℝ) ^ j * ((3 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ j) =
      (3 : ℝ)⁻¹ ^ m * ∑ j ∈ Finset.range (m + 1),
        (2 : ℝ) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    have h84 : (8 : ℝ) ^ j * (4 : ℝ)⁻¹ ^ j = (2 : ℝ) ^ j := by
      rw [← mul_pow]; norm_num
    rw [one_pow, mul_one]
    calc
      (m.choose j : ℝ) * (8 : ℝ) ^ j * ((3 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ j)
          = (3 : ℝ)⁻¹ ^ m * (((8 : ℝ) ^ j * (4 : ℝ)⁻¹ ^ j) * (m.choose j : ℝ)) := by ring
      _ = (3 : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ j * (m.choose j : ℝ)) := by rw [h84]
  rw [hfac, ← add_pow, ← mul_pow]
  norm_num

/-- Purity of the even Bell-product output spectrum:
    `∑_{j=0}^m C(m, j) · 8^j · (3^{-m} · 4^{-j})^2 = 6^{-m}`. -/
theorem even_spectrum_purity (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * (8 : ℝ) ^ j * ((3 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ j) ^ 2 =
      (6 : ℝ)⁻¹ ^ m := by
  have hfac :
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (8 : ℝ) ^ j * ((3 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ j) ^ 2 =
      (9 : ℝ)⁻¹ ^ m * ∑ j ∈ Finset.range (m + 1),
        ((1 / 2 : ℝ) ^ j) * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    have h3 : ((3 : ℝ)⁻¹ ^ m) ^ 2 = (9 : ℝ)⁻¹ ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h84 : (8 : ℝ) ^ j * ((4 : ℝ)⁻¹ ^ j) ^ 2 = (1 / 2 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]; norm_num
    rw [one_pow, mul_one, mul_pow, h3]
    calc
      (m.choose j : ℝ) * (8 : ℝ) ^ j * ((9 : ℝ)⁻¹ ^ m * ((4 : ℝ)⁻¹ ^ j) ^ 2)
          = (9 : ℝ)⁻¹ ^ m * (((8 : ℝ) ^ j * ((4 : ℝ)⁻¹ ^ j) ^ 2) * (m.choose j : ℝ)) := by ring
      _ = (9 : ℝ)⁻¹ ^ m * ((1 / 2 : ℝ) ^ j * (m.choose j : ℝ)) := by rw [h84]
  rw [hfac, ← add_pow, ← mul_pow]
  norm_num

/-! ### 3. Odd channel factor top eigenspace characterization -/

/-- For any trace-one qutrit matrix `σ`, `whChannel 1 σ = (1/2) (I - σᵀ)`. -/
theorem whChannel_one_trace_one (σ : Matrix (QWord 1) (QWord 1) ℂ)
    (ht : Matrix.trace σ = 1) :
    whChannel 1 σ = (1 / 2 : ℂ) • (1 - σᵀ) := by
  rw [whChannel_one, ht, one_smul]

/-- Top eigenspace characterization for the odd factor: `v` is a `1/2`-eigenvector of
    `whChannel 1 σ` if and only if `v ∈ ker σᵀ`. -/
theorem whChannel_one_top_eigenspace_iff (σ : Matrix (QWord 1) (QWord 1) ℂ)
    (ht : Matrix.trace σ = 1) (v : QWord 1 → ℂ) :
    whChannel 1 σ *ᵥ v = (1 / 2 : ℂ) • v ↔ σᵀ *ᵥ v = 0 := by
  rw [whChannel_one_trace_one σ ht, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    have h2 := congrArg (fun u : QWord 1 → ℂ => (2 : ℂ) • u) h
    simp only [smul_smul] at h2
    have hmul : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
    rw [hmul, one_smul, one_smul] at h2
    funext i
    have hi := congrFun h2 i
    simp only [Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linear_combination -hi
  · intro h
    rw [h, sub_zero]

/-! ### 4. Relative-entropy minimizer condition (`Theorem face`) -/

/-- Sufficiency half of Theorem `face`: any separable state `ω` satisfying the
    linear support equation `ω * P_n n = (q_n / 3^n) • P_n n` lies in the exposed
    separable face `Tr(P_n n * ω) = q_n` and attains the exact minimal relative
    entropy `ENNReal.ofReal (-Real.logb 2 q_n)`. -/
theorem face_minimizer_of_mul_P_n (n : ℕ) (ω : Matrix (CopyN n) (CopyN n) ℂ)
    (hsep : IsSeparableState n ω)
    (hblk : ω * P_n n = ((maxProdOverlap n / (3 : ℝ) ^ n : ℝ) : ℂ) • P_n n) :
    (Matrix.trace (P_n n * ω)).re = maxProdOverlap n ∧
    matrixRelEntropy n ω = ENNReal.ofReal (-Real.logb 2 (maxProdOverlap n)) := by
  let c : ℝ := maxProdOverlap n / (3 : ℝ) ^ n
  have hω : ω.IsHermitian := separable_hermitian n ω hsep
  have hc_pos : 0 < c := div_pos (maxProdOverlap_pos n) (by positivity)
  have htr : (Matrix.trace (P_n n * ω)).re = maxProdOverlap n := by
    rw [Matrix.trace_mul_comm, hblk, Matrix.trace_smul, smul_eq_mul, P_n_trace]
    have hcast : (3 : ℂ) ^ n = (((3 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  refine ⟨htr, ?_⟩
  classical
  unfold matrixRelEntropy
  rw [dite_eq_left hω]
  have hsupp : HasSupport (projWeights n hω) hω.eigenvalues := by
    intro j hj
    rw [eigenvalue_eq_of_mul_P_n n hω c hblk j hj]
    exact hc_pos
  unfold spectralRelEntropy
  rw [if_pos hsupp]
  congr 1
  have hsum_eq :
      ∑ j : CopyN n, projWeights n hω j * Real.logb 2 (hω.eigenvalues j) =
      Real.logb 2 c := by
    calc
      ∑ j : CopyN n, projWeights n hω j * Real.logb 2 (hω.eigenvalues j)
          = ∑ j : CopyN n, projWeights n hω j * Real.logb 2 c := by
            apply Finset.sum_congr rfl; intro j _
            by_cases hj : 0 < projWeights n hω j
            · rw [eigenvalue_eq_of_mul_P_n n hω c hblk j hj]
            · have hz : projWeights n hω j = 0 :=
                le_antisymm (not_lt.mp hj) (projWeights_nonneg n hω j)
              simp [hz]
      _ = (∑ j : CopyN n, projWeights n hω j) * Real.logb 2 c := by rw [← Finset.sum_mul]
      _ = Real.logb 2 c := by rw [projWeights_sum n hω, one_mul]
  rw [hsum_eq]
  have hlog : Real.logb 2 c =
      Real.logb 2 (maxProdOverlap n) - Real.logb 2 ((3 : ℝ) ^ n) :=
    Real.logb_div (ne_of_gt (maxProdOverlap_pos n)) (by positivity)
  rw [hlog]
  ring

end QutritWernerHolevo.EqualityFace
