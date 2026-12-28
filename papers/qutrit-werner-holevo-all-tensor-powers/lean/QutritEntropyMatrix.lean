import QutritEntropyEquiv

/-!
# Matrix-level spectral relative entropy for E9 (unconditional `IsLeast` over separable states)

Closes the final spectral-diagonalization wrapper in `LEAN-ENTROPY-BRIDGE.md` §3–§4
directly on complex density matrices `σ : Matrix (CopyN n) (CopyN n) ℂ` using Mathlib's
`Matrix.IsHermitian.spectral_theorem` and `eigenvectorUnitary`:
1. For any Hermitian `σ`, define the spectral weights
   `projWeights n hσ j = ((Uᴴ * P_n n * U) j j).re / 3^n`,
   and prove unconditionally that they are nonnegative, sum to 1, and satisfy
   `3^n * ∑ j, projWeights n hσ j * hσ.eigenvalues j = (Tr(P_n n * σ)).re`.
2. Define `matrixRelEntropy n σ : ENNReal` directly on matrices (with `⊤` if
   non-Hermitian or on support mismatch).
3. Prove the unconditional lower bound over every separable state `IsSeparableState n σ`:
   `ENNReal.ofReal (-Real.logb 2 (maxProdOverlap n)) ≤ matrixRelEntropy n σ`.
4. Prove the 5-line block-eigenvalue lemma from `τ * P_n n = (c : ℂ) • P_n n`
   and deduce exact attainment at the twirled optimal pure product state `twirlN n σ_*`.
5. Conclude `IsLeast` for all `n`, exact finite-copy values for `2*m` and `2*m + 1`,
   and the regularized entropy limit `Real.logb 2 3 / 2`.
-/

open scoped BigOperators Matrix
open Filter Topology

namespace QutritWernerHolevo.Entropy.MatrixBridge

open QutritWernerHolevo.Entropy
open QutritWernerHolevo.Entropy.Tensor
open QutritWernerHolevo.Entropy.Equiv

/-! ### 1. Hermiticity of pure and separable states -/

theorem pureState_hermitian {α : Type*} (v : α → ℂ) :
    (pureState v).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, pureState, star_mul', star_star]
  ring

theorem separable_hermitian (n : ℕ) (σ : Matrix (CopyN n) (CopyN n) ℂ)
    (hsep : IsSeparableState n σ) :
    σ.IsHermitian := by
  rcases hsep with ⟨k, w, ρs, _hw_nonneg, _hw_sum, hpure, rfl⟩
  change (∑ i : Fin k, (w i : ℂ) • ρs i)ᴴ = ∑ i : Fin k, (w i : ℂ) • ρs i
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases hpure i with ⟨a, b, _, _, hρ⟩
  rw [hρ, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (pureState_hermitian (prodVec a b)).eq]

/-! ### 2. Spectral decomposition helpers via `Matrix.IsHermitian.eigenvectorUnitary` -/

private lemma spectral_decomp {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ.IsHermitian) :
    σ = (hσ.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) *
      (hσ.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  have h := hσ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

private lemma unitary_conjTranspose_mul {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ.IsHermitian) :
    (hσ.eigenvectorUnitary : Matrix α α ℂ)ᴴ * (hσ.eigenvectorUnitary : Matrix α α ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hσ.eigenvectorUnitary.prop

private lemma unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ.IsHermitian) :
    (hσ.eigenvectorUnitary : Matrix α α ℂ) * (hσ.eigenvectorUnitary : Matrix α α ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hσ.eigenvectorUnitary.prop

/-- Spectral weights `a_j = ⟨v_j, P_n v_j⟩ / 3^n` extracted from Mathlib's
    `eigenvectorUnitary` of any Hermitian matrix `σ`. -/
noncomputable def projWeights (n : ℕ) {σ : Matrix (CopyN n) (CopyN n) ℂ}
    (hσ : σ.IsHermitian) (j : CopyN n) : ℝ :=
  let U : Matrix (CopyN n) (CopyN n) ℂ := hσ.eigenvectorUnitary
  ((Uᴴ * P_n n * U) j j).re / (3 : ℝ) ^ n

theorem projWeights_nonneg (n : ℕ) {σ : Matrix (CopyN n) (CopyN n) ℂ}
    (hσ : σ.IsHermitian) (j : CopyN n) :
    0 ≤ projWeights n hσ j := by
  unfold projWeights
  apply div_nonneg _ (by positivity)
  let U : Matrix (CopyN n) (CopyN n) ℂ := hσ.eigenvectorUnitary
  let M : Matrix (CopyN n) (CopyN n) ℂ := P_n n * U
  have hmat : Uᴴ * P_n n * U = Mᴴ * M := by
    dsimp only [M]
    rw [Matrix.conjTranspose_mul, P_n_hermitian]
    calc Uᴴ * P_n n * U
        = Uᴴ * (P_n n * P_n n) * U := by rw [P_n_idem]
      _ = Uᴴ * P_n n * (P_n n * U) := by simp only [Matrix.mul_assoc]
  have hdiag : (Uᴴ * P_n n * U) j j = ∑ p : CopyN n, star (M p j) * M p j := by
    rw [hmat, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Matrix.conjTranspose_apply]
  rw [hdiag, Complex.re_sum]
  apply Finset.sum_nonneg
  intro p _
  have hre : (star (M p j) * M p j).re = ‖M p j‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre]
  positivity

theorem projWeights_sum (n : ℕ) {σ : Matrix (CopyN n) (CopyN n) ℂ}
    (hσ : σ.IsHermitian) :
    ∑ j : CopyN n, projWeights n hσ j = 1 := by
  unfold projWeights
  rw [← Finset.sum_div]
  have htr : ∑ j : CopyN n,
      (((hσ.eigenvectorUnitary : Matrix (CopyN n) (CopyN n) ℂ)ᴴ *
        P_n n * (hσ.eigenvectorUnitary : Matrix (CopyN n) (CopyN n) ℂ)) j j).re =
      (3 : ℝ) ^ n := by
    rw [← Complex.re_sum]
    change (Matrix.trace
      ((hσ.eigenvectorUnitary : Matrix (CopyN n) (CopyN n) ℂ)ᴴ *
        P_n n * (hσ.eigenvectorUnitary : Matrix (CopyN n) (CopyN n) ℂ))).re = (3 : ℝ) ^ n
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_mul_conjTranspose hσ,
      Matrix.one_mul, P_n_trace]
    have hcast : ((3 : ℂ) ^ n) = (((3 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rw [htr]
  exact div_self (by positivity)

theorem projWeights_overlap (n : ℕ) {σ : Matrix (CopyN n) (CopyN n) ℂ}
    (hσ : σ.IsHermitian) :
    (3 : ℝ) ^ n * ∑ j : CopyN n, projWeights n hσ j * hσ.eigenvalues j =
      (Matrix.trace (P_n n * σ)).re := by
  unfold projWeights
  have hmul : (3 : ℝ) ^ n * ∑ j : CopyN n,
      (((hσ.eigenvectorUnitary : Matrix (CopyN n) (CopyN n) ℂ)ᴴ *
        P_n n * (hσ.eigenvectorUnitary : Matrix (CopyN n) (CopyN n) ℂ)) j j).re /
        (3 : ℝ) ^ n * hσ.eigenvalues j =
      ∑ j : CopyN n,
        (((hσ.eigenvectorUnitary : Matrix (CopyN n) (CopyN n) ℂ)ᴴ *
          P_n n * (hσ.eigenvectorUnitary : Matrix (CopyN n) (CopyN n) ℂ)) j j).re *
          hσ.eigenvalues j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [hmul]
  let U : Matrix (CopyN n) (CopyN n) ℂ := hσ.eigenvectorUnitary
  let D : Matrix (CopyN n) (CopyN n) ℂ := Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ))
  have htr_eq : Matrix.trace (P_n n * σ) = Matrix.trace ((Uᴴ * P_n n * U) * D) := by
    conv_lhs => rw [spectral_decomp hσ]
    change Matrix.trace (P_n n * (U * D * Uᴴ)) = Matrix.trace ((Uᴴ * P_n n * U) * D)
    rw [show P_n n * (U * D * Uᴴ) = (P_n n * U * D) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr_eq]
  change ∑ j : CopyN n, ((Uᴴ * P_n n * U) j j).re * hσ.eigenvalues j =
    (∑ j : CopyN n, ((Uᴴ * P_n n * U) * D) j j).re
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-! ### 3. Matrix-level relative entropy `D(P_n / 3^n ‖ σ)` and unconditional `IsLeast` -/

/-- Extended-real relative entropy `D(P_n / 3^n ‖ σ)` defined directly on complex
    matrices via Mathlib's Hermitian spectral decomposition (`⊤` if non-Hermitian
    or if the support condition fails). -/
noncomputable def matrixRelEntropy (n : ℕ) (σ : Matrix (CopyN n) (CopyN n) ℂ) : ENNReal := by
  classical
  exact if hσ : σ.IsHermitian then
    spectralRelEntropy ((3 : ℝ) ^ n) (projWeights n hσ) hσ.eigenvalues
  else ⊤

/-- Unconditional lower bound `D(P_n / 3^n ‖ σ) ≥ -log₂ w_*` over every separable
    density matrix `σ` across `A^n : B^n`. -/
theorem matrixRelEntropy_ge_neg_logb (n : ℕ) (σ : Matrix (CopyN n) (CopyN n) ℂ)
    (hsep : IsSeparableState n σ) :
    ENNReal.ofReal (-Real.logb 2 (maxProdOverlap n)) ≤ matrixRelEntropy n σ := by
  classical
  have hσ : σ.IsHermitian := separable_hermitian n σ hsep
  unfold matrixRelEntropy
  rw [dite_eq_left hσ]
  by_cases hsupp : HasSupport (projWeights n hσ) hσ.eigenvalues
  · have hj := spectralRelEntropy_ge_neg_logb (projWeights n hσ) hσ.eigenvalues
      ((3 : ℝ) ^ n) (by positivity) (projWeights_nonneg n hσ) (projWeights_sum n hσ)
    rw [projWeights_overlap n hσ] at hj
    have hw_pos : 0 < (Matrix.trace (P_n n * σ)).re := by
      rw [← projWeights_overlap n hσ]
      apply mul_pos (by positivity)
      have hex : ∃ j : CopyN n, 0 < projWeights n hσ j := by
        by_contra hall
        push_neg at hall
        have hz : ∑ j : CopyN n, projWeights n hσ j = 0 :=
          Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (projWeights_nonneg n hσ j)
        linarith [projWeights_sum n hσ]
      obtain ⟨j0, hj0⟩ := hex
      exact Finset.sum_pos'
        (fun j _ => by
          by_cases hj : 0 < projWeights n hσ j
          · exact (mul_pos hj (hsupp j hj)).le
          · have : projWeights n hσ j = 0 :=
              le_antisymm (not_lt.mp hj) (projWeights_nonneg n hσ j)
            simp [this])
        ⟨j0, Finset.mem_univ j0, mul_pos hj0 (hsupp j0 hj0)⟩
    have hw_le : (Matrix.trace (P_n n * σ)).re ≤ maxProdOverlap n :=
      separable_overlap_le_max n σ hsep
    have hlog : -Real.logb 2 (maxProdOverlap n) ≤
        -Real.logb 2 ((Matrix.trace (P_n n * σ)).re) :=
      neg_le_neg (Real.logb_le_logb_of_le (by norm_num) hw_pos hw_le)
    exact (ENNReal.ofReal_le_ofReal hlog).trans hj
  · unfold spectralRelEntropy
    rw [if_neg hsupp]
    exact le_top

/-- Five-line block-eigenvalue lemma: if a Hermitian matrix `τ` satisfies
    `τ * P_n n = (c : ℂ) • P_n n`, then every eigenvalue of `τ` with nonzero
    `P_n`-support weight equals `c`. -/
theorem eigenvalue_eq_of_mul_P_n (n : ℕ) {τ : Matrix (CopyN n) (CopyN n) ℂ}
    (hτ : τ.IsHermitian) (c : ℝ)
    (hblk : τ * P_n n = (c : ℂ) • P_n n)
    (j : CopyN n) (hj : 0 < projWeights n hτ j) :
    hτ.eigenvalues j = c := by
  let U : Matrix (CopyN n) (CopyN n) ℂ := hτ.eigenvectorUnitary
  let D : Matrix (CopyN n) (CopyN n) ℂ := Matrix.diagonal (fun k => (hτ.eigenvalues k : ℂ))
  have hdiag_mul : D * (Uᴴ * P_n n * U) = (c : ℂ) • (Uᴴ * P_n n * U) := by
    have h1 : Uᴴ * (τ * P_n n) * U = Uᴴ * ((c : ℂ) • P_n n) * U := by
      rw [hblk]
    have hL : Uᴴ * (τ * P_n n) * U = D * (Uᴴ * P_n n * U) := by
      calc Uᴴ * (τ * P_n n) * U
          = Uᴴ * ((U * D * Uᴴ) * P_n n) * U := by conv_lhs => rw [spectral_decomp hτ]
        _ = (Uᴴ * U) * D * (Uᴴ * P_n n * U) := by simp only [Matrix.mul_assoc]
        _ = D * (Uᴴ * P_n n * U) := by rw [unitary_conjTranspose_mul hτ, Matrix.one_mul]
    have hR : Uᴴ * ((c : ℂ) • P_n n) * U = (c : ℂ) • (Uᴴ * P_n n * U) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [← hL, ← hR, h1]
  have hentry := congrArg (fun M : Matrix (CopyN n) (CopyN n) ℂ => (M j j).re) hdiag_mul
  have hLHS : ((D * (Uᴴ * P_n n * U)) j j).re =
      hτ.eigenvalues j * ((Uᴴ * P_n n * U) j j).re := by
    simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hRHS : (((c : ℂ) • (Uᴴ * P_n n * U)) j j).re =
      c * ((Uᴴ * P_n n * U) j j).re := by
    simp only [Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hLHS, hRHS] at hentry
  have hpos : 0 < ((Uᴴ * P_n n * U) j j).re := by
    unfold projWeights at hj
    have hr : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    exact (div_pos_iff_of_pos_right hr).mp hj
  exact mul_right_cancel₀ (ne_of_gt hpos) hentry

/-- Exact matrix-level evaluation on the twirled optimal pure product state. -/
theorem matrixRelEntropy_twirled_eq (n : ℕ) (a b : PartyN n → ℂ)
    (ha : IsNormalizedVec a) (hb : IsNormalizedVec b)
    (hatt : (star (prodVec a b) ⬝ᵥ (P_n n *ᵥ prodVec a b)).re = maxProdOverlap n) :
    matrixRelEntropy n (twirlN n (pureState (prodVec a b))) =
      ENNReal.ofReal (-Real.logb 2 (maxProdOverlap n)) := by
  classical
  set σ0 : Matrix (CopyN n) (CopyN n) ℂ := pureState (prodVec a b)
  set τ : Matrix (CopyN n) (CopyN n) ℂ := twirlN n σ0
  have hτ : τ.IsHermitian :=
    twirlN_hermitian n σ0 (pureState_hermitian (prodVec a b)).eq
  have htr_real : Matrix.trace (P_n n * σ0) = ((maxProdOverlap n : ℝ) : ℂ) := by
    have htr : Matrix.trace (P_n n * σ0) = star (prodVec a b) ⬝ᵥ (P_n n *ᵥ prodVec a b) :=
      trace_mul_pureState (P_n n) (prodVec a b)
    have hconj : star (Matrix.trace (P_n n * σ0)) = Matrix.trace (P_n n * σ0) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, P_n_hermitian,
        (pureState_hermitian (prodVec a b)).eq, Matrix.trace_mul_comm]
    have him : (Matrix.trace (P_n n * σ0)).im = 0 := by
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    apply Complex.ext
    · rw [htr, hatt, Complex.ofReal_re]
    · rw [him, Complex.ofReal_im]
  have hblk : τ * P_n n = (((maxProdOverlap n / (3 : ℝ) ^ n : ℝ) : ℂ)) • P_n n := by
    dsimp only [τ]
    rw [twirlN_mul_P_n, htr_real]
    congr 1
    push_cast
    rfl
  unfold matrixRelEntropy
  rw [dite_eq_left hτ]
  exact spectralRelEntropy_twirled_eq (projWeights n hτ) hτ.eigenvalues
    ((3 : ℝ) ^ n) (maxProdOverlap n) (by positivity) (maxProdOverlap_pos n)
    (projWeights_nonneg n hτ) (projWeights_sum n hτ)
    (fun j hj => eigenvalue_eq_of_mul_P_n n hτ (maxProdOverlap n / (3 : ℝ) ^ n) hblk j hj)

/-- Main unconditional matrix-level E9 theorem: the minimum relative entropy
    `D(P_n / 3^n ‖ σ)` over all separable states `σ` across `A^n : B^n` is attained
    and equals `-log₂ (maxProdOverlap n)`. -/
theorem e9_matrixRelEntropy_isLeast (n : ℕ) :
    IsLeast (matrixRelEntropy n '' {σ | IsSeparableState n σ})
      (ENNReal.ofReal (-Real.logb 2 (maxProdOverlap n))) := by
  constructor
  · obtain ⟨a, b, ha, hb, hatt⟩ := (maxProdOverlap_greatest n).1
    have hpure : IsSeparableState n (pureState (prodVec a b)) :=
      ⟨1, fun _ => 1, fun _ => pureState (prodVec a b),
        fun _ => by norm_num, by simp, fun _ => ⟨a, b, ha, hb, rfl⟩, by simp⟩
    exact ⟨twirlN n (pureState (prodVec a b)), twirlN_preserves_separable n _ hpure,
      matrixRelEntropy_twirled_eq n a b ha hb hatt.symm⟩
  · rintro _ ⟨σ, hsep, rfl⟩
    exact matrixRelEntropy_ge_neg_logb n σ hsep

theorem e9_matrixRelEntropy_even (m : ℕ) :
    IsLeast (matrixRelEntropy (2 * m) '' {σ | IsSeparableState (2 * m) σ})
      (ENNReal.ofReal ((m : ℝ) * Real.logb 2 3)) := by
  rw [← e9_sep_relEntropy_even m]
  exact e9_matrixRelEntropy_isLeast (2 * m)

theorem e9_matrixRelEntropy_odd (m : ℕ) :
    IsLeast (matrixRelEntropy (2 * m + 1) '' {σ | IsSeparableState (2 * m + 1) σ})
      (ENNReal.ofReal ((m : ℝ) * Real.logb 2 3 + 1)) := by
  rw [← e9_sep_relEntropy_odd m]
  exact e9_matrixRelEntropy_isLeast (2 * m + 1)

theorem e9_matrixRelEntropy_limit :
    Tendsto (fun n : ℕ => -Real.logb 2 (maxProdOverlap n) / (n : ℝ))
      atTop (𝓝 (Real.logb 2 3 / 2)) :=
  e9_sep_relEntropy_limit

end QutritWernerHolevo.Entropy.MatrixBridge
