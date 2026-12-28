import QutritEntropyTensor

/-!
# Spectral relative entropy, compact product-vector maximization, and Choi equivalence for E9

Formalizes §3 and §4 of `LEAN-ENTROPY-BRIDGE.md`, closing the full unconditional
bridge from the finite twirl to the already-verified `QutritWernerHolevo.whOperatorMax`:
1. Exact entrywise Choi identity `P_n n p q = (2^n)⁻¹ * tensorGramKernel n (groupEquiv n p) (groupEquiv n q)`.
2. Compactness and attainment of the maximum normalized pure-product overlap
   `maxProdOverlap n` (`w_* > 0`), linearity upper bound over all separable states
   `IsSeparableState n σ`, and exact unconditional equality
   `maxProdOverlap n = whOperatorMax n`.
3. Extended-real (`ENNReal`) spectral relative entropy with support convention
   (`⊤` on support mismatch), scalar Jensen lower bound
   `ENNReal.ofReal (-Real.logb 2 w) ≤ spectralRelEntropy r a lam`,
   and exact evaluation on the twirled scalar support block.
4. Direct coupling to `QutritWernerHolevo.qutrit_werner_holevo_all_tensor_powers`
   yielding the exact finite-copy values `-Real.logb 2 (maxProdOverlap (2*m)) = m * log₂ 3`,
   `-Real.logb 2 (maxProdOverlap (2*m+1)) = m * log₂ 3 + 1`, and the regularized limit
   `Real.logb 2 3 / 2`.
-/

open scoped BigOperators Matrix
open Filter Topology

namespace QutritWernerHolevo.Entropy.Equiv

open QutritWernerHolevo.Entropy
open QutritWernerHolevo.Entropy.Tensor

/-! ### 1. Exact Choi kernel bridge between `P_n` and `tensorGramKernel` -/

theorem Pminus_eq_oneCopyKernel (p q : TwoQ) :
    Pminus p q = (2⁻¹ : ℂ) * (oneCopyKernel p.1 p.2 q.1 q.2 : ℂ) := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp only [Pminus, P2, swapMat, oneCopyKernel, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, Int.cast_sub, Int.cast_ite,
    Int.cast_one, Int.cast_zero]

theorem P_n_eq_tensorGramKernel (n : ℕ) (p q : CopyN n) :
    P_n n p q =
      ((2 : ℂ) ^ n)⁻¹ * tensorGramKernel n (groupEquiv n p) (groupEquiv n q) := by
  unfold P_n prodMat tensorGramKernel groupEquiv
  simp only [Equiv.coe_fn_mk, Pminus_eq_oneCopyKernel, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

theorem prodOverlap_eq_gram (n : ℕ) (a b : PartyN n → ℂ) :
    (star (prodVec a b) ⬝ᵥ (P_n n *ᵥ prodVec a b)).re =
      (star (qProduct n a b) ⬝ᵥ (tensorGramKernel n *ᵥ qProduct n a b)).re / (2 : ℝ) ^ n := by
  have hc : star (prodVec a b) ⬝ᵥ (P_n n *ᵥ prodVec a b) =
      ((2 : ℂ) ^ n)⁻¹ * (star (qProduct n a b) ⬝ᵥ (tensorGramKernel n *ᵥ qProduct n a b)) := by
    dsimp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    calc
      ∑ p : CopyN n, star (prodVec a b p) * ∑ q : CopyN n, P_n n p q * prodVec a b q
          = ∑ p : CopyN n, ∑ q : CopyN n,
              ((2 : ℂ) ^ n)⁻¹ * (star (qProduct n a b (groupEquiv n p)) *
                (tensorGramKernel n (groupEquiv n p) (groupEquiv n q) *
                  qProduct n a b (groupEquiv n q))) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q _
            rw [P_n_eq_tensorGramKernel]
            change star (qProduct n a b (groupEquiv n p)) *
                (((2 : ℂ) ^ n)⁻¹ * tensorGramKernel n (groupEquiv n p) (groupEquiv n q) *
                  qProduct n a b (groupEquiv n q)) = _
            ring
      _ = ∑ u : QWord n × QWord n, ∑ v : QWord n × QWord n,
              ((2 : ℂ) ^ n)⁻¹ * (star (qProduct n a b u) *
                (tensorGramKernel n u v * qProduct n a b v)) := by
            refine Fintype.sum_equiv (groupEquiv n) _ _ fun p => ?_
            exact Fintype.sum_equiv (groupEquiv n) _ _ fun _ => rfl
      _ = ((2 : ℂ) ^ n)⁻¹ * ∑ u : QWord n × QWord n,
              star (qProduct n a b u) * ∑ v : QWord n × QWord n,
                tensorGramKernel n u v * qProduct n a b v := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.mul_sum, Finset.mul_sum]
  rw [hc]
  have hinv : (((2 : ℂ) ^ n)⁻¹ : ℂ) = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by
    push_cast; rfl
  rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    div_eq_inv_mul]

theorem isNormalizedVec_iff_vecSq {α : Type*} [Fintype α] (v : α → ℂ) :
    IsNormalizedVec v ↔ vecSq v = 1 := by
  simp only [IsNormalizedVec, vecSq, Complex.normSq_eq_norm_sq]

/-! ### 2. Compact product-vector maximization and Choi equality `w_* = whOperatorMax` -/

noncomputable def prodOverlapValues (n : ℕ) : Set ℝ :=
  {r | ∃ a b : PartyN n → ℂ, IsNormalizedVec a ∧ IsNormalizedVec b ∧
    r = (star (prodVec a b) ⬝ᵥ (P_n n *ᵥ prodVec a b)).re}

theorem prodOverlapValues_eq_scaled_gram (n : ℕ) :
    prodOverlapValues n = (fun r : ℝ => r / (2 : ℝ) ^ n) '' gramValues n := by
  ext r
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨(star (qProduct n a b) ⬝ᵥ (tensorGramKernel n *ᵥ qProduct n a b)).re,
      ⟨a, b, (isNormalizedVec_iff_vecSq a).mp ha, (isNormalizedVec_iff_vecSq b).mp hb, rfl⟩,
      (prodOverlap_eq_gram n a b).symm⟩
  · rintro ⟨s, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    exact ⟨a, b, (isNormalizedVec_iff_vecSq a).mpr ha, (isNormalizedVec_iff_vecSq b).mpr hb,
      (prodOverlap_eq_gram n a b).symm⟩

theorem prodOverlapValues_compact (n : ℕ) : IsCompact (prodOverlapValues n) := by
  rw [prodOverlapValues_eq_scaled_gram]
  exact (gramValues_compact n).image (continuous_id.div_const _)

theorem prodOverlapValues_nonempty (n : ℕ) : (prodOverlapValues n).Nonempty := by
  rw [prodOverlapValues_eq_scaled_gram]
  exact (gramValues_nonempty n).image _

/-- Maximum overlap `w_*` of `P_n` with normalized pure product vectors across `A^n : B^n`. -/
noncomputable def maxProdOverlap (n : ℕ) : ℝ := sSup (prodOverlapValues n)

theorem maxProdOverlap_greatest (n : ℕ) :
    IsGreatest (prodOverlapValues n) (maxProdOverlap n) :=
  (prodOverlapValues_compact n).isGreatest_sSup (prodOverlapValues_nonempty n)

/-- Unconditional Choi contraction equality identifying `w_*` with the verified
    channel operator norm maximum `whOperatorMax n`. -/
theorem maxProdOverlap_eq_whOperatorMax (n : ℕ) :
    maxProdOverlap n = whOperatorMax n := by
  rw [whOperatorMax_eq, tSq_eq_gram]
  have hg := (gramValues_compact n).isGreatest_sSup (gramValues_nonempty n)
  have hp := maxProdOverlap_greatest n
  apply le_antisymm
  · obtain ⟨a, b, ha, hb, he⟩ := hp.1
    have hmem : (star (qProduct n a b) ⬝ᵥ (tensorGramKernel n *ᵥ qProduct n a b)).re ∈
        gramValues n :=
      ⟨a, b, (isNormalizedVec_iff_vecSq a).mp ha, (isNormalizedVec_iff_vecSq b).mp hb, rfl⟩
    rw [he, prodOverlap_eq_gram]
    exact div_le_div_of_nonneg_right (hg.2 hmem) (by positivity)
  · obtain ⟨a, b, ha, hb, he⟩ := hg.1
    have hmem : (star (prodVec a b) ⬝ᵥ (P_n n *ᵥ prodVec a b)).re ∈ prodOverlapValues n :=
      ⟨a, b, (isNormalizedVec_iff_vecSq a).mpr ha, (isNormalizedVec_iff_vecSq b).mpr hb, rfl⟩
    have hle := hp.2 hmem
    rwa [prodOverlap_eq_gram, ← he] at hle

theorem maxProdOverlap_pos (n : ℕ) : 0 < maxProdOverlap n := by
  rw [maxProdOverlap_eq_whOperatorMax, whOperatorMax_eq]
  have ht : 0 < tSq n := lt_of_lt_of_le zero_lt_one (tSq_positive n)
  exact div_pos ht (by positivity)

theorem trace_mul_pureState {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (v : α → ℂ) :
    Matrix.trace (M * pureState v) = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Linearity bound: every separable density matrix across `A^n : B^n` has
    `P_n`-overlap at most `maxProdOverlap n`. -/
theorem separable_overlap_le_max (n : ℕ) (σ : Matrix (CopyN n) (CopyN n) ℂ)
    (hsep : IsSeparableState n σ) :
    (Matrix.trace (P_n n * σ)).re ≤ maxProdOverlap n := by
  rcases hsep with ⟨k, w, ρs, hw_nonneg, hw_sum, hpure, rfl⟩
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  calc
    ∑ i : Fin k, (Matrix.trace (P_n n * ((w i : ℂ) • ρs i))).re
        = ∑ i : Fin k, w i * (Matrix.trace (P_n n * ρs i)).re := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    _ ≤ ∑ i : Fin k, w i * maxProdOverlap n := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hw_nonneg i)
          rcases hpure i with ⟨a, b, ha, hb, hρ⟩
          rw [hρ, trace_mul_pureState]
          exact (maxProdOverlap_greatest n).2 ⟨a, b, ha, hb, rfl⟩
    _ = maxProdOverlap n := by
          rw [← Finset.sum_mul, hw_sum, one_mul]

/-! ### 3. Extended-real spectral relative entropy with support convention -/

/-- Support containment condition: wherever the target weight `a j > 0`,
    the argument eigenvalue `lam j > 0`. -/
def HasSupport {ι : Type*} (a lam : ι → ℝ) : Prop :=
  ∀ j : ι, 0 < a j → 0 < lam j

/-- Spectral quantum relative entropy `D(ρ‖σ)` in `ENNReal` with the standard
    convention `D(ρ‖σ) = ⊤` when `supp(ρ) ⊄ supp(σ)`. -/
noncomputable def spectralRelEntropy {ι : Type*} [Fintype ι]
    (r : ℝ) (a lam : ι → ℝ) : ENNReal := by
  classical
  exact if HasSupport a lam then
    ENNReal.ofReal (-Real.logb 2 r - ∑ j : ι, a j * Real.logb 2 (lam j))
  else ⊤

/-- Extended-real lower bound `D(ρ‖σ) ≥ -log₂ w` (`LEAN-ENTROPY-BRIDGE.md` (2)),
    covering both support-contained and support-mismatch cases. -/
theorem spectralRelEntropy_ge_neg_logb {ι : Type*} [Fintype ι]
    (a lam : ι → ℝ) (r : ℝ) (hr : 0 < r)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_sum : ∑ j : ι, a j = 1) :
    ENNReal.ofReal (-Real.logb 2 (r * ∑ j : ι, a j * lam j)) ≤
      spectralRelEntropy r a lam := by
  classical
  unfold spectralRelEntropy
  by_cases hsupp : HasSupport a lam
  · rw [if_pos hsupp]
    exact ENNReal.ofReal_le_ofReal
      (scalar_jensen_rel_entropy a lam r hr ha_nonneg ha_sum hsupp)
  · rw [if_neg hsupp]
    exact le_top

/-- Exact evaluation on any state whose eigenvalue on the entire `P_n`-support
    equals the uniform scalar `w / r` (such as `T_n(σ_*)`). -/
theorem spectralRelEntropy_twirled_eq {ι : Type*} [Fintype ι]
    (a lam : ι → ℝ) (r w : ℝ) (hr : 0 < r) (hw : 0 < w)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_sum : ∑ j : ι, a j = 1)
    (hblock : ∀ j, 0 < a j → lam j = w / r) :
    spectralRelEntropy r a lam = ENNReal.ofReal (-Real.logb 2 w) := by
  classical
  unfold spectralRelEntropy
  have hsupp : HasSupport a lam := fun j hj => by
    rw [hblock j hj]
    exact div_pos hw hr
  rw [if_pos hsupp]
  congr 1
  have hsum_eq : ∑ j : ι, a j * Real.logb 2 (lam j) =
      ∑ j : ι, a j * Real.logb 2 (w / r) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 0 < a j
    · rw [hblock j hj]
    · have haz : a j = 0 := le_antisymm (not_lt.mp hj) (ha_nonneg j)
      simp [haz]
  rw [hsum_eq]
  exact scalar_rel_entropy_exact a r w hr hw ha_sum

/-! ### 4. Exact finite-copy values and regularized limit for `maxProdOverlap` -/

theorem e9_sep_relEntropy_even (m : ℕ) :
    -Real.logb 2 (maxProdOverlap (2 * m)) = (m : ℝ) * Real.logb 2 3 := by
  rw [maxProdOverlap_eq_whOperatorMax]
  exact e9_finite_copy_even m

theorem e9_sep_relEntropy_odd (m : ℕ) :
    -Real.logb 2 (maxProdOverlap (2 * m + 1)) = (m : ℝ) * Real.logb 2 3 + 1 := by
  rw [maxProdOverlap_eq_whOperatorMax]
  exact e9_finite_copy_odd m

theorem e9_sep_relEntropy_limit :
    Tendsto (fun n : ℕ => -Real.logb 2 (maxProdOverlap n) / (n : ℝ))
      atTop (𝓝 (Real.logb 2 3 / 2)) := by
  have h : (fun n : ℕ => -Real.logb 2 (maxProdOverlap n) / (n : ℝ)) =
      (fun n : ℕ => -Real.logb 2 (whOperatorMax n) / (n : ℝ)) := by
    funext n
    rw [maxProdOverlap_eq_whOperatorMax]
  rw [h]
  exact e9_regularized_limit

end QutritWernerHolevo.Entropy.Equiv
