import F19.OperatorWigner
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Operator-Level Fock Wigner Formula and Displaced Two-Level Superposition Sharp F19 Theorem

This module proves:
1. The exact operator-level Fock cross-term `wignerInner (fockState n) (fockState 0) α` (zero integrals).
2. The exact operator-level Fock Wigner function
   `wignerW (fockState n) (x, p) = (1/π) (-1)^n exp(-(x² + p²)) L_n(2(x² + p²))`
   via the Bargmann–Fock inner product `inner_eq_bargmann_integral`.
3. **Headline Operator-Level Theorem 2 (`F19.operator_displaced_twoLevel_sharp_f19`)**:
   For every `n ≥ 46`, every `c₀, cₙ ∈ ℂ` with `cₙ ≠ 0` and `‖c₀‖² + ‖cₙ‖² = 1`, and every
   displacement `α ∈ ℂ`, the normalized Hilbert-space state
   `D(α) (c₀|0⟩ + cₙ|n⟩) ∈ ℓ²(ℕ, ℂ)` satisfies the exact operator-level sharp F19 inequality
   with strictness.
-/

noncomputable section

open MeasureTheory Complex Real Filter Topology
open scoped InnerProductSpace BigOperators

namespace F19

/-! ### Section 1: Exact Operator-Level Fock Wigner Cross-Term and Laguerre Formula -/

lemma weylPhase_zero_right (α : ℂ) : weylPhase α 0 = 1 := by
  unfold weylPhase; simp

lemma weylPhase_self (α : ℂ) : weylPhase α α = 1 := by
  unfold weylPhase
  have h0 : α * starRingEnd ℂ α - starRingEnd ℂ α * α = 0 := by ring
  rw [h0, zero_div, Complex.exp_zero]

/-- Displaced parity applied to vacuum `|0⟩` yields the coherent state `|2α⟩`. -/
theorem wignerOp_fockState_zero (α : ℂ) :
    weylDisplacement α (parityOp ((weylDisplacement α).symm (fockState 0))) = coherentState (2 * α) := by
  rw [← coherentState_zero, weylDisplacement_symm, weylDisplacement_coherentState,
      weylPhase_zero_right, one_smul, add_zero, parityOp_coherentState, neg_neg,
      weylDisplacement_coherentState, weylPhase_self, one_smul, ← two_mul]

/-- Exact operator-level cross-term `⟨n | D(α) Π D(α)† | 0⟩ = exp(-2|α|²) (2α)^n / √(n!)`. -/
theorem wignerInner_fockState_zero (n : ℕ) (α : ℂ) :
    wignerInner (fockState n) (fockState 0) α =
      (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (2 * α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ) := by
  unfold wignerInner
  rw [wignerOp_fockState_zero, lp.inner_eq_tsum]
  have hterm : ∀ k : ℕ, ⟪(fockState n : ℕ → ℂ) k, (coherentState (2 * α) : ℕ → ℂ) k⟫_ℂ =
      if k = n then coherentCoeff (2 * α) n else 0 := by
    intro k
    by_cases hkn : k = n
    · subst hkn; simp [RCLike.inner_apply]
    · simp [hkn]
  simp_rw [hterm, tsum_ite_eq]
  unfold coherentCoeff
  have hnorm : -(‖2 * α‖ ^ 2 / 2) = -2 * ‖α‖ ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat, mul_pow]; ring
  rw [hnorm]

/-- Exact conjugate cross-term `⟨0 | D(α) Π D(α)† | n⟩ = exp(-2|α|²) (2 conj α)^n / √(n!)`. -/
theorem wignerInner_zero_fockState (n : ℕ) (α : ℂ) :
    wignerInner (fockState 0) (fockState n) α =
      (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (2 * starRingEnd ℂ α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ) := by
  have hconj : starRingEnd ℂ (wignerInner (fockState n) (fockState 0) α) =
      wignerInner (fockState 0) (fockState n) α := by
    unfold wignerInner
    rw [inner_conj_symm]
    have h1 : ⟪weylDisplacement α (parityOp ((weylDisplacement α).symm (fockState 0))), fockState n⟫_ℂ =
        ⟪parityOp ((weylDisplacement α).symm (fockState 0)), (weylDisplacement α).symm (fockState n)⟫_ℂ := by
      rw [← (weylDisplacement α).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
    have h2 : ⟪fockState 0, weylDisplacement α (parityOp ((weylDisplacement α).symm (fockState n)))⟫_ℂ =
        ⟪(weylDisplacement α).symm (fockState 0), parityOp ((weylDisplacement α).symm (fockState n))⟫_ℂ := by
      rw [← (weylDisplacement α).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
    rw [h1, h2, parityOp_selfAdjoint]
  rw [← hconj, wignerInner_fockState_zero]
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_ofNat]

/-- Auxiliary `ℓ²(ℕ, ℂ)` vector whose Bargmann function is `z ↦ z^k * exp(w * z)`. -/
def monomialExpCoeff (k : ℕ) (w : ℂ) (m : ℕ) : ℂ :=
  if k ≤ m then (Real.sqrt (Nat.factorial m) : ℂ) / (Nat.factorial (m - k) : ℂ) * w ^ (m - k) else 0

lemma monomialExpCoeff_memℓp (k : ℕ) (w : ℂ) : Memℓp (monomialExpCoeff k w) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_two]
  rw [← summable_nat_add_iff k]
  have hdom : Summable (fun j : ℕ => ((Nat.factorial k : ℝ) * 2 ^ k) * ((2 * ‖w‖ ^ 2) ^ j / (Nat.factorial j : ℝ))) :=
    (Real.summable_pow_div_factorial (2 * ‖w‖ ^ 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) hdom
  unfold monomialExpCoeff
  have hle : k ≤ j + k := Nat.le_add_left k j
  have hsub : j + k - k = j := Nat.add_sub_cancel j k
  simp only [hle, ↓reduceIte, hsub]
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_natCast, norm_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      ← pow_mul, mul_comm j 2, pow_mul]
  -- (j + k)! / (j!)² = k! * C(j + k, k) / j! ≤ k! * 2^(j + k) / j!
  have hfac_eq : (Nat.factorial (j + k) : ℝ) / ((Nat.factorial j : ℝ) ^ 2) =
      (Nat.factorial k : ℝ) * ((j + k).choose k : ℝ) / (Nat.factorial j : ℝ) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k j)
    rw [Nat.add_sub_cancel] at hch
    have hchR : ((j + k).choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial j : ℝ) =
        (Nat.factorial (j + k) : ℝ) := by exact_mod_cast hch
    have hj_ne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hj_ne]
    linarith [hchR]
  have hch_le : ((j + k).choose k : ℝ) ≤ 2 ^ (j + k) := by
    have hleN : (j + k).choose k ≤ 2 ^ (j + k) := by
      have hsum := Nat.sum_range_choose (j + k)
      have hmem : k ∈ Finset.range (j + k + 1) := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) (le_of_eq hsum)
    exact_mod_cast hleN
  rw [hfac_eq, mul_pow]
  have h1 : (Nat.factorial k : ℝ) * ((j + k).choose k : ℝ) / (Nat.factorial j : ℝ) * (‖w‖ ^ 2) ^ j ≤
      (Nat.factorial k : ℝ) * (2 ^ j * 2 ^ k) / (Nat.factorial j : ℝ) * (‖w‖ ^ 2) ^ j := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by simpa [pow_add] using hch_le) (Nat.cast_nonneg _)
  calc (Nat.factorial k : ℝ) * ((j + k).choose k : ℝ) / (Nat.factorial j : ℝ) * (‖w‖ ^ 2) ^ j
      ≤ (Nat.factorial k : ℝ) * (2 ^ j * 2 ^ k) / (Nat.factorial j : ℝ) * (‖w‖ ^ 2) ^ j := h1
    _ = (Nat.factorial k : ℝ) * 2 ^ k * (2 ^ j * (‖w‖ ^ 2) ^ j / (Nat.factorial j : ℝ)) := by ring

def monomialExpVec (k : ℕ) (w : ℂ) : FockSpace :=
  ⟨monomialExpCoeff k w, monomialExpCoeff_memℓp k w⟩

lemma bargmann_monomialExpVec (k : ℕ) (w z : ℂ) :
    bargmann (monomialExpVec k w) z = z ^ k * Complex.exp (w * z) := by
  unfold bargmann monomialExpVec
  have hshift : (∑' m : ℕ, monomialExpCoeff k w m * z ^ m / (Real.sqrt (Nat.factorial m) : ℂ)) =
      ∑' j : ℕ, monomialExpCoeff k w (j + k) * z ^ (j + k) / (Real.sqrt (Nat.factorial (j + k)) : ℂ) := by
    have hinj : Function.Injective (fun j : ℕ => j + k) := fun a b h => by dsimp only at h; omega
    rw [← tsum_subtype_eq_of_support_subset (s := Set.range (fun j : ℕ => j + k))]
    · rw [← (Equiv.ofInjective (fun j : ℕ => j + k) hinj).tsum_eq]; rfl
    · intro m hm
      simp only [Function.mem_support, ne_eq] at hm
      unfold monomialExpCoeff at hm
      by_cases hle : k ≤ m
      · exact ⟨m - k, by dsimp only; omega⟩
      · simp [hle] at hm
  change (∑' m : ℕ, monomialExpCoeff k w m * z ^ m / (Real.sqrt (Nat.factorial m) : ℂ)) = _
  rw [hshift]
  have hterm : ∀ j : ℕ,
      monomialExpCoeff k w (j + k) * z ^ (j + k) / (Real.sqrt (Nat.factorial (j + k)) : ℂ) =
      z ^ k * ((w * z) ^ j / (Nat.factorial j : ℂ)) := by
    intro j
    unfold monomialExpCoeff
    have hle : k ≤ j + k := Nat.le_add_left k j
    have hsub : j + k - k = j := Nat.add_sub_cancel j k
    simp only [hle, ↓reduceIte, hsub]
    have hsq_ne : (Real.sqrt (Nat.factorial (j + k)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    rw [pow_add, mul_pow]
    field_simp [hsq_ne]
  simp_rw [hterm]
  have hexp_sum : (∑' j : ℕ, (w * z) ^ j / (Nat.factorial j : ℂ)) = Complex.exp (w * z) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, hexp_sum]

/-- Key Bargmann Gaussian moment integral via `inner_eq_bargmann_integral`:
    `∬ gaussDensity(p) * (conj z)^n / √(n!) * z^k * exp(w * z) dp = √(n!)/(n-k)! * w^(n-k)` (`k ≤ n`). -/
lemma bargmann_monomial_exp_integral (n k : ℕ) (w : ℂ) :
    ∫ p : ℝ × ℝ, (gaussDensity p : ℂ) *
        (starRingEnd ℂ (bargmann (fockState n) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
          (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ k * Complex.exp (w * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))) =
      monomialExpCoeff k w n := by
  have hinner := inner_eq_bargmann_integral (fockState n) (monomialExpVec k w)
  simp_rw [bargmann_monomialExpVec] at hinner
  rw [← hinner, lp.inner_eq_tsum]
  have hterm : ∀ m : ℕ, ⟪(fockState n : ℕ → ℂ) m, (monomialExpVec k w : ℕ → ℂ) m⟫_ℂ =
      if m = n then monomialExpCoeff k w n else 0 := by
    intro m
    by_cases hmn : m = n
    · subst hmn; simp [RCLike.inner_apply, monomialExpVec]
    · simp [hmn]
  simp_rw [hterm, tsum_ite_eq]

/-- Finite polynomial-times-Gaussian expansion of each Fock matrix coefficient. -/
theorem wignerInner_fockState_expansion (m n : ℕ) (α : ℂ) :
    wignerInner (fockState m) (fockState n) α =
      ∑ k ∈ Finset.range (n + 1),
        ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) *
          ((n.choose k : ℂ) * (2 * starRingEnd ℂ α) ^ (n - k) * (-1 : ℂ) ^ k /
            (Real.sqrt (Nat.factorial n) : ℂ))) * monomialExpCoeff k (2 * α) m := by
  rw [wignerInner_eq_bargmann_integral]
  -- Expand bargmann (fockState n) (2 * conj α - z) via binomial theorem
  have hexpand : ∀ p : ℝ × ℝ,
      (gaussDensity p : ℂ) *
        (starRingEnd ℂ (bargmann (fockState m) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
          ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * Complex.exp (2 * α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
            bargmann (fockState n) (2 * starRingEnd ℂ α - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))) =
      ∑ k ∈ Finset.range (n + 1),
        ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * ((n.choose k : ℂ) * (2 * starRingEnd ℂ α) ^ (n - k) * (-1 : ℂ) ^ k / (Real.sqrt (Nat.factorial n) : ℂ))) *
        ((gaussDensity p : ℂ) *
          (starRingEnd ℂ (bargmann (fockState m) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
            (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ k * Complex.exp (2 * α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))))) := by
    intro p
    set z : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    rw [bargmann_fockState n (2 * starRingEnd ℂ α - z)]
    have hbin : (2 * starRingEnd ℂ α - z) ^ n =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (2 * starRingEnd ℂ α) ^ (n - k) * (-1 : ℂ) ^ k * z ^ k := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      apply Finset.sum_congr rfl
      intro k _
      rw [neg_eq_neg_one_mul z, mul_pow]
      ring
    rw [hbin, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hexpand]
  -- Each summand is integrable since bargmannIso (fockState n) and bargmannIso (monomialExpVec k (2α)) are in L²(gaussMeasure)!
  have hint_term : ∀ k : ℕ, Integrable (fun p : ℝ × ℝ =>
      (gaussDensity p : ℂ) *
        (starRingEnd ℂ (bargmann (fockState m) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
          (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ k * Complex.exp (2 * α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))))) volume := by
    intro k
    have hL2 := L2.integrable_inner (𝕜 := ℂ) (bargmannIso (fockState m)) (bargmannIso (monomialExpVec k (2 * α)))
    have hae : (fun p : ℝ × ℝ => ⟪(bargmannIso (fockState m) : ℝ × ℝ → ℂ) p, (bargmannIso (monomialExpVec k (2 * α)) : ℝ × ℝ → ℂ) p⟫_ℂ)
        =ᵐ[gaussMeasure]
        (fun p : ℝ × ℝ => starRingEnd ℂ (bargmann (fockState m) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
          (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ k * Complex.exp (2 * α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))) := by
      filter_upwards [bargmannIso_apply_ae (fockState m), bargmannIso_apply_ae (monomialExpVec k (2 * α))] with p h1 h2
      rw [h1, h2, bargmann_monomialExpVec, RCLike.inner_apply, mul_comm]
    have hgi : Integrable (fun p : ℝ × ℝ => starRingEnd ℂ (bargmann (fockState m) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ k * Complex.exp (2 * α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))) gaussMeasure :=
      hL2.congr hae
    unfold gaussMeasure at hgi
    have hgi' : Integrable (fun p : ℝ × ℝ =>
        starRingEnd ℂ (bargmann (fockState m) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
          (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ k * Complex.exp (2 * α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))))
        (volume.withDensity (fun p => ((gaussDensity p).toNNReal : ENNReal))) := by
      have heq : (fun p => ENNReal.ofReal (gaussDensity p)) = fun p => ((gaussDensity p).toNNReal : ENNReal) := rfl
      rwa [heq] at hgi
    rw [integrable_withDensity_iff_integrable_smul₀
      (gaussDensity_measurable.real_toNNReal.aemeasurable)] at hgi'
    refine hgi'.congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussDensity_nonneg p), Complex.real_smul]
  rw [MeasureTheory.integral_finsetSum _ (fun k _ => (hint_term k).const_mul _)]
  simp_rw [integral_const_mul, bargmann_monomial_exp_integral]

/-- Exact operator-level Fock diagonal Wigner expectation:
    `⟨n | D(α) Π D(α)† | n⟩ = exp(-2|α|²) * (-1)^n * L_n(4|α|²)`. -/
theorem wignerInner_fockState (n : ℕ) (α : ℂ) :
    wignerInner (fockState n) (fockState n) α =
      (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (-1 : ℂ) ^ n * (laguerre n (4 * ‖α‖ ^ 2) : ℂ) := by
  rw [wignerInner_fockState_expansion]
  have hsum_eval : (∑ k ∈ Finset.range (n + 1),
      ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * ((n.choose k : ℂ) * (2 * starRingEnd ℂ α) ^ (n - k) * (-1 : ℂ) ^ k / (Real.sqrt (Nat.factorial n) : ℂ))) *
        monomialExpCoeff k (2 * α) n) =
      (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (-1 : ℂ) ^ n *
        ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j * (n.choose j : ℂ) / (Nat.factorial j : ℂ) * (4 * ((‖α‖ ^ 2 : ℝ) : ℂ)) ^ j := by
    rw [Finset.mul_sum]
    -- Re-index j = n - k via Finset.sum_range_reflect
    rw [← Finset.sum_range_reflect (fun k =>
      (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * ((n.choose k : ℂ) * (2 * starRingEnd ℂ α) ^ (n - k) * (-1 : ℂ) ^ k / (Real.sqrt (Nat.factorial n) : ℂ)) *
        monomialExpCoeff k (2 * α) n) (n + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hidx : n + 1 - 1 - j = n - j := by omega
    have hsub : n - (n - j) = j := by omega
    rw [hidx]
    unfold monomialExpCoeff
    have hle' : n - j ≤ n := Nat.sub_le n j
    simp only [hle', ↓reduceIte, hsub]
    have hsq_ne : (Real.sqrt (Nat.factorial n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
    have hch : n.choose (n - j) = n.choose j := Nat.choose_symm hj_le
    have hnorm4 : (2 * starRingEnd ℂ α) * (2 * α) = 4 * ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      have hm : α * starRingEnd ℂ α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      linear_combination 4 * hm
    have hsign : (-1 : ℂ) ^ (n - j) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ j := by
      have h1 : (-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      have h2 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ℂ) ^ (n - j) = (-1 : ℂ) ^ (n - j) * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) := by rw [h2, mul_one]
        _ = ((-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ j := by ring
        _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ j := by rw [h1]
    rw [hch, hsign]
    have hpow4 : (2 * starRingEnd ℂ α) ^ j * (2 * α) ^ j = (4 * ((‖α‖ ^ 2 : ℝ) : ℂ)) ^ j := by
      rw [← mul_pow, hnorm4]
    calc (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) *
          ((n.choose j : ℂ) * (2 * starRingEnd ℂ α) ^ j * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ j) / (Real.sqrt (Nat.factorial n) : ℂ)) *
          ((Real.sqrt (Nat.factorial n) : ℂ) / (Nat.factorial j : ℂ) * (2 * α) ^ j)
        = (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (-1 : ℂ) ^ n *
          ((-1 : ℂ) ^ j * (n.choose j : ℂ) / (Nat.factorial j : ℂ) * ((2 * starRingEnd ℂ α) ^ j * (2 * α) ^ j)) *
          ((Real.sqrt (Nat.factorial n) : ℂ) / (Real.sqrt (Nat.factorial n) : ℂ)) := by ring
      _ = (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (-1 : ℂ) ^ n *
          ((-1 : ℂ) ^ j * (n.choose j : ℂ) / (Nat.factorial j : ℂ) * (4 * ((‖α‖ ^ 2 : ℝ) : ℂ)) ^ j) := by
          rw [hpow4, div_self hsq_ne, mul_one]
  rw [hsum_eval]
  congr 1
  unfold laguerre
  push_cast
  rfl

/-- Exact operator-level Fock Wigner function on `ℝ²` (`ℏ = 1`):
    `W_{|n⟩}(x, p) = (1/π) (-1)^n exp(-(x² + p²)) L_n(2(x² + p²))`. -/
theorem wignerW_fockState (n : ℕ) (q : ℝ × ℝ) :
    wignerW (fockState n) q =
      (1 / Real.pi) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) * (-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2)) := by
  unfold wignerW
  rw [wignerInner_fockState, norm_sq_phaseToComplex]
  have h1 : -2 * ((q.1 ^ 2 + q.2 ^ 2) / 2) = -(q.1 ^ 2 + q.2 ^ 2) := by ring
  have h2 : 4 * ((q.1 ^ 2 + q.2 ^ 2) / 2) = 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
  rw [h1, h2]
  have hcast : (Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) : ℂ) * (-1 : ℂ) ^ n * (laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2)) : ℂ) =
      ((Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) * (-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  ring

/-- Helper: for any continuous `2π`-periodic function `f`, `n ≥ 1`, and phase `φ₀`,
    `∫ θ in 0..2π, f (n * θ + φ₀) = ∫ θ in 0..2π, f θ`. -/
lemma intervalIntegral_periodic_mul_add {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hcont : Continuous f) {n : ℕ} (hn : 1 ≤ n) (φ₀ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((n : ℝ) * θ + φ₀) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomp : ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((n : ℝ) * θ + φ₀) =
      ((n : ℝ)⁻¹) * ∫ u in φ₀..((n : ℝ) * (2 * Real.pi) + φ₀), f u := by
    rw [intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_of_le (by linarith [mul_pos hn_pos Real.two_pi_pos])]
    have hderiv : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        HasDerivWithinAt (fun t : ℝ => (n : ℝ) * t + φ₀) (n : ℝ) (Set.Ioc 0 (2 * Real.pi)) θ := by
      intro θ _
      simpa using (((hasDerivAt_id θ).const_mul (n : ℝ)).add_const φ₀).hasDerivWithinAt
    have hinj : Set.InjOn (fun t : ℝ => (n : ℝ) * t + φ₀) (Set.Ioc 0 (2 * Real.pi)) := by
      intro a _ b _ h; exact mul_left_cancel₀ hn_pos.ne' (add_right_cancel h)
    have himg : (fun t : ℝ => (n : ℝ) * t + φ₀) '' Set.Ioc (0 : ℝ) (2 * Real.pi) =
        Set.Ioc φ₀ ((n : ℝ) * (2 * Real.pi) + φ₀) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨hu1, hu2⟩
        refine ⟨(u - φ₀) / (n : ℝ), ⟨div_pos (by linarith) hn_pos, ?_⟩, ?_⟩
        · rw [div_le_iff₀ hn_pos]; linarith
        · field_simp [hn_pos.ne']; ring
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hderiv hinj f
    rw [himg] at hchg
    rw [hchg]
    have hsmul : ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), |(n : ℝ)| • f ((n : ℝ) * θ + φ₀) =
        (n : ℝ) * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f ((n : ℝ) * θ + φ₀) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
      rw [smul_eq_mul, abs_of_pos hn_pos]
    rw [hsmul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hper_mul : ∫ u in φ₀..((n : ℝ) * (2 * Real.pi) + φ₀), f u =
      (n : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
    have hnat : ∀ m : ℕ, ∫ u in φ₀..((m : ℝ) * (2 * Real.pi) + φ₀), f u =
        (m : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have hstep := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable φ₀ ((k : ℝ) * (2 * Real.pi) + φ₀))
          (hcont.intervalIntegrable ((k : ℝ) * (2 * Real.pi) + φ₀) (((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + φ₀))
        rw [← hstep, ih]
        have htail : ∫ u in ((k : ℝ) * (2 * Real.pi) + φ₀)..(((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + φ₀), f u =
            ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
          have h := hf.intervalIntegral_add_eq ((k : ℝ) * (2 * Real.pi) + φ₀) 0
          rw [zero_add, show (k : ℝ) * (2 * Real.pi) + φ₀ + 2 * Real.pi =
            ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + φ₀ by push_cast; ring] at h
          exact h
        rw [htail]; push_cast; ring
    exact hnat n
  rw [hper_mul] at hcomp
  rw [hcomp]
  field_simp [hn_pos.ne']

/-! ### Section 2: Operator-Level Sharp F19 for Displaced Two-Level Superpositions (`n ≥ 46`) -/

lemma twoLevel_norm_sq {n : ℕ} (hn : 1 ≤ n) (c₀ cₙ : ℂ) :
    ‖c₀ • fockState 0 + cₙ • fockState n‖ ^ 2 = ‖c₀‖ ^ 2 + ‖cₙ‖ ^ 2 := by
  have horth : ⟪c₀ • fockState 0, cₙ • fockState n⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, fockState_inner, if_neg (by omega : 0 ≠ n), mul_zero, mul_zero]
  rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero,
      norm_smul, norm_smul, fockState_norm, fockState_norm, mul_one, mul_one]

/-- Exact polar-coordinate Wigner function of `c₀|0⟩ + cₙ|n⟩`. -/
lemma wignerW_twoLevel_polar (n : ℕ) (c₀ cₙ : ℂ) (ρ θ : ℝ) (hρ : 0 < ρ) :
    wignerW (c₀ • fockState 0 + cₙ • fockState n) (ρ * Real.cos θ, ρ * Real.sin θ) =
      (1 / Real.pi) * Real.exp (-(ρ ^ 2)) *
        (‖c₀‖ ^ 2 + ‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2)) +
          2 * ‖c₀‖ * ‖cₙ‖ * X_n n (ρ ^ 2) * Real.cos ((n : ℝ) * θ + Complex.arg (starRingEnd ℂ cₙ * c₀))) := by
  unfold wignerW
  set α : ℂ := phaseToComplex (ρ * Real.cos θ, ρ * Real.sin θ)
  have hnorm_sq : ‖α‖ ^ 2 = ρ ^ 2 / 2 := by
    rw [norm_sq_phaseToComplex]
    have hcs : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ; nlinarith [sq_nonneg ρ]
    rw [hcs]
  have h2α : 2 * α = ((Real.sqrt 2 * ρ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold α phaseToComplex
    rw [Complex.exp_mul_I]
    have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]; ring
    · simp only [Complex.mul_im, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero, zero_mul, add_zero, mul_one, zero_add]
      field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]; ring
  -- Expand bilinear form ⟨c₀|0⟩ + cₙ|n⟩, T(c₀|0⟩ + cₙ|n⟩)⟩
  have hbilin : wignerInner (c₀ • fockState 0 + cₙ • fockState n) (c₀ • fockState 0 + cₙ • fockState n) α =
      starRingEnd ℂ c₀ * (c₀ * wignerInner (fockState 0) (fockState 0) α) +
      starRingEnd ℂ c₀ * (cₙ * wignerInner (fockState 0) (fockState n) α) +
      (starRingEnd ℂ cₙ * (c₀ * wignerInner (fockState n) (fockState 0) α) +
       starRingEnd ℂ cₙ * (cₙ * wignerInner (fockState n) (fockState n) α)) := by
    unfold wignerInner
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]; ring
  change (1 / Real.pi) * (wignerInner (c₀ • fockState 0 + cₙ • fockState n) (c₀ • fockState 0 + cₙ • fockState n) α).re = _
  rw [hbilin]
  rw [wignerInner_fockState 0 α, wignerInner_fockState n α,
      wignerInner_zero_fockState n α, wignerInner_fockState_zero n α]
  have hlag0 : laguerre 0 (4 * ‖α‖ ^ 2) = 1 := by unfold laguerre; simp
  rw [hlag0, pow_zero, mul_one, Complex.ofReal_one, mul_one]
  -- Combine conjugate cross terms: z + conj z = 2 Re(z)
  have hconj_cross : starRingEnd ℂ c₀ * (cₙ * ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (2 * starRingEnd ℂ α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ))) =
      starRingEnd ℂ (starRingEnd ℂ cₙ * (c₀ * ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (2 * α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)))) := by
    simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal, starRingEnd_self_apply, map_ofNat]
    ring
  have hnorm0 : starRingEnd ℂ c₀ * c₀ = ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnormn : starRingEnd ℂ cₙ * cₙ = ((‖cₙ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hcross_re : (starRingEnd ℂ cₙ * (c₀ * ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (2 * α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)))).re =
      Real.exp (-(ρ ^ 2)) * (‖c₀‖ * ‖cₙ‖ * X_n n (ρ ^ 2) *
        Real.cos ((n : ℝ) * θ + Complex.arg (starRingEnd ℂ cₙ * c₀))) := by
    have hexp_eq : -2 * ‖α‖ ^ 2 = -(ρ ^ 2) := by rw [hnorm_sq]; ring
    rw [hexp_eq, h2α, mul_pow, ← Complex.exp_nat_mul]
    have hXn : (Real.sqrt 2 * ρ) ^ n / Real.sqrt (Nat.factorial n) = X_n n (ρ ^ 2) := by
      unfold X_n
      congr 1
      have hsq : Real.sqrt 2 * ρ = Real.sqrt (2 * ρ ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hρ.le]
      rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hpolar_c : starRingEnd ℂ cₙ * c₀ =
        ((‖c₀‖ * ‖cₙ‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg (starRingEnd ℂ cₙ * c₀) : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (starRingEnd ℂ cₙ * c₀)
      rw [norm_mul, RCLike.norm_conj, mul_comm ‖cₙ‖ ‖c₀‖] at h
      exact h.symm
    have hrew : starRingEnd ℂ cₙ * (c₀ * ((Real.exp (-(ρ ^ 2)) : ℂ) *
          (((Real.sqrt 2 * ρ : ℝ) : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) /
          (Real.sqrt (Nat.factorial n) : ℂ))) =
        ((Real.exp (-(ρ ^ 2)) * (‖c₀‖ * ‖cₙ‖ * X_n n (ρ ^ 2)) : ℝ) : ℂ) *
          Complex.exp ((((n : ℝ) * θ + Complex.arg (starRingEnd ℂ cₙ * c₀) : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← mul_assoc (starRingEnd ℂ cₙ) c₀, hpolar_c]
      rw [← hXn]
      rw [show (((n : ℝ) * θ + Complex.arg (starRingEnd ℂ cₙ * c₀) : ℝ) : ℂ) * Complex.I =
          (n : ℂ) * ((θ : ℂ) * Complex.I) + (Complex.arg (starRingEnd ℂ cₙ * c₀) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add]
      push_cast; ring
    rw [hrew, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    ring
  rw [hconj_cross]
  simp only [Complex.add_re, Complex.conj_re]
  rw [hcross_re]
  have h1 : (starRingEnd ℂ c₀ * (c₀ * (Real.exp (-2 * ‖α‖ ^ 2) : ℂ))).re =
      Real.exp (-(ρ ^ 2)) * ‖c₀‖ ^ 2 := by
    rw [← mul_assoc, hnorm0, show -2 * ‖α‖ ^ 2 = -(ρ ^ 2) by rw [hnorm_sq]; ring,
        ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have h2 : (starRingEnd ℂ cₙ * (cₙ * ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (-1 : ℂ) ^ n * (laguerre n (4 * ‖α‖ ^ 2) : ℂ)))).re =
      Real.exp (-(ρ ^ 2)) * (‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2))) := by
    rw [← mul_assoc, hnormn, show -2 * ‖α‖ ^ 2 = -(ρ ^ 2) by rw [hnorm_sq]; ring,
        show 4 * ‖α‖ ^ 2 = 2 * ρ ^ 2 by rw [hnorm_sq]; ring]
    have hcast : ((‖cₙ‖ ^ 2 : ℝ) : ℂ) * ((Real.exp (-(ρ ^ 2)) : ℂ) * (-1 : ℂ) ^ n * (laguerre n (2 * ρ ^ 2) : ℂ)) =
        ((Real.exp (-(ρ ^ 2)) * (‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2))) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [h1, h2]
  ring

/-- Exact operator-to-planar Wigner `L¹` identity for `c₀|0⟩ + cₙ|n⟩` (`n ≥ 1`, `cₙ ≠ 0`). -/
theorem wignerL1Norm_twoLevel_eq {n : ℕ} (hn : 1 ≤ n) {c₀ cₙ : ℂ} (hcₙ : cₙ ≠ 0) :
    wignerL1Norm (c₀ • fockState 0 + cₙ • fockState n) =
      ‖cₙ‖ ^ 2 * twoLevelWigner (‖c₀‖ / ‖cₙ‖) n (fun u => (-1 : ℝ) ^ n * laguerre n (2 * u)) := by
  unfold wignerL1Norm twoLevelWigner
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  set s : ℝ := ‖c₀‖ / ‖cₙ‖
  set φ₀ : ℝ := Complex.arg (starRingEnd ℂ cₙ * c₀)
  have hcn_pos : 0 < ‖cₙ‖ := norm_pos_iff.mpr hcₙ
  have hcn_ne : ‖cₙ‖ ≠ 0 := hcn_pos.ne'
  have hpol_eq : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • |wignerW (c₀ • fockState 0 + cₙ • fockState n) (polarCoord.symm p)| =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (‖cₙ‖ ^ 2 / Real.pi) * (p.1 * Real.exp (-(p.1 ^ 2)) *
          |s ^ 2 + (-1 : ℝ) ^ n * laguerre n (2 * p.1 ^ 2) +
            2 * s * X_n n (p.1 ^ 2) * Real.cos ((n : ℝ) * p.2 + φ₀)|) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun ⟨ρ, θ⟩ hp => ?_)
    have hρ : 0 < ρ := hp.1
    simp only [polarCoord_symm_apply, smul_eq_mul]
    rw [wignerW_twoLevel_polar n c₀ cₙ ρ θ hρ]
    have hfac : ‖c₀‖ ^ 2 + ‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2)) +
        2 * ‖c₀‖ * ‖cₙ‖ * X_n n (ρ ^ 2) * Real.cos ((n : ℝ) * θ + φ₀) =
        ‖cₙ‖ ^ 2 * (s ^ 2 + (-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2) +
          2 * s * X_n n (ρ ^ 2) * Real.cos ((n : ℝ) * θ + φ₀)) := by
      dsimp only [s]; field_simp [hcn_ne]
    rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi),
        abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hcn_pos)]
    ring
  rw [hpol_eq, Measure.volume_eq_prod]
  -- Fubini on Ioi 0 × Ioo (-π) π
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ =>
      (‖cₙ‖ ^ 2 / Real.pi) * (p.1 * Real.exp (-(p.1 ^ 2)) *
        |s ^ 2 + (-1 : ℝ) ^ n * laguerre n (2 * p.1 ^ 2) +
          2 * s * X_n n (p.1 ^ 2) * Real.cos ((n : ℝ) * p.2 + φ₀)|))
      (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    -- Dominate by C * ρ * exp(-ρ²) * (s² + |L_n(2ρ²)| + 2 s X_n(ρ²)) * 1
    have hdom_rad : IntegrableOn (fun ρ : ℝ =>
        (‖cₙ‖ ^ 2 / Real.pi) * (ρ * Real.exp (-(ρ ^ 2)) *
          (s ^ 2 + |(-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2)| + 2 * s * X_n n (ρ ^ 2))))
        (Set.Ioi 0) volume := by
      -- Pull back from u = ρ² where ∫ exp(-u) (s² + |L_n(2u)| + 2 s X_n(u)) du < ∞
      have h1 : IntegrableOn (fun ρ : ℝ => ρ * Real.exp (-(ρ ^ 2))) (Set.Ioi 0) volume := by
        simpa using integrableOn_pow_mul_exp_neg_sq 1
      have h2 : IntegrableOn (fun ρ : ℝ => ρ * Real.exp (-(ρ ^ 2)) * |laguerre n (2 * ρ ^ 2)|) (Set.Ioi 0) volume := by
        -- |laguerre n (2ρ²)| is a polynomial in ρ² bounded by sum of powers
        unfold laguerre
        have hsum : IntegrableOn (fun ρ : ℝ => ∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) * (ρ ^ (2 * j + 1) * Real.exp (-(ρ ^ 2)))) (Set.Ioi 0) volume :=
          integrable_finsetSum _ (fun j _ => (integrableOn_pow_mul_exp_neg_sq (2 * j + 1)).const_mul _)
        have hcont : Continuous (fun ρ : ℝ => ρ * Real.exp (-(ρ ^ 2)) *
            |∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * (2 * ρ ^ 2) ^ j|) := by
          refine (continuous_id.mul (Real.continuous_exp.comp (continuous_pow 2).neg)).mul ?_
          exact (continuous_finsetSum _ (fun j _ => continuous_const.mul ((continuous_const.mul (continuous_pow 2)).pow j))).abs
        refine hsum.mono' hcont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
        have hρ' : 0 < ρ := hρ
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hρ'.le (Real.exp_nonneg _)) (abs_nonneg _))]
        have htri := Finset.abs_sum_le_sum_abs (fun j => (-1 : ℝ) ^ j * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * (2 * ρ ^ 2) ^ j) (Finset.range (n + 1))
        calc ρ * Real.exp (-(ρ ^ 2)) * |∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * (2 * ρ ^ 2) ^ j|
            ≤ ρ * Real.exp (-(ρ ^ 2)) * ∑ j ∈ Finset.range (n + 1), |(-1 : ℝ) ^ j * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * (2 * ρ ^ 2) ^ j| :=
              mul_le_mul_of_nonneg_left htri (mul_nonneg hρ'.le (Real.exp_nonneg _))
          _ = ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) * (ρ ^ (2 * j + 1) * Real.exp (-(ρ ^ 2))) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
              rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
                  abs_of_nonneg (by positivity), mul_pow, ← pow_mul, mul_comm 2 j, pow_succ]
              ring
      have h3 : IntegrableOn (fun ρ : ℝ => ρ * Real.exp (-(ρ ^ 2)) * X_n n (ρ ^ 2)) (Set.Ioi 0) volume := by
        have heq : Set.EqOn (fun ρ : ℝ => ρ * Real.exp (-(ρ ^ 2)) * X_n n (ρ ^ 2))
            (fun ρ : ℝ => ((Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n)) * (ρ ^ (n + 1) * Real.exp (-(ρ ^ 2)))) (Set.Ioi 0) := by
          intro ρ hρ
          unfold X_n
          have hρ' : 0 < ρ := hρ
          have hsq : (2 * ρ ^ 2) ^ ((n : ℝ) / 2) = (Real.sqrt 2) ^ n * ρ ^ n := by
            have h1 : 2 * ρ ^ 2 = (Real.sqrt 2 * ρ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
            rw [h1, ← Real.rpow_natCast (Real.sqrt 2 * ρ) 2, ← Real.rpow_mul (by positivity),
                show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow]
          dsimp only
          rw [hsq, pow_succ]; ring
        exact IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_neg_sq (n + 1)).const_mul _) heq.symm measurableSet_Ioi
      have hall : IntegrableOn (fun ρ : ℝ =>
          (‖cₙ‖ ^ 2 / Real.pi) * (s ^ 2 * (ρ * Real.exp (-(ρ ^ 2))) +
            ρ * Real.exp (-(ρ ^ 2)) * |laguerre n (2 * ρ ^ 2)| +
            (2 * s) * (ρ * Real.exp (-(ρ ^ 2)) * X_n n (ρ ^ 2)))) (Set.Ioi 0) volume :=
        (((h1.const_mul _).add h2).add (h3.const_mul _)).const_mul _
      refine hall.congr_fun (fun ρ _ => ?_) measurableSet_Ioi
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; ring
    have hdom : IntegrableOn (fun p : ℝ × ℝ =>
        ((‖cₙ‖ ^ 2 / Real.pi) * (p.1 * Real.exp (-(p.1 ^ 2)) *
          (s ^ 2 + |(-1 : ℝ) ^ n * laguerre n (2 * p.1 ^ 2)| + 2 * s * X_n n (p.1 ^ 2)))) * (1 : ℝ))
        (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
      by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact hdom_rad.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        (‖cₙ‖ ^ 2 / Real.pi) * (p.1 * Real.exp (-(p.1 ^ 2)) *
          |s ^ 2 + (-1 : ℝ) ^ n * laguerre n (2 * p.1 ^ 2) +
            2 * s * X_n n (p.1 ^ 2) * Real.cos ((n : ℝ) * p.2 + φ₀)|))
        (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      refine Continuous.continuousOn ?_
      refine continuous_const.mul ((continuous_fst.mul (Real.continuous_exp.comp (continuous_fst.pow 2).neg)).mul ?_)
      refine Continuous.abs ?_
      have hlag_cont : Continuous (fun p : ℝ × ℝ => (-1 : ℝ) ^ n * laguerre n (2 * p.1 ^ 2)) := by
        unfold laguerre
        exact continuous_const.mul (continuous_finsetSum _ (fun j _ =>
          continuous_const.mul ((continuous_const.mul (continuous_fst.pow 2)).pow j)))
      have hX_cont : Continuous (fun p : ℝ × ℝ => X_n n (p.1 ^ 2)) := by
        unfold X_n
        exact (Continuous.rpow_const (continuous_const.mul (continuous_fst.pow 2))
          (fun _ => Or.inr (by positivity))).div_const _
      exact (continuous_const.add hlag_cont).add
        ((continuous_const.mul hX_cont).mul (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).add continuous_const)))
    refine hdom.mono' (hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with ⟨ρ, θ⟩ hp
    have hρ : 0 < ρ := hp.1
    rw [Real.norm_of_nonneg (by positivity), mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hXnn : 0 ≤ X_n n (ρ ^ 2) := by unfold X_n; positivity
    have hcos : |Real.cos ((n : ℝ) * θ + φ₀)| ≤ 1 := Real.abs_cos_le_one _
    calc |s ^ 2 + (-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2) + 2 * s * X_n n (ρ ^ 2) * Real.cos ((n : ℝ) * θ + φ₀)|
        ≤ |s ^ 2 + (-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2)| + |2 * s * X_n n (ρ ^ 2) * Real.cos ((n : ℝ) * θ + φ₀)| :=
          abs_add_le _ _
      _ ≤ (|s ^ 2| + |(-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2)|) + (2 * s * X_n n (ρ ^ 2) * 1) := by
          apply add_le_add (abs_add_le _ _)
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s * X_n n (ρ ^ 2))]
          exact mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = s ^ 2 + |(-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2)| + 2 * s * X_n n (ρ ^ 2) := by
          rw [abs_of_nonneg (sq_nonneg s), mul_one]
  rw [MeasureTheory.setIntegral_prod _ hint_prod]
  -- Evaluate the inner angular integral via periodicity and intervalIntegral_periodic_mul_add
  have hinner : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (‖cₙ‖ ^ 2 / Real.pi) * (ρ * Real.exp (-(ρ ^ 2)) *
          |s ^ 2 + (-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2) +
            2 * s * X_n n (ρ ^ 2) * Real.cos ((n : ℝ) * θ + φ₀)|)) =
      ‖cₙ‖ ^ 2 * (2 * ρ * (Real.exp (-(ρ ^ 2)) *
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          |s ^ 2 + (-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2) + 2 * s * X_n n (ρ ^ 2) * Real.cos φ|))) := by
    intro ρ _
    rw [integral_const_mul, integral_const_mul,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    set g : ℝ → ℝ := fun φ => |s ^ 2 + (-1 : ℝ) ^ n * laguerre n (2 * ρ ^ 2) + 2 * s * X_n n (ρ ^ 2) * Real.cos φ|
    have hg_per : Function.Periodic g (2 * Real.pi) := fun φ => by simp [g, Real.cos_add_two_pi]
    have hg_cont : Continuous g :=
      ((continuous_const.add (continuous_const.mul Real.continuous_cos))).abs
    have hshift_per : Function.Periodic (fun θ => g ((n : ℝ) * θ + φ₀)) (2 * Real.pi) := by
      intro θ
      change g ((n : ℝ) * (θ + 2 * Real.pi) + φ₀) = g ((n : ℝ) * θ + φ₀)
      rw [show (n : ℝ) * (θ + 2 * Real.pi) + φ₀ = ((n : ℝ) * θ + φ₀) + (n : ℝ) * (2 * Real.pi) by ring]
      exact hg_per.nat_mul n _
    have hshift_eq : ∫ θ in (-Real.pi)..Real.pi, g ((n : ℝ) * θ + φ₀) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((n : ℝ) * θ + φ₀) := by
      have h := hshift_per.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
      exact h
    change (‖cₙ‖ ^ 2 / Real.pi) * (ρ * Real.exp (-(ρ ^ 2)) * ∫ θ in (-Real.pi)..Real.pi, g ((n : ℝ) * θ + φ₀)) = _
    rw [hshift_eq, intervalIntegral_periodic_mul_add hg_per hg_cont hn φ₀]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  congr 1
  -- Substitution u = ρ² on (0, ∞)
  have hderiv : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * ρ) (Set.Ioi 0) ρ := by
    intro ρ _
    have hd := (hasDerivAt_pow 2 ρ).hasDerivWithinAt (s := Set.Ioi 0)
    rwa [show (2 : ℕ) * ρ ^ (2 - 1) = 2 * ρ by norm_num] at hd
  have hinj : Set.InjOn (fun t : ℝ => t ^ 2) (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha' : 0 < a := ha; have hb' : 0 < b := hb; nlinarith
  have himg : (fun t : ℝ => t ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, h⟩ => by subst h; positivity, fun hu => ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => Real.exp (-u) * ((2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + (-1 : ℝ) ^ n * laguerre n (2 * u) + 2 * s * X_n n u * Real.cos φ|))
  rw [himg] at hchg
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
  have hρ' : 0 < ρ := hρ
  rw [smul_eq_mul, abs_of_pos (by linarith : 0 < 2 * ρ)]

/-- Exact operator-to-planar Bargmann Husimi identity for `c₀|0⟩ + cₙ|n⟩` (`n ≥ 1`, `cₙ ≠ 0`). -/
theorem bargmannHusimi_twoLevel_eq {n : ℕ} (hn : 1 ≤ n) {c₀ cₙ : ℂ} (hcₙ : cₙ ≠ 0) :
    bargmannHusimi (c₀ • fockState 0 + cₙ • fockState n) =
      ‖cₙ‖ * twoLevelHusimi (‖c₀‖ / ‖cₙ‖) n := by
  unfold bargmannHusimi twoLevelHusimi
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  set s : ℝ := ‖c₀‖ / ‖cₙ‖
  set φ₁ : ℝ := Complex.arg (starRingEnd ℂ c₀ * cₙ)
  have hcn_pos : 0 < ‖cₙ‖ := norm_pos_iff.mpr hcₙ
  have hcn_ne : ‖cₙ‖ ≠ 0 := hcn_pos.ne'
  have hpol_eq : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (‖bargmann (c₀ • fockState 0 + cₙ • fockState n)
        (((polarCoord.symm p).1 : ℂ) + ((polarCoord.symm p).2 : ℂ) * Complex.I)‖ *
        Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ‖cₙ‖ * (p.1 * Real.exp (-(p.1 ^ 2 / 2)) *
          Real.sqrt (s ^ 2 + 2 * s * X_n n (p.1 ^ 2 / 2) * Real.cos ((n : ℝ) * p.2 + φ₁) +
            (X_n n (p.1 ^ 2 / 2)) ^ 2)) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun ⟨ρ, θ⟩ hp => ?_)
    have hρ : 0 < ρ := hp.1
    simp only [polarCoord_symm_apply, smul_eq_mul]
    rw [bargmann_add, bargmann_smul, bargmann_smul, bargmann_fockState, bargmann_fockState]
    have hcs : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ; nlinarith [sq_nonneg ρ]
    rw [hcs, pow_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one, mul_one]
    have hz : ((ρ * Real.cos θ : ℝ) : ℂ) + ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I =
        (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, mul_add]; push_cast; ring
    have hXn : ρ ^ n / Real.sqrt (Nat.factorial n) = X_n n (ρ ^ 2 / 2) := by
      unfold X_n
      congr 1
      rw [show 2 * (ρ ^ 2 / 2) = ρ ^ 2 by ring, ← Real.rpow_natCast ρ n,
          ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]
      congr 1; push_cast; ring
    have hnorm_sq : ‖c₀ + cₙ * (((ρ * Real.cos θ : ℝ) : ℂ) + ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ n /
        (Real.sqrt (Nat.factorial n) : ℂ)‖ ^ 2 =
        ‖cₙ‖ ^ 2 * (s ^ 2 + 2 * s * X_n n (ρ ^ 2 / 2) * Real.cos ((n : ℝ) * θ + φ₁) +
          (X_n n (ρ ^ 2 / 2)) ^ 2) := by
      rw [hz, mul_pow, ← Complex.exp_nat_mul]
      have hterm : cₙ * ((ρ : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) / (Real.sqrt (Nat.factorial n) : ℂ) =
          cₙ * ((X_n n (ρ ^ 2 / 2) : ℂ) * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) := by
        rw [← hXn]; push_cast; ring
      rw [hterm, norm_add_sq (𝕜 := ℂ), norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by unfold X_n; positivity),
          show ‖Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))‖ = 1 by rw [show (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _]
      have hinner_re : (⟪c₀, cₙ * ((X_n n (ρ ^ 2 / 2) : ℂ) * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)))⟫_ℂ).re =
          ‖c₀‖ * ‖cₙ‖ * X_n n (ρ ^ 2 / 2) * Real.cos ((n : ℝ) * θ + φ₁) := by
        rw [RCLike.inner_apply]
        have hpolar : starRingEnd ℂ c₀ * cₙ =
            ((‖c₀‖ * ‖cₙ‖ : ℝ) : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) := by
          have h := Complex.norm_mul_exp_arg_mul_I (starRingEnd ℂ c₀ * cₙ)
          rw [norm_mul, RCLike.norm_conj] at h
          exact h.symm
        have hrew : cₙ * ((X_n n (ρ ^ 2 / 2) : ℂ) * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) * starRingEnd ℂ c₀ =
            ((‖c₀‖ * ‖cₙ‖ * X_n n (ρ ^ 2 / 2) : ℝ) : ℂ) *
              Complex.exp ((((n : ℝ) * θ + φ₁ : ℝ) : ℂ) * Complex.I) := by
          calc _ = (starRingEnd ℂ c₀ * cₙ) * ((X_n n (ρ ^ 2 / 2) : ℂ) * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
            _ = ((‖c₀‖ * ‖cₙ‖ : ℝ) : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) *
                  ((X_n n (ρ ^ 2 / 2) : ℂ) * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) := by rw [hpolar]
            _ = ((‖c₀‖ * ‖cₙ‖ * X_n n (ρ ^ 2 / 2) : ℝ) : ℂ) *
                  Complex.exp ((((n : ℝ) * θ + φ₁ : ℝ) : ℂ) * Complex.I) := by
                rw [show (((n : ℝ) * θ + φ₁ : ℝ) : ℂ) * Complex.I =
                  (φ₁ : ℂ) * Complex.I + (n : ℂ) * ((θ : ℂ) * Complex.I) by push_cast; ring,
                  Complex.exp_add]
                push_cast; ring
        rw [hrew, Complex.exp_mul_I]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      change ‖c₀‖ ^ 2 + 2 * (⟪c₀, cₙ * ((X_n n (ρ ^ 2 / 2) : ℂ) * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)))⟫_ℂ).re +
          (‖cₙ‖ * (X_n n (ρ ^ 2 / 2) * 1)) ^ 2 = _
      rw [hinner_re, mul_one]
      dsimp only [s]; field_simp [hcn_ne]
    have hnorm_eq : ‖c₀ + cₙ * (((ρ * Real.cos θ : ℝ) : ℂ) + ((ρ * Real.sin θ : ℝ) : ℂ) * Complex.I) ^ n /
        (Real.sqrt (Nat.factorial n) : ℂ)‖ =
        ‖cₙ‖ * Real.sqrt (s ^ 2 + 2 * s * X_n n (ρ ^ 2 / 2) * Real.cos ((n : ℝ) * θ + φ₁) +
          (X_n n (ρ ^ 2 / 2)) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcn_pos.le]
    rw [← mul_div_assoc cₙ, hnorm_eq, neg_div]
    ring
  rw [hpol_eq, Measure.volume_eq_prod]
  -- Fubini on Ioi 0 × Ioo (-π) π
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ =>
      ‖cₙ‖ * (p.1 * Real.exp (-(p.1 ^ 2 / 2)) *
        Real.sqrt (s ^ 2 + 2 * s * X_n n (p.1 ^ 2 / 2) * Real.cos ((n : ℝ) * p.2 + φ₁) +
          (X_n n (p.1 ^ 2 / 2)) ^ 2)))
      (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have h1 : IntegrableOn (fun ρ : ℝ => ρ * Real.exp (-(ρ ^ 2 / 2))) (Set.Ioi 0) volume := by
      have h := integrableOn_pow_mul_exp_neg_sq 1
      -- Change variable ρ ↦ ρ / √2
      have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => Real.sqrt 2 * x) (Real.sqrt 2) (Set.Ioi 0) t :=
        fun t _ => by simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2) |>.hasDerivWithinAt
      have hdom : IntegrableOn (fun ρ : ℝ => ρ * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2)) (Set.Ioi 0) volume := by
        have hc := integrable_pow_mul_cexp_neg_sq_add (a := 1 / 2) (by norm_num) 0 1
        refine IntegrableOn.congr_fun hc.norm.integrableOn (fun ρ hρ => ?_) measurableSet_Ioi
        have hρ' : 0 < ρ := hρ
        rw [pow_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ'.le, Complex.norm_exp]
        congr 2; simp [Complex.mul_re, sq]
      refine hdom.congr_fun (fun ρ _ => ?_) measurableSet_Ioi
      dsimp only; rw [show -(1 / 2 : ℝ) * ρ ^ 2 = -(ρ ^ 2 / 2) by ring]
    have h2 : IntegrableOn (fun ρ : ℝ => ρ * Real.exp (-(ρ ^ 2 / 2)) * X_n n (ρ ^ 2 / 2)) (Set.Ioi 0) volume := by
      have hc := integrable_pow_mul_cexp_neg_sq_add (a := 1 / 2) (by norm_num) 0 (n + 1)
      have hdom : IntegrableOn (fun ρ : ℝ => ((1 / Real.sqrt (Nat.factorial n)) * (ρ ^ (n + 1) * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2)))) (Set.Ioi 0) volume := by
        refine IntegrableOn.congr_fun (hc.norm.integrableOn.const_mul (1 / Real.sqrt (Nat.factorial n))) (fun ρ hρ => ?_) measurableSet_Ioi
        have hρ' : 0 < ρ := hρ
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ'.le, Complex.norm_exp]
        congr 3; simp [Complex.mul_re, sq]
      refine hdom.congr_fun (fun ρ hρ => ?_) measurableSet_Ioi
      have hρ' : 0 < ρ := hρ
      unfold X_n
      dsimp only
      have hr : (2 * (ρ ^ 2 / 2)) ^ ((n : ℝ) / 2) = ρ ^ n := by
        rw [show 2 * (ρ ^ 2 / 2) = ρ ^ 2 by ring, ← Real.rpow_natCast ρ 2,
            ← Real.rpow_mul hρ'.le, show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring,
            Real.rpow_natCast]
      rw [hr, pow_succ, show -(1 / 2 : ℝ) * ρ ^ 2 = -(ρ ^ 2 / 2) by ring]
      ring
    have hdom_rad : IntegrableOn (fun ρ : ℝ =>
        ‖cₙ‖ * (s * (ρ * Real.exp (-(ρ ^ 2 / 2))) + ρ * Real.exp (-(ρ ^ 2 / 2)) * X_n n (ρ ^ 2 / 2))) (Set.Ioi 0) volume :=
      ((h1.const_mul s).add h2).const_mul ‖cₙ‖
    have hdom : IntegrableOn (fun p : ℝ × ℝ =>
        (‖cₙ‖ * (s * (p.1 * Real.exp (-(p.1 ^ 2 / 2))) + p.1 * Real.exp (-(p.1 ^ 2 / 2)) * X_n n (p.1 ^ 2 / 2))) * (1 : ℝ))
        (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
      by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact hdom_rad.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ‖cₙ‖ * (p.1 * Real.exp (-(p.1 ^ 2 / 2)) *
          Real.sqrt (s ^ 2 + 2 * s * X_n n (p.1 ^ 2 / 2) * Real.cos ((n : ℝ) * p.2 + φ₁) +
            (X_n n (p.1 ^ 2 / 2)) ^ 2))) := by
      have hX_cont : Continuous (fun p : ℝ × ℝ => X_n n (p.1 ^ 2 / 2)) := by
        unfold X_n
        exact (Continuous.rpow_const (continuous_const.mul ((continuous_fst.pow 2).div_const 2))
          (fun _ => Or.inr (by positivity))).div_const _
      refine continuous_const.mul ((continuous_fst.mul (Real.continuous_exp.comp ((continuous_fst.pow 2).div_const 2).neg)).mul ?_)
      exact Real.continuous_sqrt.comp (((continuous_const.add
        ((continuous_const.mul hX_cont).mul (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).add continuous_const)))).add
        (hX_cont.pow 2)))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with ⟨ρ, θ⟩ hp
    have hρ : 0 < ρ := hp.1
    rw [Real.norm_of_nonneg (by positivity), mul_one]
    have hXnn : 0 ≤ X_n n (ρ ^ 2 / 2) := by unfold X_n; positivity
    have hsq_le : s ^ 2 + 2 * s * X_n n (ρ ^ 2 / 2) * Real.cos ((n : ℝ) * θ + φ₁) + (X_n n (ρ ^ 2 / 2)) ^ 2 ≤
        (s + X_n n (ρ ^ 2 / 2)) ^ 2 := by
      have hcos : Real.cos ((n : ℝ) * θ + φ₁) ≤ 1 := Real.cos_le_one _
      nlinarith [mul_nonneg (show 0 ≤ 2 * s by positivity) hXnn]
    have hrt_le : Real.sqrt (s ^ 2 + 2 * s * X_n n (ρ ^ 2 / 2) * Real.cos ((n : ℝ) * θ + φ₁) + (X_n n (ρ ^ 2 / 2)) ^ 2) ≤
        s + X_n n (ρ ^ 2 / 2) :=
      le_trans (Real.sqrt_le_sqrt hsq_le) (by rw [Real.sqrt_sq (by positivity)])
    calc ‖cₙ‖ * (ρ * Real.exp (-(ρ ^ 2 / 2)) *
          Real.sqrt (s ^ 2 + 2 * s * X_n n (ρ ^ 2 / 2) * Real.cos ((n : ℝ) * θ + φ₁) + (X_n n (ρ ^ 2 / 2)) ^ 2))
        ≤ ‖cₙ‖ * (ρ * Real.exp (-(ρ ^ 2 / 2)) * (s + X_n n (ρ ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt_le (by positivity)) (norm_nonneg _)
      _ = ‖cₙ‖ * (s * (ρ * Real.exp (-(ρ ^ 2 / 2))) + ρ * Real.exp (-(ρ ^ 2 / 2)) * X_n n (ρ ^ 2 / 2)) := by ring
  rw [MeasureTheory.setIntegral_prod _ hint_prod]
  have hinner : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ‖cₙ‖ * (ρ * Real.exp (-(ρ ^ 2 / 2)) *
          Real.sqrt (s ^ 2 + 2 * s * X_n n (ρ ^ 2 / 2) * Real.cos ((n : ℝ) * θ + φ₁) +
            (X_n n (ρ ^ 2 / 2)) ^ 2))) =
      (2 * Real.pi * ‖cₙ‖) * (ρ * (Real.exp (-(ρ ^ 2 / 2)) *
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt (s ^ 2 + 2 * s * X_n n (ρ ^ 2 / 2) * Real.cos φ + (X_n n (ρ ^ 2 / 2)) ^ 2)))) := by
    intro ρ _
    rw [integral_const_mul, integral_const_mul,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    set g : ℝ → ℝ := fun φ => Real.sqrt (s ^ 2 + 2 * s * X_n n (ρ ^ 2 / 2) * Real.cos φ + (X_n n (ρ ^ 2 / 2)) ^ 2)
    have hg_per : Function.Periodic g (2 * Real.pi) := fun φ => by simp [g, Real.cos_add_two_pi]
    have hg_cont : Continuous g :=
      Real.continuous_sqrt.comp ((continuous_const.add (continuous_const.mul Real.continuous_cos)).add continuous_const)
    have hshift_per : Function.Periodic (fun θ => g ((n : ℝ) * θ + φ₁)) (2 * Real.pi) := by
      intro θ
      change g ((n : ℝ) * (θ + 2 * Real.pi) + φ₁) = g ((n : ℝ) * θ + φ₁)
      rw [show (n : ℝ) * (θ + 2 * Real.pi) + φ₁ = ((n : ℝ) * θ + φ₁) + (n : ℝ) * (2 * Real.pi) by ring]
      exact hg_per.nat_mul n _
    have hshift_eq : ∫ θ in (-Real.pi)..Real.pi, g ((n : ℝ) * θ + φ₁) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((n : ℝ) * θ + φ₁) := by
      have h := hshift_per.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
      exact h
    change ‖cₙ‖ * (ρ * Real.exp (-(ρ ^ 2 / 2)) * ∫ θ in (-Real.pi)..Real.pi, g ((n : ℝ) * θ + φ₁)) = _
    rw [hshift_eq, intervalIntegral_periodic_mul_add hg_per hg_cont hn φ₁]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  -- Substitution u = ρ² / 2 on (0, ∞), du = ρ dρ
  have hderiv : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => t ^ 2 / 2) ρ (Set.Ioi 0) ρ := by
    intro ρ _
    have hd := ((hasDerivAt_pow 2 ρ).div_const 2).hasDerivWithinAt (s := Set.Ioi 0)
    rwa [show (2 : ℕ) * ρ ^ (2 - 1) / 2 = ρ by norm_num] at hd
  have hinj : Set.InjOn (fun t : ℝ => t ^ 2 / 2) (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha' : 0 < a := ha; have hb' : 0 < b := hb; nlinarith
  have himg : (fun t : ℝ => t ^ 2 / 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, h⟩ => by subst h; positivity,
      fun hu => ⟨Real.sqrt (2 * u), Real.sqrt_pos.mpr (by positivity), by rw [Real.sq_sqrt (by positivity)]; ring⟩⟩
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => Real.exp (-u) * ((2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (s ^ 2 + 2 * s * X_n n u * Real.cos φ + (X_n n u) ^ 2)))
  rw [himg] at hchg
  rw [hchg]
  have hcongr : ∫ ρ in Set.Ioi (0 : ℝ), ρ * (Real.exp (-(ρ ^ 2 / 2)) *
      ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (s ^ 2 + 2 * s * X_n n (ρ ^ 2 / 2) * Real.cos φ + (X_n n (ρ ^ 2 / 2)) ^ 2))) =
      ∫ ρ in Set.Ioi (0 : ℝ), |ρ| • (Real.exp (-(ρ ^ 2 / 2)) *
      ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (s ^ 2 + 2 * s * X_n n (ρ ^ 2 / 2) * Real.cos φ + (X_n n (ρ ^ 2 / 2)) ^ 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
    rw [smul_eq_mul, abs_of_pos hρ]
  rw [hcongr]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Pure Fock state `|n⟩` (`n ≥ 8`): `twoLevelWigner 0 n L = A_n ≤ (19/20) B_n < B_n = (twoLevelHusimi 0 n)²`. -/
lemma pure_fock_sharp_f19 {n : ℕ} (hn : 8 ≤ n) :
    twoLevelWigner 0 n (fun u => (-1 : ℝ) ^ n * laguerre n (2 * u)) < (twoLevelHusimi 0 n) ^ 2 := by
  have hW : twoLevelWigner 0 n (fun u => (-1 : ℝ) ^ n * laguerre n (2 * u)) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * |(-1 : ℝ) ^ n * laguerre n (2 * u)| := by
    unfold twoLevelWigner
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_add, add_zero,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  have hH : twoLevelHusimi 0 n = Real.sqrt (B_n n) := by
    unfold twoLevelHusimi
    have h1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) *
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (0 ^ 2 + 2 * 0 * X_n n u * Real.cos φ + (X_n n u) ^ 2)) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * X_n n u := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      have hu' : 0 < u := hu
      have hXnn : 0 ≤ X_n n u := by unfold X_n; positivity
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_add,
        Real.sqrt_sq hXnn, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    rw [h1]
    exact integral_exp_neg_mul_Xn n
  rw [hW, hH, Real.sq_sqrt (B_n_pos n).le]
  have hrat := laguerre_diagonal_ratio_le_19_20 hn
  linarith [B_n_pos n]

/-- **Headline Operator-Level Theorem 2 (Displaced High-Order Two-Level Superpositions)**:
    For every `n ≥ 46`, every `c₀, cₙ ∈ ℂ` with `cₙ ≠ 0` and `‖c₀‖² + ‖cₙ‖² = 1`, and every
    Weyl displacement `α ∈ ℂ`, the normalized Hilbert-space state
    `D(α) (c₀|0⟩ + cₙ|n⟩) ∈ ℓ²(ℕ, ℂ)` satisfies the exact operator-level sharp constant-one
    F19 inequality with strictness:
    `‖W_{D(α)(c₀|0⟩+cₙ|n⟩)}‖₁ < (1/(8π)) (∬ √Q_{D(α)(c₀|0⟩+cₙ|n⟩)})²`. -/
theorem operator_displaced_twoLevel_sharp_f19 {n : ℕ} (hn : 46 ≤ n)
    {c₀ cₙ : ℂ} (hcₙ : cₙ ≠ 0) (hnorm : ‖c₀‖ ^ 2 + ‖cₙ‖ ^ 2 = 1) (α : ℂ) :
    ‖weylDisplacement α (c₀ • fockState 0 + cₙ • fockState n)‖ = 1 ∧
    wignerL1Norm (weylDisplacement α (c₀ • fockState 0 + cₙ • fockState n)) <
      husimiBound (weylDisplacement α (c₀ • fockState 0 + cₙ • fockState n)) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨?_, ?_⟩
  · rw [(weylDisplacement α).norm_map]
    have hsq : ‖c₀ • fockState 0 + cₙ • fockState n‖ ^ 2 = 1 := by
      rw [twoLevel_norm_sq hn1, hnorm]
    nlinarith [norm_nonneg (c₀ • fockState 0 + cₙ • fockState n)]
  · rw [wignerL1Norm_weylDisplacement, husimiBound_weylDisplacement,
        husimiBound_eq_bargmann_sq, wignerL1Norm_twoLevel_eq hn1 hcₙ,
        bargmannHusimi_twoLevel_eq hn1 hcₙ, mul_pow]
    have hcn2 : 0 < ‖cₙ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcₙ)
    apply mul_lt_mul_of_pos_left _ hcn2
    by_cases hc₀ : c₀ = 0
    · subst hc₀
      simp only [norm_zero, zero_div]
      exact pure_fock_sharp_f19 (by omega)
    · have hs : 0 < ‖c₀‖ / ‖cₙ‖ := div_pos (norm_pos_iff.mpr hc₀) (norm_pos_iff.mpr hcₙ)
      exact twoLevel_laguerre_sharp_f19 hn hs

/-- Explicit integrability of `wignerW (c₀ • |0⟩ + cₙ • |n⟩)` on `ℝ²` for all `n : ℕ` and `c₀, cₙ ∈ ℂ`. -/
theorem wignerW_twoLevel_integrable (n : ℕ) (c₀ cₙ : ℂ) :
    Integrable (wignerW (c₀ • fockState 0 + cₙ • fockState n)) volume := by
  -- Use Cartesian polynomial-times-Gaussian domination on ℝ²
  have h1d : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ (2 * k) * Real.exp (-(x ^ 2))) volume := by
    intro k
    have hint := (integrable_pow_mul_cexp_neg_sq_add (a := 1) (by norm_num) 0 (2 * k)).norm
    have hcont : Continuous (fun x : ℝ => x ^ (2 * k) * Real.exp (-(x ^ 2))) :=
      (continuous_pow (2 * k)).mul (Real.continuous_exp.comp (continuous_pow 2).neg)
    refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hev : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hev (Real.exp_nonneg _)),
        norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        show |x| ^ (2 * k) = x ^ (2 * k) by rw [pow_mul, sq_abs, ← pow_mul], Complex.norm_exp]
    have hre : (-((1 : ℝ) : ℂ) * (x : ℂ) ^ 2 + 0 * (x : ℂ)).re = -(x ^ 2) := by
      simp [Complex.mul_re, sq]
    rw [hre]
  have hpoly2d : ∀ k : ℕ, Integrable (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2) ^ k * Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) volume := by
    intro k
    have h0 : Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) volume := by simpa using h1d 0
    have hp1 : Integrable (fun q : ℝ × ℝ => (q.1 ^ (2 * k) * Real.exp (-(q.1 ^ 2))) * Real.exp (-(q.2 ^ 2))) volume := by
      rw [Measure.volume_eq_prod]; exact (h1d k).mul_prod h0
    have hp2 : Integrable (fun q : ℝ × ℝ => Real.exp (-(q.1 ^ 2)) * (q.2 ^ (2 * k) * Real.exp (-(q.2 ^ 2)))) volume := by
      rw [Measure.volume_eq_prod]; exact h0.mul_prod (h1d k)
    have hdom := (hp1.add hp2).const_mul ((2 : ℝ) ^ k)
    have hcont : Continuous (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2) ^ k * Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) :=
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).pow k).mul
        (Real.continuous_exp.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)).neg)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hxy : (x ^ 2 + y ^ 2) ^ k ≤ 2 ^ k * (x ^ (2 * k) + y ^ (2 * k)) := by
      have hmax : x ^ 2 + y ^ 2 ≤ 2 * max (x ^ 2) (y ^ 2) := by
        linarith [le_max_left (x ^ 2) (y ^ 2), le_max_right (x ^ 2) (y ^ 2)]
      calc (x ^ 2 + y ^ 2) ^ k ≤ (2 * max (x ^ 2) (y ^ 2)) ^ k := pow_le_pow_left₀ (by positivity) hmax k
        _ = 2 ^ k * (max (x ^ 2) (y ^ 2)) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (x ^ (2 * k) + y ^ (2 * k)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rcases le_total (x ^ 2) (y ^ 2) with h | h
            · rw [max_eq_right h, ← pow_mul]; linarith [show 0 ≤ x ^ (2 * k) by rw [pow_mul]; positivity]
            · rw [max_eq_left h, ← pow_mul]; linarith [show 0 ≤ y ^ (2 * k) by rw [pow_mul]; positivity]
    have hexp : Real.exp (-(x ^ 2 + y ^ 2)) = Real.exp (-(x ^ 2)) * Real.exp (-(y ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (x ^ 2 + y ^ 2) ^ k * Real.exp (-(x ^ 2 + y ^ 2))
        ≤ 2 ^ k * (x ^ (2 * k) + y ^ (2 * k)) * Real.exp (-(x ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_right hxy (Real.exp_nonneg _)
      _ = 2 ^ k * ((x ^ (2 * k) * Real.exp (-(x ^ 2))) * Real.exp (-(y ^ 2)) +
            Real.exp (-(x ^ 2)) * (y ^ (2 * k) * Real.exp (-(y ^ 2)))) := by rw [hexp]; ring
  -- Express wignerW (c₀ • |0⟩ + cₙ • |n⟩) directly in Cartesian coordinates and bound its norm
  have hformula : ∀ q : ℝ × ℝ, wignerW (c₀ • fockState 0 + cₙ • fockState n) q =
      (1 / Real.pi) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) *
        (‖c₀‖ ^ 2 + ‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2))) +
          2 * (starRingEnd ℂ cₙ * c₀ * (2 * phaseToComplex q) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)).re) := by
    intro q
    unfold wignerW
    set α : ℂ := phaseToComplex q
    have hbilin : wignerInner (c₀ • fockState 0 + cₙ • fockState n) (c₀ • fockState 0 + cₙ • fockState n) α =
        starRingEnd ℂ c₀ * (c₀ * wignerInner (fockState 0) (fockState 0) α) +
        starRingEnd ℂ c₀ * (cₙ * wignerInner (fockState 0) (fockState n) α) +
        (starRingEnd ℂ cₙ * (c₀ * wignerInner (fockState n) (fockState 0) α) +
         starRingEnd ℂ cₙ * (cₙ * wignerInner (fockState n) (fockState n) α)) := by
      unfold wignerInner
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]; ring
    rw [hbilin, wignerInner_fockState 0 α, wignerInner_fockState n α,
        wignerInner_zero_fockState n α, wignerInner_fockState_zero n α]
    have hlag0 : laguerre 0 (4 * ‖α‖ ^ 2) = 1 := by unfold laguerre; simp
    rw [hlag0, pow_zero, mul_one, Complex.ofReal_one, mul_one]
    have hconj_cross : starRingEnd ℂ c₀ * (cₙ * ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (2 * starRingEnd ℂ α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ))) =
        starRingEnd ℂ (starRingEnd ℂ cₙ * (c₀ * ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * (2 * α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)))) := by
      simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal, starRingEnd_self_apply, map_ofNat]; ring
    have hnorm0 : starRingEnd ℂ c₀ * c₀ = ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hnormn : starRingEnd ℂ cₙ * cₙ = ((‖cₙ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hexp_eq : -2 * ‖α‖ ^ 2 = -(q.1 ^ 2 + q.2 ^ 2) := by
      rw [norm_sq_phaseToComplex]; ring
    have h4_eq : 4 * ‖α‖ ^ 2 = 2 * (q.1 ^ 2 + q.2 ^ 2) := by
      rw [norm_sq_phaseToComplex]; ring
    rw [hconj_cross, hexp_eq, h4_eq]
    simp only [Complex.add_re, Complex.conj_re]
    have h1 : (starRingEnd ℂ c₀ * (c₀ * (Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) : ℂ))).re =
        Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) * ‖c₀‖ ^ 2 := by
      rw [← mul_assoc, hnorm0, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    have h2 : (starRingEnd ℂ cₙ * (cₙ * ((Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) : ℂ) * (-1 : ℂ) ^ n * (laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2)) : ℂ)))).re =
        Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) * (‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2)))) := by
      rw [← mul_assoc, hnormn]
      have hcast : ((‖cₙ‖ ^ 2 : ℝ) : ℂ) * ((Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) : ℂ) * (-1 : ℂ) ^ n * (laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2)) : ℂ)) =
          ((Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) * (‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2)))) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    have h3 : (starRingEnd ℂ cₙ * (c₀ * ((Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) : ℂ) * (2 * α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)))).re =
        Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) * (starRingEnd ℂ cₙ * c₀ * (2 * α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)).re := by
      have hfac : starRingEnd ℂ cₙ * (c₀ * ((Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) : ℂ) * (2 * α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ))) =
          (Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) : ℂ) * (starRingEnd ℂ cₙ * c₀ * (2 * α) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)) := by ring
      rw [hfac, Complex.re_ofReal_mul]
    rw [h1, h2, h3]; ring
  rw [show wignerW (c₀ • fockState 0 + cₙ • fockState n) = fun q =>
      (1 / Real.pi) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) *
        (‖c₀‖ ^ 2 + ‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2))) +
          2 * (starRingEnd ℂ cₙ * c₀ * (2 * phaseToComplex q) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)).re) from funext hformula]
  have hcont : Continuous (fun q : ℝ × ℝ =>
      (1 / Real.pi) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) *
        (‖c₀‖ ^ 2 + ‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2))) +
          2 * (starRingEnd ℂ cₙ * c₀ * (2 * phaseToComplex q) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)).re)) := by
    have hphase_cont : Continuous phaseToComplex := by
      unfold phaseToComplex
      exact ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).div_const _
    have hlag_cont : Continuous (fun q : ℝ × ℝ => laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2))) := by
      unfold laguerre
      exact continuous_finsetSum _ (fun j _ =>
        continuous_const.mul ((continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2))).pow j))
    exact (continuous_const.mul (Real.continuous_exp.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)).neg)).mul
      ((continuous_const.add (continuous_const.mul (continuous_const.mul hlag_cont))).add
        (continuous_const.mul (Complex.continuous_re.comp
          ((continuous_const.mul ((continuous_const.mul hphase_cont).pow n)).div_const _))))
  -- Dominate by finite sum of (q.1² + q.2²)^k * exp(-(q.1² + q.2²))
  have hdom_lag : Integrable (fun q : ℝ × ℝ =>
      ∑ j ∈ Finset.range (n + 1),
        (‖cₙ‖ ^ 2 * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) *
          ((q.1 ^ 2 + q.2 ^ 2) ^ j * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)))) volume :=
    integrable_finsetSum _ (fun j _ => (hpoly2d j).const_mul _)
  have hdom_cross : Integrable (fun q : ℝ × ℝ =>
      (2 * ‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n)) *
        ((1 + (q.1 ^ 2 + q.2 ^ 2) ^ n) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)))) volume := by
    have hsum : Integrable (fun q : ℝ × ℝ =>
        (q.1 ^ 2 + q.2 ^ 2) ^ 0 * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) +
        (q.1 ^ 2 + q.2 ^ 2) ^ n * Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) volume :=
      (hpoly2d 0).add (hpoly2d n)
    refine (hsum.const_mul (2 * ‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n))).congr (ae_of_all _ fun q => ?_)
    simp only [pow_zero, one_mul]; ring
  have hdom : Integrable (fun q : ℝ × ℝ =>
      (1 / Real.pi) * (‖c₀‖ ^ 2 * ((q.1 ^ 2 + q.2 ^ 2) ^ 0 * Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) +
        (∑ j ∈ Finset.range (n + 1),
          (‖cₙ‖ ^ 2 * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) *
            ((q.1 ^ 2 + q.2 ^ 2) ^ j * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)))) +
        (2 * ‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n)) *
          ((1 + (q.1 ^ 2 + q.2 ^ 2) ^ n) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2))))) volume :=
    ((((hpoly2d 0).const_mul _).add hdom_lag).add hdom_cross).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi),
      abs_of_pos (Real.exp_pos _)]
  have hre_le : |(starRingEnd ℂ cₙ * c₀ * (2 * phaseToComplex q) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)).re| ≤
      ‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n) * (1 + (q.1 ^ 2 + q.2 ^ 2) ^ n) := by
    have habs := Complex.abs_re_le_norm (starRingEnd ℂ cₙ * c₀ * (2 * phaseToComplex q) ^ n / (Real.sqrt (Nat.factorial n) : ℂ))
    rw [norm_div, norm_mul, norm_mul, RCLike.norm_conj, norm_pow, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at habs
    have h2p : 2 * ‖phaseToComplex q‖ = Real.sqrt 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
      have hsq : (2 * ‖phaseToComplex q‖) ^ 2 = (Real.sqrt 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, norm_sq_phaseToComplex, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        ring
      have hnonneg : 0 ≤ Real.sqrt 2 * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [norm_nonneg (phaseToComplex q), hnonneg, hsq]
    rw [h2p] at habs
    rw [mul_pow (Real.sqrt 2)] at habs
    have hpow_le : (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ n ≤ 1 + (q.1 ^ 2 + q.2 ^ 2) ^ n := by
      by_cases h1 : q.1 ^ 2 + q.2 ^ 2 ≤ 1
      · have hs1 : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
        have hp1 : (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ n ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) hs1
        linarith [pow_nonneg (show 0 ≤ q.1 ^ 2 + q.2 ^ 2 by positivity) n]
      · push Not at h1
        have hsle : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ q.1 ^ 2 + q.2 ^ 2 := by
          have hsq : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ^ 2 ≤ (q.1 ^ 2 + q.2 ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]; nlinarith
          nlinarith [Real.sqrt_nonneg (q.1 ^ 2 + q.2 ^ 2)]
        have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsle n
        linarith
    calc |(starRingEnd ℂ cₙ * c₀ * (2 * phaseToComplex q) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)).re|
        ≤ ‖cₙ‖ * ‖c₀‖ * ((Real.sqrt 2) ^ n * (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ n) / Real.sqrt (Nat.factorial n) := habs
      _ = (‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n)) * (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ n := by ring
      _ ≤ (‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n)) * (1 + (q.1 ^ 2 + q.2 ^ 2) ^ n) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hlag_le : |‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2)))| ≤
      ∑ j ∈ Finset.range (n + 1), (‖cₙ‖ ^ 2 * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) * (q.1 ^ 2 + q.2 ^ 2) ^ j := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow, abs_neg, abs_one, one_pow, one_mul]
    unfold laguerre
    have htri := Finset.abs_sum_le_sum_abs (fun j => (-1 : ℝ) ^ j * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * (2 * (q.1 ^ 2 + q.2 ^ 2)) ^ j) (Finset.range (n + 1))
    calc ‖cₙ‖ ^ 2 * |∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * (2 * (q.1 ^ 2 + q.2 ^ 2)) ^ j|
        ≤ ‖cₙ‖ ^ 2 * ∑ j ∈ Finset.range (n + 1), |(-1 : ℝ) ^ j * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * (2 * (q.1 ^ 2 + q.2 ^ 2)) ^ j| :=
          mul_le_mul_of_nonneg_left htri (sq_nonneg _)
      _ = ∑ j ∈ Finset.range (n + 1), (‖cₙ‖ ^ 2 * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) * (q.1 ^ 2 + q.2 ^ 2) ^ j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
          rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (by positivity), mul_pow]
          ring
  have htri_all : |‖c₀‖ ^ 2 + ‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2))) +
      2 * (starRingEnd ℂ cₙ * c₀ * (2 * phaseToComplex q) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)).re| ≤
      ‖c₀‖ ^ 2 + (∑ j ∈ Finset.range (n + 1), (‖cₙ‖ ^ 2 * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) * (q.1 ^ 2 + q.2 ^ 2) ^ j) +
      (2 * ‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n)) * (1 + (q.1 ^ 2 + q.2 ^ 2) ^ n) := by
    have h1 := abs_add_le (‖c₀‖ ^ 2 + ‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2))))
      (2 * (starRingEnd ℂ cₙ * c₀ * (2 * phaseToComplex q) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)).re)
    have h2 := abs_add_le (‖c₀‖ ^ 2) (‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2))))
    rw [abs_of_nonneg (sq_nonneg ‖c₀‖)] at h2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    have h2eq : 2 * (‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n) * (1 + (q.1 ^ 2 + q.2 ^ 2) ^ n)) =
        (2 * ‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n)) * (1 + (q.1 ^ 2 + q.2 ^ 2) ^ n) := by ring
    linarith [h1, h2, hlag_le, hre_le, h2eq]
  calc 1 / Real.pi * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) *
        |‖c₀‖ ^ 2 + ‖cₙ‖ ^ 2 * ((-1 : ℝ) ^ n * laguerre n (2 * (q.1 ^ 2 + q.2 ^ 2))) +
          2 * (starRingEnd ℂ cₙ * c₀ * (2 * phaseToComplex q) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)).re|
      ≤ 1 / Real.pi * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) *
        (‖c₀‖ ^ 2 + (∑ j ∈ Finset.range (n + 1), (‖cₙ‖ ^ 2 * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) * (q.1 ^ 2 + q.2 ^ 2) ^ j) +
          (2 * ‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n)) * (1 + (q.1 ^ 2 + q.2 ^ 2) ^ n)) :=
        mul_le_mul_of_nonneg_left htri_all (by positivity)
    _ = 1 / Real.pi * (‖c₀‖ ^ 2 * ((q.1 ^ 2 + q.2 ^ 2) ^ 0 * Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) +
        (∑ j ∈ Finset.range (n + 1), (‖cₙ‖ ^ 2 * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) *
          ((q.1 ^ 2 + q.2 ^ 2) ^ j * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)))) +
        (2 * ‖c₀‖ * ‖cₙ‖ * (Real.sqrt 2) ^ n / Real.sqrt (Nat.factorial n)) *
          ((1 + (q.1 ^ 2 + q.2 ^ 2) ^ n) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2)))) := by
        simp only [pow_zero, one_mul]
        have hsum_eq : Real.exp (-(q.1 ^ 2 + q.2 ^ 2)) *
            (∑ j ∈ Finset.range (n + 1), (‖cₙ‖ ^ 2 * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) * (q.1 ^ 2 + q.2 ^ 2) ^ j) =
            ∑ j ∈ Finset.range (n + 1),
              (‖cₙ‖ ^ 2 * (n.choose j : ℝ) / (Nat.factorial j : ℝ) * 2 ^ j) * ((q.1 ^ 2 + q.2 ^ 2) ^ j * Real.exp (-(q.1 ^ 2 + q.2 ^ 2))) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [mul_assoc (1 / Real.pi), mul_add (Real.exp _), mul_add (Real.exp _), hsum_eq]
        ring

theorem wignerW_displaced_twoLevel_integrable (n : ℕ) (c₀ cₙ : ℂ) (α : ℂ) :
    Integrable (wignerW (weylDisplacement α (c₀ • fockState 0 + cₙ • fockState n))) volume :=
  wignerW_weylDisplacement_integrable α (wignerW_twoLevel_integrable n c₀ cₙ)

end F19

#print axioms F19.wignerOp_fockState_zero
#print axioms F19.wignerInner_fockState_zero
#print axioms F19.wignerInner_zero_fockState
#print axioms F19.wignerInner_fockState
#print axioms F19.wignerW_fockState
#print axioms F19.wignerL1Norm_twoLevel_eq
#print axioms F19.bargmannHusimi_twoLevel_eq
#print axioms F19.operator_displaced_twoLevel_sharp_f19
#print axioms F19.wignerW_twoLevel_integrable
#print axioms F19.wignerW_displaced_twoLevel_integrable
