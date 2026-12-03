module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section


/-!
# Finite Exponential Sums (Trigonometric Polynomials)

This file provides the analytic and asymptotic lemmas on finite exponential sums
`f(z) = ∑ j ∈ S, c j * exp (I * ω j * z)` used in:
1. The Fixed-Partition Theorem (identity theorem for entire exponential sums).
2. The Spectral Product Factorization Theorem (factoring a constant product of
   exponential polynomials into single-frequency monomials).
-/

namespace O13Battery

open Complex Filter Topology Finset

/-- A finite exponential sum `z ↦ ∑ j ∈ S, c j * exp (I * ω j * z)` is analytic on all of `ℂ`. -/
lemma analyticOnNhd_exp_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ω : ι → ℝ) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑ j ∈ S, c j * Complex.exp (Complex.I * (ω j : ℂ) * z)) Set.univ := by
  intro z _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)

/-- Helper: if `r < 0`, then `exp (r * τ) → 0` in `ℂ` as `τ → +∞`. -/
private lemma tendsto_cexp_ofReal_mul_zero {r : ℝ} (hr : r < 0) :
    Tendsto (fun τ : ℝ => Complex.exp (((r * τ : ℝ) : ℂ))) atTop (𝓝 0) := by
  have hreal : Tendsto (fun τ : ℝ => Real.exp (r * τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hr tendsto_id)
  have hcomp : Tendsto (fun τ : ℝ => ((Real.exp (r * τ) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hreal
  simpa [Complex.ofReal_exp] using hcomp

/-- If a finite exponential sum vanishes on an infinite subset of a compact real interval `[a, b]`,
then it vanishes on all of `ℂ`. -/
theorem exp_sum_eq_zero_of_infinite_zeros_in_Icc {ι : Type*} (S : Finset ι)
    (c : ι → ℂ) (ω : ι → ℝ) {a b : ℝ} {A : Set ℝ}
    (hA_sub : A ⊆ Set.Icc a b) (hA_inf : A.Infinite)
    (hzero : ∀ t ∈ A, ∑ j ∈ S, c j * Complex.exp (Complex.I * (ω j : ℂ) * (t : ℂ)) = 0) :
    ∀ z : ℂ, ∑ j ∈ S, c j * Complex.exp (Complex.I * (ω j : ℂ) * z) = 0 := by
  set f : ℂ → ℂ := fun z => ∑ j ∈ S, c j * Complex.exp (Complex.I * (ω j : ℂ) * z)
  have hf_an : AnalyticOnNhd ℂ f Set.univ := analyticOnNhd_exp_sum S c ω
  -- Find an accumulation point t₀ ∈ [a, b] of A via compactness applied to 𝓟 A ⊓ cofinite
  have hne_bot : (𝓟 A ⊓ cofinite).NeBot := by
    rw [inf_comm, Filter.inf_principal_neBot_iff]
    intro U hU
    have hfin : Uᶜ.Finite := Filter.mem_cofinite.1 hU
    have hdiff : (A \ Uᶜ).Nonempty := (hA_inf.sdiff hfin).nonempty
    obtain ⟨x, hxA, hxU⟩ := hdiff
    exact ⟨x, by simpa using hxU, hxA⟩
  have hle : 𝓟 A ⊓ cofinite ≤ 𝓟 (Set.Icc a b) := inf_le_of_left_le (principal_mono.2 hA_sub)
  obtain ⟨t₀, _, ht₀_cl⟩ := isCompact_Icc (a := a) (b := b) hle
  -- Map the accumulation point to ℂ via Complex.ofReal
  have hfreq : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), f z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, ht₀V, hVU⟩ := hU
    have hV_real : Complex.ofReal ⁻¹' V ∈ 𝓝 t₀ :=
      (hV_open.preimage Complex.continuous_ofReal).mem_nhds ht₀V
    have hnot_t₀ : ({t₀}ᶜ : Set ℝ) ∈ cofinite := by rw [Filter.mem_cofinite, compl_compl]; exact Set.finite_singleton t₀
    have hmem_inf : (Complex.ofReal ⁻¹' V ∩ {t₀}ᶜ) ∩ A ∈ 𝓝 t₀ ⊓ (𝓟 A ⊓ cofinite) := by
      have h1 : Complex.ofReal ⁻¹' V ∈ 𝓝 t₀ ⊓ (𝓟 A ⊓ cofinite) :=
        Filter.mem_inf_of_left hV_real
      have h2 : ({t₀}ᶜ : Set ℝ) ∈ 𝓝 t₀ ⊓ (𝓟 A ⊓ cofinite) :=
        Filter.mem_inf_of_right (Filter.mem_inf_of_right hnot_t₀)
      have h3 : A ∈ 𝓝 t₀ ⊓ (𝓟 A ⊓ cofinite) :=
        Filter.mem_inf_of_right (Filter.mem_inf_of_left (Set.Subset.rfl))
      exact Filter.inter_mem (Filter.inter_mem h1 h2) h3
    have : (𝓝 t₀ ⊓ (𝓟 A ⊓ cofinite)).NeBot := ht₀_cl
    obtain ⟨t, ⟨htV, htne⟩, htA⟩ := Filter.nonempty_of_mem hmem_inf
    refine ⟨(t : ℂ), hVU ⟨htV, ?_⟩, hzero t htA⟩
    simp [Set.mem_compl_iff, Set.mem_singleton_iff] at htne ⊢
    exact htne
  have hzero_univ : Set.EqOn f 0 Set.univ :=
    hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (t₀ : ℂ)) hfreq
  intro z
  exact hzero_univ (Set.mem_univ z)

/-- If a finite exponential sum with distinct real frequencies vanishes on all of `ℂ`,
then every coefficient is zero. -/
theorem exp_sum_coeff_eq_zero_of_eq_zero {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (c : ι → ℂ) (ω : ι → ℝ) (hinj : Set.InjOn ω (S : Set ι))
    (hzero : ∀ z : ℂ, ∑ j ∈ S, c j * Complex.exp (Complex.I * (ω j : ℂ) * z) = 0) :
    ∀ j ∈ S, c j = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨j₀, hj₀, hmax⟩ := S.exists_max_image ω hne
      have hc₀ : c j₀ = 0 := by
        have htend : Tendsto
            (fun τ : ℝ => ∑ j ∈ S, c j * Complex.exp (((ω j - ω j₀) * τ : ℝ) : ℂ))
            atTop (𝓝 (c j₀)) := by
          have hsplit : ∀ τ : ℝ,
              ∑ j ∈ S, c j * Complex.exp (((ω j - ω j₀) * τ : ℝ) : ℂ) =
              c j₀ + ∑ j ∈ S.erase j₀, c j * Complex.exp (((ω j - ω j₀) * τ : ℝ) : ℂ) := by
            intro τ
            rw [← Finset.add_sum_erase S _ hj₀]
            simp
          simp_rw [hsplit]
          have hrest : Tendsto
              (fun τ : ℝ => ∑ j ∈ S.erase j₀, c j * Complex.exp (((ω j - ω j₀) * τ : ℝ) : ℂ))
              atTop (𝓝 0) := by
            rw [show (0 : ℂ) = ∑ _j ∈ S.erase j₀, (0 : ℂ) by simp]
            apply tendsto_finsetSum
            intro j hj
            have hjS : j ∈ S := Finset.mem_of_mem_erase hj
            have hjne : j ≠ j₀ := Finset.ne_of_mem_erase hj
            have hlt : ω j < ω j₀ := lt_of_le_of_ne (hmax j hjS) (fun h => hjne (hinj hjS hj₀ h))
            simpa using (tendsto_cexp_ofReal_mul_zero (sub_neg.2 hlt)).const_mul (c j)
          simpa using tendsto_const_nhds.add hrest
        have hzero_tau : ∀ τ : ℝ,
            ∑ j ∈ S, c j * Complex.exp (((ω j - ω j₀) * τ : ℝ) : ℂ) = 0 := by
          intro τ
          have h1 := hzero (-Complex.I * (τ : ℂ))
          have hmul : Complex.exp (-(ω j₀ * τ : ℝ) : ℂ) *
              (∑ j ∈ S, c j * Complex.exp (Complex.I * (ω j : ℂ) * (-Complex.I * (τ : ℂ)))) = 0 := by
            rw [h1, mul_zero]
          rw [Finset.mul_sum] at hmul
          rw [← hmul]
          apply Finset.sum_congr rfl
          intro j _
          rw [show Complex.exp (-(ω j₀ * τ : ℝ) : ℂ) *
                (c j * Complex.exp (Complex.I * (ω j : ℂ) * (-Complex.I * (τ : ℂ)))) =
              c j * (Complex.exp (-(ω j₀ * τ : ℝ) : ℂ) *
                Complex.exp (Complex.I * (ω j : ℂ) * (-Complex.I * (τ : ℂ)))) by ring]
          rw [← Complex.exp_add]
          congr 2
          have hI : Complex.I * -Complex.I = 1 := by simp
          have h2 : Complex.I * (ω j : ℂ) * (-Complex.I * (τ : ℂ)) =
              (Complex.I * -Complex.I) * ((ω j : ℂ) * (τ : ℂ)) := by ring
          rw [h2, hI, one_mul]
          push_cast; ring
        simp_rw [hzero_tau] at htend
        exact tendsto_nhds_unique htend tendsto_const_nhds
      intro j hj
      by_cases hjj : j = j₀
      · exact hjj ▸ hc₀
      · apply ih (S.erase j₀) (Finset.erase_ssubset hj₀)
        · exact hinj.mono (Finset.erase_subset j₀ S)
        · intro z
          have h1 := hzero z
          rw [← Finset.add_sum_erase S _ hj₀, hc₀, zero_mul, zero_add] at h1
          exact h1
        · exact Finset.mem_erase.2 ⟨hjj, hj⟩
    · intro j hj
      exact absurd ⟨j, hj⟩ hne

/-- Auxiliary lemma: if `exp (s * τ) → L ≠ 0` as `τ → +∞` (for real `s`), then `s = 0`. -/
private lemma eq_zero_of_tendsto_exp_mul_atTop_ne_zero {s : ℝ} {L : ℂ} (hL : L ≠ 0)
    (ht : Tendsto (fun τ : ℝ => Complex.exp ((s * τ : ℝ) : ℂ)) atTop (𝓝 L)) : s = 0 := by
  have hnorm : Tendsto (fun τ : ℝ => Real.exp (s * τ)) atTop (𝓝 ‖L‖) := by
    have h1 := ht.norm
    have heq : (fun τ : ℝ => ‖Complex.exp ((s * τ : ℝ) : ℂ)‖) = (fun τ : ℝ => Real.exp (s * τ)) := by
      ext τ; rw [Complex.norm_exp]; simp
    rwa [heq] at h1
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h0 : Tendsto (fun τ : ℝ => Real.exp (s * τ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hs tendsto_id)
    have hL0 : ‖L‖ = 0 := tendsto_nhds_unique hnorm h0
    exact absurd (norm_eq_zero.1 hL0) hL
  · rfl
  · have hinf : Tendsto (fun τ : ℝ => Real.exp (s * τ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hs tendsto_id)
    exact absurd (not_tendsto_nhds_of_tendsto_atTop hinf ‖L‖) (fun h => h hnorm)

/-- If a product of finite exponential sums with nonzero coefficients is identically equal
to a nonzero constant `C` on `ℝ`, then every factor has a unique frequency (is a single monomial). -/
theorem exp_poly_prod_const_implies_card_eq_one {m : ℕ}
    (F : Fin m → Finset ℝ) (a : (α : Fin m) → ℝ → ℂ)
    (ha_ne : ∀ α, ∀ ν ∈ F α, a α ν ≠ 0)
    {C : ℂ} (hC : C ≠ 0)
    (hprod : ∀ t : ℝ, ∏ α : Fin m, (∑ ν ∈ F α, a α ν * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))) = C) :
    ∀ α : Fin m, (F α).card = 1 := by
  have hne : ∀ α, (F α).Nonempty := by
    intro α
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 := hprod 0
    have hzero : ∏ β : Fin m, (∑ ν ∈ F β, a β ν * Complex.exp (Complex.I * (ν : ℂ) * (0 : ℂ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ α) (by simp [h])
    exact hC (h0.symm.trans hzero)
  have hprod_C : ∀ z : ℂ,
      ∏ α : Fin m, (∑ ν ∈ F α, a α ν * Complex.exp (Complex.I * (ν : ℂ) * z)) = C := by
    set g : ℂ → ℂ := fun z =>
      (∏ α : Fin m, (∑ ν ∈ F α, a α ν * Complex.exp (Complex.I * (ν : ℂ) * z))) - C
    have hg_an : AnalyticOnNhd ℂ g Set.univ := by
      intro z _
      refine (Finset.analyticAt_fun_prod _ fun α _ => ?_).sub analyticAt_const
      exact analyticOnNhd_exp_sum (F α) (a α) id z (Set.mem_univ z)
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hV_open, h0V, hVU⟩ := hU
      have hV_real : Complex.ofReal ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
        (hV_open.preimage Complex.continuous_ofReal).mem_nhds h0V
      rw [Metric.mem_nhds_iff] at hV_real
      obtain ⟨δ, hδ, hball⟩ := hV_real
      have hδ2 : (0 : ℝ) < δ / 2 := half_pos hδ
      refine ⟨((δ / 2 : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos hδ2, hδ]
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        exact ne_of_gt hδ2
      · show (∏ α : Fin m, ∑ ν ∈ F α, a α ν * Complex.exp (Complex.I * (ν : ℂ) * ((δ / 2 : ℝ) : ℂ))) - C = 0
        rw [hprod (δ / 2), sub_self]
    have hzero := hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (0 : ℂ)) hfreq
    intro z
    exact sub_eq_zero.1 (hzero (Set.mem_univ z))
  let νmax : Fin m → ℝ := fun α => (F α).max' (hne α)
  let νmin : Fin m → ℝ := fun α => (F α).min' (hne α)
  have hsum_max : ∑ α : Fin m, νmax α = 0 := by
    have hfactor : ∀ α : Fin m, Tendsto
        (fun τ : ℝ => Complex.exp (-(νmax α * τ : ℝ) : ℂ) *
          (∑ ν ∈ F α, a α ν * Complex.exp (Complex.I * (ν : ℂ) * (-Complex.I * (τ : ℂ)))))
        atTop (𝓝 (a α (νmax α))) := by
      intro α
      have hmem : νmax α ∈ F α := Finset.max'_mem (F α) (hne α)
      have hrew : ∀ τ : ℝ,
          Complex.exp (-(νmax α * τ : ℝ) : ℂ) *
            (∑ ν ∈ F α, a α ν * Complex.exp (Complex.I * (ν : ℂ) * (-Complex.I * (τ : ℂ)))) =
          a α (νmax α) + ∑ ν ∈ (F α).erase (νmax α),
            a α ν * Complex.exp (((ν - νmax α) * τ : ℝ) : ℂ) := by
        intro τ
        rw [Finset.mul_sum, ← Finset.add_sum_erase (F α) _ hmem]
        congr 1
        · have hI : Complex.I * -Complex.I = 1 := by simp
          rw [show Complex.exp (-(νmax α * τ : ℝ) : ℂ) *
                (a α (νmax α) * Complex.exp (Complex.I * (νmax α : ℂ) * (-Complex.I * (τ : ℂ)))) =
              a α (νmax α) * (Complex.exp (-(νmax α * τ : ℝ) : ℂ) *
                Complex.exp (Complex.I * (νmax α : ℂ) * (-Complex.I * (τ : ℂ)))) by ring]
          rw [← Complex.exp_add]
          have : (-(νmax α * τ : ℝ) : ℂ) + Complex.I * (νmax α : ℂ) * (-Complex.I * (τ : ℂ)) = 0 := by
            have h1 : Complex.I * (νmax α : ℂ) * (-Complex.I * (τ : ℂ)) =
                (Complex.I * -Complex.I) * ((νmax α : ℂ) * (τ : ℂ)) := by ring
            rw [h1, hI, one_mul]; push_cast; ring
          rw [this, Complex.exp_zero, mul_one]
        · apply Finset.sum_congr rfl; intro ν _
          have hI : Complex.I * -Complex.I = 1 := by simp
          rw [show Complex.exp (-(νmax α * τ : ℝ) : ℂ) *
                (a α ν * Complex.exp (Complex.I * (ν : ℂ) * (-Complex.I * (τ : ℂ)))) =
              a α ν * (Complex.exp (-(νmax α * τ : ℝ) : ℂ) *
                Complex.exp (Complex.I * (ν : ℂ) * (-Complex.I * (τ : ℂ)))) by ring]
          rw [← Complex.exp_add]
          congr 2
          have h1 : Complex.I * (ν : ℂ) * (-Complex.I * (τ : ℂ)) =
              (Complex.I * -Complex.I) * ((ν : ℂ) * (τ : ℂ)) := by ring
          rw [h1, hI, one_mul]; push_cast; ring
      simp_rw [hrew]
      have hrest : Tendsto
          (fun τ : ℝ => ∑ ν ∈ (F α).erase (νmax α),
            a α ν * Complex.exp (((ν - νmax α) * τ : ℝ) : ℂ))
          atTop (𝓝 0) := by
        rw [show (0 : ℂ) = ∑ _ν ∈ (F α).erase (νmax α), (0 : ℂ) by simp]
        apply tendsto_finsetSum
        intro ν hν
        have hlt : ν < νmax α := lt_of_le_of_ne
          (Finset.le_max' (F α) ν (Finset.mem_of_mem_erase hν)) (Finset.ne_of_mem_erase hν)
        simpa using (tendsto_cexp_ofReal_mul_zero (sub_neg.2 hlt)).const_mul (a α ν)
      simpa using tendsto_const_nhds.add hrest
    have hprod_tend : Tendsto
        (fun τ : ℝ => Complex.exp (((-(∑ α : Fin m, νmax α)) * τ : ℝ) : ℂ) * C)
        atTop (𝓝 (∏ α : Fin m, a α (νmax α))) := by
      have ht := tendsto_finsetProd Finset.univ (fun α _ => hfactor α)
      convert ht using 1
      ext τ
      rw [Finset.prod_mul_distrib, hprod_C (-Complex.I * (τ : ℂ)), ← Complex.exp_sum]
      congr 2
      push_cast; rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
    have hprod_ne : (∏ α : Fin m, a α (νmax α)) / C ≠ 0 :=
      div_ne_zero (Finset.prod_ne_zero_iff.2 (fun α _ => ha_ne α (νmax α) (Finset.max'_mem _ _))) hC
    have ht_div : Tendsto
        (fun τ : ℝ => Complex.exp (((-(∑ α : Fin m, νmax α)) * τ : ℝ) : ℂ))
        atTop (𝓝 ((∏ α : Fin m, a α (νmax α)) / C)) := by
      have := hprod_tend.div_const C
      simpa [mul_div_cancel_right₀ _ hC] using this
    have hneg0 := eq_zero_of_tendsto_exp_mul_atTop_ne_zero hprod_ne ht_div
    linarith
  have hsum_min : ∑ α : Fin m, νmin α = 0 := by
    have hfactor : ∀ α : Fin m, Tendsto
        (fun τ : ℝ => Complex.exp ((νmin α * τ : ℝ) : ℂ) *
          (∑ ν ∈ F α, a α ν * Complex.exp (Complex.I * (ν : ℂ) * (Complex.I * (τ : ℂ)))))
        atTop (𝓝 (a α (νmin α))) := by
      intro α
      have hmem : νmin α ∈ F α := Finset.min'_mem (F α) (hne α)
      have hrew : ∀ τ : ℝ,
          Complex.exp ((νmin α * τ : ℝ) : ℂ) *
            (∑ ν ∈ F α, a α ν * Complex.exp (Complex.I * (ν : ℂ) * (Complex.I * (τ : ℂ)))) =
          a α (νmin α) + ∑ ν ∈ (F α).erase (νmin α),
            a α ν * Complex.exp (((νmin α - ν) * τ : ℝ) : ℂ) := by
        intro τ
        rw [Finset.mul_sum, ← Finset.add_sum_erase (F α) _ hmem]
        congr 1
        · have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          rw [show Complex.exp ((νmin α * τ : ℝ) : ℂ) *
                (a α (νmin α) * Complex.exp (Complex.I * (νmin α : ℂ) * (Complex.I * (τ : ℂ)))) =
              a α (νmin α) * (Complex.exp ((νmin α * τ : ℝ) : ℂ) *
                Complex.exp (Complex.I * (νmin α : ℂ) * (Complex.I * (τ : ℂ)))) by ring]
          rw [← Complex.exp_add]
          have : ((νmin α * τ : ℝ) : ℂ) + Complex.I * (νmin α : ℂ) * (Complex.I * (τ : ℂ)) = 0 := by
            have h1 : Complex.I * (νmin α : ℂ) * (Complex.I * (τ : ℂ)) =
                (Complex.I * Complex.I) * ((νmin α : ℂ) * (τ : ℂ)) := by ring
            rw [h1, hI]; push_cast; ring
          rw [this, Complex.exp_zero, mul_one]
        · apply Finset.sum_congr rfl; intro ν _
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          rw [show Complex.exp ((νmin α * τ : ℝ) : ℂ) *
                (a α ν * Complex.exp (Complex.I * (ν : ℂ) * (Complex.I * (τ : ℂ)))) =
              a α ν * (Complex.exp ((νmin α * τ : ℝ) : ℂ) *
                Complex.exp (Complex.I * (ν : ℂ) * (Complex.I * (τ : ℂ)))) by ring]
          rw [← Complex.exp_add]
          congr 2
          have h1 : Complex.I * (ν : ℂ) * (Complex.I * (τ : ℂ)) =
              (Complex.I * Complex.I) * ((ν : ℂ) * (τ : ℂ)) := by ring
          rw [h1, hI]; push_cast; ring
      simp_rw [hrew]
      have hrest : Tendsto
          (fun τ : ℝ => ∑ ν ∈ (F α).erase (νmin α),
            a α ν * Complex.exp (((νmin α - ν) * τ : ℝ) : ℂ))
          atTop (𝓝 0) := by
        rw [show (0 : ℂ) = ∑ _ν ∈ (F α).erase (νmin α), (0 : ℂ) by simp]
        apply tendsto_finsetSum
        intro ν hν
        have hlt : νmin α < ν := lt_of_le_of_ne
          (Finset.min'_le (F α) ν (Finset.mem_of_mem_erase hν)) (Ne.symm (Finset.ne_of_mem_erase hν))
        simpa using (tendsto_cexp_ofReal_mul_zero (sub_neg.2 hlt)).const_mul (a α ν)
      simpa using tendsto_const_nhds.add hrest
    have hprod_tend : Tendsto
        (fun τ : ℝ => Complex.exp (((∑ α : Fin m, νmin α) * τ : ℝ) : ℂ) * C)
        atTop (𝓝 (∏ α : Fin m, a α (νmin α))) := by
      have ht := tendsto_finsetProd Finset.univ (fun α _ => hfactor α)
      convert ht using 1
      ext τ
      rw [Finset.prod_mul_distrib, hprod_C (Complex.I * (τ : ℂ)), ← Complex.exp_sum]
      congr 2
      push_cast; rw [← Finset.sum_mul]
    have hprod_ne : (∏ α : Fin m, a α (νmin α)) / C ≠ 0 :=
      div_ne_zero (Finset.prod_ne_zero_iff.2 (fun α _ => ha_ne α (νmin α) (Finset.min'_mem _ _))) hC
    have ht_div : Tendsto
        (fun τ : ℝ => Complex.exp (((∑ α : Fin m, νmin α) * τ : ℝ) : ℂ))
        atTop (𝓝 ((∏ α : Fin m, a α (νmin α)) / C)) := by
      have := hprod_tend.div_const C
      simpa [mul_div_cancel_right₀ _ hC] using this
    exact eq_zero_of_tendsto_exp_mul_atTop_ne_zero hprod_ne ht_div
  have hdiff_zero : ∑ α : Fin m, (νmax α - νmin α) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_max, hsum_min, sub_self]
  have hdiff_nn : ∀ α ∈ (Finset.univ : Finset (Fin m)), 0 ≤ νmax α - νmin α :=
    fun α _ => sub_nonneg.2 (Finset.min'_le _ _ (Finset.max'_mem _ _))
  have heq_all := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).1 hdiff_zero
  intro α
  have hα : νmax α = νmin α := sub_eq_zero.1 (heq_all α (Finset.mem_univ α))
  have hsub : F α = {νmin α} := by
    ext ν
    simp only [Finset.mem_singleton]
    constructor
    · intro hν
      have h1 : νmin α ≤ ν := Finset.min'_le _ _ hν
      have h2 : ν ≤ νmax α := Finset.le_max' _ _ hν
      linarith
    · intro hν; rw [hν]; exact Finset.min'_mem _ _
  rw [hsub, Finset.card_singleton]

end O13Battery
